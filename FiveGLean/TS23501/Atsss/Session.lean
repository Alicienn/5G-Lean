/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.UserPlane.Addressing

/-!
# TS 23.501: Multi-Access PDU Sessions (clauses 5.32.1 to 5.32.4 and 5.32.7)

Establishment of MA PDU Sessions over 3GPP and non-3GPP accesses, the rules the
network provides, GBR QoS Flows across accesses and EPS interworking.
-/

namespace FiveGLean.TS23501.Atsss

open FiveGLean.Spec
open FiveGLean.TS23501 (PduType)

/-- The two accesses of an MA PDU Session. -/
inductive Leg where
  | threeGpp
  | non3Gpp
  deriving DecidableEq, Repr

def Leg.other : Leg → Leg
  | .threeGpp => .non3Gpp
  | .non3Gpp => .threeGpp

@[simp] theorem Leg.other_other (l : Leg) : l.other.other = l := by cases l <;> rfl

/-! ## Clause 5.32.1: general -/

/-- Optional support of ATSSS. -/
@[req "REQ-23501-5.32.1-001"]
structure AtsssSupport where
  ue : Bool
  network : Bool
  deriving DecidableEq, Repr

/-- An MA PDU Session: a PDU Session with user plane resources possibly on two
access networks, at any time on both, one or none. -/
@[req "REQ-23501-5.32.1-002" "REQ-23501-5.32.2-028"]
structure MaSession where
  id : Nat
  type : PduType
  up3Gpp : Bool := false
  upNon3Gpp : Bool := false
  /-- The 3GPP leg may use a PDN connection in EPC, without QoS
  differentiation there. -/
  epsLeg : Bool := false
  deriving DecidableEq, Repr

/-- IPv4, IPv6, IPv4v6 and Ethernet MA PDU Sessions exist, not Unstructured. -/
@[req "REQ-23501-5.32.1-004" "REQ-23501-5.32.1-008"]
def typeAllowed (t : PduType) : Bool := t != .unstructured

/-- A UE may ask for an MA PDU Session with one or two accesses registered. -/
@[req "REQ-23501-5.32.1-003"]
def mayRequestMa (s : AtsssSupport) (registered : List Leg) : Bool :=
  s.ue && !registered.isEmpty

/-- LADN: an MA PDU Session request is rejected, and the "Network-Upgrade
Allowed" indication is not forwarded to the SMF. -/
@[req "REQ-23501-5.32.1-005" "REQ-23501-5.32.1-006"]
def amfOnLadn (ladn maRequest upgradeAllowed : Bool) : Option Bool :=
  if ladn && maRequest then none else some (upgradeAllowed && !ladn)

theorem ladn_ma_rejected (u) : amfOnLadn true true u = none := rfl

/-- With the 3GPP leg in EPC (or the non-3GPP one), the session uses the PDN
connection's resources; the SMF updates rules to the absence of QoS
differentiation on 3GPP. -/
@[req "REQ-23501-5.32.1-007" "REQ-23501-5.32.1-009"]
def qosDifferentiationOn (s : MaSession) (l : Leg) : Bool := !(l == .threeGpp && s.epsLeg)

/-! ## Clause 5.32.2: establishment -/

/-- A UE's registrations: the PLMN per access. -/
structure Registrations where
  threeGpp : Option Nat
  non3Gpp : Option Nat
  deriving DecidableEq, Repr

/-- The accesses over which the UE sends PDU Session Establishment Requests, in
order: with the same PLMN either leg first, then the other; with different
PLMNs one first, the other after establishment; with one registration, that
one. -/
@[req "REQ-23501-5.32.2-001" "REQ-23501-5.32.2-002" "REQ-23501-5.32.2-003"
  "REQ-23501-5.32.2-004"]
def requestLegs (r : Registrations) (first : Leg) : List Leg :=
  match r.threeGpp, r.non3Gpp with
  | some _, some _ => [first, first.other]
  | some _, none => [.threeGpp]
  | none, some _ => [.non3Gpp]
  | none, none => []

/-- After registering over the second access the UE adds resources there. -/
@[req "REQ-23501-5.32.2-005"]
def MaSession.addLeg (s : MaSession) : Leg → MaSession
  | .threeGpp => { s with up3Gpp := true }
  | .non3Gpp => { s with upNon3Gpp := true }

/-- The capabilities the UE sends with the request. -/
@[req "REQ-23501-5.32.2-006"]
structure UeAtsssCapabilities where
  functionalities : List String
  modes : List String
  performancePerQosFlow : Bool := false
  deriving DecidableEq, Repr

/-- How the network's activated functionalities restrict the default rules. -/
inductive Activation where
  | mptcp
  | mpquicUdp
  | atsssLlOnlyActiveStandby
  | other
  deriving DecidableEq, Repr

/-- What the network provides to the UE on activation. -/
structure ProvidedRules where
  /-- A rule for traffic the main functionality does not carry (non-MPTCP or
  non-MPQUIC-UDP), with the functionalities it may use. -/
  restFunctionalities : List String
  measurementInfo : Bool
  activeStandbyRule : Bool
  deriving DecidableEq, Repr

/-- With MPTCP or MPQUIC active the network gives a rule for the remaining
traffic using the other functionalities; with only ATSSS-LL Active-Standby a
rule saying how the traffic is steered. -/
@[req "REQ-23501-5.32.2-007" "REQ-23501-5.32.2-008" "REQ-23501-5.32.2-009"
  "REQ-23501-5.32.2-010"]
def rulesForMptcp (selected : List String) (measure : Bool) : ProvidedRules :=
  ⟨selected.filter fun f => f == "ATSSS-LL" || f == "MPQUIC-UDP" || f == "MPQUIC-IP",
    measure, false⟩

@[req "REQ-23501-5.32.2-012" "REQ-23501-5.32.2-013" "REQ-23501-5.32.2-014"]
def rulesForMpquicUdp (selected : List String) (measure : Bool) : ProvidedRules :=
  ⟨selected.filter fun f => f == "ATSSS-LL" || f == "MPTCP" || f == "MPQUIC-IP",
    measure, false⟩

@[req "REQ-23501-5.32.2-011" "REQ-23501-5.32.2-015" "REQ-23501-5.32.2-017"
  "REQ-23501-5.32.2-019"]
def rulesForActiveStandbyOnly (measure : Bool) : ProvidedRules := ⟨["ATSSS-LL"], measure, true⟩

/-- In every case the UE receives at least one ATSSS rule, possibly with
measurement assistance. -/
@[req "REQ-23501-5.32.2-016" "REQ-23501-5.32.2-018" "REQ-23501-5.32.2-020"
  "REQ-23501-5.32.2-021"]
def atsssRuleCount (rules : List Nat) : Bool := !rules.isEmpty

/-- The S-NSSAI requested must be allowed on both accesses, else the session is
not established. -/
@[req "REQ-23501-5.32.2-022" "REQ-23501-5.32.2-023"]
def mayEstablish (allowed3Gpp allowedNon3Gpp : List Nat) (snssai : Option Nat) : Bool :=
  match snssai with
  | some s => allowed3Gpp.contains s && allowedNon3Gpp.contains s
  | none => true

/-- Without dynamic PCC the SMF derives ATSSS and N4 rules from local
configuration; the UE gets the uplink rules and the UPF the downlink ones. -/
@[req "REQ-23501-5.32.2-024" "REQ-23501-5.32.2-025" "REQ-23501-5.32.2-026"]
def rulesFor (pcf : Option (List Nat × List Nat)) (localCfg : List Nat × List Nat) :
    List Nat × List Nat :=
  pcf.getD localCfg

/-- When UP security protection is required, the SMF only confirms the MA PDU
session if it can be provided on both accesses. -/
@[req "REQ-23501-5.32.2-027"]
def confirmMa (securityRequired securityOnBoth : Bool) : Bool := !securityRequired || securityOnBoth

/-- How user plane resources of a leg come back. -/
inductive LegActivation where
  | pduSessionEstablishment (sessionId : Nat)
  | ueServiceRequest
  | networkServiceRequest
  deriving DecidableEq, Repr

/-- Adding a leg uses an Establishment Request with the session ID; re-activation
a UE or network triggered Service Request, which can also move the non-3GPP
resources of single access sessions. -/
@[req "REQ-23501-5.32.2-029" "REQ-23501-5.32.2-030" "REQ-23501-5.32.2-031"
  "REQ-23501-5.32.2-032"]
def activation (s : MaSession) (byNetwork legEverEstablished : Bool) : LegActivation :=
  if byNetwork then .networkServiceRequest
  else if legEverEstablished then .ueServiceRequest else .pduSessionEstablishment s.id

/-- The ATSSS rules of a UE, by Rule ID. -/
abbrev RuleSet := List (Nat × Nat)

/-- The SMF adds, updates or removes individual rules. -/
@[req "REQ-23501-5.32.2-033"]
def RuleSet.apply (r : RuleSet) (id : Nat) : Option Nat → RuleSet
  | some v => (id, v) :: r.filter (·.1 != id)
  | none => r.filter (·.1 != id)

theorem RuleSet.lookup_updated (r : RuleSet) (i v) : (r.apply i (some v)).lookup i = some v := by
  simp [RuleSet.apply]

/-- How an MA PDU Session comes to exist: on request, by network upgrade of a
single access request, or at a modification when moving from EPS. -/
@[req "REQ-23501-5.32.2-034" "REQ-23501-5.32.2-035" "REQ-23501-5.32.2-036"]
inductive MaOrigin where
  | ueRequest
  | networkUpgrade
  | epsMobilityModification
  deriving DecidableEq, Repr

/-- Without ATSSS support the UE does not request an MA PDU Session. -/
@[req "REQ-23501-5.32.2-037"]
def ueRequestIndication (s : AtsssSupport) (wants : Bool) : Bool := s.ue && wants

/-- Non-3GPP access path switching: only when the AMF indicates support, using
the capability learnt over non-3GPP with different PLMNs; the UE may ask to keep
using the old AN resources when a serving SMF supports switching. -/
@[req "REQ-23501-5.32.2-038" "REQ-23501-5.32.2-039" "REQ-23501-5.32.2-040"]
def pathSwitch (amfSupports3Gpp amfSupportsNon3Gpp differentPlmns smfSupports : Bool) :
    Bool × Bool :=
  let supported := if differentPlmns then amfSupportsNon3Gpp else amfSupports3Gpp
  (supported, supported && smfSupports)

/-- A URSP rule preferring "Multi-Access" triggers an MA PDU Session request. -/
@[req "REQ-23501-5.32.2-041" "REQ-23501-5.32.2-042"]
def ueRequestsMa (s : AtsssSupport) (urspMultiAccess : Bool) : Bool := s.ue && urspMultiAccess

/-! ## Clauses 5.32.3 and 5.32.4: policy and QoS -/

/-- With dynamic PCC the PCF's PCC rules carry MA PDU Session Control
information steering both directions. -/
@[req "REQ-23501-5.32.3-001"]
structure MaControl where
  steeringMode : String
  functionality : String
  deriving DecidableEq, Repr

/-- The same QFI is used on both accesses; a flow is Non-GBR or GBR. -/
@[req "REQ-23501-5.32.4-001" "REQ-23501-5.32.4-002"]
structure MaFlow where
  qfi : Nat
  gbr : Bool
  /-- Accesses the PCC rule allows. -/
  allowed : List Leg
  notificationControl : Bool := false
  deriving DecidableEq, Repr

/-- What the SMF does with a GBR flow when resources are lacking. -/
inductive GbrAction where
  | keep
  | move (to : Leg)
  | release
  | releaseAndNotifyResourceFailure
  deriving DecidableEq, Repr

/-- A GBR flow on `current`: with the current access failing, move it when the
rule allows the other access, which is available; else release it and report
the PCC rule removal. When both accesses lack resources it is released. -/
@[req "REQ-23501-5.32.4-005" "REQ-23501-5.32.4-007" "REQ-23501-5.32.4-008"
  "REQ-23501-5.32.4-009"]
def gbrOnCurrentFailure (f : MaFlow) (current : Leg) (otherAvailable : Bool) : GbrAction :=
  if f.allowed.contains current.other && otherAvailable then .move current.other else .release

/-- An unavailable access alone releases nothing while the flow is on the other,
and nothing is reported about GFBR. -/
@[req "REQ-23501-5.32.4-016"]
def gbrOnLegUnavailable (f : MaFlow) (current lost : Leg) (otherAvailable : Bool) : GbrAction :=
  if lost != current then .keep else gbrOnCurrentFailure f current otherAvailable

@[req "REQ-23501-5.32.4-015"]
theorem gbr_both_unavailable (f : MaFlow) (c : Leg) : gbrOnLegUnavailable f c c false = .release := by
  simp [gbrOnLegUnavailable, gbrOnCurrentFailure]

theorem gbr_move_allowed (f c o l) (h : gbrOnCurrentFailure f c o = .move l) :
    l ∈ f.allowed ∧ l = c.other := by
  unfold gbrOnCurrentFailure at h
  split at h
  · rename_i cond
    cases h
    simp only [Bool.and_eq_true, List.contains_iff_mem] at cond
    exact ⟨cond.1, rfl⟩
  · cases h

/-- What the SMF tells the PCF. -/
inductive PcfReport where
  | resourceAllocationFailure (leg : Leg)
  | ruleRemoved
  | gfbrNotGuaranteed
  | gfbrGuaranteedAgain
  deriving DecidableEq, Repr

/-- Resources missing on one access are reported with its Access Type; the SMF
provides the QoS profile to the other access to move the flow there. -/
@[req "REQ-23501-5.32.4-003" "REQ-23501-5.32.4-004" "REQ-23501-5.32.4-006"
  "REQ-23501-5.32.4-010"]
def onAllocationFailure (failed : Leg) : PcfReport := .resourceAllocationFailure failed

/-- When the other access does not accept the QoS profile: without Notification
Control release and report removal; with it, notify, later confirm on
acceptance, or delete. -/
@[req "REQ-23501-5.32.4-011" "REQ-23501-5.32.4-012" "REQ-23501-5.32.4-013"
  "REQ-23501-5.32.4-014"]
def onProfileAnswer (f : MaFlow) (accepted : Bool) : List PcfReport × Bool :=
  match f.notificationControl, accepted with
  | _, true => ([.gfbrGuaranteedAgain], true)
  | false, false => ([.ruleRemoved], false)
  | true, false => ([.gfbrNotGuaranteed, .ruleRemoved], false)

/-- QoS rules may come over one access; with MPTCP or MPQUIC the derived QoS rule
uses the MA PDU Session address and the final destination. -/
@[req "REQ-23501-5.32.4-017" "REQ-23501-5.32.4-018"]
def derivedRuleKey (maAddress finalDestination : Nat) : Nat × Nat := (maAddress, finalDestination)

/-! ## Clause 5.32.7: EPS interworking -/

/-- Which core serves each access leg. -/
structure LegCores where
  threeGppInEpc : Bool
  non3GppInEpc : Bool
  deriving DecidableEq, Repr

/-- A PDN connection may become an MA PDU Session on transfer to 5GS when both
sides support ATSSS; the SMF+PGW-C decides from capability, subscription and
policy. -/
@[req "REQ-23501-5.32.7.1-001" "REQ-23501-5.32.7.2-004"]
def upgradeOnTransfer (s : AtsssSupport) (subscribed policy : Bool) : Bool :=
  s.ue && s.network && subscribed && policy

/-- With 3GPP access in EPC and non-3GPP in 5GC the session has resources on
both; the SMF may move traffic to non-3GPP; back in 5GS the 3GPP leg is added by
establishment. -/
@[req "REQ-23501-5.32.7.2-001" "REQ-23501-5.32.7.2-002" "REQ-23501-5.32.7.2-003"]
def moveToNon3Gpp (s : MaSession) (available : Bool) : Leg :=
  if available && s.upNon3Gpp then .non3Gpp else .threeGpp

/-- With the non-3GPP leg through ePDG/EPC and a move to EPS: keep the session
if EPC supports both legs, else release one leg; the UE adds no extra EPC
leg. -/
@[req "REQ-23501-5.32.7.2-005" "REQ-23501-5.32.7.2-006" "REQ-23501-5.32.7.2-007"]
def onBothInEpc (bothLegsSupported : Bool) (releaseChoice : Leg) : Option Leg :=
  if bothLegsSupported then none else some releaseChoice

/-- The options of a UE moving from 5GS to EPS and back. -/
inductive EpsMove where
  | handoverMaToEps
  | stayInFiveGsReportUnavailable
  deriving DecidableEq, Repr

@[req "REQ-23501-5.32.7.3-001" "REQ-23501-5.32.7.3-002" "REQ-23501-5.32.7.3-003"]
def onMoveToEps (transfer : Bool) : EpsMove × List Leg :=
  if transfer then (.handoverMaToEps, [.threeGpp, .non3Gpp])
  else (.stayInFiveGsReportUnavailable, [.non3Gpp])

/-- Back in 5GS the PDN connection is transferred, asking for an MA PDU Session
(or allowing an upgrade) when it was not already its 3GPP leg. -/
@[req "REQ-23501-5.32.7.3-004" "REQ-23501-5.32.7.3-005"]
def requestIndicationAfterEps (wasMaLeg policyForSingle : Bool) : Option String :=
  if wasMaLeg then none
  else some (if policyForSingle then "MA PDU Request" else "MA PDU Network-Upgrade Allowed")

end FiveGLean.TS23501.Atsss
