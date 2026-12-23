/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.PolicyAssociation

/-!
# TS 23.502: background data transfer, spending limits, UE policy associations
and application triggered policy (clauses 4.16.7 to 4.16.16)
-/

namespace FiveGLean.TS23502.PolicyServices

open FiveGLean.Spec
open FiveGLean.TS23502.PolicyAssociation

/-- A stored background data transfer policy. -/
structure BdtPolicy where
  reference : Nat
  asp : Nat
  window : Nat
  lowEnergy : Bool := false
  deriving DecidableEq, Repr

/-- The request for notification asks for BDT warning notifications, which the
PCF may then send. -/
@[req "REQ-23502-4.16.7.2-001" "REQ-23502-4.16.7.2-002"]
def warnAf (requested degraded : Bool) : Bool := requested && degraded

/-- The H-PCF may query the stored policies of all ASPs and request network
performance analytics for the desired window and area. -/
@[req "REQ-23502-4.16.7.2-003" "REQ-23502-4.16.7.2-004"]
def negotiationInputs (useUdr useNwdaf : Bool) : List Action :=
  (if useUdr then [.udrQuery] else []) ++ (if useNwdaf then [.nwdafSubscribe] else [])

/-- The AF may change the energy indicator to withdraw its interest in low energy
windows; the H-PCF may take it into account at reselection. -/
@[req "REQ-23502-4.16.7.2-005" "REQ-23502-4.16.7.2-006"]
def reselect (energyInterest : Bool) (candidates : List BdtPolicy) : List BdtPolicy :=
  if energyInterest then candidates.filter (·.lowEnergy) else candidates

/-- The BDT warning procedure: with no new candidate, the previous policy is kept
and nothing is sent to the ASP. -/
@[req "REQ-23502-4.16.7.3-001" "REQ-23502-4.16.7.3-002"]
def bdtWarning (previous : BdtPolicy) (candidates : List BdtPolicy) :
    BdtPolicy × Option (List BdtPolicy) :=
  if candidates.isEmpty then (previous, none) else (previous, some candidates)

/-- The CHF drives policy decisions by policy counter statuses; it may give pending
statuses that apply later. -/
structure CounterStatus where
  counter : Nat
  status : Nat
  pending : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- Status applying at time `t`: among the pending statuses whose activation time
has passed, the one activated latest, in whatever order the CHF listed them; else
the current one. -/
@[req "REQ-23502-4.16.8.1-001" "REQ-23502-4.16.8.5-001"]
def statusAt (s : CounterStatus) (t : Nat) : Nat :=
  ((s.pending.filter (·.1 ≤ t)).foldl (fun best e => if best.1 ≤ e.1 then e else best)
    (0, s.status)).2

#guard statusAt ⟨1, 0, [(20, 2), (10, 1)]⟩ 30 = 2

theorem statusAt_no_pending (c v t : Nat) : statusAt ⟨c, v, []⟩ t = v := rfl

/-- Scenarios that establish a UE Policy Association. -/
inductive UePolicyScenario where
  | initialRegistration
  | amfRelocationWithPcfChange
  | epsTo5gs
  | indicatorEnabled
  deriving DecidableEq, Repr

/-- The UE Policy Association is established in the listed scenarios: in the first
three when the AMF has none yet, and when the indicator is turned on. -/
@[req "REQ-23502-4.16.11.1-001" "REQ-23502-4.16.11.1-002" "REQ-23502-4.16.11.1-003"
  "REQ-23502-4.16.11.1-004"]
def needsUePolicy (s : UePolicyScenario) (hasAssociation : Bool) : Bool :=
  match s with
  | .initialRegistration | .amfRelocationWithPcfChange | .epsTo5gs => !hasAssociation
  | .indicatorEnabled => true

/-- A change of the indicator received from the UDM while registered, from
disabled to enabled. -/
@[req "REQ-23502-4.16.11.1-005" "REQ-23502-4.16.11.1-006"]
def indicatorTurnedOn (old new registered : Bool) : Bool := !old && new && registered

/-- Capabilities of the UE relevant for the UE Policy Association. -/
structure UeCapabilities where
  andsp : Bool
  urspReporting : Bool
  urspInEps : Bool
  n3iwfBySlice : Bool
  tngfBySlice : Bool
  deriving DecidableEq, Repr

/-- The create request of the AMF. -/
structure UePolicyRequest where
  supi : Nat
  internalGroups : List Nat
  psis : List Nat
  osId : Option Nat
  capabilities : UeCapabilities
  hPcfId : Option Nat := none
  notifyProvisioning : Bool := false
  deriving DecidableEq, Repr

/-- The create request carries identity, location data, group list and the UE
Policy Container; in roaming the AMF may add the selected H-PCF, it forwards the
slice based N3IWF and TNGF selection capabilities and may ask to be notified when
ANDSP provisioning has finished. -/
@[req "REQ-23502-4.16.11.1-007" "REQ-23502-4.16.11.1-008" "REQ-23502-4.16.11.1-009"
  "REQ-23502-4.16.11.1-010"]
def createUePolicy (supi : Nat) (groups psis : List Nat) (os : Option Nat)
    (c : UeCapabilities) (hpcf : Option Nat) (notify : Bool) : UePolicyRequest :=
  { supi, internalGroups := groups, psis, osId := os, capabilities := c,
    hPcfId := hpcf, notifyProvisioning := notify }

/-- Capabilities survive the forwarding. -/
theorem createUePolicy_capabilities (supi : Nat) (g p : List Nat) (os : Option Nat)
    (c : UeCapabilities) (h : Option Nat) (n : Bool) :
    (createUePolicy supi g p os c h n).capabilities = c := rfl

/-- UE context policy control data held in the UDR. -/
structure UeContextData where
  pei : Nat
  osId : Option Nat
  capabilities : UeCapabilities
  deriving DecidableEq, Repr

/-- The H-PCF stores the UE context data received at initial registration and may
read it back after an AMF and PCF change; the H-UDR returns the subscribed data. -/
@[req "REQ-23502-4.16.11.1-011" "REQ-23502-4.16.11.1-012" "REQ-23502-4.16.11.1-013"
  "REQ-23502-4.16.11.1-017"]
def ueContext (stored : Option UeContextData) (received : Option UeContextData) :
    Option UeContextData := received <|> stored

/-- A V-PCF may fetch the URSP guidance of inbound roamers' PLMN, and the H-PCF
may hand the V-PCF the ANDSP indication that the request lacked. -/
@[req "REQ-23502-4.16.11.1-014" "REQ-23502-4.16.11.1-018"]
def andspIndication (inRequest inUdr : Option Bool) : Option Bool := inRequest <|> inUdr

/-- The create response may carry policy control request triggers, the PCF may
register in the BSF if it did not at the AM association, and get or store the 5G
VN group data for each Internal Group ID. -/
@[req "REQ-23502-4.16.11.1-015" "REQ-23502-4.16.11.1-016" "REQ-23502-4.16.11.1-019"
  "REQ-23502-4.16.11.1-020"]
def vnGroupCache (cache : List (Nat × List Nat)) (groups : List Nat)
    (fetch : Nat → List Nat) : List (Nat × List Nat) :=
  groups.foldl (fun acc g => if acc.any (·.1 == g) then acc else acc ++ [(g, fetch g)]) cache

/-- The PCF may subscribe to the subscription data, the VN group data and the
analytics. -/
@[req "REQ-23502-4.16.11.1-021" "REQ-23502-4.16.11.1-022" "REQ-23502-4.16.11.1-023"]
def ueSubscriptions (p : PcfPolicy) : List Action :=
  (if p.subscribesUdr then [.udrSubscribe] else []) ++
  (if p.usesNwdaf && !p.roaming then [.nwdafSubscribe] else [])

/-- The UE policy container and its destination. -/
structure UePolicyUpdate where
  container : List UInt8
  triggers : List String
  viaVpcf : Bool
  deriving DecidableEq, Repr

/-- AMF initiated modification: the AMF may add the selected H-PCF and the slice
capabilities; the H-PCF sends the container in the update notification when
roaming. -/
@[req "REQ-23502-4.16.12.1.1-001" "REQ-23502-4.16.12.1.1-002" "REQ-23502-4.16.12.1.1-003"
  "REQ-23502-4.16.12.1.1-004"]
def ueUpdate (p : PcfPolicy) (container : List UInt8) (triggers : List String) :
    UePolicyUpdate := { container, triggers, viaVpcf := p.roaming }

/-- A modification carrying the UE policy container, with or without AMF
relocation. -/
@[req "REQ-23502-4.16.12.1.1-005" "REQ-23502-4.16.12.1.2-001" "REQ-23502-4.16.12.1.2-002"
  "REQ-23502-4.16.12.1.2-003"]
def relocationMatch (met : Bool) (info : String) : Option String :=
  if met then some info else none

/-- The roaming H-PCF sends the container through the V-PCF. -/
@[req "REQ-23502-4.16.12.1.2-004" "REQ-23502-4.16.12.2-005" "REQ-23502-4.16.12.2-006"]
theorem ueUpdate_roaming (p : PcfPolicy) (c : List UInt8) (t : List String)
    (h : p.roaming = true) : (ueUpdate p c t).viaVpcf = true := h

/-- PCF initiated modification: after a group data change every association of the
group members is updated. -/
@[req "REQ-23502-4.16.12.2-001" "REQ-23502-4.16.12.2-002" "REQ-23502-4.16.12.2-003"
  "REQ-23502-4.16.12.2-004"]
def affected (associations : List (Nat × Nat)) (group : Nat) : List Nat :=
  (associations.filter (·.2 == group)).map (·.1)

/-- New triggers and the service parameters of the V-PCF feed the URSP rules. -/
@[req "REQ-23502-4.16.12.2-007" "REQ-23502-4.16.12.2-008" "REQ-23502-4.16.12.2-009"
  "REQ-23502-4.16.12.2-010"]
def urspRules (hRules vParams : List String) : List String := hRules ++ vParams

/-- AMF initiated termination of the UE Policy Association. -/
@[req "REQ-23502-4.16.13.1-001" "REQ-23502-4.16.13.1-002" "REQ-23502-4.16.13.1-003"
  "REQ-23502-4.16.13.1-004"]
def terminateUePolicy (p : PcfPolicy) (amAssociationRemains countersRemain : Bool) :
    List Action :=
  (if p.subscribesUdr then [.udrUnsubscribe] else []) ++
  (if p.registersBsf && !amAssociationRemains then [.bsfDeregister] else []) ++
  (if p.storesCounters then [.udrStoreCounters] else []) ++
  (if p.usesNwdaf && !p.roaming then [.nwdafUnsubscribe] else []) ++
  (if p.usesChf then [if countersRemain then .chfModifyReport else .chfTerminateReport] else [])

/-- The PCF deregisters from the BSF only when no AM association for the UE
remains; counters may be stored and analytics unsubscribed. -/
@[req "REQ-23502-4.16.13.1-005" "REQ-23502-4.16.13.1-006" "REQ-23502-4.16.13.1-007"
  "REQ-23502-4.16.13.1-008"]
theorem bsf_kept_with_am (p : PcfPolicy) (c : Bool) :
    Action.bsfDeregister ∉ terminateUePolicy p true c := by
  cases p; cases c <;> simp [terminateUePolicy]

/-- A PCF initiated removal deletes the UE policies, keeps the association with a
default profile, or notifies the AMF of the removal. -/
inductive Removal where
  | removeAndNotify
  | keepWithDefault
  deriving DecidableEq, Repr

/-- What a PCF does when it decides to remove the UE policies. -/
@[req "REQ-23502-4.16.13.2-001" "REQ-23502-4.16.13.2-002" "REQ-23502-4.16.13.2-003"
  "REQ-23502-4.16.13.2-004"]
def removeUePolicy (defaultProfile : Bool) : Removal :=
  if defaultProfile then .keepWithDefault else .removeAndNotify

/-- No access and mobility policy change from application traffic in home routed
PDU Sessions. -/
@[req "REQ-23502-4.16.14.1-001"]
def mayChangeAm (homeRouted : Bool) : Bool := !homeRouted

/-- How the PCF for the UE learns of SM Policy Associations. -/
inductive Discovery where
  | bsfSubscription
  | bindingViaAmf
  deriving DecidableEq, Repr

/-- The PCF subscribes to the BSF or provides its binding to the AMF, then may
change the access and mobility policy (for example the RFSP index) on reports. -/
@[req "REQ-23502-4.16.14.2.1-001" "REQ-23502-4.16.14.2.1-002" "REQ-23502-4.16.14.2.2-001"
  "REQ-23502-4.16.14.2.2-002"]
def onReport (viaBsf : Bool) (rfsp : Nat) (newRfsp : Option Nat) : Discovery × Nat :=
  (if viaBsf then .bsfSubscription else .bindingViaAmf, newRfsp.getD rfsp)

/-- A planned data transfer with QoS requirements policy. -/
structure PdtqPolicy where
  reference : Nat
  selected : Bool := false
  deriving DecidableEq, Repr

/-- The AF selects one of several PDTQ policies, or none; the selection is
reported to the PCF and stored. -/
@[req "REQ-23502-4.16.15.1-001" "REQ-23502-4.16.15.1-002" "REQ-23502-4.16.15.1-003"]
def selectPdtq (candidates : List PdtqPolicy) (choice : Option Nat) : List PdtqPolicy :=
  candidates.map fun p => { p with selected := choice == some p.reference }

/-- At most the chosen reference is selected. -/
theorem selectPdtq_only_choice (c : List PdtqPolicy) (r : Nat) (p : PdtqPolicy)
    (h : p ∈ selectPdtq c (some r)) (hs : p.selected = true) : p.reference = r := by
  simp only [selectPdtq, List.mem_map] at h
  obtain ⟨q, _, rfl⟩ := h
  simp only [beq_iff_eq, Option.some.injEq] at hs
  exact hs.symm

/-- Negotiation: the NEF authorizes the AF, maps the ASP to DNN and S-NSSAI (else
the PCF does), and the PCF analytics filter may carry them. -/
@[req "REQ-23502-4.16.15.2.1-001" "REQ-23502-4.16.15.2.1-002" "REQ-23502-4.16.15.2.1-003"
  "REQ-23502-4.16.15.2.1-004"]
def mapAsp (authorized : Bool) (nefMap pcfMap : Option (Nat × Nat)) : Option (Nat × Nat) :=
  if authorized then nefMap <|> pcfMap else none

/-- The analytics filter carries the DNN, S-NSSAI and application, and the
reference is stored with the policy. -/
@[req "REQ-23502-4.16.15.2.1-005" "REQ-23502-4.16.15.2.1-006"]
def storePdtq (udr : List PdtqPolicy) (p : PdtqPolicy) : List PdtqPolicy :=
  udr.filter (·.reference != p.reference) ++ [p]

/-- PDTQ warning: with no new candidate the previous policy is kept and the AF
response only carries the reference. -/
@[req "REQ-23502-4.16.15.2.2-001" "REQ-23502-4.16.15.2.2-002" "REQ-23502-4.16.15.2.2-003"]
def pdtqWarning (previous : PdtqPolicy) (candidates : List PdtqPolicy) :
    Nat × Option (List PdtqPolicy) :=
  (previous.reference, if candidates.isEmpty then none else some candidates)

/-- Forwarding of URSP enforcement reports to the PCF for the UE: subscribe at the
BSF, or give the PCF binding to the AMF, possibly for several DNN/S-NSSAI. -/
@[req "REQ-23502-4.16.16.2-001" "REQ-23502-4.16.16.2-002" "REQ-23502-4.16.16.2-003"
  "REQ-23502-4.16.16.2-004"]
def urspSubscriptions (supi : Nat) (combos : List (Nat × Nat)) : List (Nat × Nat × Nat) :=
  combos.map fun c => (supi, c.1, c.2)

/-- With local breakout the H-PCF asks the V-PCF, by a policy control request
trigger, to forward the reported connection capabilities. -/
@[req "REQ-23502-4.16.16.3-001" "REQ-23502-4.16.16.3-002" "REQ-23502-4.16.16.3-003"]
def forwardToHpcf (requested : Bool) (capabilities : List Nat) : List Nat :=
  if requested then capabilities else []

end FiveGLean.TS23502.PolicyServices
