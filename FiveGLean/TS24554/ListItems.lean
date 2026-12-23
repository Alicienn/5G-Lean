/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.DiscoveryMatchReport
import FiveGLean.TS24554.DiscoveryResources
import FiveGLean.TS24554.LinkQos
import FiveGLean.TS24554.MultiHopRouting

/-!
# TS 24.554: conditions and fields given as list items

Sentences that appear as list items of a condition or of a parameter list: match report
counters, radio resources in a PLMN to be selected, preconditions of link procedures, QoS
information and monitoring in limited service.
-/

namespace FiveGLean.TS24554.ListItems

open Discovery

/-! ## The counter of a match report (6.2.8 to 6.2.10) -/

/-- Both candidates share the 27 upper bits of the lower layer time and the 4 received
bits, and differ in bit 28. -/
@[req "REQ-24554-6.2.8.2-015" "REQ-24554-6.2.8.2-016" "REQ-24554-6.2.8.2-017"
  "REQ-24554-6.2.8.2-018"]
theorem open_candidates (time : BitVec 32) (lsb : BitVec 4) :
    (counterCandidate time lsb 0).extractLsb' 4 1 = 0 ∧
    (counterCandidate time lsb 1).extractLsb' 4 1 = 1 := by
  unfold counterCandidate
  constructor <;> bv_decide

@[req "REQ-24554-6.2.8.2-019" "REQ-24554-6.2.9.2-012" "REQ-24554-6.2.9.2-013"
  "REQ-24554-6.2.9.2-014"]
theorem candidate_parts (time : BitVec 32) (lsb : BitVec 4) (bit : BitVec 1) :
    (counterCandidate time lsb bit).extractLsb' 0 4 = lsb ∧
    (counterCandidate time lsb bit).extractLsb' 5 27 = time.extractLsb' 5 27 := by
  unfold counterCandidate
  constructor <;> bv_decide

@[req "REQ-24554-6.2.9.2-015" "REQ-24554-6.2.9.2-016" "REQ-24554-6.2.9.2-017"
  "REQ-24554-6.2.10.2-013"]
theorem restricted_candidates (time : BitVec 32) (lsb : BitVec 4) (bit : BitVec 1) :
    (counterCandidate time lsb bit).extractLsb' 4 1 = bit := by
  unfold counterCandidate
  bv_decide

@[req "REQ-24554-6.2.10.2-014" "REQ-24554-6.2.10.2-015" "REQ-24554-6.2.10.2-016"
  "REQ-24554-6.2.10.2-017"]
theorem report_is_a_candidate (time : BitVec 32) (lsb : BitVec 4) :
    reportCounter time lsb = counterCandidate time lsb 0 ∨
    reportCounter time lsb = counterCandidate time lsb 1 := by
  unfold reportCounter
  dsimp only
  split
  · exact .inl rfl
  · exact .inr rfl

/-- A restricted report also says whether the latest metadata is wanted. -/
@[req "REQ-24554-6.2.9.2-018" "REQ-24554-6.2.10.2-018"]
def withMetadata (r : MatchReport) (wanted : Bool) : MatchReport :=
  { r with metadataWanted := wanted }

/-! ## Radio resources offered by another PLMN or SNPN -/

/-- The conditions under which the UE has to move to another PLMN or SNPN to use the
provisioned radio resources. -/
@[req "REQ-24554-6.2.16-011" "REQ-24554-6.2.16-012" "REQ-24554-6.2.16-013"
  "REQ-24554-7.3.2.3-014"]
def mustReselect (s : RadioSituation) : Bool :=
  !s.reported.isEmpty && s.reported.all (fun p => !s.registeredOrEquivalent.contains p)
    && s.reported.any s.authorised.contains && !s.emergencySession

/-- Then it either de-registers and selects, or does not start. -/
@[req "REQ-24554-6.2.16-014" "REQ-24554-6.2.16-015" "REQ-24554-7.3.2.3-017"
  "REQ-24554-7.3.2.3-018"]
theorem connected_reselect_or_stop (s : RadioSituation) (h : mustReselect s = true)
    (p : parametersSelected s = true) (o : s.operatorManaged = true)
    (i : s.noInterference = false) (c : s.idle = false) :
    decide6216 s = .deregisterAndSelectOrStop := by
  unfold mustReselect at h
  unfold decide6216
  rw [p, o, i, c, h]
  rfl

@[req "REQ-24554-7.3.2.3-015" "REQ-24554-7.3.2.3-016" "REQ-24554-8.2.1.4-011"
  "REQ-24554-8.2.1.4-012"]
theorem emergency_never_reselects (s : RadioSituation) (h : s.emergencySession = true) :
    mustReselect s = false := by simp [mustReselect, h]

@[req "REQ-24554-8.2.1.4-013" "REQ-24554-8.2.1.4-014" "REQ-24554-8.2.1.4-015"
  "REQ-24554-8.2.4-011"]
theorem idle_reselects (s : RadioSituation) (h : mustReselect s = true)
    (p : parametersSelected s = true) (o : s.operatorManaged = true)
    (i : s.noInterference = false) (c : s.idle = true) : decide6216 s = .selectPlmn := by
  unfold mustReselect at h
  unfold decide6216
  rw [p, o, i, c, h]
  rfl

@[req "REQ-24554-8.2.4-012" "REQ-24554-8.2.4-013" "REQ-24554-8.2.4-014"
  "REQ-24554-8.2.4-015"]
theorem registered_plmn_never_reselects (s : RadioSituation) (p : Nat)
    (h : p ∈ s.reported) (r : p ∈ s.registeredOrEquivalent) : mustReselect s = false := by
  have : s.reported.all (fun q => !s.registeredOrEquivalent.contains q) = false := by
    rw [List.all_eq_false]
    exact ⟨p, h, by simp [r]⟩
  unfold mustReselect
  rw [this]
  simp

@[req "REQ-24554-8.2.15.3-1011" "REQ-24554-8.2.15.3-1012" "REQ-24554-8.2.15.3-1013"
  "REQ-24554-8.2.15.3-1014"]
def multiHopRadio (s : RadioSituation) : RadioDecision := decide6216 s

@[req "REQ-24554-8.2.15.3-1015"]
theorem multiHop_without_area (s : RadioSituation) (h : s.area = none) :
    multiHopRadio s = .stop := no_area_no_discovery s h

/-! ## Direct link establishment preconditions (7.2.2.2) -/

inductive LimitedReason where
  | noSuitableCell | plmnNotAllowed | servicesNotAllowed | noUsimEmergency | other
  deriving Repr, DecidableEq

structure Coverage where
  authorisedServing : Bool
  authorisedOutOfCoverage : Bool
  servedByNgRan : Bool
  limited : Option LimitedReason
  inNonOperatorArea : Bool
  emergencyRsc : Bool
  u2nLink : Bool
  deriving Repr, DecidableEq

/-- Where the initiating UE may use PC5 at all. -/
@[req "REQ-24554-7.2.2.2-075" "REQ-24554-7.2.2.2-076" "REQ-24554-7.2.2.2-077"
  "REQ-24554-7.2.2.2-078"]
def coverageAllows (c : Coverage) : Bool :=
  match c.limited with
  | none => c.authorisedServing || (!c.servedByNgRan && c.authorisedOutOfCoverage)
  | some .noUsimEmergency => c.u2nLink && c.emergencyRsc && c.authorisedOutOfCoverage
  | some .other => c.inNonOperatorArea && c.authorisedOutOfCoverage
  | some _ => c.authorisedOutOfCoverage

@[req "REQ-24554-7.2.2.2-079" "REQ-24554-7.2.2.2-080" "REQ-24554-7.2.2.2-081"
  "REQ-24554-7.2.2.2-082"]
theorem limited_other_needs_area (c : Coverage) (h : c.limited = some .other)
    (a : c.inNonOperatorArea = false) : coverageAllows c = false := by
  simp [coverageAllows, h, a]

structure LinkPreconditions where
  sameProtocol : Bool
  policyCompatible : Bool
  links : Nat
  maxLinks : Nat
  t5088Running : Bool
  existing : Bool
  deriving Repr, DecidableEq

/-- A new link is set up when the existing one does not fit, the limit is not reached and
no congestion back-off runs for the peer. -/
@[req "REQ-24554-7.2.2.2-083" "REQ-24554-7.2.2.2-084" "REQ-24554-7.2.2.2-085"
  "REQ-24554-7.2.2.2-086"]
def needsNewLink (p : LinkPreconditions) : Bool :=
  (!p.existing || !p.sameProtocol || !p.policyCompatible) &&
  decide (p.links < p.maxLinks) && !p.t5088Running

theorem backoff_blocks_link (p : LinkPreconditions) (h : p.t5088Running = true) :
    needsNewLink p = false := by simp [needsNewLink, h]

inductive RelaySecurityPlane where
  | userPlane | controlPlane
  deriving Repr, DecidableEq

structure RelaySecurityState where
  plane : RelaySecurityPlane
  relayLink : Bool
  cpPruk : Bool
  rangingSlpk : Bool := false
  ranging : Bool := false
  deriving Repr, DecidableEq

/-- Which stored key the request can rely on: a CP-PRUK for the control plane procedure,
an SLPK for ranging and sidelink positioning. -/
@[req "REQ-24554-7.2.2.2-087" "REQ-24554-7.2.2.2-088" "REQ-24554-7.2.2.2-089"
  "REQ-24554-7.2.2.2-090"]
def includesCpPrukId (s : RelaySecurityState) : Bool :=
  s.relayLink && s.plane == .controlPlane && s.cpPruk

@[req "REQ-24554-7.2.2.2-091" "REQ-24554-7.2.2.2-092"]
def includesSlpkId (s : RelaySecurityState) : Bool := s.ranging && s.rangingSlpk

@[req "REQ-24554-7.2.2.3-057" "REQ-24554-7.2.2.3-058"]
def acceptRefused (securityFails identifiedByPei emergency : Bool) : Bool :=
  securityFails || (identifiedByPei && !emergency)

/-! ## Keep-alive, security mode and re-keying -/

@[req "REQ-24554-7.2.5.2-014"]
def keepaliveTriggered (timerExpired upperLayerAsks : Bool) : Bool :=
  timerExpired || upperLayerAsks

structure SmcStart where
  initiatorWantsProtection : Bool
  targetWantsProtection : Bool
  emergencyPei : Bool
  needsAuthenticationInfo : Bool
  relayNonce2 : Bool
  deriving Repr, DecidableEq

/-- What the security mode command carries: null algorithms when neither side wants
protection, a new KNRP for an unidentified emergency UE, authentication data and Nonce_2
where the method or the relay link needs them. -/
@[req "REQ-24554-7.2.10.2-040" "REQ-24554-7.2.10.2-041" "REQ-24554-7.2.10.2-042"
  "REQ-24554-7.2.10.2-043"]
def smcContents (s : SmcStart) : Bool × Bool × Bool × Bool :=
  (s.emergencyPei || !(s.initiatorWantsProtection || s.targetWantsProtection),
   s.emergencyPei, s.needsAuthenticationInfo, s.relayNonce2)

@[req "REQ-24554-7.2.11.2-015" "REQ-24554-7.2.11.2-016" "REQ-24554-7.2.11.2-017"
  "REQ-24554-7.2.11.2-018"]
def rekeyIncludesPrukId (relayLink networkAssisted cpPruk : Bool) (p : RelaySecurityPlane) :
    Bool :=
  relayLink && networkAssisted && (p == .userPlane || cpPruk)

/-! ## QoS information passed with a PC5 QoS flow (7.3.2) -/

structure LowerLayerInfo where
  l2Ids : Nat × Nat
  pqfi : Nat
  proseIds : List Nat
  params : Link.QosParams
  nrTxProfile : Option Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-7.3.2.1.2-012" "REQ-24554-7.3.2.1.2-013" "REQ-24554-7.3.2.1.2-014"
  "REQ-24554-7.3.2.1.2-015"]
def lowerLayerInfo (f : Link.QosFlow) (l2 : Nat × Nat) (profile : Nat → Option Nat) :
    LowerLayerInfo :=
  { l2Ids := l2, pqfi := f.pqfi, proseIds := f.proseIds, params := f.params,
    nrTxProfile := f.proseIds.head?.bind profile }

@[req "REQ-24554-7.3.2.1.2-016" "REQ-24554-7.3.2.1.2-017" "REQ-24554-7.3.2.1.2-018"
  "REQ-24554-7.3.2.1.2-019"]
def ruleOf (id pqfi : Nat) (filters : List Link.PacketFilter) (precedence : Nat) :
    Link.QosRule := ⟨id, pqfi, filters, precedence⟩

@[req "REQ-24554-7.3.2.1.2-020" "REQ-24554-7.3.2.1.2-021" "REQ-24554-7.3.2.1.2-022"
  "REQ-24554-7.3.2.1.2-023"]
theorem info_matches_flow (f : Link.QosFlow) (l : Nat × Nat) (p : Nat → Option Nat) :
    (lowerLayerInfo f l p).pqfi = f.pqfi ∧ (lowerLayerInfo f l p).params = f.params ∧
    (lowerLayerInfo f l p).l2Ids = l := ⟨rfl, rfl, rfl⟩

/-- A data unit goes down with the PQFI of the matching rule and the NR Tx profile. -/
@[req "REQ-24554-7.3.2.2-011" "REQ-24554-7.3.2.2-012"]
def tag (r : Link.QosRule) (proseId : Nat) (profile : Nat → Option Nat) : Nat × Option Nat :=
  (r.pqfi, profile proseId)

/-- A blocked UE that meets the conditions selects another network, after de-registering
when connected, or does not start. -/
@[req "REQ-24554-7.3.2.3-008"]
theorem blocked_reselects (s : RadioSituation) (h : mustReselect s = true)
    (p : parametersSelected s = true) (o : s.operatorManaged = true)
    (i : s.noInterference = false) :
    decide6216 s = .selectPlmn ∨ decide6216 s = .deregisterAndSelectOrStop := by
  cases c : s.idle
  · exact Or.inr (connected_reselect_or_stop s h p o i c)
  · exact Or.inl (idle_reselects s h p o i c)

/-! ## Monitoring in limited service -/

inductive Reject where
  | noSuitableCell | plmnNotAllowed | servicesNotAllowed
  deriving Repr, DecidableEq

structure Monitoring where
  limited : Option Reject
  authorisedOutOfCoverage : Bool
  configured : Bool
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.1.2.5.2-012" "REQ-24554-8.2.1.2.5.2-013" "REQ-24554-8.2.1.2.5.2-014"
  "REQ-24554-8.2.1.2.5.2-015"]
def mayMonitorLimited (m : Monitoring) : Bool :=
  m.limited.isSome && m.authorisedOutOfCoverage && m.configured

@[req "REQ-24554-8.2.15.3-1004" "REQ-24554-8.2.15.3-1005" "REQ-24554-8.2.15.3-1006"
  "REQ-24554-8.2.15.3-1007"]
theorem unconfigured_never_monitors (m : Monitoring) (h : m.configured = false) :
    mayMonitorLimited m = false := by simp [mayMonitorLimited, h]

/-! ## Multi-hop relays -/

/-- Security setup of a UE-to-UE relay link: user plane, or control plane with a CP-PRUK,
from the target end UE. -/
@[req "REQ-24554-8.2.15.3-999" "REQ-24554-8.2.15.3-1000" "REQ-24554-8.2.15.3-1001"
  "REQ-24554-8.2.15.3-1002"]
def u2uSecurityApplies (targetEndUe userPlane cpPruk : Bool) : Bool :=
  targetEndUe && (userPlane || cpPruk)

/-- A received hop limit that differs from the stored one is noticed. -/
@[req "REQ-24554-8.2.15.3-1003"]
def hopLimitChanged (received stored : Option Nat) : Bool :=
  received.any (fun r => stored != some r)

end FiveGLean.TS24554.ListItems
