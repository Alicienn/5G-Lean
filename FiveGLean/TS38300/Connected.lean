/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38300.Mobility
import FiveGLean.TS38304.Paging

/-!
# TS 38.300 clauses 9.2.4 to 9.4: measurements, paging, random access, RLF, inter-RAT mobility,
and roaming restrictions
-/

namespace FiveGLean.TS38300

open FiveGLean.Spec

/-! ## Measurements (9.2.4) -/

/-- A measurement report: results of the best X beams, when configured. -/
@[req "REQ-38300-9.2.4-001"]
def bestBeams (configured : Option Nat) (beams : List (Nat × Int)) : List (Nat × Int) :=
  match configured with
  | some x => (beams.mergeSort (fun a b => b.2 ≤ a.2)).take x
  | none => []

theorem bestBeams_length (x : Nat) (b : List (Nat × Int)) : (bestBeams (some x) b).length ≤ x := by
  simp [bestBeams]; omega

/-- Points of the measurement model at which the reporting criteria are evaluated. -/
inductive MeasPoint where
  /-- L3 filtered beam and cell results (points C and C1). -/
  | cell
  /-- L1 filtered beam results (points B and B1). -/
  | l1Beam
  deriving DecidableEq, Repr

/-- The UE evaluates the reporting criteria each time a new result arrives at those points. -/
@[req "REQ-38300-9.2.4-002" "REQ-38300-9.2.4-003"]
def evaluate {σ : Type} (criteria : σ → Nat → σ) (s : σ) (results : List (MeasPoint × Nat)) : σ :=
  results.foldl (fun acc r => criteria acc r.2) s

theorem evaluate_each {σ : Type} (c : σ → Nat → σ) (s : σ) (p : MeasPoint) (v : Nat)
    (l : List (MeasPoint × Nat)) : evaluate c s ((p, v) :: l) = evaluate c (c s v) l := rfl

/-- SSB based measurements: a gap may be configured according to the reported requirement
information; without a gap requirement the UE measures gaplessly. -/
@[req "REQ-38300-9.2.4-004" "REQ-38300-9.2.4-005" "REQ-38300-9.2.4-006"]
def measurementGap (gapRequirementReported gapNeeded : Bool) : Bool :=
  gapRequirementReported && gapNeeded

theorem gapless_scenario (r : Bool) : measurementGap r false = false := by simp [measurementGap]

/-- Early measurements in IDLE or INACTIVE: configured by SI or `RRCRelease`, their availability is
indicated in `RRCSetupComplete` or `RRCResumeComplete`, and results are requested only after
security activation. -/
@[req "REQ-38300-9.2.4-007" "REQ-38300-9.2.4-008" "REQ-38300-9.2.4-010"]
def availabilityMessage (fromInactive hasResults : Bool) : Option String :=
  if !hasResults then none
  else some (if fromInactive then "RRCResumeComplete" else "RRCSetupComplete")

@[req "REQ-38300-9.2.4-009"]
def requestEarlyResults (securityActivated available : Bool) : Bool :=
  securityActivated && available

theorem no_request_before_security (a : Bool) : requestEarlyResults false a = false := rfl

/-! ## Paging (9.2.5) -/

/-- The POs of a DRX cycle are numbered and a UE is assigned one by its identity. -/
@[req "REQ-38300-9.2.5-001"]
def pagingOccasionOf (ueIdentity posPerCycle : Nat) : Nat := ueIdentity % posPerCycle

theorem po_in_range (u n : Nat) (h : 0 < n) : pagingOccasionOf u n < n := Nat.mod_lt _ h

/-- A UE may use the paging cause. -/
@[req "REQ-38300-9.2.5-002"]
def handlePagingCause (cause : Option Nat) (preferred : Nat → Bool) : Bool :=
  cause.all preferred

/-- The gNB may update the radio capability for paging at initial context setup. -/
@[req "REQ-38300-9.2.5-003"]
def radioCapabilityUpdate (stored reported : Option (List UInt8)) : Option (List UInt8) :=
  reported.or stored

/-- Information the AMF and NG-RAN exchange for paging optimisation. -/
structure PagingAttempt where
  count : Nat
  intended : Nat
  nextAreaScope : Option Nat := none
  deriving DecidableEq, Repr

/-- The next attempt increases the count by one. -/
@[req "REQ-38300-9.2.5-005" "REQ-38300-9.2.5-006" "REQ-38300-9.2.5-008"]
def nextAttempt (p : PagingAttempt) (scope : Option Nat) : PagingAttempt :=
  { p with count := p.count + 1, nextAreaScope := scope }

theorem attempts_increment (p : PagingAttempt) (s : Option Nat) :
    (nextAttempt p s).count = p.count + 1 ∧ (nextAttempt p s).intended = p.intended := ⟨rfl, rfl⟩

/-- At context release the node may recommend cells and nodes; the node may give RAN paging
attempt information. -/
@[req "REQ-38300-9.2.5-004" "REQ-38300-9.2.5-007"]
def releaseRecommendation (lastCells lastNodes : List Nat) (provide : Bool) :
    Option (List Nat × List Nat) :=
  if provide then some (lastCells, lastNodes) else none

/-- Subgroup paging: with a supported subgroup the UE monitors its PO only when its subgroup is
paged; without support (in the cell, at the UE, or the CN ID out of range) it monitors the PO. -/
structure Subgrouping where
  /-- The UE's subgroup ID is supported in the cell and it can monitor the PEI / LP-WUS. -/
  usable : Bool
  subgroup : Nat
  deriving DecidableEq, Repr

@[req "REQ-38300-9.2.5-009" "REQ-38300-9.2.5-010" "REQ-38300-9.2.5-011"]
def monitorPo (s : Subgrouping) (indicated : List Nat) : Bool :=
  !s.usable || indicated.contains s.subgroup

theorem unsupported_monitors_po (g : Nat) (i : List Nat) : monitorPo ⟨false, g⟩ i = true := rfl

/-- A UE expecting an MBS group notification ignores PEI and LP-WUS. -/
@[req "REQ-38300-9.2.5-016"]
def monitorPoMbs (expectsGroupNotification : Bool) (s : Subgrouping) (i : List Nat) : Bool :=
  expectsGroupNotification || monitorPo s i

theorem mbs_always_monitors (s : Subgrouping) (i : List Nat) : monitorPoMbs true s i = true := rfl

/-- LP-WUS monitoring may start when the MR (and LR, if configured) measurements are above the
entry thresholds. -/
@[req "REQ-38300-9.2.5-012"]
def lpWusEntry (mr mrThreshold : Int) (lr : Option (Int × Int)) : Bool :=
  mrThreshold < mr && lr.all (fun p => p.2 < p.1)

/-- A UE with PEI or LP-WUS monitoring supports at least UE-ID based subgrouping. -/
@[req "REQ-38300-9.2.5-013"]
def subgroupingMethods (cnAssigned : Bool) : List String :=
  "UE_ID" :: (if cnAssigned then ["CN"] else [])

theorem ueId_method_supported (b : Bool) : "UE_ID" ∈ subgroupingMethods b := by
  simp [subgroupingMethods]

/-- PEI monitoring may be restricted to the last used cell, which a PEI capable UE stores from
each `RRCRelease` not forbidding the update. -/
@[req "REQ-38300-9.2.5-014" "REQ-38300-9.2.5-015"]
def lastUsedCell (current : Option Nat) (releaseCell : Nat) (noUpdate : Bool) : Option Nat :=
  if noUpdate then current else some releaseCell

def peiMonitored (restricted : Bool) (lastUsed : Option Nat) (cell : Nat) : Bool :=
  !restricted || lastUsed == some cell

/-- The network supports all PO to LO associations, and a UE supporting paging adaptation monitors
the separately signalled POs. -/
@[req "REQ-38300-9.2.5-017" "REQ-38300-9.2.5-018"]
def adaptationPos (supported : Bool) (normal : List Nat) (adaptation : Option (List Nat)) :
    List Nat :=
  if supported then adaptation.getD normal else normal

/-! ## Random access and radio link failure (9.2.6, 9.2.7, 9.2.9) -/

/-- Power ramping: MSG1 may be retransmitted with more power as indicated by the network. -/
@[req "REQ-38300-9.2.6-001"]
def preamblePower (initial step attempt : Nat) : Nat := initial + step * attempt

theorem power_ramps (i s n : Nat) : preamblePower i s n ≤ preamblePower i s (n + 1) := by
  simp [preamblePower, Nat.mul_add]

/-- BH RLF indications between an IAB-DU and its child nodes. -/
inductive BhRlfMsg where
  | detection
  | recovery
  | failure
  deriving DecidableEq, Repr

/-- Causes of a detection indication sent downstream. -/
inductive DetectionCause where
  | ownParentLink
  | indicationFromParent
  deriving DecidableEq, Repr

/-- After sending a detection indication, the IAB-DU may send recovery to the same child when the
cause of the detection is repaired (own RLF recovery, or a recovery indication from the parent);
if re-establishment fails it may send a failure indication. -/
@[req "REQ-38300-9.2.7-002" "REQ-38300-9.2.7-003" "REQ-38300-9.2.7-004"]
def bhIndication (cause : DetectionCause) (ownRecovered parentRecovered reestFailed : Bool) :
    Option BhRlfMsg :=
  if reestFailed then some .failure
  else match cause with
    | .ownParentLink => if ownRecovered then some .recovery else none
    | .indicationFromParent => if parentRecovered then some .recovery else none

/-- A child receiving a detection indication may reroute upstream traffic over another available
BH link. -/
@[req "REQ-38300-9.2.7-001"]
def rerouteOnDetection (links : List BhLink) (rid : TS38340.RoutingId) (failedParent : Nat) :
    Option BhLink :=
  links.find? (fun l => l.id != failedParent && bhAvailable l rid)

theorem reroute_avoids_failed (ls : List BhLink) (r : TS38340.RoutingId) (p : Nat) (l : BhLink)
    (h : rerouteOnDetection ls r p = some l) : l.id ≠ p ∧ bhAvailable l r = true := by
  have := List.find?_some h
  simpa using this

/-- In a secondary TAG the UE may use any activated SCell as timing reference and should not
change it unnecessarily. -/
@[req "REQ-38300-9.2.9-001"]
def timingReference (current : Option Nat) (activated : List Nat) : Option Nat :=
  match current with
  | some c => if activated.contains c then some c else activated.head?
  | none => activated.head?

theorem timing_reference_kept (c : Nat) (a : List Nat) (h : a.contains c = true) :
    timingReference (some c) a = some c := by
  simp only [timingReference, h, ite_true]

/-! ## Inter-RAT mobility (9.3) -/

/-- E-UTRA measurements also use gap requirement information when reported. -/
@[req "REQ-38300-9.3.1.3-001" "REQ-38300-9.3.2.3-001"]
def eutraGap (gapRequirementReported gapNeeded : Bool) : Bool :=
  measurementGap gapRequirementReported gapNeeded

/-- Security at handover to E-UTRA/EPC follows the E-UTRA handover procedures. -/
@[req "REQ-38300-9.3.2.2-001"]
def interSystemSecurity (toEpc : Bool) : String :=
  if toEpc then "E-UTRA handover procedures" else "NR handover procedures"

/-- Data forwarding preparation towards an eNB: the source decides the mapped E-RABs and
indicates direct forwarding availability. -/
structure ForwardingPrep where
  erabs : List Nat
  directPathIndicated : Bool
  deriving DecidableEq, Repr

@[req "REQ-38300-9.3.2.4-001" "REQ-38300-9.3.2.4-002" "REQ-38300-9.3.3.1-001"]
def prepareForwarding (candidates : List Nat) (forwardable : Nat → Bool) (directPath : Bool) :
    ForwardingPrep :=
  ⟨candidates.filter forwardable, directPath⟩

/-- Handover to UTRAN is initiated from the radio conditions when SRVCC is indicated as
possible. -/
@[req "REQ-38300-9.3.4.1-001"]
def srvccHandover (radioTriggered srvccIndicated : Bool) : Bool := radioTriggered && srvccIndicated

theorem no_srvcc_without_indication (r : Bool) : srvccHandover r false = false := by
  simp [srvccHandover]

/-! ## Roaming and access restrictions (9.4) -/

/-- A network identity: a PLMN or an SNPN. -/
structure Restrictions where
  serving : Nat
  equivalent : List Nat := []
  /-- PNI-NPN mobility information: allowed CAGs and whether non-CAG cells are allowed. -/
  cag : Option (List Nat × Bool) := none
  deriving DecidableEq, Repr

/-- Access to CAG cells needs PNI-NPN information; without any information there is no
restriction for mobility except PNI-NPN. -/
@[req "REQ-38300-9.4-004" "REQ-38300-9.4-006"]
def mobilityAllowed (r : Option Restrictions) (targetPlmn : Nat) (targetCag : Option Nat) : Bool :=
  match targetCag with
  | some c => (r.bind (·.cag)).any (·.1.contains c)
  | none =>
    match r with
    | none => true
    | some x => targetPlmn == x.serving || x.equivalent.contains targetPlmn

theorem cag_needs_information (p c : Nat) : mobilityAllowed none p (some c) = false := rfl
theorem no_information_no_restriction (p : Nat) : mobilityAllowed none p none = true := rfl

/-- The AMF provides the information and may update it; the gNB then uses it for subsequent
mobility actions. -/
@[req "REQ-38300-9.4-001" "REQ-38300-9.4-005"]
def updateRestrictions (current : Option Restrictions) (fromAmf : Option Restrictions) :
    Option Restrictions := fromAmf.or current

/-- The information has the serving PLMN/SNPN, equivalent ones and may have PNI-NPN
restrictions. -/
@[req "REQ-38300-9.4-002" "REQ-38300-9.4-003"]
def restrictionsOf (serving : Nat) (equivalent : List Nat) (cag : Option (List Nat × Bool)) :
    Restrictions := ⟨serving, equivalent, cag⟩

/-- At Xn handover to an equivalent PLMN or SNPN, the target becomes serving and the old serving
identity moves to the equivalent list. -/
@[req "REQ-38300-9.4-008" "REQ-38300-9.4-009"]
def changeServing (r : Restrictions) (target : Nat) : Restrictions :=
  if target == r.serving then r
  else { r with serving := target,
                equivalent := r.serving :: r.equivalent.filter (· != target) }

theorem changeServing_spec (r : Restrictions) (t : Nat) (h : t ≠ r.serving) :
    (changeServing r t).serving = t ∧ r.serving ∈ (changeServing r t).equivalent ∧
      t ∉ (changeServing r t).equivalent := by
  have h' : (t == r.serving) = false := by simpa using h
  simp [changeServing, h', h]

/-- How restriction information was received. -/
inductive Source where
  | ng
  | xn
  | local_
  deriving DecidableEq, Repr

/-- Only information received over NG or Xn is propagated at handover or context retrieval. -/
@[req "REQ-38300-9.4-007"]
def propagate (s : Source) (r : Restrictions) (target : Nat) : Option Restrictions :=
  match s with
  | .local_ => none
  | _ => some (changeServing r target)

/-- The XnAP list and the container with the NGAP list, for protocol version differences. -/
structure XnRestrictions where
  xnList : Restrictions
  container : Option Restrictions := none
  deriving DecidableEq, Repr

/-- A source node that cannot understand everything may carry the 5GC list in a container. -/
@[req "REQ-38300-9.4-010" "REQ-38300-9.4-011"]
def packRestrictions (xn : Restrictions) (ngap : Restrictions) (fullyUnderstood : Bool) :
    XnRestrictions := ⟨xn, if fullyUnderstood then none else some ngap⟩

/-- The receiver uses the container content, except serving and equivalent identities which come
from the XnAP list; it may propagate the container further. -/
@[req "REQ-38300-9.4-012" "REQ-38300-9.4-013"]
def unpackRestrictions (x : XnRestrictions) : Restrictions :=
  match x.container with
  | some c => { c with serving := x.xnList.serving, equivalent := x.xnList.equivalent }
  | none => x.xnList

theorem unpack_identities_from_xn (x : XnRestrictions) :
    (unpackRestrictions x).serving = x.xnList.serving ∧
      (unpackRestrictions x).equivalent = x.xnList.equivalent := by
  unfold unpackRestrictions; split <;> exact ⟨rfl, rfl⟩

end FiveGLean.TS38300
