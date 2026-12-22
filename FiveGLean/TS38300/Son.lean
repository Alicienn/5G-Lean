/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38300.SelfConfig

/-!
# TS 38.300 clause 15.5: self-optimisation (load balancing, mobility robustness, RACH, UE history,
coverage and capacity, PCI)
-/

namespace FiveGLean.TS38300

open FiveGLean.Spec

/-! ## Load balancing (15.5.1) -/

/-- Load information items exchanged for mobility load balancing. -/
inductive LoadInfo where
  | prbUsage
  | tnlCapacity
  | cellCapacityClass
  | capacityValue
  | hwCapacity
  | rrcConnections
  | activeUes
  | nrUChannelLoad
  | mimoPrbUsage
  deriving DecidableEq, Repr

/-- Load information supported within NG-RAN (intra-system). -/
@[req "REQ-38300-15.5.1.2-001" "REQ-38300-15.5.1.2-002" "REQ-38300-15.5.1.2-003"
  "REQ-38300-15.5.1.2-004"]
def intraSystemLoad : List LoadInfo :=
  [.prbUsage, .tnlCapacity, .cellCapacityClass, .capacityValue]

@[req "REQ-38300-15.5.1.2-005" "REQ-38300-15.5.1.2-006" "REQ-38300-15.5.1.2-007"
  "REQ-38300-15.5.1.2-008"]
def intraSystemLoadMore : List LoadInfo :=
  [.hwCapacity, .rrcConnections, .activeUes]

@[req "REQ-38300-15.5.1.2-009"]
def nrULoad (dlOccupancy ulOccupancy dlThreshold ulThreshold : Nat) : Nat × Nat × Nat × Nat :=
  (dlOccupancy, ulOccupancy, dlThreshold, ulThreshold)

/-- Load information supported between NG-RAN and another system. -/
@[req "REQ-38300-15.5.1.5-001" "REQ-38300-15.5.1.5-002" "REQ-38300-15.5.1.5-003"
  "REQ-38300-15.5.1.5-004"]
def interSystemLoad : List LoadInfo := [.cellCapacityClass, .capacityValue, .rrcConnections]

@[req "REQ-38300-15.5.1.5-005" "REQ-38300-15.5.1.5-006"]
def interSystemLoadMore : List LoadInfo := [.activeUes, .mimoPrbUsage]

/-- The source cell may hand UEs over because of load. -/
@[req "REQ-38300-15.5.1.3-001"]
def loadHandover (sourceLoad targetLoad threshold : Nat) : Bool :=
  threshold < sourceLoad && targetLoad < sourceLoad

theorem never_to_more_loaded (s t th : Nat) (h : loadHandover s t th = true) : t < s := by
  simp [loadHandover] at h; exact h.2

/-- A mobility settings change: the other side accepts it or answers a failure with the allowed
delta range; the source considers the answer before applying it. Reselection configuration may
follow. -/
@[req "REQ-38300-15.5.1.4-001" "REQ-38300-15.5.1.4-002" "REQ-38300-15.5.1.4-003"]
def changeMobility (current delta : Int) (allowed : Option (Int × Int)) : Int :=
  match allowed with
  | some (lo, hi) => if lo ≤ delta ∧ delta ≤ hi then current + delta else current
  | none => current + delta

theorem change_respects_range (c d lo hi : Int) (h : ¬(lo ≤ d ∧ d ≤ hi)) :
    changeMobility c d (some (lo, hi)) = c := by
  simp [changeMobility, h]

/-! ## Mobility robustness: failure reports (15.5.2.2) -/

/-- Where a failure report travels: over Xn, or over NG RAN configuration transfer. -/
inductive Route where
  | xn
  | ng
  deriving DecidableEq, Repr

/-- The route to the last serving node: Xn when there is an interface, otherwise NG. -/
def routeTo (xnAvailable : Bool) : Route := if xnAvailable then .xn else .ng

/-- A failure indication is initiated after a re-establishment at another node, to all nodes using
the signalled PCI, or when the RLF report is fetched from the UE. -/
@[req "REQ-38300-15.5.2.2.2-001" "REQ-38300-15.5.2.2.2-002" "REQ-38300-15.5.2.2.3-004"]
def failureIndicationTargets (pci : Nat) (neighbours : List (Nat × Nat)) : List Nat :=
  (neighbours.filter (·.2 == pci)).map (·.1)

theorem indications_cover_pci (p n : Nat) (l : List (Nat × Nat)) (h : (n, p) ∈ l) :
    n ∈ failureIndicationTargets p l := by
  simp only [failureIndicationTargets, List.mem_map, List.mem_filter]
  exact ⟨(n, p), ⟨h, by simp⟩, rfl⟩

@[req "REQ-38300-15.5.2.2.2-003" "REQ-38300-15.5.2.2.2-004" "REQ-38300-15.5.2.2.2-005"
  "REQ-38300-15.5.2.2.3-005"]
def rlfReportForward (xnAvailable : Bool) : Route × String :=
  match routeTo xnAvailable with
  | .xn => (.xn, "Failure Indication")
  | .ng => (.ng, "RAN Configuration Transfer")

@[req "REQ-38300-15.5.2.2.3-001" "REQ-38300-15.5.2.2.3-002" "REQ-38300-15.5.2.2.3-003"
  "REQ-38300-15.5.2.2.1-001"]
def lteRlfReportRoute (lastServingEutran xnAvailable : Bool) : Route :=
  if lastServingEutran then .ng else routeTo xnAvailable

theorem eutran_via_ng (b : Bool) : lteRlfReportRoute true b = .ng := rfl

/-- Failure classes found by the analysis. -/
inductive MroCause where
  | tooLate
  | tooEarly
  | wrongCell
  | tooEarlyInterSystem
  deriving DecidableEq, Repr

/-- After a too early handover or one to a wrong cell the node whose configuration caused the
failure is informed by Handover Report or configuration transfer, possibly with the RLF report. -/
@[req "REQ-38300-15.5.2.2.2-006" "REQ-38300-15.5.2.2.2-007" "REQ-38300-15.5.2.2.3-006"
  "REQ-38300-15.5.2.2.3-007"]
def causingNodeReport (c : MroCause) (causing : Nat) (rlfReport : Option (List UInt8)) :
    Option (Nat × String × Option (List UInt8)) :=
  match c with
  | .tooEarly | .wrongCell => some (causing, "Handover Report", rlfReport)
  | .tooEarlyInterSystem => some (causing, "RAN Configuration Transfer", rlfReport)
  | .tooLate => none

/-- Too late handover with CHO and candidate SCGs: the report may go to the candidate nodes of the
candidate PSCells. -/
@[req "REQ-38300-15.5.2.2.2-008"]
def candidateScgReports (c : MroCause) (candidateScgNodes : List Nat) : List Nat :=
  if c == .tooLate then candidateScgNodes else []

/-- LBT failures: the UE reports UL ones in the RLF report, DL ones are collected by the gNBs; the
target gives them to the source if the source asked at handover preparation. -/
structure LbtStats where
  ulFailures : Nat
  dlFailures : Nat
  deriving DecidableEq, Repr

@[req "REQ-38300-15.5.2.2.2-009" "REQ-38300-15.5.2.2.2-010" "REQ-38300-15.5.2.2.2-011"]
def lbtForMro (fromUe : Nat) (dlAtSource dlAtTarget : Nat) : LbtStats :=
  ⟨fromUe, dlAtSource + dlAtTarget⟩

@[req "REQ-38300-15.5.2.2.2-012" "REQ-38300-15.5.2.2.2-015"]
def targetLbtReport (requested mobilityFailed : Bool) (dlFailures : Nat) : Option Nat :=
  if requested && mobilityFailed then some dlFailures else none

theorem lbt_report_only_if_requested (m : Bool) (n : Nat) : targetLbtReport false m n = none := rfl

/-- The handover report of a too early or wrong cell handover carries the C-RNTI of the source of
the last successful handover. -/
structure HandoverReport where
  cause : MroCause
  sourceCRnti : Option Nat
  mobilityInformation : Option (List UInt8) := none
  deriving DecidableEq

@[req "REQ-38300-15.5.2.2.2-013" "REQ-38300-15.5.2.2.2-014"]
def handoverReport (c : MroCause) (sourceCRnti : Nat) (mobilityInfo : Option (List UInt8)) :
    HandoverReport :=
  let carries := c == .tooEarly || c == .wrongCell
  ⟨c, if carries then some sourceCRnti else none, mobilityInfo⟩

theorem c_rnti_in_early_and_wrong (c : MroCause) (h : c = .tooEarly ∨ c = .wrongCell)
    (r : Nat) : (handoverReport c r none).sourceCRnti = some r := by
  rcases h with rfl | rfl <;> rfl

/-- One failed re-establishment followed by a successful setup counts as one failure. -/
@[req "REQ-38300-15.5.2.2.2-016" "REQ-38300-15.5.2.2.2-017"]
def countFailures (events : List (Nat × String)) : Nat := (events.map (·.1)).eraseDups.length

example : countFailures [(1, "reestablishment failure"), (1, "setup success")] = 1 := by decide

/-! ## Unnecessary handover to another system (15.5.2.3) -/

/-- Coverage and quality condition of the source system, given in `HANDOVER REQUIRED`. -/
structure CoverageCondition where
  threshold : Int
  period : Nat
  deriving DecidableEq, Repr

/-- The gNB may add the condition to `HANDOVER REQUIRED`; with a source threshold that is too high
the handover to EPS is unnecessary. -/
@[req "REQ-38300-15.5.2.3-001" "REQ-38300-15.5.2.3-002" "REQ-38300-15.5.2.3-003"]
def handoverRequiredCondition (detect : Bool) (threshold : Int) (period : Nat) :
    Option CoverageCondition :=
  if detect then some ⟨threshold, period⟩ else none

/-- A measurement of one source-system cell in the other system. -/
structure SourceMeas where
  nrCells : List Int
  deriving DecidableEq, Repr

/-- Events during the collection period at the other system node. -/
structure CollectionWindow where
  measurements : List SourceMeas
  interrupted : Bool := false
  deriving DecidableEq, Repr

/-- Decide whether to report: in all measurement reports of the period some source cell exceeds
the threshold, at least one NR cell is included, and no other inter-system handover interrupted
it. -/
@[req "REQ-38300-15.5.2.3-004" "REQ-38300-15.5.2.3-005" "REQ-38300-15.5.2.3-006"
  "REQ-38300-15.5.2.3-007"]
def unnecessaryHoReport (c : CoverageCondition) (w : CollectionWindow) : Bool :=
  !w.interrupted && !w.measurements.isEmpty
    && w.measurements.all (fun m => m.nrCells.any (c.threshold < ·))

@[req "REQ-38300-15.5.2.3-008"]
theorem no_report_without_nr_cell (c : CoverageCondition) (w : CollectionWindow)
    (h : ⟨[]⟩ ∈ w.measurements) : unnecessaryHoReport c w = false := by
  simp only [unnecessaryHoReport]
  have : w.measurements.all (fun m => m.nrCells.any (c.threshold < ·)) = false := by
    rw [List.all_eq_false]; exact ⟨_, h, by simp⟩
  simp [this]

theorem no_report_when_interrupted (c : CoverageCondition) (m : List SourceMeas) :
    unnecessaryHoReport c ⟨m, true⟩ = false := by
  simp [unnecessaryHoReport]

/-- The source system may then adjust its inter-system handover threshold. -/
@[req "REQ-38300-15.5.2.3-009"]
def adjustThreshold (current step : Int) (unnecessary : Bool) : Int :=
  if unnecessary then current - step else current

/-! ## Inter-system ping-pong (15.5.2.4) -/

/-- An inter-system handover of the UE history. -/
structure ItHandover where
  fromNode : Nat
  toNode : Nat
  time : Nat
  deriving DecidableEq, Repr

/-- A potential ping-pong: back to the first system within the window; the event may repeat and is
counted each time. -/
@[req "REQ-38300-15.5.2.4-001" "REQ-38300-15.5.2.4-003" "REQ-38300-15.5.2.4-005"]
def pingPongs (window : Nat) : List ItHandover → Nat
  | a :: b :: rest =>
    (if b.time ≤ a.time + window then 1 else 0) + pingPongs window (b :: rest)
  | _ => 0

example : pingPongs 10 [⟨1, 2, 0⟩, ⟨2, 1, 5⟩, ⟨1, 2, 8⟩] = 2 := by decide

/-- The solution collects statistics, verifies coverage (possibly with the unnecessary handover
procedure) and tells the first source when the nodes differ. -/
@[req "REQ-38300-15.5.2.4-002" "REQ-38300-15.5.2.4-004" "REQ-38300-15.5.2.4-006"
  "REQ-38300-15.5.2.4-007"]
def pingPongActions (firstSource secondTarget : Nat) (suspected verifyCoverage : Bool) :
    List String :=
  if !suspected then []
  else (if firstSource != secondTarget then ["notify first source"] else []) ++
    (if verifyCoverage then ["Unnecessary HO procedure"] else [])

/-! ## Changes of mobility parameters (15.5.2.5) -/

/-- OAM limits of the handover trigger tuning. -/
structure MroLimits where
  maxDeviation : Nat
  minInterval : Nat
  /-- Time the UE context is kept for analysis. -/
  tStoreUeContext : Nat
  deriving DecidableEq, Repr

/-- A change of the handover trigger is applied only within the allowed deviation from the default
and after the minimum interval, which keeps the algorithm stable. -/
@[req "REQ-38300-15.5.2.5-001" "REQ-38300-15.5.2.5-002" "REQ-38300-15.5.2.5-003"
  "REQ-38300-15.5.2.5-004"]
def tuneTrigger (l : MroLimits) (dflt current proposed : Int) (lastChange now : Nat) : Int :=
  if (proposed - dflt).natAbs ≤ l.maxDeviation ∧ lastChange + l.minInterval ≤ now then proposed
  else current

theorem tune_within_limits (l : MroLimits) (d c p : Int) (t n : Nat)
    (h : (c - d).natAbs ≤ l.maxDeviation) : (tuneTrigger l d c p t n - d).natAbs ≤ l.maxDeviation := by
  unfold tuneTrigger
  split
  · next hc => exact hc.1
  · exact h

@[req "REQ-38300-15.5.2.5-005" "REQ-38300-15.5.2.5-006"]
def keepContext (l : MroLimits) (releasedAt now : Nat) : Bool := now < releasedAt + l.tStoreUeContext

/-! ## Successful handover and PSCell reports (15.5.2.7, 15.5.2.8), SN RA, UE history -/

/-- Triggers of a successful handover report. -/
inductive ShrTrigger where
  | t304
  | t310
  | t312
  | other
  deriving DecidableEq, Repr

/-- The UE collects the report when configured by the network and makes it available. -/
@[req "REQ-38300-15.5.2.7-001" "REQ-38300-15.5.2.8-001"]
def collectReport (configured stored : Bool) : Bool := configured && stored

/-- With a T310 or T312 triggered report the target may forward it to the source node. -/
@[req "REQ-38300-15.5.2.7-002"]
def forwardShr (t : ShrTrigger) (xnAvailable : Bool) : Option (Route × String) :=
  if t == .t310 || t == .t312 then
    some (routeTo xnAvailable, "Access and Mobility Indication")
  else none

/-- A failure shortly after a successful mobility may produce both reports; the node that set the
trigger may then ignore the successful one. -/
@[req "REQ-38300-15.5.2.7-003" "REQ-38300-15.5.2.7-004"]
def dedupReports (rlfSameEvent : Bool) (shr : Option Nat) : Option Nat :=
  if rlfSameEvent then none else shr

/-- The receiver of a report may analyse the mobility configuration. -/
@[req "REQ-38300-15.5.2.7-005" "REQ-38300-15.5.3-001"]
def analyseReport (report : Option Nat) (snRaSupported : Bool) : Bool × Bool :=
  (report.isSome, snRaSupported)

/-- UE history information: PCell and PSCell mobility, reported on connection; when the list is
full the UE's information is discarded. -/
@[req "REQ-38300-15.5.4-001" "REQ-38300-15.5.4-002"]
def mergeHistory {α : Type} (cap : Nat) (network ue : List α) : List α :=
  if cap ≤ network.length then network else network ++ ue

theorem history_full_drops_ue {α : Type} (c : Nat) (n u : List α) (h : c ≤ n.length) :
    mergeHistory c n u = n := by
  simp [mergeHistory, h]

/-- The target may update the SCG activation time given at handover preparation. -/
@[req "REQ-38300-15.5.4-003"]
def scgActivationTime (previous : Nat) (updated : Option Nat) : Nat := updated.getD previous

/-! ## Coverage and capacity optimisation (15.5.5) -/

/-- A coverage configuration: radio parameter values with their allowed adjustment ranges. -/
structure CoverageConfig where
  value : Int
  range : Option (Int × Int) := none
  deriving DecidableEq, Repr

/-- OAM gives alternative configurations; a node adjusts within the range and switches between
them. -/
@[req "REQ-38300-15.5.5.2-001" "REQ-38300-15.5.5.2-002" "REQ-38300-15.5.5.3-001"]
def adjustCoverage (c : CoverageConfig) (v : Int) : CoverageConfig :=
  match c.range with
  | some (lo, hi) => if lo ≤ v ∧ v ≤ hi then { c with value := v } else c
  | none => c

theorem adjust_in_range (c : CoverageConfig) (v lo hi : Int) (h : c.range = some (lo, hi))
    (hc : lo ≤ c.value ∧ c.value ≤ hi) :
    lo ≤ (adjustCoverage c v).value ∧ (adjustCoverage c v).value ≤ hi := by
  simp only [adjustCoverage, h]
  split
  · next hv => exact hv
  · exact hc

/-- A change notified by NG-RAN node configuration update: modified cells with their coverage
state, planned reconfiguration with replacing cells, cells added inactive. -/
structure CoverageNotification where
  modified : List (Nat × Nat)
  planned : List (Nat × List Nat) := []
  inactive : List Nat := []
  deriving DecidableEq, Repr

/-- A node notifies neighbours of a change; the receiver may use the state to restore robustness
state and adopt matching configurations. -/
@[req "REQ-38300-15.5.5.3-002" "REQ-38300-15.5.5.3-003" "REQ-38300-15.5.5.3-004"]
def restoreMroState (stored : List (Nat × Nat)) (n : CoverageNotification) : List (Nat × Nat) :=
  n.modified.filterMap fun c => (stored.lookup c.2).map (c.1, ·)

/-- The receiver avoids connection failures by knowing planned and inactive cells, reducing
mobility impact, and not handing over to inactive cells. -/
@[req "REQ-38300-15.5.5.3-005" "REQ-38300-15.5.5.3-006" "REQ-38300-15.5.5.3-007"
  "REQ-38300-15.5.5.3-008"]
def handoverTargets (candidates : List Nat) (n : CoverageNotification) : List Nat :=
  candidates.filter fun c => !n.inactive.contains c && !(n.planned.map (·.1)).contains c

theorem no_handover_to_inactive (c : List Nat) (n : CoverageNotification) (x : Nat)
    (h : x ∈ n.inactive) : x ∉ handoverTargets c n := by
  simp [handoverTargets, h]

/-! ## PCI optimisation (15.5.6) -/

/-- The gNB may remove from the allowed PCI list those reported by UEs, by neighbours over Xn, or
detected over the air. -/
@[req "REQ-38300-15.5.6.2-001"]
def restrictPcis (allowed ueReported xnReported detected : List Nat) : List Nat :=
  allowed.filter fun p =>
    !ueReported.contains p && !xnReported.contains p && !detected.contains p

theorem no_reported_pci (a u x d : List Nat) (p : Nat) (h : p ∈ u) : p ∉ restrictPcis a u x d := by
  simp [restrictPcis, h]

end FiveGLean.TS38300
