/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.Anr

/-!
# TS 36.300 clause 22.4.2: mobility robustness optimisation

A connection failure after or during a handover is classified as too late, too early or to the
wrong cell from where the UE re-establishes and whether the failing eNB had just taken the UE over
(within `Tstore_UE_cntxt`). Unnecessary handovers to another RAT and ping-pong are statistics
over reports, and all automatic changes stay within the OAM range.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## Detection of too late, too early and wrong cell handovers (22.4.2.2) -/

/-- The history the eNB that controls the failing cell holds about a UE. -/
structure HoHistory where
  /-- The source eNB of the last completed incoming handover, and how long ago. -/
  incoming : Option (Nat × Nat)
  /-- A handover prepared for this UE in this eNB. -/
  prepared : Bool := false
  deriving DecidableEq, Repr

/-- Had eNB `a` handed the UE over to us within the store time? -/
def HoHistory.recent (h : HoHistory) (store a : Nat) : Bool :=
  h.prepared || h.incoming.any fun p => p.1 = a && p.2 ≤ store

inductive MroClass where | tooLate | tooEarly | wrongCell
  deriving DecidableEq, Repr

/-- `lastSource` is the eNB `A` of the last handover, `failed` the eNB `B` where the radio link
failed and `reestablished` the eNB `C` where the UE came back. -/
def classify (store : Nat) (history : HoHistory) (lastSource failed reestablished : Nat) :
    MroClass :=
  if history.recent store lastSource && lastSource != failed then
    if reestablished = lastSource then .tooEarly
    else if reestablished != failed then .wrongCell
    else .tooLate
  else .tooLate

/-- A too early handover: back to the source shortly after the handover. -/
theorem too_early (s : Nat) (h : HoHistory) (a b : Nat) (hr : h.recent s a = true) (hab : a ≠ b) :
    classify s h a b a = .tooEarly := by
  simp [classify, hr, hab]

/-- A handover to the wrong cell: the UE comes back in a third eNB. -/
theorem wrong_cell (s : Nat) (h : HoHistory) (a b c : Nat) (hr : h.recent s a = true)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) : classify s h a b c = .wrongCell := by
  simp [classify, hr, hab, hca, hcb]

/-- Without a recent handover the failure is not blamed on it. -/
theorem no_recent_handover_too_late (s : Nat) (h : HoHistory) (a b c : Nat)
    (hr : h.recent s a = false) : classify s h a b c = .tooLate := by
  simp [classify, hr]

/-- eNB B may tell eNB A that a UE re-establishing in B named a cell of A as last serving; A
finds out whether the failure happened in the serving cell. -/
@[req "REQ-36300-22.4.2.2-001" "REQ-36300-22.4.2.2-006"]
def rlfIndicationNeeded (lastServingEnb reestablishEnb : Nat) : Bool :=
  lastServingEnb != reestablishEnb

/-- A HANDOVER REPORT of "too early handover" or "handover to wrong cell" from B to A, when the
RLF INDICATION from C (or from B itself) comes within the store time. -/
inductive HoReportKind where | tooEarly | wrongCell
  deriving DecidableEq, Repr

@[req "REQ-36300-22.4.2.2-002" "REQ-36300-22.4.2.2-003" "REQ-36300-22.4.2.2-004"]
def handoverReport (store : Nat) (history : HoHistory) (a b c : Nat) : Option HoReportKind :=
  match classify store history a b c with
  | .tooEarly => some .tooEarly
  | .wrongCell => some .wrongCell
  | .tooLate => none

theorem report_iff_recent (s : Nat) (h : HoHistory) (a b c : Nat)
    (hn : handoverReport s h a b c ≠ none) : h.recent s a = true := by
  cases hr : h.recent s a
  · exact absurd (by simp [handoverReport, no_recent_handover_too_late s h a b c hr]) hn
  · rfl

/-- After a handover failure the eNB where the UE came back may indicate it to the source. -/
@[req "REQ-36300-22.4.2.2-005"]
def hofIndication (handoverFailure : Bool) (reestablishEnb sourceEnb : Nat) : Option (Nat × Nat) :=
  if handoverFailure then some (reestablishEnb, sourceEnb) else none

/-- The elements of an RLF INDICATION. -/
structure RlfIndication where
  failureCellPci : Nat
  reestablishmentCellEcgi : Nat
  cRnti : Nat
  shortMacI : Option Nat
  report : Option (List Nat)
  cause : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-22.4.2.2-007" "REQ-36300-22.4.2.2-008" "REQ-36300-22.4.2.2-009"
  "REQ-36300-22.4.2.2-010"]
def mkRlfIndication (pci ecgi cRnti : Nat) (shortMacI : Option Nat) (report : Option (List Nat))
    (cause : Option Nat) : RlfIndication := ⟨pci, ecgi, cRnti, shortMacI, report, cause⟩

theorem mandatory_contents (p e c : Nat) (m : Option Nat) (r : Option (List Nat))
    (k : Option Nat) : (mkRlfIndication p e c m r k).failureCellPci = p ∧
    (mkRlfIndication p e c m r k).reestablishmentCellEcgi = e ∧
    (mkRlfIndication p e c m r k).cRnti = c := ⟨rfl, rfl, rfl⟩

/-- shortMAC-I is the 16 least significant bits of a MAC-I computed for the source cell and the
re-establishment cell identity. -/
@[req "REQ-36300-22.4.2.2-011"]
def shortMacOf (macI : Nat) : Nat := macI % 65536

theorem shortMac_16_bits (m : Nat) : shortMacOf m < 65536 := Nat.mod_lt _ (by omega)

@[req "REQ-36300-22.4.2.2-012" "REQ-36300-22.4.2.2-013"]
def optionalFields (ueReport : Option (List Nat)) (reestablishmentCause : Option Nat) :
    Option (List Nat) × Option Nat := (ueReport, reestablishmentCause)

/-- The indication goes to every eNB that controls a cell with the PCI the UE signalled. -/
@[req "REQ-36300-22.4.2.2-014"]
def indicationTargets (cells : List (Nat × Nat)) (pci : Nat) : List Nat :=
  ((cells.filter fun c => c.1 = pci).map Prod.snd).eraseDups

theorem target_controls_pci (cells : List (Nat × Nat)) (p e : Nat)
    (h : e ∈ indicationTargets cells p) : (p, e) ∈ cells := by
  simp only [indicationTargets, List.mem_eraseDups, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at h
  obtain ⟨⟨a, b⟩, ⟨hm, ha⟩, he⟩ := h
  simp only at ha he
  subst ha he
  exact hm

/-- The UE may give the RLF Report after a successful re-establishment; its measurements and
cause may point at coverage and exclude irrelevant events. -/
structure RlfReport where
  cause : Nat
  measurements : List Int
  deriving DecidableEq, Repr

@[req "REQ-36300-22.4.2.2-015"]
def reportAfterReestablishment (successful : Bool) (r : RlfReport) : Option RlfReport :=
  if successful then some r else none

@[req "REQ-36300-22.4.2.2-016" "REQ-36300-22.4.2.2-020" "REQ-36300-22.4.2.2-030"]
def coverageProblem (floor : Int) (r : RlfReport) : Bool := r.measurements.all (· < floor)

@[req "REQ-36300-22.4.2.2-017" "REQ-36300-22.4.2.2-021" "REQ-36300-22.4.2.2-031"]
def relevantForMro (irrelevantCauses : List Nat) (floor : Int) (r : RlfReport) : Bool :=
  !irrelevantCauses.contains r.cause && !coverageProblem floor r

theorem coverage_not_mro (i : List Nat) (f : Int) (r : RlfReport) (h : coverageProblem f r = true) :
    relevantForMro i f r = false := by
  simp [relevantForMro, h]

/-- The eNB that receives the report may forward it to the eNB that served the UE before the
failure, over X2 or through the configuration transfer procedures of S1 (and through the MME
when the receiver is an NG-RAN node). -/
inductive ForwardPath where | x2 | s1ConfigurationTransfer
  deriving DecidableEq, Repr

@[req "REQ-36300-22.4.2.2-018" "REQ-36300-22.4.2.2-019" "REQ-36300-22.4.2.2-024"
  "REQ-36300-22.4.2.2-029"]
def forwardReport (fromNgRan x2Available : Bool) : ForwardPath :=
  if x2Available && !fromNgRan then .x2 else .s1ConfigurationTransfer

/-- In a too early or wrong cell case the receiver of the indication may inform the eNB whose
mobility configuration caused the failure by HANDOVER REPORT; the details may come from UE and
network. -/
@[req "REQ-36300-22.4.2.2-022" "REQ-36300-22.4.2.2-023"]
def informCausingEnb (kind : Option HoReportKind) (causingEnb : Nat) : Option Nat :=
  kind.map fun _ => causingEnb

/-- A HANDOVER REPORT includes the C-RNTI of the source cell of the last completed handover, if
supported, and Mobility Information prepared by the source may identify data of that
handover. -/
structure HoReportMessage where
  kind : HoReportKind
  sourceCRnti : Option Nat
  mobilityInfo : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-22.4.2.2-025" "REQ-36300-22.4.2.2-026"]
def mkHandoverReport (k : HoReportKind) (supported : Bool) (cRnti : Nat)
    (mobilityInfo : Option Nat) : HoReportMessage :=
  ⟨k, if supported then some cRnti else none, mobilityInfo⟩

/-- A failed re-establishment followed by a connection setup can report the same failure twice:
it is counted once. -/
@[req "REQ-36300-22.4.2.2-027" "REQ-36300-22.4.2.2-028"]
def countFailures (failureIds : List Nat) : Nat := failureIds.eraseDups.length

theorem two_reports_once (x : Nat) : countFailures [x, x] = 1 := by
  simp [countFailures, List.eraseDups_cons]

/-- A too early inter-RAT handover may be told to the UTRAN node with eNB Direct Information
Transfer over S1. -/
@[req "REQ-36300-22.4.2.2-032"]
def informUtran (tooEarlyInterRat : Bool) : Option String :=
  if tooEarlyInterRat then some "eNB Direct Information Transfer" else none

/-! ## Unnecessary handover to another RAT (22.4.2.3) -/

/-- Coverage and quality conditions the source puts in HANDOVER REQUIRED. -/
structure CoverageCondition where
  rsrpThreshold : Int
  periodMs : Nat
  deriving DecidableEq, Repr

/-- The handover was unnecessary (too early inter-RAT handover without failure) if, during the
period, some source RAT cell was above the threshold in every measurement report. -/
def unnecessaryHo (c : CoverageCondition) (reports : List (List (Nat × Int))) : Bool :=
  !reports.isEmpty && reports.all fun r => r.any fun m => c.rsrpThreshold < m.2

@[req "REQ-36300-22.4.2.3-001" "REQ-36300-22.4.2.3-002"]
def likelyUnnecessary (servingThreshold otherSignal sourceSignal : Int) : Bool :=
  decide (sourceSignal < servingThreshold) && decide (otherSignal > sourceSignal)

/-- The source may add the condition to HANDOVER REQUIRED; the other RAT may let the UE keep
measuring the source RAT and report once or periodically. -/
@[req "REQ-36300-22.4.2.3-003" "REQ-36300-22.4.2.3-004"]
def handoverRequiredCondition (detect : Bool) (c : CoverageCondition) : Option CoverageCondition :=
  if detect then some c else none

structure UnnecessaryHoReport where
  utran : Bool
  sourceEcgi : Nat
  targetCellId : Nat
  strongCells : List Nat
  deriving DecidableEq, Repr

/-- After the period the target RAT evaluates the reports, and sends the report only when the
condition held in all of them: the handover type and problem, the source ECGI, the target cell
and the source cells above the threshold in the first report. -/
@[req "REQ-36300-22.4.2.3-005" "REQ-36300-22.4.2.3-006" "REQ-36300-22.4.2.3-012"
  "REQ-36300-22.4.2.3-013"]
def unnecessaryReport (c : CoverageCondition) (utran : Bool) (sourceEcgi targetCellId : Nat)
    (reports : List (List (Nat × Int))) : Option UnnecessaryHoReport :=
  if unnecessaryHo c reports then
    some ⟨utran, sourceEcgi, targetCellId,
      (reports.head?.getD []).filterMap fun m => if c.rsrpThreshold < m.2 then some m.1 else none⟩
  else none

/-- The fields of a report: the type (to UTRAN or GERAN), the source ECGI, the target cell and
the list of cells above the threshold. -/
@[req "REQ-36300-22.4.2.3-007" "REQ-36300-22.4.2.3-008" "REQ-36300-22.4.2.3-009"
  "REQ-36300-22.4.2.3-010"]
def UnnecessaryHoReport.handoverType (r : UnnecessaryHoReport) : String :=
  if r.utran then "LTE to UTRAN" else "LTE to GERAN"

@[req "REQ-36300-22.4.2.3-011"]
theorem report_cells_above (c : CoverageCondition) (u : Bool) (s t : Nat)
    (rs : List (List (Nat × Int))) (r : UnnecessaryHoReport)
    (h : unnecessaryReport c u s t rs = some r) :
    ∀ x ∈ r.strongCells, ∃ v, (x, v) ∈ rs.head?.getD [] ∧ c.rsrpThreshold < v := by
  intro x hx
  unfold unnecessaryReport at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [List.mem_filterMap] at hx
    obtain ⟨⟨a, v⟩, hm, he⟩ := hx
    split at he
    · simp only [Option.some.injEq] at he
      subst he
      exact ⟨v, hm, by assumption⟩
    · simp at he
  · simp at h

/-- No report when no E-UTRAN cell can be included, or if the period is interrupted by a
handover to another RAT, or by an intra-UMTS relocation or inter-BSS handover. -/
@[req "REQ-36300-22.4.2.3-014"]
def reportSuppressed (noEutranCell interrupted : Bool) : Bool := noEutranCell || interrupted

/-- The source RAT may adjust its thresholds on the report. -/
@[req "REQ-36300-22.4.2.3-015"]
def adjustThreshold (threshold : Int) (reportReceived : Bool) (step : Int) : Int :=
  if reportReceived then threshold - step else threshold

/-! ## O&M limits (22.4.2.4) -/

/-- OAM gives the maximum deviation of the handover trigger. -/
structure MroLimits where
  maxDeviation : Nat
  tStoreMs : Nat
  deriving DecidableEq, Repr

/-- Every automatic change of the handover or reselection parameters stays within the OAM
range. -/
@[req "REQ-36300-22.4.2.4-001" "REQ-36300-22.4.2.4-002" "REQ-36300-22.4.2.4-003"]
def adjustTrigger (l : MroLimits) (wanted : Int) : Int :=
  max (-(l.maxDeviation : Int)) (min wanted (l.maxDeviation : Int))

theorem trigger_in_range (l : MroLimits) (w : Int) :
    -(l.maxDeviation : Int) ≤ adjustTrigger l w ∧ adjustTrigger l w ≤ (l.maxDeviation : Int) := by
  unfold adjustTrigger
  omega

/-- `Tstore_UE_cntxt` is configurable by OAM. -/
@[req "REQ-36300-22.4.2.4-004"]
def MroLimits.withStore (l : MroLimits) (t : Nat) : MroLimits := { l with tStoreMs := t }

/-- OAM may define several coverage configurations of a cell, an inactive one included, and the
eNB picks the best one dynamically. -/
structure Coverage where
  id : Nat
  active : Bool
  score : Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-22.4.2.4-005" "REQ-36300-22.4.2.4-006" "REQ-36300-22.4.2.4-007"]
def selectCoverage (configs : List Coverage) : Option Coverage :=
  (configs.filter (·.active)).foldl (fun best c => match best with
    | none => some c
    | some b => if b.score < c.score then some c else some b) none

/-! ## Inter-RAT and inter-system ping-pong (22.4.2.5, 22.4.2.8) -/

/-- A return handover: from the E-UTRAN cell to another RAT and back shortly after. -/
structure HoLeg where
  from_ : Nat
  to : Nat
  atMs : Nat
  deriving DecidableEq, Repr

def pingPong (window : Nat) (first second : HoLeg) : Bool :=
  first.from_ == second.to && first.to == second.from_ && second.atMs - first.atMs ≤ window

/-- The statistics of ping-pong are collected by the responsible node, maybe from the UE History
Information of HANDOVER REQUIRED; the event may recur. -/
@[req "REQ-36300-22.4.2.5-001" "REQ-36300-22.4.2.5-003" "REQ-36300-22.4.2.5-005"]
def countPingPong (window : Nat) : List HoLeg → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if pingPong window a b then 1 else 0) + countPingPong window (b :: rest)

theorem two_bounces (w : Nat) (h : 1 ≤ w) :
    countPingPong w [⟨1, 2, 0⟩, ⟨2, 1, 1⟩, ⟨1, 2, 2⟩] = 2 := by
  have h1 : pingPong w ⟨1, 2, 0⟩ ⟨2, 1, 1⟩ = true := by simp [pingPong, h]
  have h2 : pingPong w ⟨2, 1, 1⟩ ⟨1, 2, 2⟩ = true := by simp [pingPong, h]
  simp [countPingPong, h1, h2]

/-- The solution: collect statistics, then verify coverage, to see whether leaving was
unavoidable; the Unnecessary HO to another RAT procedure may be used for that. -/
@[req "REQ-36300-22.4.2.5-002" "REQ-36300-22.4.2.5-004" "REQ-36300-22.4.2.5-007"]
def pingPongSteps (needCoverageCheck : Bool) : List String :=
  ["collect statistics"] ++ if needCoverageCheck then
    ["coverage verification with Unnecessary HO to another RAT"] else []

/-- When the two handovers involve different eNBs, the target of the second may report the
potential ping-pong to the source of the first by HANDOVER REPORT. -/
@[req "REQ-36300-22.4.2.5-006"]
def reportPingPong (potential : Bool) (sourceOfFirst targetOfSecond : Nat) : Option Nat :=
  if potential && sourceOfFirst != targetOfSecond then some sourceOfFirst else none

theorem same_node_no_report (p : Bool) (a : Nat) : reportPingPong p a a = none := by
  cases p <;> simp [reportPingPong]

@[req "REQ-36300-22.4.2.8-001" "REQ-36300-22.4.2.8-003" "REQ-36300-22.4.2.8-005"]
def countInterSystemPingPong (window : Nat) (legs : List HoLeg) : Nat := countPingPong window legs

@[req "REQ-36300-22.4.2.8-002" "REQ-36300-22.4.2.8-004"]
def interSystemSteps : List String := ["collect statistics", "verify coverage"]

@[req "REQ-36300-22.4.2.8-006"]
def reportInterSystemPingPong (potential : Bool) (sourceOfFirst targetOfSecond : Nat) :
    Option Nat := reportPingPong potential sourceOfFirst targetOfSecond

/-! ## Coverage reconfiguration and NB-IoT (22.4.2.6, 22.4.2.7) -/

/-- What an eNB tells its neighbours about its coverage with ENB CONFIGURATION UPDATE. -/
structure CoverageNotice where
  modifiedCells : List Nat
  inactiveCells : List Nat := []
  replacingCells : List Nat := []
  planned : Bool := false
  deriving Repr

/-- An eNB may autonomously switch between configured coverage configurations and tell its
neighbours which cells it changes. -/
@[req "REQ-36300-22.4.2.6-001" "REQ-36300-22.4.2.6-002"]
def coverageNotice (modified : List Nat) : CoverageNotice := { modifiedCells := modified }

/-- The receiver may use it to tune its robustness functions, e.g. restore an earlier state,
avoid failures with the replacing and inactive cells, and lessen the impact on mobility. -/
structure NeighbourView where
  avoided : List Nat
  restoreState : Bool
  deriving Repr

@[req "REQ-36300-22.4.2.6-003" "REQ-36300-22.4.2.6-004" "REQ-36300-22.4.2.6-005"
  "REQ-36300-22.4.2.6-006"]
def onCoverageNotice (n : CoverageNotice) : NeighbourView :=
  ⟨n.inactiveCells, !n.modifiedCells.isEmpty⟩

/-- The receiver avoids triggering handovers towards cells indicated inactive. -/
@[req "REQ-36300-22.4.2.6-007"]
def handoverTargetsAllowed (v : NeighbourView) (cells : List Nat) : List Nat :=
  cells.filter (!v.avoided.contains ·)

theorem no_handover_to_inactive (n : CoverageNotice) (cells : List Nat) (c : Nat)
    (h : c ∈ n.inactiveCells) : c ∉ handoverTargetsAllowed (onCoverageNotice n) cells := by
  simp [handoverTargetsAllowed, onCoverageNotice, List.mem_filter, h]

/-- For NB-IoT the analysis data can come from the UE and the network, and the report may be
forwarded to the former serving eNB. -/
@[req "REQ-36300-22.4.2.7-001" "REQ-36300-22.4.2.7-002"]
def nbIotReportForward (r : Option RlfReport) (formerEnb : Nat) : Option (Nat × RlfReport) :=
  r.map fun x => (formerEnb, x)

end FiveGLean.TS36300
