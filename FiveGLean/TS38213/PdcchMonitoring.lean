/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 10: PDCCH monitoring capability, spans and candidates not to monitor

* PDCCH receptions of two linked candidates and the units of the monitoring budgets.
* Spans of `monitoringCapabilityConfig = r16monitoringcapability` and slot groups of `r17`.
* Candidates the UE is not required to monitor (SS/PBCH block, LTE CRS, unavailable RB sets).
* The number of cells the blind decoding capability counts and its split between MCG and SCG in
  NR-DC.
-/

namespace FiveGLean.TS38213.Monitoring

/-! ### Linked candidates -/

/-- A PDCCH candidate: its first and last symbol. -/
structure Candidate where
  first : Nat
  last : Nat
  deriving Repr, DecidableEq

/-- A reception of two linked candidates starts with the earlier one and ends with the one that
ends later. -/
@[req "REQ-38213-10-007" "REQ-38213-10-008" "REQ-38213-10-009"]
def reception (a b : Candidate) : Candidate := ⟨min a.first b.first, max a.last b.last⟩

theorem reception_contains (a b : Candidate) :
    (reception a b).first ≤ a.first ∧ a.last ≤ (reception a b).last ∧
      (reception a b).first ≤ b.first ∧ b.last ≤ (reception a b).last := by
  simp only [reception]; omega

theorem reception_comm (a b : Candidate) : reception a b = reception b a := by
  simp [reception, Nat.min_comm, Nat.max_comm]

/-! ### Budget units -/

inductive Capability | r15 | r16 | r17
  deriving Repr, DecidableEq

inductive Unit | slot | span | slotGroup
  deriving Repr, DecidableEq

/-- The unit of the candidate and CCE maxima: per slot, per span or per group of `X_s` slots.
Without `monitoringCapabilityConfig` it is per slot up to `μ = 3` and per slot group above. -/
@[req "REQ-38213-10-012" "REQ-38213-10-013" "REQ-38213-10-014" "REQ-38213-10-016"]
def budgetUnit (configured : Option Capability) (mu : Nat) : Unit :=
  match configured with
  | some .r15 => .slot
  | some .r16 => .span
  | some .r17 => .slotGroup
  | none => if mu ≤ 3 then .slot else .slotGroup

/-! ### Spans and slot groups -/

/-- A span of consecutive symbols: first symbol and number of symbols. -/
structure Span where
  start : Nat
  len : Nat
  deriving Repr, DecidableEq

/-- Spans of a combination `(X, Y)`: at most `Y` symbols each, first symbols at least `X`
apart. -/
@[req "REQ-38213-10-021" "REQ-38213-10-023" "REQ-38213-10-024"]
def validSpans (x y : Nat) : List Span → Bool
  | a :: b :: rest => decide (a.len ≤ y) && decide (a.start + x ≤ b.start) &&
      validSpans x y (b :: rest)
  | [a] => decide (a.len ≤ y)
  | [] => true

theorem validSpans_len (x y : Nat) : ∀ (l : List Span), validSpans x y l = true →
    ∀ s ∈ l, s.len ≤ y := by
  intro l
  induction l with
  | nil => intro _ s hs; cases hs
  | cons a rest ih =>
    intro h s hs
    cases rest with
    | nil =>
      simp [validSpans] at h hs; subst hs; exact h
    | cons b t =>
      simp only [validSpans, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.1 hs with rfl | hs
      · exact h.1.1
      · exact ih h.2 s hs

/-- The combinations of `μ = 0, 1`. -/
@[req "REQ-38213-10-020"]
def spanCombinations : List (Nat × Nat) := [(2, 2), (4, 3), (7, 3)]

/-- Every combination has spans shorter than their separation. -/
theorem spanCombinations_ok : ∀ c ∈ spanCombinations, c.2 ≤ c.1 := by decide

/-- Groups of `X_s` slots are consecutive from the start of a subframe. -/
@[req "REQ-38213-10-028" "REQ-38213-10-029" "REQ-38213-10-030"]
def slotGroup (xs slot : Nat) : Nat := slot / xs

theorem slotGroup_start (xs g : Nat) (h : 0 < xs) : slotGroup xs (g * xs) = g := by
  simp [slotGroup, Nat.mul_div_cancel g h]

/-! ### Candidates not required to be monitored -/

/-- What a candidate overlaps. -/
structure Overlap where
  ssbSib1 : Bool := false
  ssbDedicated : Bool := false
  secondSsb : Bool := false
  ssbAdditionalPci : Bool := false
  lteCrs : Bool := false
  unavailableRbSet : Bool := false
  deriving Repr, DecidableEq

/-- The UE need not monitor a candidate overlapping an SS/PBCH block of the applicable
configuration (SIB1 before the dedicated one is known, the dedicated one, the second blocks,
the additional PCI), LTE CRS without the capability, or an RB set indicated unavailable. A
candidate of a Type0-PDCCH CSS set is monitored over the SIB1 and dedicated blocks. -/
@[req "REQ-38213-10-039" "REQ-38213-10-044" "REQ-38213-10-048" "REQ-38213-10-052"]
def mayDrop (type0Css dedicatedKnown crsCapable : Bool) (o : Overlap) : Bool :=
  (!type0Css && !dedicatedKnown && o.ssbSib1) || (!type0Css && dedicatedKnown && o.ssbDedicated) ||
    o.secondSsb || o.ssbAdditionalPci || (o.lteCrs && !crsCapable) || o.unavailableRbSet

theorem mayDrop_none (t d c : Bool) : mayDrop t d c {} = false := by
  cases t <;> cases d <;> cases c <;> rfl

/-- LTE CRS overlap: monitored only with `pdcch-CandidateReception-WithCRSOverlap` and the
capability. -/
@[req "REQ-38213-10-056" "REQ-38213-10-057"]
def monitorsOverCrs (configured capable : Bool) : Bool := configured && capable

/-- Without the available RB set indicator all RB sets are monitored; with it, not the
unavailable ones. -/
@[req "REQ-38213-10-058" "REQ-38213-10-059"]
def monitoredRbSets (indicator : Option (List Bool)) (sets : Nat) : List Nat :=
  (List.range sets).filter fun i => (indicator.map (·.getD i false)).getD true

theorem monitoredRbSets_all (n : Nat) : monitoredRbSets none n = List.range n := by
  simp [monitoredRbSets]

/-! ### Number of cells of the capability -/

/-- `N_cells^cap`: the cells with one CORESET pool plus `R` times those with two pools, or the
value the UE reports. -/
@[req "REQ-38213-10-063" "REQ-38213-10-065" "REQ-38213-10-066" "REQ-38213-10-067"]
def capCells (n0 n1 r : Nat) (reported : Option Nat) : Nat := reported.getD (n0 + r * n1)

theorem capCells_ge (n0 n1 r : Nat) (h : 1 ≤ r) : n0 + n1 ≤ capCells n0 n1 r none := by
  have : 1 * n1 ≤ r * n1 := Nat.mul_le_mul_right _ h
  simp only [capCells, Option.getD_none]
  omega

/-- For the `r16` capability the count is that of the configured cells, or the reported
`pdcch-MonitoringCA`. -/
@[req "REQ-38213-10-081" "REQ-38213-10-082" "REQ-38213-10-083"]
def capCellsR16 (configured : Nat) (reported : Option Nat) : Nat := reported.getD configured

/-! ### NR-DC split -/

/-- The MCG and SCG values together fit the reported value, or the number of cells when none is
reported. -/
@[req "REQ-38213-10-071" "REQ-38213-10-072" "REQ-38213-10-089" "REQ-38213-10-090"]
def splitFits (reported : Option Nat) (cells mcg scg : Nat) : Bool :=
  decide (mcg + scg ≤ reported.getD cells)

theorem splitFits_each (r : Option Nat) (n m s : Nat) (h : splitFits r n m s = true) :
    m ≤ r.getD n ∧ s ≤ r.getD n := by
  unfold splitFits at h; simp only [decide_eq_true_eq] at h; omega

/-- The capability values the UE may indicate for one of the cell groups: up to `CA − 1` of the
reported capability for one monitoring capability, `CA` for mixed ones, else a small list. -/
inductive Indication
  /-- one monitoring capability, `r15`, `r16` or `r17` -/
  | single (c : Capability)
  /-- the part of capability `c` in a mixed configuration -/
  | mixed (c : Capability)
  deriving Repr, DecidableEq

/-- The values without a reported carrier aggregation capability. -/
@[req "REQ-38213-10-078" "REQ-38213-10-096" "REQ-38213-10-114" "REQ-38213-10-193"]
def unreportedRange : Indication → List Nat
  | .single .r16 => [1]
  | .single _ => [1, 2, 3]
  | .mixed .r16 => [0, 1]
  | .mixed _ => [0, 1, 2]

/-- The values with a reported capability `ca`. -/
@[req "REQ-38213-10-075" "REQ-38213-10-093" "REQ-38213-10-111" "REQ-38213-10-190"]
def reportedRange (k : Indication) (ca : Nat) : List Nat :=
  match k with
  | .single _ => (List.range (ca - 1)).map (· + 1)
  | .mixed _ => List.range (ca + 1)

/-- An indication pair for MCG and SCG: each value in the range and the sum covering the
reported capability, or the maximum number of NR-DC cells when none is reported. -/
@[req "REQ-38213-10-076" "REQ-38213-10-079" "REQ-38213-10-191" "REQ-38213-10-194"]
def indicationOk (k : Indication) (ca : Option Nat) (maxCells mcg scg : Nat) : Bool :=
  let range := match ca with
    | some c => reportedRange k c
    | none => unreportedRange k
  range.contains mcg && range.contains scg && decide (ca.getD maxCells ≤ mcg + scg)

/-- With one capability each group reports at least one cell and less than the whole. -/
theorem indicationOk_single_bounds (c : Capability) (ca n m s : Nat)
    (h : indicationOk (.single c) (some ca) n m s = true) : 1 ≤ m ∧ m < ca ∧ 1 ≤ s ∧ s < ca := by
  simp only [indicationOk, reportedRange, Bool.and_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, List.mem_map, List.mem_range] at h
  obtain ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, _⟩ := h
  omega

end FiveGLean.TS38213.Monitoring
