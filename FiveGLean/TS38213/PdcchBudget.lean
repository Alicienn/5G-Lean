/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Batteries.Data.List.Lemmas
import Mathlib.Data.Finset.Card
import FiveGLean.Core.Spec
import FiveGLean.TS38213.Pdcch

/-!
# TS 38.213 clauses 10.1 and 10.4: PDCCH budget, overbooking, search space set groups

* Tables 10.1-2A, 10.1-2B, 10.1-3A, 10.1-3B (span and group-of-slots budgets).
* Budgets with several cells: when more cells than the capability `N_cells^cap`
  are configured, the per-SCS budget is `⌊N^cap · M^max · N^{DL,μ} / Σ_j N^{DL,j}⌋`.
* Counting non-overlapped CCEs (different CORESET index or first symbol).
* PDCCH candidate allocation to USS sets after the CSS sets (the pseudo-code of
  clause 10.1: allocation stops at the first USS set that does not fit), the
  overbooking rule for the primary cell.
* QCL `typeD` collision: the CORESET of the lowest CSS (else USS) set is kept.
* CCE-to-REG mapping (TS 38.211 clause 7.3.2.2, not part of TS 38.213).
* Search space set groups (clause 10.4): switching delay table, timer, group
  switching by DCI 2_0 or implicitly, PDCCH monitoring adaptation field.

The equations (`M_PDCCH^total`, the pseudo-code variables) are absent from the
converted text (AMB-3801).
-/

namespace FiveGLean.TS38213

/-! ### Span and group-of-slots tables -/

/-- Monitoring span combination `(X, Y)`. -/
abbrev SpanCombo := Nat × Nat

/-- Table 10.1-2A: candidates per span, `μ ∈ {0, 1}`, combination `(2,2)`, `(4,3)`, `(7,3)`. -/
@[req "REQ-38213-10.1-248" "REQ-38213-10.1-249"]
def maxCandidatesPerSpan (mu : Nat) (c : SpanCombo) : Option Nat :=
  match mu, c with
  | 0, (2, 2) => some 14 | 0, (4, 3) => some 28 | 0, (7, 3) => some 44
  | 1, (2, 2) => some 12 | 1, (4, 3) => some 24 | 1, (7, 3) => some 36
  | _, _ => none

/-- Table 10.1-3A: non-overlapped CCEs per span. -/
@[req "REQ-38213-10.1-267" "REQ-38213-10.1-268"]
def maxCcesPerSpan (mu : Nat) (c : SpanCombo) : Option Nat :=
  match mu, c with
  | 0, (2, 2) => some 18 | 0, (4, 3) => some 36 | 0, (7, 3) => some 56
  | 1, (2, 2) => some 18 | 1, (4, 3) => some 36 | 1, (7, 3) => some 56
  | _, _ => none

/-- Table 10.1-2B: candidates per group of slots, `μ ∈ {5, 6}`, combination
`(4,1)`, `(4,2)`, `(8,1)`, `(8,4)`; `none` for `-`. -/
@[req "REQ-38213-10.1-251" "REQ-38213-10.1-252"]
def maxCandidatesPerGroup (mu : Nat) (c : SpanCombo) : Option Nat :=
  match mu, c with
  | 5, (4, 1) => some 20 | 5, (4, 2) => some 20
  | 6, (4, 1) => some 10 | 6, (4, 2) => some 10 | 6, (8, 1) => some 20 | 6, (8, 4) => some 20
  | _, _ => none

/-- Table 10.1-3B: non-overlapped CCEs per group of slots. -/
@[req "REQ-38213-10.1-270" "REQ-38213-10.1-271"]
def maxCcesPerGroup (mu : Nat) (c : SpanCombo) : Option Nat :=
  match mu, c with
  | 5, (4, 1) => some 32 | 5, (4, 2) => some 32
  | 6, (4, 1) => some 16 | 6, (4, 2) => some 16 | 6, (8, 1) => some 32 | 6, (8, 4) => some 32
  | _, _ => none

/-! ### Budget with several cells -/

/-- Capability `N_cells^cap`: the reported `pdcch-BlindDetectionCA`, otherwise
`n0 + r · n1`, where `n0` and `n1` are the numbers of configured downlink cells of
the two sets (without and with two `coresetPoolIndex` values) and `r ∈ {1, 2}` is
the reported `R`. -/
@[req "REQ-38213-10.1-279" "REQ-38213-10.1-280" "REQ-38213-10.1-281"]
def cellCapacity (reported : Option Nat) (n0 n1 r : Nat) : Nat := reported.getD (n0 + r * n1)

/-- Weighted numbers of downlink cells per SCS configuration `μ = 0 … 3`. -/
abbrev CellsPerMu := List Nat

/-- Budget (candidates or CCEs per slot) of the active BWPs of the cells with SCS
`μ` (each entry of `cells` is `N_cells,0 + γ · N_cells,1` for one SCS), given the single-cell maximum `maxMu`: the plain per-cell maximum times the
number of cells when the total number of cells is within the capability, and the
proportional share `⌊cap · max · n_μ / Σ n⌋` otherwise. -/
@[req "REQ-38213-10.1-282" "REQ-38213-10.1-288" "REQ-38213-10.1-291"]
def multiCellBudget (cap : Nat) (cells : CellsPerMu) (mu maxMu : Nat) : Nat :=
  let n := cells.getD mu 0
  let total := cells.sum
  if total ≤ cap then maxMu * n else cap * maxMu * n / total

/-- Within the capability each cell gets its full single-cell maximum. -/
theorem multiCellBudget_within (cap : Nat) (cells : CellsPerMu) (mu maxMu : Nat)
    (h : cells.sum ≤ cap) : multiCellBudget cap cells mu maxMu = maxMu * cells.getD mu 0 := by
  simp [multiCellBudget, h]

/-- Above the capability the budget of one SCS group is at most `cap · max`. -/
theorem multiCellBudget_le (cap : Nat) (cells : CellsPerMu) (mu maxMu : Nat)
    (hn : cells.getD mu 0 ≤ cells.sum) (hc : cells.sum ≤ cap → cells.getD mu 0 ≤ cap) :
    multiCellBudget cap cells mu maxMu ≤ cap * maxMu := by
  unfold multiCellBudget
  dsimp only
  split
  · rename_i h
    have := hc h
    calc maxMu * cells.getD mu 0 ≤ maxMu * cap := Nat.mul_le_mul_left _ this
      _ = cap * maxMu := Nat.mul_comm _ _
  · rename_i h
    apply Nat.div_le_of_le_mul
    calc cap * maxMu * cells.getD mu 0 ≤ cap * maxMu * cells.sum := Nat.mul_le_mul_left _ hn
      _ = cells.sum * (cap * maxMu) := Nat.mul_comm _ _

/-! ### Non-overlapped CCEs -/

/-- A CCE of a monitored candidate: CORESET index, first symbol of the PDCCH
candidate reception and CCE index. CCEs are non-overlapped if they differ in the
CORESET index or in the first symbol. -/
structure CceUse where
  coreset : Nat
  firstSymbol : Nat
  cce : Nat
  deriving DecidableEq, Repr

/-- Number of non-overlapped CCEs of a collection. -/
@[req "REQ-38213-10.1-254" "REQ-38213-10.1-255" "REQ-38213-10.1-256"]
def countNonOverlapped (l : List CceUse) : Nat := l.eraseDups.length

theorem countNonOverlapped_le (l : List CceUse) : countNonOverlapped l ≤ l.length := by
  unfold countNonOverlapped
  exact List.eraseDups_sublist.length_le

/-- Candidates of a search space set: the number of counted candidates and the
CCEs they use. -/
structure SsAlloc where
  id : Nat
  candidates : Nat
  cces : List CceUse
  deriving Repr

/-- New non-overlapped CCEs a set adds to the already counted ones. -/
@[req "REQ-38213-10.1-335"]
def newCces (seen : List CceUse) (s : SsAlloc) : List CceUse :=
  (s.cces.eraseDups).filter fun c => c ∉ seen

/-- Allocation of candidates to USS sets (ascending index), with remaining
candidate budget `m` and CCE budget `c`, given the CCEs already counted (CSS sets
and allocated USS sets): a set is allocated when its candidates and its new CCEs
fit in what remains; the loop stops at the first set that does not fit. -/
@[req "REQ-38213-10.1-339" "REQ-38213-10.1-340" "REQ-38213-10.1-341" "REQ-38213-10.1-342"]
def allocUss : Nat → Nat → List CceUse → List SsAlloc → List SsAlloc
  | _, _, _, [] => []
  | m, c, seen, s :: rest =>
    let nc := newCces seen s
    if s.candidates ≤ m && nc.length ≤ c then
      s :: allocUss (m - s.candidates) (c - nc.length) (seen ++ nc) rest
    else []

/-- Budgets left for USS sets after the CSS sets (never negative). -/
def ussBudget (total css : Nat) : Nat := total - css

/-- Allocated USS sets are a prefix of the sets in index order. -/
theorem allocUss_prefix (m c : Nat) (seen : List CceUse) (l : List SsAlloc) :
    (allocUss m c seen l).IsPrefix l := by
  induction l generalizing m c seen with
  | nil => simp [allocUss]
  | cons s rest ih =>
    unfold allocUss
    dsimp only
    split
    · obtain ⟨t, ht⟩ := ih (m - s.candidates) (c - (newCces seen s).length) (seen ++ newCces seen s)
      exact ⟨t, by simp [ht]⟩
    · exact List.nil_prefix

/-- The allocated candidates never exceed the candidate budget. -/
theorem allocUss_candidates_le (m c : Nat) (seen : List CceUse) (l : List SsAlloc) :
    ((allocUss m c seen l).map (·.candidates)).sum ≤ m := by
  induction l generalizing m c seen with
  | nil => simp [allocUss]
  | cons s rest ih =>
    unfold allocUss
    dsimp only
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.map_cons, List.sum_cons]
      have := ih (m - s.candidates) (c - (newCces seen s).length) (seen ++ newCces seen s)
      omega
    · simp

/-- The CCEs that are counted after the allocation are those counted before plus at most the
CCE budget: overbooking never exceeds it. -/
theorem allocUss_cces_le (m c : Nat) (seen : List CceUse) (l : List SsAlloc) :
    (seen ++ (allocUss m c seen l).flatMap (·.cces)).toFinset.card ≤ seen.toFinset.card + c := by
  induction l generalizing m c seen with
  | nil => simp [allocUss]
  | cons s rest ih =>
    unfold allocUss
    dsimp only
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hih := ih (m - s.candidates) (c - (newCces seen s).length) (seen ++ newCces seen s)
      have heq : (seen ++ (s :: allocUss (m - s.candidates) (c - (newCces seen s).length)
            (seen ++ newCces seen s) rest).flatMap (·.cces)).toFinset =
          (seen ++ newCces seen s ++ (allocUss (m - s.candidates) (c - (newCces seen s).length)
            (seen ++ newCces seen s) rest).flatMap (·.cces)).toFinset := by
        ext x
        by_cases hx : x ∈ seen <;>
          simp [newCces, List.mem_eraseDups, hx]
      have hcard : (seen ++ newCces seen s).toFinset.card ≤
          seen.toFinset.card + (newCces seen s).length := by
        rw [List.toFinset_append]
        exact Nat.le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_left (List.toFinset_card_le _) _)
      rw [heq]
      omega
    · simp

/-- When all the sets fit, in candidates and in CCEs, none is dropped. Together with the two
bounds, allocation is exact: it drops sets only when the budgets force it. -/
theorem allocUss_all (m c : Nat) (seen : List CceUse) (l : List SsAlloc)
    (hm : (l.map (·.candidates)).sum ≤ m)
    (hc : (seen ++ l.flatMap (·.cces)).toFinset.card ≤ seen.toFinset.card + c) :
    allocUss m c seen l = l := by
  induction l generalizing m c seen with
  | nil => simp [allocUss]
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons] at hm
    have heq : (seen ++ (s :: rest).flatMap (·.cces)).toFinset =
        (seen ++ newCces seen s ++ rest.flatMap (·.cces)).toFinset := by
      ext x
      by_cases hx : x ∈ seen <;>
        simp [newCces, List.mem_eraseDups, hx]
    have hcard : (seen ++ newCces seen s).toFinset.card =
        seen.toFinset.card + (newCces seen s).length := by
      have hnd : (newCces seen s).Nodup := List.Nodup.filter _ List.nodup_eraseDups
      rw [List.toFinset_append, Finset.card_union_of_disjoint,
        List.toFinset_card_of_nodup hnd]
      rw [Finset.disjoint_left]
      intro x hx hn
      simp only [newCces, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx hn
      exact hn.2 hx
    rw [heq] at hc
    have hle : (seen ++ newCces seen s).toFinset.card ≤
        (seen ++ newCces seen s ++ rest.flatMap (·.cces)).toFinset.card :=
      Finset.card_le_card (by intro x hx; simp only [List.mem_toFinset] at hx ⊢
                              exact List.mem_append_left _ hx)
    have hfit : s.candidates ≤ m ∧ (newCces seen s).length ≤ c := ⟨by omega, by omega⟩
    unfold allocUss
    simp only [hfit.1, hfit.2, decide_true, Bool.and_self, ite_true]
    rw [ih (m - s.candidates) (c - (newCces seen s).length) (seen ++ newCces seen s)
      (by omega) (by omega)]

/-- CSS sets must not exceed the budget (the UE does not expect that). -/
@[req "REQ-38213-10.1-304"]
def cssWithinBudget (cssCandidates cssCces maxCand maxCce : Nat) : Bool :=
  decide (cssCandidates ≤ maxCand) && decide (cssCces ≤ maxCce)

/-! ### QCL typeD collision -/

/-- A search space set monitored in overlapping occasions: cell index, search
space set index, and whether it is a CSS. -/
structure TypeDSet where
  cell : Nat
  ssIndex : Nat
  isCss : Bool
  deriving DecidableEq, Repr

/-- Ordering key: lowest cell index, then lowest search space set index. -/
private def keyLt (a b : Nat × Nat) : Bool := decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 < b.2))

private def minBy (key : TypeDSet → Nat × Nat) : List TypeDSet → Option TypeDSet
  | [] => none
  | x :: t =>
    match minBy key t with
    | none => some x
    | some y => if keyLt (key y) (key x) then some y else some x

/-- The set whose CORESET `typeD` properties are kept: the CSS set with the lowest
index in the lowest-index cell containing a CSS set, if any; otherwise the USS set
with the lowest index in the cell with the lowest index. -/
@[req "REQ-38213-10.1-349" "REQ-38213-10.1-350"]
def typeDWinner (l : List TypeDSet) : Option TypeDSet :=
  match minBy (fun s => (s.cell, s.ssIndex)) (l.filter (·.isCss)) with
  | some w => some w
  | none => minBy (fun s => (s.cell, s.ssIndex)) l

private theorem minBy_mem (key : TypeDSet → Nat × Nat) (l : List TypeDSet) (w : TypeDSet)
    (h : minBy key l = some w) : w ∈ l := by
  induction l generalizing w with
  | nil => simp [minBy] at h
  | cons x t ih =>
    unfold minBy at h
    split at h
    · simp at h; subst h; simp
    · rename_i y hy
      split at h
      · simp at h; subst h; exact List.mem_cons_of_mem _ (ih y hy)
      · simp at h; subst h; simp

theorem typeDWinner_mem (l : List TypeDSet) (w : TypeDSet) (h : typeDWinner l = some w) :
    w ∈ l := by
  unfold typeDWinner at h
  split at h
  · rename_i w' hw
    simp at h; subst h
    exact (List.mem_filter.mp (minBy_mem _ _ _ hw)).1
  · exact minBy_mem _ _ _ h

/-- If some CSS set is present, the winner is a CSS set. -/
theorem typeDWinner_css (l : List TypeDSet) (s : TypeDSet) (hs : s ∈ l) (hc : s.isCss = true)
    (w : TypeDSet) (h : typeDWinner l = some w) : w.isCss = true := by
  unfold typeDWinner at h
  split at h
  · rename_i w' hw
    simp at h; subst h
    exact (List.mem_filter.mp (minBy_mem _ _ _ hw)).2
  · rename_i hn
    exfalso
    have : s ∈ l.filter (·.isCss) := List.mem_filter.mpr ⟨hs, hc⟩
    revert hn
    generalize l.filter (·.isCss) = f at this
    intro hn
    cases f with
    | nil => cases this
    | cons x t => unfold minBy at hn; split at hn <;> (try split at hn) <;> simp at hn

/-! ### CCE-to-REG mapping (TS 38.211 clause 7.3.2.2) -/

/-- Number of CCEs of a CORESET of `nRb` resource blocks and `nSymb` symbols: 6
REGs per CCE. -/
def numCces (nRb nSymb : Nat) : Nat := nRb * nSymb / 6

/-- Interleaver of the REG bundles: `f(x) = (r·C + c + n_shift) mod (N_REG / L)` with
`x = c·R + r`, `r = 0 … R−1`, `c = 0 … C−1`, `C = N_REG / (L·R)`. -/
def interleaveF (nReg bundleSize interleaverSize nShift x : Nat) : Nat :=
  let c := nReg / (bundleSize * interleaverSize)
  let r := x % interleaverSize
  let q := x / interleaverSize
  (r * c + q + nShift) % (nReg / bundleSize)

/-- REG bundles of CCE `j`: interleaved (`some (R, nShift)`) or non-interleaved
(bundle index `6 j / L`, consecutive). -/
def cceBundles (nReg bundleSize : Nat) (interleaving : Option (Nat × Nat)) (j : Nat) :
    List Nat :=
  let per := 6 / bundleSize
  (List.range per).map fun i =>
    let x := j * per + i
    match interleaving with
    | none => x
    | some (r, nShift) => interleaveF nReg bundleSize r nShift x

/-- REG indices (in time-first order) of CCE `j`. -/
def cceRegs (nReg bundleSize : Nat) (interleaving : Option (Nat × Nat)) (j : Nat) :
    List Nat :=
  (cceBundles nReg bundleSize interleaving j).flatMap fun b =>
    (List.range bundleSize).map (b * bundleSize + ·)

/-- Non-interleaved CCE `j` consists of the 6 consecutive REGs `6 j … 6 j + 5`. -/
theorem cceRegs_nonInterleaved_len (nReg j : Nat) :
    (cceRegs nReg 6 none j).length = 6 := by
  simp [cceRegs, cceBundles]

/-- Every interleaved bundle index is a valid bundle. -/
theorem interleaveF_lt (nReg l r s x : Nat) (h : 0 < nReg / l) : interleaveF nReg l r s x < nReg / l := by
  unfold interleaveF
  exact Nat.mod_lt _ h

/-! ### Search space set groups (clause 10.4) -/

/-- Table 10.4-1: minimum `searchSpaceSwitchDelay` in symbols for SCS
configuration `μ` and UE processing capability 1 or 2. -/
@[req "REQ-38213-10.4-009" "REQ-38213-10.4-010" "REQ-38213-10.4-011"]
def switchDelayMin (mu : Nat) (cap2 : Bool) : Option Nat :=
  match mu, cap2 with
  | 0, false => some 25 | 1, false => some 25 | 2, false => some 25
  | 3, false => some 40 | 5, false => some 160 | 6, false => some 320
  | 0, true => some 10 | 1, true => some 12 | 2, true => some 22
  | _, _ => none

/-- First slot starting at least `delta` symbols after symbol index `e`. -/
@[req "REQ-38213-10.4-021" "REQ-38213-10.4-024" "REQ-38213-10.4-032"]
def firstSlotAfter (e delta : Nat) : Nat := (e + delta + 13) / 14

/-- First slot of a group of `groupLen` slots starting at least `delta` symbols
after symbol index `e`. -/
@[req "REQ-38213-10.4-022" "REQ-38213-10.4-025" "REQ-38213-10.4-033"]
def firstGroupSlotAfter (e delta groupLen : Nat) : Nat :=
  (firstSlotAfter e delta + groupLen - 1) / groupLen * groupLen

/-- Slot (absolute) in which a group switch takes effect: the first slot that
starts at least `delta` symbols after the last symbol (end symbol index `e`, i.e.
the index of the next symbol) of the triggering PDCCH; with `μ ∈ {5, 6}` the first
slot of a group of `groupLen` slots. -/
def switchSlot (e delta groupLen : Nat) : Nat :=
  if groupLen ≤ 1 then firstSlotAfter e delta else firstGroupSlotAfter e delta groupLen

theorem switchSlot_ge (e delta : Nat) : e + delta ≤ 14 * switchSlot e delta 1 := by
  simp [switchSlot, firstSlotAfter]; omega

/-- State of the search space set group switching of one serving cell. -/
structure SsgState where
  group : Nat := 0
  timer : Option Nat := none
  deriving DecidableEq, Repr

/-- Explicit switching with `SearchSpaceSwitchTrigger`: the flag of DCI 2_0 selects
group 0 or 1; flag 1 starts the timer. -/
@[req "REQ-38213-10.4-019" "REQ-38213-10.4-020" "REQ-38213-10.4-023" "REQ-38213-10.4-026"]
def SsgState.byFlag (timerValue : Option Nat) (_ : SsgState) (flag : Bool) : SsgState :=
  if flag then { group := 1, timer := timerValue } else { group := 0, timer := none }

/-- Implicit switching without trigger: a DCI detected in group 0 switches to
group 1; any DCI in group 1 restarts the timer. -/
@[req "REQ-38213-10.4-030" "REQ-38213-10.4-031" "REQ-38213-10.4-034"]
def SsgState.byDci (timerValue : Option Nat) (s : SsgState) : SsgState :=
  if s.group = 0 then { group := 1, timer := timerValue } else { s with timer := timerValue }

/-- One slot elapses: the timer is decremented; at expiry the UE returns to group 0. -/
@[req "REQ-38213-10.4-016" "REQ-38213-10.4-017" "REQ-38213-10.4-027" "REQ-38213-10.4-035"]
def SsgState.slot (s : SsgState) : SsgState :=
  match s.timer with
  | some t => if t ≤ 1 then { group := 0, timer := none } else { s with timer := some (t - 1) }
  | none => s

/-- After the timer runs out the UE monitors group 0. -/
theorem SsgState.slot_expiry (s : SsgState) (h : s.timer = some 1) : s.slot.group = 0 := by
  simp [SsgState.slot, h]

/-- The timer never increases while slots elapse. -/
theorem SsgState.slot_timer_le (s : SsgState) (t : Nat) (h : s.slot.timer = some t) :
    ∃ t0, s.timer = some t0 ∧ t < t0 := by
  unfold SsgState.slot at h
  split at h
  · rename_i t0 ht0
    split at h
    · simp at h
    · simp at h; exact ⟨t0, ht0, by omega⟩
  · rename_i hn; rw [hn] at h; simp at h

/-- Decoded PDCCH monitoring adaptation field. -/
inductive Adapt
  | noSkip
  | skip (durationIdx : Nat)
  | group (g : Nat)
  | reserved
  deriving DecidableEq, Repr

/-- Interpretation of the PDCCH monitoring adaptation field (1 or 2 bits). `groups`:
`searchSpaceGroupIdList-r17` provided; `nDur`: number of values in
`pdcch-SkippingDurationList` (0 if not provided). -/
@[req "REQ-38213-10.4-005" "REQ-38213-10.4-006"]
def adaptField (groups : Bool) (nDur bits value : Nat) : Adapt :=
  if groups && nDur = 0 then
    if bits = 1 then (if value = 0 then .group 0 else .group 1)
    else match value with | 0 => .group 0 | 1 => .group 1 | 2 => .group 2 | _ => .reserved
  else if groups then
    -- both lists, 2-bit field
    match value with
    | 0 => .group 0
    | 1 => .group 1
    | 2 => .skip 0
    | _ => if nDur ≥ 2 then .skip 1 else .reserved
  else
    if bits = 1 then (if value = 0 then .noSkip else .skip 0)
    else match value with
      | 0 => .noSkip | 1 => .skip 0 | 2 => .skip 1
      | _ => if nDur ≥ 3 then .skip 2 else .reserved

end FiveGLean.TS38213
