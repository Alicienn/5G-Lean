/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38212.Dci
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Perm.Subperm

/-!
# TS 38.212 clauses 7.3.1 and 7.3.1.0: DCI field mapping and size alignment

* The information bits of a DCI format: fields in order, most significant bit first, padded
  to at least 12 bits.
* Fitting DCI format 0_0 to a target size: zero padding, or truncation of the most significant
  bits of the frequency domain resource assignment.
* The size alignment procedure of clause 7.3.1.0 (steps 0 to 4D) on the numbers of
  information bits, and the configurations the UE is not expected to handle.

Theorems: the fallback formats 0_0 and 1_0 always end with equal sizes; step 2 separates the
sizes of formats 0_1 and 1_1 from the fallback size; and, without formats 0_3 and 1_3, the
procedure always reaches the "3 sizes with C-RNTI" budget when the fallback size of step 4A is
the size of the common search space.
-/

namespace FiveGLean.TS38212

/-! ## Field mapping -/

/-- Zero padding up to `n` bits; nothing happens when `a` is already that long. -/
def dciPadTo (n : Nat) (a : Bits) : Bits := a ++ List.replicate (n - a.length) false

theorem length_dciPadTo (n : Nat) (a : Bits) : (dciPadTo n a).length = max n a.length := by
  simp only [dciPadTo, List.length_append, List.length_replicate]
  omega

/-- Clause 7.3.1: the information bits `a_0 .. a_{A-1}` of a DCI format. `fields` are the
fields in the order of the format description (padding fields included), each written most
significant bit first. Fewer than 12 bits are padded with zeros to 12. -/
@[req "REQ-38212-7.3.1-028" "REQ-38212-7.3.1-029" "REQ-38212-7.3.1-031"]
def dciPayload (fields : List Bits) : Bits := dciPadTo 12 fields.flatten

theorem length_dciPayload (fields : List Bits) :
    (dciPayload fields).length = max 12 fields.flatten.length :=
  length_dciPadTo 12 _

/-- The most significant bit of the first field is `a_0`. -/
theorem dciPayload_head (b : Bool) (f : Bits) (fields : List Bits) :
    (dciPayload ((b :: f) :: fields))[0]? = some b := by
  simp [dciPayload, dciPadTo]

/-- Clause 7.3.1.0 steps 0 and 4A: DCI format 0_0, made of the bits before the frequency
domain resource assignment, that field and the bits after it, fitted to `target` bits:
zero padding when shorter, otherwise the first (most significant) bits of the frequency
domain resource assignment are removed. -/
@[req "REQ-38212-7.3.1.0-007" "REQ-38212-7.3.1.0-008" "REQ-38212-7.3.1.0-041"
  "REQ-38212-7.3.1.0-042"]
def dci00Fit (pre fdra post : Bits) (target : Nat) : Bits :=
  let n := pre.length + fdra.length + post.length
  if n < target then dciPadTo target (pre ++ fdra ++ post)
  else pre ++ fdra.drop (n - target) ++ post

/-- The fitted format has exactly the target size, provided that the frequency domain
resource assignment is wide enough to absorb the excess. -/
theorem length_dci00Fit (pre fdra post : Bits) (target : Nat)
    (h : pre.length + fdra.length + post.length - target ≤ fdra.length) :
    (dci00Fit pre fdra post target).length = target := by
  dsimp only [dci00Fit]
  split
  · rw [length_dciPadTo]
    simp only [List.length_append]
    omega
  · simp only [List.length_append, List.length_drop]
    omega

/-- Clause 7.3.1: the size of DCI format 0_3 or 1_3 is that of the entry of the scheduled
cell combination list which gives the largest size. -/
def dciLargestEntry {α : Type} (sizeOf : α → Nat) (entries : List α) : Nat :=
  entries.foldr (fun e m => max (sizeOf e) m) 0

theorem le_dciLargestEntry {α : Type} (sizeOf : α → Nat) {entries : List α} {e : α}
    (h : e ∈ entries) : sizeOf e ≤ dciLargestEntry sizeOf entries := by
  induction entries with
  | nil => simp at h
  | cons x xs ih =>
    simp only [dciLargestEntry, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- Size of DCI format 0_3 or 1_3: with `scheduledCellComboListDCI-0-3` (or `-1-3`) configured,
that of its entry giving the largest size; otherwise that given by the cells of
`scheduledCellListDCI-0-3` (or `-1-3`). -/
@[req "REQ-38212-7.3.1-034" "REQ-38212-7.3.1-035"]
def dciMultiCellSize {α : Type} (sizeOf : α → Nat) (comboList : Option (List α))
    (cellList : α) : Nat :=
  match comboList with
  | some entries => dciLargestEntry sizeOf entries
  | none => sizeOf cellList

/-! ## Size alignment -/

/-- Number of information bits of a format, counting the padding to 12 bits of clause 7.3.1. -/
def dciMin12 (n : Nat) : Nat := max 12 n

/-- Sizes of an uplink format on the non-supplementary and, if PUSCH is configured on both
carriers, on the supplementary uplink: clause 7.3.1.0 pads the smaller one to the larger. -/
@[req "REQ-38212-7.3.1.0-012" "REQ-38212-7.3.1.0-018" "REQ-38212-7.3.1.0-024"]
def dciBothCarriers (nonSul : Nat) (sul : Option Nat) : Nat :=
  match sul with
  | none => dciMin12 nonSul
  | some s => max (dciMin12 nonSul) (dciMin12 s)

/-- A UE-specific search space pair: an uplink format (with its supplementary uplink size) and
the downlink format monitored with it. -/
structure DciPair where
  ul : Nat
  ulSul : Option Nat := none
  dl : Nat
  deriving Repr, DecidableEq

/-- The numbers of information bits, before alignment, of everything the UE monitors for one
scheduled cell. -/
structure DciSizeConfig where
  /-- DCI format 0_0 in a common search space (initial UL BWP), clause 7.3.1.0 step 0. -/
  common00 : Nat
  /-- DCI format 1_0 in a common search space (CORESET 0, else the initial DL BWP). -/
  common10 : Nat
  /-- Whether the common search space formats are monitored with C-RNTI. -/
  commonCRnti : Bool := true
  /-- Formats 0_0 and 1_0 in a UE-specific search space (active BWPs), step 1. -/
  fallback : Option DciPair := none
  /-- Format 0_0 with the initial UL BWP, used again in step 4A. -/
  initial00 : Nat := 0
  /-- Format 1_0 with CORESET 0 or the initial DL BWP, used again in step 4A. -/
  initial10 : Nat := 0
  /-- Formats 0_1 and 1_1, step 2. -/
  nonFallback : Option DciPair := none
  /-- Formats 0_2 and 1_2, step 2A. -/
  compact : Option DciPair := none
  /-- Format 0_3, when the cell counts its size (step 2B). -/
  multi03 : Option Nat := none
  /-- Format 1_3, when the cell counts its size (step 2B). -/
  multi13 : Option Nat := none
  /-- Other monitored sizes, with whether their CRC is scrambled by C-RNTI. -/
  others : List (Nat × Bool) := []
  deriving Repr

/-- The sizes during and after the procedure; `none` means the format is not monitored. -/
structure DciSizes where
  common00 : Nat
  common10 : Nat
  f00 : Option Nat
  f10 : Option Nat
  f01 : Option Nat
  f11 : Option Nat
  f02 : Option Nat
  f12 : Option Nat
  f03 : Option Nat
  f13 : Option Nat
  deriving Repr, DecidableEq

/-- Steps 0, 1, 2, 2A and 2B. In step 0 format 0_0 takes the size of format 1_0 (see
`dci00Fit`). In step 1 both fallback formats take the larger size. In step 2 one padding bit
is appended to format 0_1 (1_1) when its size equals the fallback size. -/
@[req "REQ-38212-7.3.1.0-013" "REQ-38212-7.3.1.0-014" "REQ-38212-7.3.1.0-019"
  "REQ-38212-7.3.1.0-020"]
def dciFirstPass (c : DciSizeConfig) : DciSizes :=
  let fb := c.fallback.map fun p => max (dciBothCarriers p.ul p.ulSul) (dciMin12 p.dl)
  let pad := fun n => if fb = some n then n + 1 else n
  { common00 := dciMin12 c.common10
    common10 := dciMin12 c.common10
    f00 := fb
    f10 := fb
    f01 := c.nonFallback.map fun p => pad (dciBothCarriers p.ul p.ulSul)
    f11 := c.nonFallback.map fun p => pad (dciMin12 p.dl)
    f02 := c.compact.map fun p => dciBothCarriers p.ul p.ulSul
    f12 := c.compact.map fun p => dciMin12 p.dl
    f03 := c.multi03.map dciMin12
    f13 := c.multi13.map dciMin12 }

/-- The sizes of all monitored formats. -/
def DciSizes.all (s : DciSizes) (c : DciSizeConfig) : List Nat :=
  [s.common00, s.common10] ++
    [s.f00, s.f10, s.f01, s.f11, s.f02, s.f12, s.f03, s.f13].filterMap id ++
    c.others.map (·.1)

/-- The sizes of the monitored formats whose CRC is scrambled by C-RNTI. -/
def DciSizes.cRnti (s : DciSizes) (c : DciSizeConfig) : List Nat :=
  (if c.commonCRnti then [s.common00, s.common10] else []) ++
    [s.f00, s.f10, s.f01, s.f11, s.f02, s.f12, s.f03, s.f13].filterMap id ++
    c.others.filterMap fun o => if o.2 then some o.1 else none

/-- Step 3: at most 4 different sizes, and at most 3 with C-RNTI. -/
@[req "REQ-38212-7.3.1.0-031" "REQ-38212-7.3.1.0-032"]
def DciSizes.withinBudget (s : DciSizes) (c : DciSizeConfig) : Bool :=
  decide ((s.all c).dedup.length ≤ 4) && decide ((s.cRnti c).dedup.length ≤ 3)

/-- Step 4A: the number of resource blocks of the format 1_0 whose size the fallback formats of
the UE-specific search space take: the size of CORESET 0 if it is configured for the cell, else
that of the initial DL bandwidth part. -/
@[req "REQ-38212-7.3.1.0-037" "REQ-38212-7.3.1.0-038" "REQ-38212-7.3.1.0-039"]
def dciStep4ARbs (coreset0 : Option Nat) (initialDlBwp : Nat) : Nat :=
  coreset0.getD initialDlBwp

/-- Step 4A: the padding bit of step 2 is removed, and the fallback formats of the UE-specific
search space take the size of format 1_0 determined with the initial bandwidth parts. -/
@[req "REQ-38212-7.3.1.0-036"]
def dciStep4A (c : DciSizeConfig) (s : DciSizes) : DciSizes :=
  let fb := c.fallback.map fun _ => dciMin12 c.initial10
  { s with
    f00 := fb
    f10 := fb
    f01 := c.nonFallback.map fun p => dciBothCarriers p.ul p.ulSul
    f11 := c.nonFallback.map fun p => dciMin12 p.dl }

/-- Both formats of a pair take the larger of their sizes. -/
def dciEqualise (a b : Option Nat) : Option Nat × Option Nat :=
  match a, b with
  | some x, some y => (some (max x y), some (max x y))
  | _, _ => (a, b)

/-- Step 4B: formats 0_2 and 1_2 take the same size. -/
@[req "REQ-38212-7.3.1.0-045" "REQ-38212-7.3.1.0-046"]
def dciStep4B (s : DciSizes) : DciSizes :=
  { s with f02 := (dciEqualise s.f02 s.f12).1, f12 := (dciEqualise s.f02 s.f12).2 }

/-- Step 4C: formats 0_1 and 1_1 take the same size. -/
@[req "REQ-38212-7.3.1.0-049" "REQ-38212-7.3.1.0-050"]
def dciStep4C (s : DciSizes) : DciSizes :=
  { s with f01 := (dciEqualise s.f01 s.f11).1, f11 := (dciEqualise s.f01 s.f11).2 }

/-- Step 4D: formats 0_3 and 1_3 take the same size (they are present only on the cell that
counts them). -/
@[req "REQ-38212-7.3.1.0-053" "REQ-38212-7.3.1.0-054"]
def dciStep4D (s : DciSizes) : DciSizes :=
  { s with f03 := (dciEqualise s.f03 s.f13).1, f13 := (dciEqualise s.f03 s.f13).2 }

/-- Apply a step only while the budget of step 3 is not met. -/
def dciUnlessDone (c : DciSizeConfig) (step : DciSizes → DciSizes) (s : DciSizes) :
    DciSizes :=
  if s.withinBudget c then s else step s

/-- Clause 7.3.1.0: the whole size alignment procedure. -/
@[req "REQ-38212-7.3.1.0-001" "REQ-38212-7.3.1.0-030" "REQ-38212-7.3.1.0-044"
  "REQ-38212-7.3.1.0-048"]
def dciAlign (c : DciSizeConfig) : DciSizes :=
  let s := dciFirstPass c
  if s.withinBudget c then s
  else dciUnlessDone c dciStep4D (dciUnlessDone c dciStep4C
    (dciUnlessDone c dciStep4B (dciStep4A c s)))

attribute [req "REQ-38212-7.3.1.0-052"] dciAlign

/-! ## Configurations the UE is not expected to handle -/

/-- Pairs of UE-specific formats whose equal sizes are forbidden when at least one pair of
their PDCCH candidates is mapped to the same resource. -/
inductive DciOverlap where
  | f00_02 | f10_12 | f01_02 | f11_12 | f00_03 | f10_13 | f01_03 | f11_13 | f02_03 | f12_13
  deriving Repr, DecidableEq

/-- Two formats are both monitored and have the same size. -/
def dciClash (a b : Option Nat) : Bool := a.isSome && a == b

/-- Clause 7.3.1.0, last paragraph: the result of the procedure is one the UE is expected to
handle. `overlap` says which pairs have PDCCH candidates on the same resource. -/
@[req "REQ-38212-7.3.1.0-055" "REQ-38212-7.3.1.0-056" "REQ-38212-7.3.1.0-057"
  "REQ-38212-7.3.1.0-058"]
def dciSupported (c : DciSizeConfig) (overlap : DciOverlap → Bool) : Bool :=
  let s := dciAlign c
  s.withinBudget c && !dciClash s.f00 s.f01 && !dciClash s.f10 s.f11 &&
    ([(.f00_02, s.f00, s.f02), (.f10_12, s.f10, s.f12), (.f01_02, s.f01, s.f02),
      (.f11_12, s.f11, s.f12), (.f00_03, s.f00, s.f03), (.f10_13, s.f10, s.f13),
      (.f01_03, s.f01, s.f03), (.f11_13, s.f11, s.f13), (.f02_03, s.f02, s.f03),
      (.f12_13, s.f12, s.f13)] : List (DciOverlap × Option Nat × Option Nat)).all
      fun p => !(overlap p.1 && dciClash p.2.1 p.2.2)

/-! ## Properties of the procedure -/

theorem dciUnlessDone_eq (c : DciSizeConfig) (step : DciSizes → DciSizes) (s : DciSizes) :
    dciUnlessDone c step s = s ∨ dciUnlessDone c step s = step s := by
  unfold dciUnlessDone
  split <;> simp

/-- An invariant of the sizes that holds after the first pass and step 4A, and that steps 4B to
4D preserve, holds for the result of the procedure. -/
theorem dciAlign_induction (c : DciSizeConfig) (P : DciSizes → Prop)
    (h0 : P (dciFirstPass c)) (hA : P (dciStep4A c (dciFirstPass c)))
    (hB : ∀ s, P s → P (dciStep4B s)) (hC : ∀ s, P s → P (dciStep4C s))
    (hD : ∀ s, P s → P (dciStep4D s)) : P (dciAlign c) := by
  have keep : ∀ (step : DciSizes → DciSizes) s, (∀ s, P s → P (step s)) → P s →
      P (dciUnlessDone c step s) := by
    intro step s hstep hs
    rcases dciUnlessDone_eq c step s with h | h <;> rw [h]
    · exact hs
    · exact hstep s hs
  simp only [dciAlign]
  split
  · exact h0
  · exact keep _ _ hD (keep _ _ hC (keep _ _ hB hA))

/-- DCI formats 0_0 and 1_0 have the same size, in the common search space and in the
UE-specific search space. -/
theorem dciAlign_fallback (c : DciSizeConfig) :
    (dciAlign c).common00 = (dciAlign c).common10 ∧ (dciAlign c).f00 = (dciAlign c).f10 :=
  dciAlign_induction c (fun s => s.common00 = s.common10 ∧ s.f00 = s.f10)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ h => h) (fun _ h => h) (fun _ h => h)

/-- After the first pass, neither format 0_1 nor format 1_1 has the fallback size of the
UE-specific search space. -/
theorem dciFirstPass_separates (c : DciSizeConfig) (n : Nat)
    (h : (dciFirstPass c).f00 = some n) :
    (dciFirstPass c).f01 ≠ some n ∧ (dciFirstPass c).f11 ≠ some n := by
  have key : ∀ (o : Option DciPair) (size : DciPair → Nat),
      (o.map fun p => if (dciFirstPass c).f00 = some (size p) then size p + 1 else size p) ≠
        some n := by
    intro o size hm
    obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hm
    rw [h] at hp
    split at hp
    · next heq =>
      have := Option.some.inj heq
      omega
    · next hne => exact hne (by rw [hp])
  exact ⟨key _ _, key _ _⟩

/-- Without formats 0_3 and 1_3 and without other C-RNTI sizes, and when the fallback size of
step 4A is the size of the common search space, the procedure always ends with at most 3
different sizes with C-RNTI. -/
theorem dciAlign_cRnti_budget (c : DciSizeConfig) (h03 : c.multi03 = none)
    (h13 : c.multi13 = none) (hothers : ∀ o ∈ c.others, o.2 = false)
    (hinit : dciMin12 c.initial10 = dciMin12 c.common10) :
    ((dciAlign c).cRnti c).dedup.length ≤ 3 := by
  have budget : ∀ s : DciSizes, s.withinBudget c = true → (s.cRnti c).dedup.length ≤ 3 := by
    intro s hs
    simp only [DciSizes.withinBudget, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.2
  have ho : (c.others.filterMap fun o => if o.2 then some o.1 else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro o hmem
    simp [hothers o hmem]
  -- three candidate sizes cover every C-RNTI size
  have three : ∀ (s : DciSizes) (a b d : Nat), (∀ x ∈ s.cRnti c, x = a ∨ x = b ∨ x = d) →
      (s.cRnti c).dedup.length ≤ 3 := by
    intro s a b d h
    have hsub : (s.cRnti c).dedup ⊆ [a, b, d] := by
      intro x hx
      simpa using h x (List.mem_dedup.mp hx)
    exact (List.subperm_of_subset (List.nodup_dedup _) hsub).length_le
  -- the state after steps 4A, 4B and 4C
  let a := dciStep4A c (dciFirstPass c)
  have final : ((dciStep4C (dciStep4B a)).cRnti c).dedup.length ≤ 3 := by
    have e2 : ∀ x, (dciStep4B a).f02 = some x ∨ (dciStep4B a).f12 = some x →
        x = ((dciStep4B a).f02).getD 0 := by
      intro x
      rcases hc : c.compact with _ | p
      · simp [a, dciStep4B, dciStep4A, dciFirstPass, dciEqualise, hc]
      · simp [a, dciStep4B, dciStep4A, dciFirstPass, dciEqualise, hc]
        omega
    have e1 : ∀ x, (dciStep4C (dciStep4B a)).f01 = some x ∨
        (dciStep4C (dciStep4B a)).f11 = some x →
        x = ((dciStep4C (dciStep4B a)).f01).getD 0 := by
      intro x
      rcases hc : c.nonFallback with _ | p
      · simp [a, dciStep4C, dciStep4B, dciStep4A, dciEqualise, hc]
      · simp [a, dciStep4C, dciStep4B, dciStep4A, dciEqualise, hc]
        omega
    refine three _ (dciMin12 c.common10) (((dciStep4C (dciStep4B a)).f01).getD 0)
      (((dciStep4B a).f02).getD 0) ?_
    intro x hx
    simp only [DciSizes.cRnti, ho, List.append_nil, List.mem_append, List.mem_filterMap,
      id_eq, exists_eq_right, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx
    · split at hx
      · left
        rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · exact List.mem_singleton.mp hx
      · simp at hx
    · have hfb : ∀ y, (c.fallback.map fun _ => dciMin12 c.initial10) = some y →
          y = dciMin12 c.common10 := by
        intro y hy
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hy
        exact hinit
      rcases hx with hx | hx | hx | hx | hx | hx | hx | hx
      · exact Or.inl (hfb x hx.symm)
      · exact Or.inl (hfb x hx.symm)
      · exact Or.inr (Or.inl (e1 x (Or.inl hx.symm)))
      · exact Or.inr (Or.inl (e1 x (Or.inr hx.symm)))
      · exact Or.inr (Or.inr (e2 x (Or.inl hx.symm)))
      · exact Or.inr (Or.inr (e2 x (Or.inr hx.symm)))
      · simp [a, dciStep4C, dciStep4B, dciStep4A, dciFirstPass, h03] at hx
      · simp [a, dciStep4C, dciStep4B, dciStep4A, dciFirstPass, h13] at hx
  -- step 4D changes nothing without formats 0_3 and 1_3
  have h4D : ∀ s : DciSizes, s.f03 = none → dciStep4D s = s := by
    intro s hs
    cases s
    simp_all [dciStep4D, dciEqualise]
  have hnone : ∀ s : DciSizes, s.f03 = none →
      (dciUnlessDone c dciStep4D s).cRnti c = s.cRnti c := by
    intro s hs
    rcases dciUnlessDone_eq c dciStep4D s with h | h <;> rw [h]
    rw [h4D s hs]
  simp only [dciAlign]
  split
  · exact budget _ ‹_›
  show ((dciUnlessDone c dciStep4D (dciUnlessDone c dciStep4C
    (dciUnlessDone c dciStep4B a))).cRnti c).dedup.length ≤ 3
  have f03none : (dciUnlessDone c dciStep4C (dciUnlessDone c dciStep4B a)).f03 = none := by
    have ha : a.f03 = none := by simp [a, dciStep4A, dciFirstPass, h03]
    rcases dciUnlessDone_eq c dciStep4B a with h1 | h1 <;> rw [h1] <;>
      rcases dciUnlessDone_eq c dciStep4C _ with h2 | h2 <;> rw [h2] <;>
      simpa [dciStep4C, dciStep4B] using ha
  rw [hnone _ f03none]
  by_cases hA : a.withinBudget c
  · have h1 : dciUnlessDone c dciStep4B a = a := by simp [dciUnlessDone, hA]
    have h2 : dciUnlessDone c dciStep4C a = a := by simp [dciUnlessDone, hA]
    rw [h1, h2]
    exact budget _ hA
  have h1 : dciUnlessDone c dciStep4B a = dciStep4B a := by simp [dciUnlessDone, hA]
  rw [h1]
  by_cases hB : (dciStep4B a).withinBudget c
  · have h2 : dciUnlessDone c dciStep4C (dciStep4B a) = dciStep4B a := by
      simp [dciUnlessDone, hB]
    rw [h2]
    exact budget _ hB
  have h2 : dciUnlessDone c dciStep4C (dciStep4B a) = dciStep4C (dciStep4B a) := by
    simp [dciUnlessDone, hB]
  rw [h2]
  exact final

/-! ## Examples -/

/-- A cell with fallback, non-fallback and compact formats: the procedure goes to step 4C and
ends with the sizes 39 (fallback), 46 (0_2 and 1_2) and 60 (0_1 and 1_1). -/
example :
    let c : DciSizeConfig :=
      { common00 := 36, common10 := 39, fallback := some { ul := 42, dl := 45 }
        initial00 := 36, initial10 := 39, nonFallback := some { ul := 55, dl := 60 }
        compact := some { ul := 40, dl := 46 } }
    (dciAlign c).f00 = some 39 ∧ (dciAlign c).f01 = some 60 ∧ (dciAlign c).f02 = some 46 ∧
      dciSupported c (fun _ => true) = true := by
  decide +kernel

/-- One padding bit in step 2 keeps format 0_1 apart from the fallback size. -/
example :
    let c : DciSizeConfig :=
      { common00 := 39, common10 := 39, fallback := some { ul := 39, dl := 39 }
        nonFallback := some { ul := 39, dl := 50 } }
    (dciAlign c).f01 = some 40 ∧ (dciAlign c).f11 = some 50 := by
  decide +kernel

end FiveGLean.TS38212
