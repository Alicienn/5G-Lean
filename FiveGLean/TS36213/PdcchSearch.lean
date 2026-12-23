/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Tactic.NormNum.Prime
import FiveGLean.TS36213.Common

/-!
# TS 36.213 clause 9.1.1: PDCCH search spaces and monitoring

The CCEs of a PDCCH candidate, the pseudo-random start `Y_k` of the UE-specific search space, the
candidate counts and reductions, and which search spaces a UE monitors.

The search spaces are computed as in the clause; the results show that candidates stay inside the
control region, that the candidates of one search space never share a CCE, and that `Y_k` is
never 0.
-/

namespace FiveGLean.TS36213.Pdcch

/-! ### Candidates -/

/-- `A` of the recursion of `Y_k`. -/
def yA : Nat := 39827

/-- `D` of the recursion of `Y_k`, the prime `2^16 + 1`. -/
def yD : Nat := 65537

/-- `Y_k` for `k = floor(n_s / 2)`, starting from `Y_{-1} = n_RNTI`. -/
def yk (rnti : Nat) : Nat → Nat
  | 0 => yA * rnti % yD
  | k + 1 => yA * yk rnti k % yD

/-- `Y_k` of a nonzero RNTI is nonzero, because `D` is prime and divides neither factor. -/
theorem yk_ne_zero (rnti k : Nat) (h1 : 0 < rnti) (h2 : rnti < yD) : yk rnti k ≠ 0 := by
  have hp : Nat.Prime yD := by unfold yD; norm_num
  have ha : ¬ yD ∣ yA := by unfold yD yA; decide
  have step : ∀ y, 0 < y → y < yD → yA * y % yD ≠ 0 := by
    intro y hy hyD h
    rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h) with h | h
    · exact ha h
    · exact absurd (Nat.le_of_dvd hy h) (by omega)
  have lt : ∀ y, y % yD < yD := fun y => Nat.mod_lt _ hp.pos
  induction k with
  | zero => exact step rnti h1 h2
  | succ k ih =>
    have hlt : yk rnti k < yD := by cases k <;> exact lt _
    exact step _ (Nat.pos_of_ne_zero ih) hlt

/-- The first CCE of candidate `m'` at aggregation level `L`:
`L ((Y + m') mod floor(N_CCE / L))`. -/
def firstCce (nCce l y m' : Nat) : Nat := l * ((y + m') % (nCce / l))

/-- The `L` CCEs of a candidate. -/
def candidateCces (nCce l y m' : Nat) : List Nat := List.range' (firstCce nCce l y m') l

/-- The control region has the CCEs of the candidate. -/
theorem candidateCces_lt (nCce l y m' : Nat) (hl : 0 < l) (h : l ≤ nCce) :
    ∀ c ∈ candidateCces nCce l y m', c < nCce := by
  intro c hc
  simp only [candidateCces, firstCce, List.mem_range'_1] at hc
  have hn : 0 < nCce / l := Nat.div_pos h hl
  have h1 := Nat.mod_lt (y + m') hn
  have h2 := Nat.mul_le_mul_left l (Nat.succ_le_of_lt h1)
  have h3 := Nat.mul_div_le nCce l
  rw [Nat.mul_succ] at h2
  omega

/-- Two candidates whose indices differ by less than the number of positions never share a
CCE. -/
theorem candidates_disjoint (nCce l y m1 m2 : Nat) (h12 : m1 < m2)
    (hm : m2 - m1 < nCce / l) :
    ∀ c ∈ candidateCces nCce l y m1, c ∉ candidateCces nCce l y m2 := by
  intro c h1 h2
  simp only [candidateCces, firstCce, List.mem_range'_1] at h1 h2
  have hne : (y + m1) % (nCce / l) ≠ (y + m2) % (nCce / l) := by
    intro he
    have hd : (nCce / l) ∣ (y + m2) - (y + m1) :=
      Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq he.symm)
    rw [show (y + m2) - (y + m1) = m2 - m1 by omega] at hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := Nat.mul_le_mul_left l (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    omega
  · have := Nat.mul_le_mul_left l (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    omega

/-- With a carrier indicator field, the candidates of carrier value `n_CI` follow those of the
lower values: `m' = m + Σ_{x < n_CI} M_x`. -/
def carrierIndex (counts : List Nat) (nCi m : Nat) : Nat := m + (counts.take nCi).sum

private theorem take_sum_step : ∀ (l : List Nat) (n1 n2 : Nat), n1 < n2 →
    (l.take n1).sum + l.getD n1 0 ≤ (l.take n2).sum := by
  intro l
  induction l with
  | nil => intro n1 n2 _; simp
  | cons a l ih =>
    intro n1 n2 h
    cases n2 with
    | zero => omega
    | succ k2 =>
      cases n1 with
      | zero => simp
      | succ k1 =>
        have := ih k1 k2 (by omega)
        simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ]
        omega

/-- Candidate indices of different carriers never coincide. -/
theorem carrierIndex_lt_next (counts : List Nat) (n1 n2 m1 m2 : Nat) (h12 : n1 < n2)
    (h1 : m1 < counts.getD n1 0) :
    carrierIndex counts n1 m1 < carrierIndex counts n2 m2 := by
  have := take_sum_step counts n1 n2 h12
  unfold carrierIndex
  omega

/-! ### Candidate counts (Tables 9.1.1-1 to 9.1.1-3) -/

/-- The common and UE-specific search spaces. -/
inductive Space where
  | common
  | ueSpecific
deriving DecidableEq, Repr

/-- Table 9.1.1-1: candidates per aggregation level. -/
def candidates (s : Space) (l : Nat) : Nat :=
  match s with
  | .ueSpecific => if l = 1 ∨ l = 2 then 6 else if l = 4 ∨ l = 8 then 2 else 0
  | .common => if l = 4 then 4 else if l = 8 then 2 else 0

/-- A UE-specific search space spans at most 16 CCEs per level, the common one 16. -/
theorem candidates_size : ∀ l ∈ [1, 2, 4, 8], candidates .ueSpecific l * l ≤ 16 ∧
    candidates .common l * l ≤ 16 := by
  decide

/-- Tables 9.1.1-2 and 9.1.1-3 in hundredths: the reduction factor of
`pdcch-candidateReductions`, the second table for the upper levels of format 4A/4B on LAA. -/
def reduction (upperLaa : Bool) (i : Fin 4) : Nat :=
  if upperLaa then [0, 50, 100, 150].getD i.val 0 else [0, 33, 66, 100].getD i.val 0

/-- `M = round(a · M_full)`. -/
def reducedCandidates (upperLaa : Bool) (i : Fin 4) (mFull : Nat) : Nat :=
  (reduction upperLaa i * mFull + 50) / 100

/-- A third, two thirds, all or none of the six candidates, and of the two. -/
theorem reducedCandidates_values :
    (List.finRange 4).map (reducedCandidates false · 6) = [0, 2, 4, 6] ∧
      (List.finRange 4).map (reducedCandidates false · 2) = [0, 1, 1, 2] ∧
      (List.finRange 4).map (reducedCandidates true · 2) = [0, 1, 2, 3] := by
  decide

/-! ### What is monitored -/

/-- The parts of the configuration that decide the monitored search spaces. -/
structure Monitor where
  primary : Bool
  drx : Bool
  mbms : Bool
  mbmsDedicated : Bool
  cif : Bool
  epdcch : Bool
  epdcchSubframe : Bool

/-- The aggregation levels of the common search space: 4 and 8 on the primary cell or for MBMS,
16 besides on an MBMS-dedicated cell, in non-DRX subframes. -/
@[req "REQ-36213-9.1.1-002" "REQ-36213-9.1.1-003" "REQ-36213-9.1.1-004"]
def commonLevels (c : Monitor) : List Nat :=
  (if (c.primary || c.mbms) && !c.drx then [4, 8] else []) ++
    (if c.mbms && c.mbmsDedicated then [16] else [])

/-- The aggregation levels of the UE-specific search space on a serving cell: 1, 2, 4, 8, except
in subframes where the UE monitors EPDCCH there instead. -/
@[req "REQ-36213-9.1.1-005" "REQ-36213-9.1.1-006" "REQ-36213-9.1.1-007"
  "REQ-36213-9.1.1-008"]
def ueLevels (c : Monitor) : List Nat :=
  if c.drx || (c.epdcch && c.epdcchSubframe) then [] else [1, 2, 4, 8]

/-- The primary cell of an awake UE always has a common search space. -/
theorem commonLevels_primary (c : Monitor) (h : c.primary = true) (hd : c.drx = false) :
    4 ∈ commonLevels c ∧ 8 ∈ commonLevels c := by
  simp [commonLevels, h, hd]

/-- The carrier indicator field is used in the UE-specific space when configured, never in the
common one. -/
@[req "REQ-36213-9.1.1-013" "REQ-36213-9.1.1-014"]
def hasCif (s : Space) (cifConfigured : Bool) : Bool := s == .ueSpecific && cifConfigured

/-- The carriers whose PDCCH is found on a monitoring cell: the cell itself and, with cross
scheduling, the cells scheduled from it. -/
@[req "REQ-36213-9.1.1-011" "REQ-36213-9.1.1-012" "REQ-36213-9.1.1-015"]
def scheduledCells (self : Nat) (cross : List Nat) : List Nat := self :: cross

/-- The cell on which a UE is monitoring is always scheduled there. -/
theorem self_mem_scheduledCells (self : Nat) (cross : List Nat) :
    self ∈ scheduledCells self cross := List.mem_cons_self

/-- A candidate with the same size and first CCE in both spaces of the primary cell is taken as
common with a carrier indicator field, else as UE-specific. -/
@[req "REQ-36213-9.1.1-016"]
def ambiguousSpace (cifForPrimary : Bool) : Space :=
  if cifForPrimary then .common else .ueSpecific

/-- The two spaces may share candidates; with `shortProcessingTime` a format 0/1A in the overlap
is received as common. -/
@[req "REQ-36213-9.1.1-009" "REQ-36213-9.1.1-010"]
def overlapSpace (shortProcessing inCommon inUe format0or1A : Bool) : Option Space :=
  if inCommon && inUe && shortProcessing && format0or1A then some .common
  else if inUe then some .ueSpecific else if inCommon then some .common else none

/-- A candidate of one of the two spaces is received in a space it belongs to. -/
theorem overlapSpace_sound (sp c u f : Bool) (s : Space) (h : overlapSpace sp c u f = some s) :
    (s = .common ∧ c = true) ∨ (s = .ueSpecific ∧ u = true) := by
  cases sp <;> cases c <;> cases u <;> cases f <;> simp_all [overlapSpace]

/-- With a carrier indicator field the received carrier value may be that of any search space
holding the candidate with the same size. -/
@[req "REQ-36213-9.1.1-017"]
def possibleCifs (inSpaceOf : Nat → Bool) (cifs : List Nat) : List Nat := cifs.filter inSpaceOf

/-- A UE attempts to decode every monitored candidate with every monitored DCI format size. -/
@[req "REQ-36213-9.1.1-001"]
def decodingAttempts {α : Type} (candidateList : List α) (sizes : List Nat) : List (α × Nat) :=
  candidateList.flatMap fun c => sizes.map (c, ·)

/-- The number of attempts is the product. -/
theorem decodingAttempts_length {α : Type} (l : List α) (s : List Nat) :
    (decodingAttempts l s).length = l.length * s.length := by
  induction l with
  | nil => simp [decodingAttempts]
  | cons a l ih =>
    simp only [decodingAttempts, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons] at ih ⊢
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- The RNTIs whose CRC the UE checks: CC-RNTI only on a LAA SCell. -/
@[req "REQ-36213-9.1.1-018"]
def ccRntiMonitored (laaSCell : Bool) : Bool := laaSCell

end FiveGLean.TS36213.Pdcch
