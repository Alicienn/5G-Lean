/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.UlFieldValues

/-!
# TS 38.212 clause 7.3.1: indicator fields of DCI formats 0_3, 1_1 and 1_3

The multi-cell formats 0_3 and 1_3 indicate an entry of a list configured by RRC; formats 1_1 to
1_3 also indicate the TCI states, the co-scheduled UE information and the channel access type.
The tables of the specification are checked against these functions row by row in
`IndicatorRows.lean`.
-/

namespace FiveGLean.TS38212.Indicator

/-- The fields of DCI formats 0_3 and 1_3 that indicate an entry of a configured list. -/
inductive ListField where
  | scheduledCells | tdra | rateMatch | zpCsiRs | tci | srsRequest | srsOffset
  deriving DecidableEq, Repr

/-- RRC name of the list behind a field, for format 0_3 (`uplink`) or 1_3. -/
def listName (uplink : Bool) (f : ListField) : String :=
  (match f with
    | .scheduledCells => "scheduledCellComboList"
    | .tdra => "tdra-FieldIndexList"
    | .rateMatch => "rateMatchList"
    | .zpCsiRs => "zp-CSI-RSList"
    | .tci => "tci-List"
    | .srsRequest => "srs-RequestList"
    | .srsOffset => "srs-OffsetList")
  ++ (if uplink then "DCI-0-3" else "DCI-1-3")

/-- The indicated entry of a configured list: entry `v`, counted from zero. -/
def indicated {α : Type} (entries : List α) (v : Nat) : Option α := entries[v]?

/-- Insert a set ID in an increasing list. -/
def insertId (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertId a l

/-- The scheduled cell set: the `v`-th smallest configured set ID, counted from zero. -/
def cellSet (ids : List Nat) (v : Nat) : Option Nat := (ids.foldr insertId [])[v]?

theorem mem_insertId {a x : Nat} {l : List Nat} : x ∈ insertId a l ↔ x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [insertId]
  | cons b l ih =>
    unfold insertId
    split
    · simp
    · simp [ih, or_left_comm]

theorem countP_insertId (p : Nat → Bool) (a : Nat) (l : List Nat) :
    (insertId a l).countP p = (a :: l).countP p := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    unfold insertId
    split
    · rfl
    · simp only [List.countP_cons] at ih ⊢
      omega

theorem pairwise_insertId {a : Nat} {l : List Nat} (hl : l.Pairwise (· < ·)) (ha : a ∉ l) :
    (insertId a l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertId]
  | cons b l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.mem_cons, not_or] at ha
    unfold insertId
    split
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun x hx => ?_, hl⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact Nat.lt_trans (by omega : a < b) (hl.1 x hx)
    · rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih hl.2 ha.2⟩
      rcases mem_insertId.mp hx with rfl | hx
      · omega
      · exact hl.1 x hx

/-- In a strictly increasing list, an element sits at the number of smaller elements. -/
theorem getElem?_countP_lt {a : Nat} {s : List Nat} (hs : s.Pairwise (· < ·)) (ha : a ∈ s) :
    s[s.countP (· < a)]? = some a := by
  induction s with
  | nil => simp at ha
  | cons b t ih =>
    rw [List.pairwise_cons] at hs
    rcases List.mem_cons.mp ha with rfl | ha
    · have : t.countP (· < a) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        have := hs.1 x hx
        simp
        omega
      simp [this]
    · have hb := hs.1 a ha
      simp [hb, ih hs.2 ha]

/-- Value `v` indicates the cell set whose ID has exactly `v` configured IDs below it: the
smallest set ID for 0, the 2nd smallest for 1, the 3rd for 2 and the 4th for 3. -/
@[req "REQ-38212-7.3.1.1.4-213" "REQ-38212-7.3.1.1.4-214" "REQ-38212-7.3.1.1.4-215"
  "REQ-38212-7.3.1.1.4-216"]
theorem cellSet_smallest (ids : List Nat) (hnd : ids.Nodup) (v a : Nat) (ha : a ∈ ids)
    (hv : ids.countP (· < a) = v) : cellSet ids v = some a := by
  have hsorted : ∀ l : List Nat, l.Nodup →
      (l.foldr insertId []).Pairwise (· < ·) ∧
        (∀ x, x ∈ l.foldr insertId [] ↔ x ∈ l) ∧
        ∀ p : Nat → Bool, (l.foldr insertId []).countP p = l.countP p := by
    intro l hl
    induction l with
    | nil => simp
    | cons b l ih =>
      rw [List.nodup_cons] at hl
      obtain ⟨h1, h2, h3⟩ := ih hl.2
      refine ⟨pairwise_insertId h1 (mt (h2 b).mp hl.1), fun x => ?_, fun p => ?_⟩
      · simp [mem_insertId, h2]
      · simp [countP_insertId, List.countP_cons, h3]
  obtain ⟨h1, h2, h3⟩ := hsorted ids hnd
  have h := getElem?_countP_lt h1 ((h2 a).mpr ha)
  rw [h3, hv] at h
  exact h

/-- Which of the two indicated TCI states apply to the PDSCH. -/
def tciSelection : Nat → Option (Bool × Bool)
  | 0 => some (true, false)
  | 1 => some (false, true)
  | 2 => some (true, true)
  | _ => none

/-- Co-scheduled UE information with the same root DMRS sequence; `all qm` is the case where
every co-scheduled UE uses modulation order `qm`. -/
inductive CoScheduled where
  | none
  | all (qm : Nat)
  | samePerPrb
  | other
  deriving DecidableEq, Repr

/-- Value of the co-scheduled UE information field. -/
def coScheduled (v : Nat) : CoScheduled :=
  if v = 0 then .none else if v ≤ 5 then .all (2 * v) else if v = 6 then .samePerPrb else .other

/-- The modulation orders of the values 1 to 5 are QPSK to 1024QAM. -/
theorem coScheduled_orders :
    (List.range' 1 5).map coScheduled = [.all 2, .all 4, .all 6, .all 8, .all 10] := by decide

end FiveGLean.TS38212.Indicator
