/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.2.1.4.2: predicted PMI reports

The `N4` slot intervals of `d` slots of a predicted PMI report and the intervals that its CQIs
refer to.
-/

namespace FiveGLean.TS38214.CsiPredictedPmi

/-- The number of slot intervals a PMI describes. -/
def n4Valid (n4 : Nat) : Bool := n4 == 1 || n4 == 2 || n4 == 4 || n4 == 8

/-- The interval length `d` in slots: 1 or `m` for aperiodic resources, the periodicity
otherwise. -/
@[req "REQ-38214-5.2.1.4.2-099" "REQ-38214-5.2.1.4.2-100"]
def intervalLength (aperiodic unitIsM : Bool) (m periodicity : Nat) : Nat :=
  if aperiodic then (if unitIsM then m else 1) else periodicity

/-- Interval `j`: its first and last slot, `[l + j·d, l + (j+1)·d - 1]`. -/
def interval (l d j : Nat) : Nat × Nat := (l + j * d, l + (j + 1) * d - 1)

/-- Consecutive intervals follow each other without gap. -/
theorem interval_next (l d j : Nat) (h : 0 < d) :
    (interval l d (j + 1)).1 = (interval l d j).2 + 1 := by
  simp only [interval, Nat.add_mul, Nat.one_mul]
  omega

theorem interval_length (l d j : Nat) (h : 0 < d) :
    (interval l d j).2 + 1 = (interval l d j).1 + d := by
  simp only [interval, Nat.add_mul, Nat.one_mul]
  omega

/-- Every slot of `[l, l + N4·d - 1]` is in one of the intervals. -/
theorem interval_cover (l d n4 s : Nat) (h : 0 < d) (h1 : l ≤ s) (h2 : s < l + n4 * d) :
    ∃ j < n4, (interval l d j).1 ≤ s ∧ s ≤ (interval l d j).2 := by
  refine ⟨(s - l) / d, (Nat.div_lt_iff_lt_mul h).mpr (by omega), ?_, ?_⟩
  · have := Nat.div_mul_le_self (s - l) d
    simp only [interval]
    omega
  · have := Nat.lt_div_mul_add (a := s - l) h
    simp only [interval, Nat.add_mul, Nat.one_mul]
    omega

/-- `N4 = 1` needs a predicted PMI codebook (with or without port selection), `N4 > 1` the
non port selection one. -/
@[req "REQ-38214-5.2.1.4.2-104" "REQ-38214-5.2.1.4.2-107"]
def codebookAllowed (n4 : Nat) (portSelection : Bool) : Bool := n4 == 1 || !portSelection

/-- The slot offset `-n_CSI_ref` of the first interval needs `d > 1` when `N4 = 1`. -/
def negativeOffsetAllowed (n4 d : Nat) : Bool := n4 != 1 || decide (1 < d)

/-- The `tdCQI` configurations. -/
inductive TdCqi where
  | oneOne | oneTwo | two
  deriving DecidableEq, Repr

/-- The interval index of each CQI report entry, per CQI: the slot of the CQI and the precoders
it assumes are those of interval `j`. `1-2` is one CQI covering the first and the last
interval, `2` is two CQIs for the first and the middle one. -/
def cqiIntervals (t : TdCqi) (n4 : Nat) : List (List Nat) :=
  match t with
  | .oneOne => [[0]]
  | .oneTwo => [[0, n4 - 1]]
  | .two => [[0], [n4 / 2]]

/-- The number `X` of CQIs per sub-band (or band). -/
@[req "REQ-38214-5.2.1.4.2-112"]
def cqiCount : TdCqi → Nat
  | .two => 2
  | _ => 1

theorem length_cqiIntervals (t : TdCqi) (n4 : Nat) : (cqiIntervals t n4).length = cqiCount t := by
  cases t <;> rfl

/-- The second CQI has a 4-bit wideband index and, with sub-band reporting, 2 bits per
sub-band. -/
@[req "REQ-38214-5.2.1.4.2-109"]
def secondCqiBits (subbands : Option Nat) : Nat :=
  4 + match subbands with
    | some n => 2 * n
    | none => 0

/-- The `N4 ∈ {1, 2, 4, 8}` consecutive intervals of `d` slots, from slot `l`, that the predicted
PMI is reported for: `[l + j·d, l + (j+1)·d - 1]` for `j = 0, …, N4 - 1`. -/
@[req "REQ-38214-5.2.1.4.2-098" "REQ-38214-5.2.1.4.2-106"]
def predictedIntervals (l n4 d : Nat) : Option (List (Nat × Nat)) :=
  if n4Valid n4 then some ((List.range n4).map (interval l d)) else none

/-- With `N4 = 1` the predicted PMI is for `[l, l + d - 1]`, and the slot offset `-n_CSI_ref`
can be configured only if `d > 1`. -/
@[req "REQ-38214-5.2.1.4.2-103"]
def singleIntervalReport (l d nCsiRef : Nat) (slotOffset : Int) : Option (Nat × Nat) :=
  if slotOffset = -(nCsiRef : Int) ∧ d ≤ 1 then none else some (l, l + d - 1)

/-- The number of CQIs of a report: `X` per sub-band of the CSI reporting band with
`subbandCQI`, or `X` for the entire band with `widebandCQI`. -/
@[req "REQ-38214-5.2.1.4.2-108"]
def tdCqiTotal (t : TdCqi) (subbandCqi : Bool) (nSubbands : Nat) : Nat :=
  cqiCount t * (if subbandCqi then nSubbands else 1)

/-- For each CQI, the (slot offset from `l`, interval index) pairs it is associated with: `1-1`
is one CQI for slot `l` and the first interval; `1-2` is one CQI for that and for slot
`l + N4·d - 1` with the last interval; `2` is two CQIs, for slot `l` with the first interval and
slot `l + N4/2 · d` with interval `N4/2`. -/
@[req "REQ-38214-5.2.1.4.2-110" "REQ-38214-5.2.1.4.2-111" "REQ-38214-5.2.1.4.2-113"
  "REQ-38214-5.2.1.4.2-114"]
def cqiAssociations (t : TdCqi) (n4 d : Nat) : List (List (Nat × Nat)) :=
  match t with
  | .oneOne => [[(0, 0)]]
  | .oneTwo => [[(0, 0), (n4 * d - 1, n4 - 1)]]
  | .two => [[(0, 0)], [(n4 / 2 * d, n4 / 2)]]

/-! ### Tests -/

example : interval 10 4 2 = (18, 21) := by decide
example : cqiIntervals .two 8 = [[0], [4]] := by decide
example : secondCqiBits (some 5) = 14 := by decide

end FiveGLean.TS38214.CsiPredictedPmi
