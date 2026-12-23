/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Types

/-!
# TS 38.101-1: aggregation of band combination relaxations

When a UE supports several band combinations containing the same band, the
additional tolerance ∆T_IB,c (and on the receiver side ∆R_IB,c) is the average
over those combinations for bands up to 1 GHz, truncated to one decimal, and the
maximum above 1 GHz or in the harmonic case. Values are non-negative tenths of
dB.
-/

namespace FiveGLean.TS38101

/-- The largest value of a list, 0 for the empty list. -/
def maxOf (l : List Nat) : Nat := l.foldr max 0

/-- The smallest value of a non-empty list, 0 for the empty list. -/
def minOf : List Nat → Nat
  | [] => 0
  | a :: l => l.foldr min a

/-- The applicable relaxation. `lowBand` says that the operating band lies at or
below 1 GHz, `harmonic` that a harmonic relation links a low band uplink to a
high band downlink in one of the combinations. -/
def aggregateRelaxation (lowBand harmonic : Bool) (values : List Nat) : Nat :=
  if lowBand && !harmonic then values.sum / values.length else maxOf values

theorem le_maxOf {a : Nat} {l : List Nat} (h : a ∈ l) : a ≤ maxOf l := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    simp only [maxOf, List.foldr_cons] at *
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem sum_le_length_mul_maxOf (l : List Nat) : l.sum ≤ l.length * maxOf l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h1 : b ≤ maxOf (b :: l) := le_maxOf (List.mem_cons_self ..)
    have h2 : maxOf l ≤ maxOf (b :: l) := by
      simp only [maxOf, List.foldr_cons]
      exact Nat.le_max_right _ _
    have h3 := Nat.mul_le_mul_left l.length h2
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The relaxation never exceeds the worst combination. -/
theorem aggregateRelaxation_le (lowBand harmonic : Bool) (l : List Nat) :
    aggregateRelaxation lowBand harmonic l ≤ maxOf l := by
  unfold aggregateRelaxation
  split
  · exact Nat.div_le_of_le_mul (sum_le_length_mul_maxOf l)
  · exact Nat.le_refl _

/-- With a single combination the relaxation is that combination's value. -/
theorem aggregateRelaxation_singleton (lowBand harmonic : Bool) (v : Nat) :
    aggregateRelaxation lowBand harmonic [v] = v := by
  cases lowBand <;> cases harmonic <;> simp [aggregateRelaxation, maxOf]

/-- Above 1 GHz the worst combination applies (clause 6.2.4). -/
theorem aggregateRelaxation_high (harmonic : Bool) (l : List Nat) :
    aggregateRelaxation false harmonic l = maxOf l := by
  simp [aggregateRelaxation]

/-- ∆T_IB,c of a single uplink carrier. -/
@[req "REQ-38101-1-6.2.4-001" "REQ-38101-1-6.2.4-002" "REQ-38101-1-6.2.4-003"]
def deltaTib (lowBand harmonic : Bool) (values : List Nat) : Nat :=
  aggregateRelaxation lowBand harmonic values

/-- ∆T_IB,c for intra-band uplink CA (clause 6.2A.4.1.1). -/
@[req "REQ-38101-1-6.2A.4.1.1-003" "REQ-38101-1-6.2A.4.1.1-004" "REQ-38101-1-6.2A.4.1.1-005"]
def deltaTibIntraContiguousCa := deltaTib

/-- ∆T_IB,c for intra-band non-contiguous uplink CA (clause 6.2A.4.1.2). -/
@[req "REQ-38101-1-6.2A.4.1.2-004" "REQ-38101-1-6.2A.4.1.2-005" "REQ-38101-1-6.2A.4.1.2-006"]
def deltaTibIntraNonContiguousCa := deltaTib

/-- ∆T_IB,c for inter-band uplink CA (clause 6.2A.4.1.3). -/
@[req "REQ-38101-1-6.2A.4.1.3-003" "REQ-38101-1-6.2A.4.1.3-004" "REQ-38101-1-6.2A.4.1.3-005"]
def deltaTibInterBandCa := deltaTib

/-- Worked values: two combinations with 0.3 and 0.6 dB give 0.4 dB below
1 GHz (truncated average) and 0.6 dB above. -/
example : deltaTib true false [3, 6] = 4 := by decide
example : deltaTib false false [3, 6] = 6 := by decide

end FiveGLean.TS38101
