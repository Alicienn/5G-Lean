/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.CsiAperiodic
import FiveGLean.TS38214.DlPower

/-!
# TS 38.214: codebook parameter tables of clauses 5.2.2.2.7 and 5.2.2.2.9, and the SGCS
quantization of clause 5.2.1.4.6

It also checks the printed rows of some tables of other clauses against the definitions that
hold them.

Fractions are held in quarters (`α`, `β`), so `3` stands for `3/4`.
-/

namespace FiveGLean.TS38214.CsiParamTables

/-! ### Table 5.2.2.2.7-1: `paramCombination-r17` -/

structure ParamR17 where
  m : Nat
  alphaQ : Nat
  betaQ : Nat
  deriving DecidableEq, Repr

/-- Rows 1 to 4 of the table, with `M = 1`. -/
@[req "REQ-38214-5.2.2.2.7-016" "REQ-38214-5.2.2.2.7-017" "REQ-38214-5.2.2.2.7-018"
  "REQ-38214-5.2.2.2.7-019"]
def paramR17Low : Nat → Option ParamR17
  | 1 => some ⟨1, 3, 2⟩
  | 2 => some ⟨1, 4, 2⟩
  | 3 => some ⟨1, 4, 3⟩
  | 4 => some ⟨1, 4, 4⟩
  | _ => none

/-- Rows 5 to 8, with `M = 2`. -/
@[req "REQ-38214-5.2.2.2.7-020" "REQ-38214-5.2.2.2.7-021" "REQ-38214-5.2.2.2.7-022"
  "REQ-38214-5.2.2.2.7-023"]
def paramR17High : Nat → Option ParamR17
  | 5 => some ⟨2, 2, 2⟩
  | 6 => some ⟨2, 3, 2⟩
  | 7 => some ⟨2, 4, 2⟩
  | 8 => some ⟨2, 4, 3⟩
  | _ => none

@[req "REQ-38214-5.2.2.2.7-003"]
def paramR17 (k : Nat) : Option ParamR17 := (paramR17Low k).or (paramR17High k)

/-- The values of `paramCombination-r17` a UE is not expected to be configured with.
`rankAbove1Restricted` says that `typeII-PortSelectionRI-Restriction-r17` allows a rank
above 1. -/
@[req "REQ-38214-5.2.2.2.7-004" "REQ-38214-5.2.2.2.7-005" "REQ-38214-5.2.2.2.7-006"
  "REQ-38214-5.2.2.2.7-007"]
def paramR17Allowed (ports k : Nat) (higherRankAllowed : Bool) : Bool :=
  !((k == 1 || k == 6) && (ports == 4 || ports == 12)) &&
    !((k == 7 || k == 8) && ports == 32) &&
    !(k == 5 && ports == 4 && higherRankAllowed)

/-- With 16 ports every row is allowed. -/
theorem paramR17Allowed_16 (k : Nat) (r : Bool) : paramR17Allowed 16 k r = true := by
  simp [paramR17Allowed]

theorem paramR17_isSome_iff (k : Nat) : (paramR17 k).isSome = true ↔ 1 ≤ k ∧ k ≤ 8 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | n + 9 => simp [paramR17, paramR17Low, paramR17High]

/-! ### Table 5.2.2.2.9-2: `paramCombination-CJT-PS-r18`, `(M, β)` in quarters -/

@[req "REQ-38214-5.2.2.2.9-022" "REQ-38214-5.2.2.2.9-023" "REQ-38214-5.2.2.2.9-024"
  "REQ-38214-5.2.2.2.9-025"]
def paramCjtPsFirst : Nat → Option (Nat × Nat)
  | 1 => some (1, 2)
  | 2 => some (1, 3)
  | 3 => some (1, 4)
  | 4 => some (2, 2)
  | _ => none

@[req "REQ-38214-5.2.2.2.9-026"]
def paramCjtPs (k : Nat) : Option (Nat × Nat) :=
  (paramCjtPsFirst k).or (if k = 5 then some (2, 3) else none)

/-! ### Table 5.2.1.4.6-1: SGCS quantization -/

/-- The 4-bit code point of an SGCS value `num / den`: code 0 up to 0.3, then steps of 0.05;
code 15 is reserved. -/
@[req "REQ-38214-5.2.1.4.6-016" "REQ-38214-5.2.1.4.6-017"]
def sgcsCode (num den : Nat) : Nat := (20 * num + den - 1) / den - 6

/-- A value of at most 1 never gives the reserved code point. -/
@[req "REQ-38214-5.2.1.4.6-035"]
theorem sgcsCode_le (num den : Nat) (hd : 0 < den) (h : num ≤ den) : sgcsCode num den ≤ 14 := by
  have : (20 * num + den - 1) / den ≤ 20 := by
    have : (20 * num + den - 1) / den < 21 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
    omega
  simp only [sgcsCode]
  omega

/-- A larger value never gets a smaller code point. -/
theorem sgcsCode_mono (a b den : Nat) (h : a ≤ b) : sgcsCode a den ≤ sgcsCode b den :=
  Nat.sub_le_sub_right (Nat.div_le_div_right (by omega)) _

/-- Rows 0 to 3, at the ends of their intervals (values in ten thousandths). -/
@[req "REQ-38214-5.2.1.4.6-020" "REQ-38214-5.2.1.4.6-021" "REQ-38214-5.2.1.4.6-022"
  "REQ-38214-5.2.1.4.6-023"]
theorem sgcs_rows_0_3 :
    sgcsCode 0 10000 = 0 ∧ sgcsCode 3000 10000 = 0 ∧
      sgcsCode 3001 10000 = 1 ∧ sgcsCode 3500 10000 = 1 ∧
      sgcsCode 3501 10000 = 2 ∧ sgcsCode 4000 10000 = 2 ∧
      sgcsCode 4001 10000 = 3 ∧ sgcsCode 4500 10000 = 3 := by decide

@[req "REQ-38214-5.2.1.4.6-024" "REQ-38214-5.2.1.4.6-025" "REQ-38214-5.2.1.4.6-026"
  "REQ-38214-5.2.1.4.6-027"]
theorem sgcs_rows_4_7 :
    sgcsCode 4501 10000 = 4 ∧ sgcsCode 5000 10000 = 4 ∧
      sgcsCode 5001 10000 = 5 ∧ sgcsCode 5500 10000 = 5 ∧
      sgcsCode 5501 10000 = 6 ∧ sgcsCode 6000 10000 = 6 ∧
      sgcsCode 6001 10000 = 7 ∧ sgcsCode 6500 10000 = 7 := by decide

@[req "REQ-38214-5.2.1.4.6-028" "REQ-38214-5.2.1.4.6-029" "REQ-38214-5.2.1.4.6-030"
  "REQ-38214-5.2.1.4.6-031"]
theorem sgcs_rows_8_11 :
    sgcsCode 6501 10000 = 8 ∧ sgcsCode 7000 10000 = 8 ∧
      sgcsCode 7001 10000 = 9 ∧ sgcsCode 7500 10000 = 9 ∧
      sgcsCode 7501 10000 = 10 ∧ sgcsCode 8000 10000 = 10 ∧
      sgcsCode 8001 10000 = 11 ∧ sgcsCode 8500 10000 = 11 := by decide

@[req "REQ-38214-5.2.1.4.6-032" "REQ-38214-5.2.1.4.6-033" "REQ-38214-5.2.1.4.6-034"]
theorem sgcs_rows_12_14 :
    sgcsCode 8501 10000 = 12 ∧ sgcsCode 9000 10000 = 12 ∧
      sgcsCode 9001 10000 = 13 ∧ sgcsCode 9500 10000 = 13 ∧
      sgcsCode 9501 10000 = 14 ∧ sgcsCode 10000 10000 = 14 := by decide

/-! ### Rows of tables defined elsewhere -/

/-- Table 4.1-1, PDSCH to DM-RS EPRE ratio, in hundredths of a dB. -/
@[req "REQ-38214-4.1-014" "REQ-38214-4.1-015" "REQ-38214-4.1-016"]
theorem pdschDmrs_rows :
    DlPower.pdschDmrsRatio false 1 = some 0 ∧ DlPower.pdschDmrsRatio true 1 = some 0 ∧
      DlPower.pdschDmrsRatio false 2 = some (-300) ∧
      DlPower.pdschDmrsRatio true 2 = some (-300) ∧
      DlPower.pdschDmrsRatio false 3 = none ∧ DlPower.pdschDmrsRatio true 3 = some (-477) := by
  decide

/-- Table 5.2.1.5.1a-1, rows `μ = 1` and `μ = 3`, and Table 5.2.1.5.1a, rows `μ = 2` and
`μ = 6`. -/
@[req "REQ-38214-5.2.1.5.1-107" "REQ-38214-5.2.1.5.1-109" "REQ-38214-5.2.1.5.1-125"
  "REQ-38214-5.2.1.5.1-128"]
theorem switching_rows (reported : Nat) :
    CsiAperiodic.additionalDelay 1 reported = some 8 ∧
      CsiAperiodic.additionalDelay 3 reported = some 28 ∧
      CsiAperiodic.nCsiRs 2 = some 10 ∧ CsiAperiodic.nCsiRs 6 = some 112 :=
  ⟨rfl, rfl, rfl, rfl⟩

end FiveGLean.TS38214.CsiParamTables
