/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.CellReselection

/-!
# Re-selection test cases of annex A, derived from clause 4.2.2

The test notes add the time to acquire system information, 1280 ms in these tests, to the periods
of tables 4.2.2.3-1 and 4.2.2.4-1 (DRX cycle 1.28 s, FR1) and round up to a whole second.
-/

namespace FiveGLean.TS38133.AnnexA

open FiveGLean.TS38133.CellReselection

/-- Assumed system information acquisition time of the tests. -/
def siMs : Nat := 1280

/-- A limit rounded up to whole seconds. -/
def roundUpToSecond (ms : Nat) : Nat := (ms + 999) / 1000 * 1000

/-- Rounding up never lowers the requirement. -/
theorem le_roundUpToSecond (ms : Nat) : ms ≤ roundUpToSecond ms := by
  unfold roundUpToSecond; omega

/-- Intra-frequency periods of the tests (A.6.1.1.1). -/
def testIntra : Periods := intraPeriods .fr1 .ms1280 20

/-- Inter-frequency periods of the tests (A.6.1.1.2). -/
def testInter : Periods := interPeriods .fr1 .ms1280

/-- Newly detectable intra-frequency cell: `T_detect + T_SI`, 33.28 s, rounded to 34 s. -/
@[req "REQ-38133-A.6.1.1.1.3-001"]
theorem newlyDetectable_limit : roundUpToSecond (testIntra.detect + siMs) = 34000 := by decide

/-- Already detected intra-frequency cell: `T_evaluate + T_SI`, 7.68 s, rounded to 8 s. -/
@[req "REQ-38133-A.6.1.1.1.3-002"]
theorem alreadyDetected_limit : roundUpToSecond (testIntra.evaluate + siMs) = 8000 := by decide

/-- Higher priority cell: the higher priority search of clause 4.2.2.7 (one layer),
`T_evaluate` and `T_SI`, 67.68 s, rounded to 68 s. -/
@[req "REQ-38133-A.6.1.1.2.3-001"]
theorem higherPriority_limit :
    roundUpToSecond (higherPrioritySearchS none 1 1 false * 1000 + testInter.evaluate + siMs)
      = 68000 := by decide

/-- Lower priority cell: `T_evaluate + T_SI`, rounded to 8 s. -/
@[req "REQ-38133-A.6.1.1.2.3-002"]
theorem lowerPriority_limit : roundUpToSecond (testInter.evaluate + siMs) = 8000 := by decide

/-- A UE that detects within `T_detect` passes the newly detectable limit. -/
theorem detect_passes (elapsed si : Nat) (h : detectOk testIntra elapsed = true)
    (hs : si ≤ siMs) : elapsed + si < roundUpToSecond (testIntra.detect + siMs) := by
  simp only [detectOk, decide_eq_true_eq] at h
  have e : testIntra.detect = 32000 := by decide
  rw [newlyDetectable_limit]
  simp only [siMs] at hs; omega

end FiveGLean.TS38133.AnnexA
