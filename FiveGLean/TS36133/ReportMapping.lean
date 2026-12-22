/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Tactic.SplitIfs
import FiveGLean.Core.Spec

/-!
# TS 36.133 clause 9.1: E-UTRA measurement report mappings

The reported values of RSRP (1 dB steps), RSRQ and RS-SINR (0.5 dB steps). The measured
quantity is given as the floor of the real value in units of the reporting step (dBm for
RSRP, half-dB for RSRQ and RS-SINR), which loses nothing because all interval bounds are
multiples of the step. The comparison signs of the tables are lost in the conversion (see
`docs/FROM_MEMORY.md`).

`extended` selects the extended RSRP or RSRQ reporting range; without it the range is the
legacy one.
-/

namespace FiveGLean.TS36133

/-- RSRP reported value (Table 9.1.4-1) from `⌊RSRP⌋` in dBm. Legacy: `RSRP_00` below
-140 dBm up to `RSRP_97` from -44 dBm. Extended: `RSRP_-17` below -156 dBm to `RSRP_-01` for
[-141, -140), then as legacy. -/
def rsrpReport (extended : Bool) (floorDbm : Int) : Int :=
  if floorDbm < -140 then
    if extended then max (floorDbm + 140) (-17) else 0
  else min (floorDbm + 141) 97

/-- RSRQ reported value (Table 9.1.7-1) from `⌊2·RSRQ⌋`. -/
def rsrqReport (extended : Bool) (halfDb : Int) : Int :=
  if halfDb < -39 then
    if extended then max (halfDb + 39) (-30) else 0
  else if halfDb < -6 then halfDb + 40
  else if extended then min (halfDb + 41) 46 else 34

/-- RS-SINR reported value (Table 9.1.17.1-1) from `⌊2·RS-SINR⌋`. -/
def rsSinrReport (halfDb : Int) : Int := max 0 (min (halfDb + 47) 127)

/-! ## Properties -/

theorem rsrpReport_range (e : Bool) (m : Int) :
    -17 ≤ rsrpReport e m ∧ rsrpReport e m ≤ 97 := by
  unfold rsrpReport; split_ifs <;> omega

theorem rsrpReport_legacy_nonneg (m : Int) : 0 ≤ rsrpReport false m := by
  unfold rsrpReport; split_ifs <;> first | omega | simp_all

/-- A stronger signal never gets a smaller report. -/
theorem rsrpReport_mono (e : Bool) {a b : Int} (h : a ≤ b) :
    rsrpReport e a ≤ rsrpReport e b := by
  unfold rsrpReport; split_ifs <;> omega

theorem rsrqReport_range (e : Bool) (m : Int) :
    -30 ≤ rsrqReport e m ∧ rsrqReport e m ≤ 46 := by
  unfold rsrqReport; split_ifs <;> omega

theorem rsrqReport_mono (e : Bool) {a b : Int} (h : a ≤ b) :
    rsrqReport e a ≤ rsrqReport e b := by
  unfold rsrqReport; split_ifs <;> omega

theorem rsSinrReport_range (m : Int) : 0 ≤ rsSinrReport m ∧ rsSinrReport m ≤ 127 := by
  unfold rsSinrReport; omega

theorem rsSinrReport_mono {a b : Int} (h : a ≤ b) : rsSinrReport a ≤ rsSinrReport b := by
  unfold rsSinrReport; omega

/-- The extended RSRP range never reports 0: the values -01 and 01 are adjacent. -/
theorem rsrpReport_extended_ne_zero (m : Int) : rsrpReport true m ≠ 0 := by
  unfold rsrpReport; split_ifs <;> first | omega | simp_all

/-- The extended RSRQ range skips the values 0 and 34. -/
theorem rsrqReport_extended_gaps (m : Int) : rsrqReport true m ≠ 0 ∧ rsrqReport true m ≠ 34 := by
  unfold rsrqReport
  simp only [ite_true]
  refine ⟨?_, ?_⟩ <;> split_ifs <;> omega

#guard rsrpReport false (-200) = 0
#guard rsrpReport true (-157) = -17
#guard rsrpReport true (-141) = -1
#guard rsrpReport true (-140) = 1
#guard rsrpReport true (-44) = 97
#guard rsrqReport true (-69) = -30
#guard rsrqReport false (-39) = 1
#guard rsrqReport true (-6) = 35
#guard rsrqReport true 5 = 46
#guard rsSinrReport (-46) = 1
#guard rsSinrReport 80 = 127

end FiveGLean.TS36133
