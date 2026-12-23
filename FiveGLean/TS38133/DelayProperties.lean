/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.IntraFrequency
import FiveGLean.TS38133.Handover
import FiveGLean.TS38133.MobilityVariants
import FiveGLean.TS38133.HandoverNtn

/-!
# TS 38.133: properties of the measurement and handover delays

Monotonicity and ordering properties of the delay models of clauses 6 and 9. They are sanity
checks of the transcribed formulas and link no requirement of their own.
-/

namespace FiveGLean.TS38133.DelayProperties

open IntraFrequency Handover

/-! ## Measurement periods (clause 9) -/

/-- Sharing the measurement occasions between more carriers never shortens a period. -/
theorem period_mono_cssf (s : Shape) (c : Nat) (d : Option Nat) (h : s.cssf ≤ c) :
    s.period d ≤ ({ s with cssf := c } : Shape).period d := by
  cases d with
  | none => exact Nat.mul_le_mul_left _ h
  | some d =>
    simp only [Shape.period]
    split <;> exact Nat.mul_le_mul_left _ h

/-- Above 320 ms of DRX, a longer cycle never shortens a period. -/
theorem period_mono_long_drx (s : Shape) (d e : Nat) (hd : 320 < d) (hde : d ≤ e) :
    s.period (some d) ≤ s.period (some e) := by
  have h1 : ¬ d ≤ 320 := by omega
  have h2 : ¬ e ≤ 320 := by omega
  simp only [Shape.period, h1, h2, ite_false]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hde)

/-- Up to 320 ms of DRX, a longer cycle never shortens a period. -/
theorem period_mono_short_drx (s : Shape) (d e : Nat) (he : e ≤ 320) (hde : d ≤ e) :
    s.period (some d) ≤ s.period (some e) := by
  have hd : d ≤ 320 := by omega
  simp only [Shape.period, hd, he, ite_true]
  refine Nat.mul_le_mul_right _ ?_
  have : max s.baseMs d ≤ max s.baseMs e := by omega
  exact Nat.max_le.2 ⟨Nat.le_max_left _ _,
    Nat.le_trans (Nat.mul_le_mul_left _ this) (Nat.le_max_right _ _)⟩

/-- The floor of a table also holds with a short DRX cycle. -/
theorem floor_le_period_short_drx (s : Shape) (d : Nat) (hd : d ≤ 320) (h : 1 ≤ s.cssf) :
    s.floorMs ≤ s.period (some d) := by
  simp only [Shape.period, hd, ite_true]
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_mul_of_pos_right _ h)

/-- Cell identification always covers PSS/SSS detection and the measurement. -/
theorem detection_add_measurement_le_identify (p m i : Nat) :
    p + m ≤ identifyWithIndex p m i ∧ p + m ≤ identifyWithoutIndex p m i := by
  unfold identifyWithIndex identifyWithoutIndex; omega

/-! ## Handover (clause 6.1) -/

/-- The interruption limit always contains the processing time and the association period. -/
theorem processing_le_interrupt (h : NrHo) :
    tProcessing h.combo + h.assocMs + 12 ≤ nrInterrupt h := by
  simp only [nrInterrupt, interruptBound]; omega

/-- A longer association period never tightens the interruption limit. -/
theorem interrupt_mono_assoc (h : NrHo) (a : Nat) (ha : h.assocMs ≤ a) :
    nrInterrupt h ≤ nrInterrupt { h with assocMs := a } := by
  simp only [nrInterrupt, interruptBound]; omega

/-- A UE that meets the delay requirement still meets it when it transmits earlier. -/
theorem nrDelayOk_earlier (rrc t u : Nat) (h : NrHo) (htu : u ≤ t)
    (ok : nrDelayOk rrc h t = true) : nrDelayOk rrc h u = true := by
  simp only [nrDelayOk, readyInTime, decide_eq_true_eq] at ok ⊢; omega

/-- A soft satellite switch is never shorter than the service overlap plus processing. -/
theorem softSwitch_covers_overlap (o s d m p : Nat) :
    o + p ≤ HandoverNtn.softSwitchDelay o s d m p := by
  unfold HandoverNtn.softSwitchDelay; omega

/-- Redirection takes at least the identification of the target cell. -/
theorem identify_le_redirect (r i s a : Nat) :
    i ≤ MobilityVariants.redirectDelay r i s a := by
  unfold MobilityVariants.redirectDelay; omega

/-- One more inter-frequency carrier to search never shortens the re-establishment delay. -/
theorem ueDelay_mono_carriers (intra x si prach : Nat) (inter : List Nat) :
    MobilityVariants.ueDelay intra inter si prach ≤
      MobilityVariants.ueDelay intra (x :: inter) si prach := by
  simp only [MobilityVariants.ueDelay, List.sum_cons]; omega

end FiveGLean.TS38133.DelayProperties
