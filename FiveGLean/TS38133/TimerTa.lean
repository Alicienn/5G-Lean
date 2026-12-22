/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.TxTiming

/-!
# TS 38.133 clauses 7.2 to 7.4: timer accuracy, timing advance, cell phase synchronisation

The timers themselves are those of TS 38.331; the timing advance command is the MAC CE of
TS 38.321 clause 5.2 and its step is defined in TS 38.213 clause 4.2.
-/

namespace FiveGLean.TS38133.TimerTa

/-! ## UE timer accuracy (7.2, 7.2A, 7.2C, 7.2D, 7.2E) -/

/-- Allowed timer error in ms: 0.1 s below 4 s, 2.5 % from 4 s on. -/
def timerToleranceMs (valueMs : Nat) : Nat := if valueMs < 4000 then 100 else valueMs / 40

/-- The internally measured duration of a timer configured with `valueMs` is accurate. Start and
stop condition detection is outside the requirement. -/
@[req "REQ-38133-7.2.2-001" "REQ-38133-7.2A.2-001" "REQ-38133-7.2C.2-001" "REQ-38133-7.2D.2-001"]
def timerOk (valueMs measuredMs : Nat) : Bool :=
  decide (measuredMs ≤ valueMs + timerToleranceMs valueMs) &&
  decide (valueMs ≤ measuredMs + timerToleranceMs valueMs)

/-- RedCap UEs with satellite access use the accuracy of clause 7.2C.2 for FR1-NTN. -/
@[req "REQ-38133-7.2E.2-001"]
def timerOkRedCapNtn := timerOk

#guard timerOk 1000 1100
#guard !timerOk 1000 1101
#guard timerOk 10000 10250
#guard !timerOk 10000 9749

/-- The two branches of the accuracy meet at 4 s. -/
theorem timerTolerance_continuous : timerToleranceMs 4000 = 100 := by decide

/-! ## Timing advance adjustment delay (7.3.2.1, 7.3A, 7.3C, 7.3D, 7.3E) -/

/-- A command received in slot `n` takes effect at slot `n + k + 1` (`k` of TS 38.213 clause 4.2),
also when a configured uplink transmission is blocked by channel access. -/
@[req "REQ-38133-7.3.2.1-001" "REQ-38133-7.3A.2.1-001"]
def taEffectSlot (n k : Nat) : Nat := n + k + 1

/-- Satellite access and ATG: slot `n + k + 1 + 2^µ K_offset`. -/
@[req "REQ-38133-7.3C.2.1-001" "REQ-38133-7.3D.2.1-001" "REQ-38133-7.3E.2.1-001"]
def taEffectSlotNtn (n k μ kOffset : Nat) : Nat := n + k + 1 + 2 ^ μ * kOffset

theorem taEffectSlot_after (n k : Nat) : n < taEffectSlot n k := by unfold taEffectSlot; omega

theorem taEffectSlotNtn_zero (n k μ : Nat) : taEffectSlotNtn n k μ 0 = taEffectSlot n k := by
  simp [taEffectSlotNtn, taEffectSlot]

/-! ## Timing advance adjustment accuracy (tables 7.3.2.2-1, 7.3A.2.2-1, 7.3C.2.2-1 and -2,
7.3D.2.2-1) -/

/-- Table 7.3.2.2-1: accuracy in `± T_c` by uplink subcarrier spacing in kHz. -/
def accuracyBase : Nat → Option Nat
  | 15 | 30 => some 256
  | 60 => some 128
  | 120 => some 32
  | 480 => some 10
  | 960 => some 6
  | _ => none

/-- Table 7.3A.2.2-1 (RedCap). -/
def accuracyRedCap (scs : Nat) : Option Nat := if scs ≤ 120 then accuracyBase scs else none

/-- Table 7.3C.2.2-1 (FR1-NTN; 60 kHz is N/A) and table 7.3C.2.2-2 (VSAT in FR2-NTN). -/
def accuracyNtn : TxTiming.NtnBand → Nat → Option Nat
  | .fr1Ntn, 15 | .fr1Ntn, 30 => some 256
  | .fr2Ntn, 60 => some 128
  | .fr2Ntn, 120 => some 32
  | _, _ => none

/-- Table 7.3D.2.2-1 (ATG; 60 kHz is N/A). -/
def accuracyAtg : Nat → Option Nat
  | 15 | 30 => some 256
  | _ => none

/-- The change of the transmit timing relative to the preceding transmission, apart from the
`N_TA,adj` changes (`adjShiftTc`, zero for terrestrial UEs), equals the signalled timing advance
step within the accuracy. -/
@[req "REQ-38133-7.3.2.2-001" "REQ-38133-7.3A.2.2-001" "REQ-38133-7.3C.2.2-001"
  "REQ-38133-7.3D.2.2-001"]
def taAccurate (accuracy : Option Nat) (signalledTc actualChangeTc adjShiftTc : Int) : Bool :=
  match accuracy with
  | none => true
  | some a => (actualChangeTc - adjShiftTc - signalledTc).natAbs ≤ a

#guard taAccurate (accuracyBase 120) 1024 1056 0
#guard !taAccurate (accuracyBase 120) 1024 1057 0

/-- The accuracy tightens as the subcarrier spacing grows. -/
theorem accuracyBase_antitone :
    ∀ a ∈ [15, 30, 60, 120, 480, 960], ∀ b ∈ [15, 30, 60, 120, 480, 960], a ≤ b →
      (accuracyBase b).getD 0 ≤ (accuracyBase a).getD 0 := by decide

/-- RedCap with satellite access: the accuracy of clause 7.3C for FR1-NTN. The text cites
clause 7.2C.2.2, which does not exist (AMB-3813303). -/
@[req "REQ-38133-7.3E.2.2-001"]
def accuracyRedCapNtn (scs : Nat) : Option Nat := accuracyNtn .fr1Ntn scs

/-! ## Cell phase synchronisation accuracy, TDD (7.4) -/

/-- `starts` are the frame start timings in ns of cells on one frequency with overlapping
coverage: every pair differs by less than 3 µs. -/
@[req "REQ-38133-7.4.2-001"]
def phaseSyncOk (starts : List Int) : Bool :=
  starts.all fun a => starts.all fun b => (a - b).natAbs < 3000

#guard phaseSyncOk [0, 1500, 2999]
#guard !phaseSyncOk [0, 3000]

end FiveGLean.TS38133.TimerTa
