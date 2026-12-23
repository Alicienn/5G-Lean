/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.SlotFormat
import FiveGLean.TS38213.IabSlotFormatTable

/-!
# TS 38.213 clause 14: IAB-MT cell search, timing and slot configuration

The procedures of an IAB-MT that differ from a UE: association periods for PRACH, DU
transmission timing from the Timing Delta MAC CE, the slot configuration of
`tdd-UL-DL-ConfigurationDedicated-IAB-MT` and the slot formats 56 to 96.
-/

namespace FiveGLean.TS38213.Iab

open FiveGLean.TS38213.SlotFormat

/-! ### Cell search and random access -/

/-- Half frames with SS/PBCH blocks may be assumed every 16 frames. -/
@[req "REQ-38213-14-003"]
def initialSsbPeriodFrames : Nat := 16

/-- Table 14-1: the numbers of PRACH configuration periods of an association period, by PRACH
configuration period in ms. -/
@[req "REQ-38213-14-010" "REQ-38213-14-011" "REQ-38213-14-012" "REQ-38213-14-013"]
def assocPeriodsLow : Nat → Option (List Nat)
  | 10 => some [1, 2, 4, 8, 16, 32, 64]
  | 20 => some [1, 2, 4, 8, 16, 32]
  | 40 => some [1, 2, 4, 8, 16]
  | 80 => some [1, 2, 4, 8]
  | _ => none

/-- Table 14-1, rows 160, 320 and 640 ms. -/
@[req "REQ-38213-14-014" "REQ-38213-14-015" "REQ-38213-14-016"]
def assocPeriods (ms : Nat) : Option (List Nat) :=
  match ms with
  | 160 => some [1, 2, 4]
  | 320 => some [1, 2]
  | 640 => some [1]
  | _ => assocPeriodsLow ms

/-- Every allowed association period is at most 640 ms. -/
theorem assocPeriods_le_640 (ms : Nat) (l : List Nat) (h : assocPeriods ms = some l) :
    ∀ n ∈ l, ms * n ≤ 640 := by
  unfold assocPeriods assocPeriodsLow at h
  split at h
  iterate 3 (cases h; decide)
  split at h
  iterate 4 (cases h; decide)
  cases h

/-! ### DU transmission timing -/

/-- `N_delta` and `G_step` of the serving cell providing the Timing Delta MAC CE. -/
@[req "REQ-38213-14-020" "REQ-38213-14-021"]
def timingParams (fr1 : Bool) : Int × Int := if fr1 then (-70528, 64) else (-17664, 32)

/-- Twice the time difference between the DU transmission of the parent and the reception by
the IAB-MT, in units of `T_c`: `T_TA / 2 + (N_delta + T_delta G_step - N_TA,offset / 2) T_c`. -/
def twiceTimeDiff (tTa nTaOffset tDelta : Int) (fr1 : Bool) : Int :=
  tTa + 2 * ((timingParams fr1).1 + tDelta * (timingParams fr1).2) - nTaOffset

/-- The IAB node may use the difference for its DU timing only when it is positive. -/
@[req "REQ-38213-14-017"]
def duTimeDiff (tTa nTaOffset tDelta : Int) (fr1 : Bool) : Option Int :=
  let d := twiceTimeDiff tTa nTaOffset tDelta fr1
  if 0 < d then some d else none

theorem duTimeDiff_pos (tTa o tD : Int) (fr1 : Bool) (d : Int)
    (h : duTimeDiff tTa o tD fr1 = some d) : 0 < d := by
  by_cases hp : 0 < twiceTimeDiff tTa o tD fr1
  · have e : duTimeDiff tTa o tD fr1 = some (twiceTimeDiff tTa o tD fr1) := ite_eq_left hp
    rw [e] at h
    injection h with h
    omega
  · have e : duTimeDiff tTa o tD fr1 = none := ite_eq_right hp
    rw [e] at h
    cases h

/-- A larger MAC CE index never decreases the difference. -/
theorem twiceTimeDiff_mono (tTa o a b : Int) (fr1 : Bool) (h : a ≤ b) :
    twiceTimeDiff tTa o a fr1 ≤ twiceTimeDiff tTa o b fr1 := by
  unfold twiceTimeDiff timingParams
  cases fr1 <;> simp <;> omega

/-- The IAB-MT transmission timing modes. -/
inductive TxMode | case1 | case6 | case7
  deriving DecidableEq, Repr

/-- Without an indication the mode is Case-1; the indicated mode applies to all serving cells
of the TAG. -/
def txMode (indication : Option TxMode) : TxMode := indication.getD .case1

/-- Where the IAB-MT transmission time comes from. -/
inductive TxTime
  | asUe
  | duTime
  | ta (timingAdvance : Nat)
  deriving DecidableEq, Repr

/-- `N_TA,offset,2 = T_offset,2 · 16 · 64 / 2^μ`. -/
def nTaOffset2 (tOffset2 mu : Nat) : Nat := tOffset2 * 16 * 64 / 2 ^ mu

/-- Case-1 (also without an indication) is as for a UE, Case-6 follows the IAB-DU, Case-7 adds `N_TA,offset,2`. -/
@[req "REQ-38213-14-027" "REQ-38213-14-028" "REQ-38213-14-026" "REQ-38213-14-029"]
def txTime (indication : Option TxMode) (tTa tOffset2 mu : Nat) : TxTime :=
  match txMode indication with
  | .case1 => .asUe
  | .case6 => .duTime
  | .case7 => .ta (tTa + nTaOffset2 tOffset2 mu)

/-! ### Slot configuration -/

/-- A slot of `slotSpecificConfigurationsToAddModList-IAB-MT`. -/
inductive Slot
  | allDownlink
  | allUplink
  | explicit (dlFirst ulLast : Option Nat)
  | explicitIab (ulFirst dlLast : Option Nat)
  deriving Repr

/-- Symbol `s` (0 to 13) of an IAB-MT slot. `explicit` puts downlink first and uplink last,
`explicit-IAB-MT` uplink first and downlink last; the rest is flexible. -/
@[req "REQ-38213-14-038" "REQ-38213-14-039" "REQ-38213-14-040" "REQ-38213-14-042"]
def Slot.sym : Slot → Nat → Sym
  | .allDownlink, _ => .D
  | .allUplink, _ => .U
  | .explicit d u, s =>
    if s < d.getD 0 then .D else if slotLen - u.getD 0 ≤ s then .U else .F
  | .explicitIab u d, s =>
    if s < u.getD 0 then .U else if slotLen - d.getD 0 ≤ s then .D else .F

/-- Without a number there are no symbols of that direction at that end. -/
theorem sym_explicit_none (s : Nat) (h : s < slotLen) :
    Slot.sym (.explicit none none) s = .F ∧ Slot.sym (.explicitIab none none) s = .F := by
  have hb : ¬(slotLen - (none : Option Nat).getD 0 ≤ s) := by
    simp only [slotLen, Option.getD_none] at h ⊢; omega
  have ha : ¬(s < (none : Option Nat).getD 0) := by simp
  constructor <;> simp only [Slot.sym, ha, hb, ite_false]

/-- With `explicit`, a missing downlink number leaves no downlink symbols and a missing uplink
number no uplink symbols. -/
@[req "REQ-38213-14-041"]
theorem explicit_missing (d u : Option Nat) (s : Nat) (h : s < slotLen) :
    Slot.sym (.explicit none u) s ≠ .D ∧ Slot.sym (.explicit d none) s ≠ .U := by
  constructor
  · simp only [Slot.sym, Option.getD_none, Nat.not_lt_zero, ite_false]
    split <;> simp
  · have hn : ¬(slotLen - (none : Option Nat).getD 0 ≤ s) := by
      simp only [slotLen, Option.getD_none] at h ⊢; omega
    simp only [Slot.sym, hn, ite_false]
    split <;> simp

/-- The same with `explicit-IAB-MT`. -/
@[req "REQ-38213-14-044"]
theorem explicitIab_missing (d u : Option Nat) (s : Nat) (h : s < slotLen) :
    Slot.sym (.explicitIab none d) s ≠ .U ∧ Slot.sym (.explicitIab u none) s ≠ .D := by
  constructor
  · simp only [Slot.sym, Option.getD_none, Nat.not_lt_zero, ite_false]
    split <;> simp
  · have hn : ¬(slotLen - (none : Option Nat).getD 0 ≤ s) := by
      simp only [slotLen, Option.getD_none] at h ⊢; omega
    simp only [Slot.sym, hn, ite_false]
    split <;> simp

/-- `explicit-IAB-MT`: the uplink number counts the first symbols, the downlink number the last
ones, and the symbols between them are flexible. -/
@[req "REQ-38213-14-043" "REQ-38213-14-045"]
theorem explicitIab_parts (u d s : Nat) :
    (s < u → Slot.sym (.explicitIab (some u) (some d)) s = .U) ∧
      (u ≤ s → slotLen - d ≤ s → Slot.sym (.explicitIab (some u) (some d)) s = .D) ∧
      (u ≤ s → s < slotLen - d → Slot.sym (.explicitIab (some u) (some d)) s = .F) := by
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · simp [Slot.sym, h]
  · simp [Slot.sym, Nat.not_lt.2 h1, h2]
  · simp [Slot.sym, Nat.not_lt.2 h1, Nat.not_le.2 h2]

/-- `explicit` and `explicit-IAB-MT` with the same counts are mirror images of each other in
direction. -/
theorem explicit_mirror (a b : Option Nat) (s : Nat) :
    Slot.sym (.explicit a b) s = .D ↔ Slot.sym (.explicitIab a b) s = .U := by
  unfold Slot.sym
  by_cases h1 : s < a.getD 0
  · simp [h1]
  · by_cases h2 : slotLen - b.getD 0 ≤ s <;> simp [h1, h2]

/-- The dedicated configuration for IAB-MT replaces `tdd-UL-DL-ConfigurationDedicated`. -/
@[req "REQ-38213-14-033"]
def dedicatedConfig {α : Type} (iabMt ue : Option α) : Option α := iabMt.or ue

/-- With simultaneous transmission and reception impossible, symbols flexible at both parent
nodes follow the MCG scheduling. -/
@[req "REQ-38213-14-047"]
def flexibleWinner (mcg scg : Sym) (mcgDirection scgDirection : Sym) : Sym :=
  if mcg = .F && scg = .F then mcgDirection else if mcg = .F then scgDirection else mcg

/-! ### Slot formats 56 to 96 -/

/-- Table 14-2 formats, else those of Table 11.1.1-1. -/
@[req "REQ-38213-14-050"]
def iabFormat (i : Nat) : Option (List Sym) :=
  if 56 ≤ i ∧ i ≤ 96 then
    (iabRowStrings[i - 56]?).map fun s => s.toList.map Sym.ofChar
  else sfiFormat i

#guard iabRowStrings.all (fun s => s.length == 14 && s.toList.all (fun c => c == 'D' || c == 'U' || c == 'F'))
#guard iabRowStrings.length = 41

theorem iabFormat_ue (i : Nat) (h : i < 56) : iabFormat i = sfiFormat i := by
  unfold iabFormat
  rw [ite_eq_right (by omega : ¬(56 ≤ i ∧ i ≤ 96))]

end FiveGLean.TS38213.Iab
