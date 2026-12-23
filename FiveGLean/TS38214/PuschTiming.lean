/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.PuschPtrs

/-!
# TS 38.214 clauses 6.3 and 6.4: frequency hopping with SBFD and PUSCH preparation time

The remaining rules of PUSCH frequency hopping (the basic start RB formulas are in
`FreqHop`), the SBFD hop start and the PUSCH preparation procedure time.

The equations were read from the OMML of the specification: `T_proc,2 =
max((N2 + d2,1 + d2 + d3 + d4)(2048 + 144) κ 2^-μ T_c + T_ext + T_switch,
d2,2)`.
-/

namespace FiveGLean.TS38214

/-! ### Frequency hopping (clauses 6.3.1 and 6.3.2) -/

/-- The hopping modes of PUSCH. -/
inductive PuschHopMode where
  | intraSlot
  | interSlot
  | interRepetition
  deriving DecidableEq, Repr

/-- Type A repetition and TB over multiple slots use intra or inter slot hopping;
type B uses inter repetition or inter slot. -/
@[req "REQ-38214-6.3.1-001" "REQ-38214-6.3.1-003" "REQ-38214-6.3.1-004" "REQ-38214-6.3.1-005"]
def puschHopModeAllowed (typeB multiSlot : Bool) : PuschHopMode → Bool
  | .intraSlot => !typeB
  | .interSlot => typeB || multiSlot
  | .interRepetition => typeB

/-- RAR UL grant and TC-RNTI DCI 0_0 PUSCHs hop as the flag says. -/
@[req "REQ-38214-6.3.1-002"]
def rarHopping (flag : Bool) : Bool := flag

/-- Two hops stay in one RB set, and inter slot OCC excludes hopping of the
repetitions. -/
@[req "REQ-38214-6.3.1-006" "REQ-38214-6.3.1-007"]
def puschHopConfigOk (sameRbSet interSlotOcc hopping : Bool) : Bool :=
  (!hopping || sameRbSet) && !(interSlotOcc && hopping)

/-- Where the hopping offsets come from. -/
inductive HopOffsetSource where
  | rarProcedure
  | offsetLists
  | offsetListsDci02
  | rrcGrant
  | msgAParameter
  deriving DecidableEq, Repr

/-- RAR grants use TS 38.213; DCI 0_0, 0_1, 0_3 the lists, DCI 0_2 its own, a Type 1
grant `rrc-ConfiguredUplinkGrant`, MsgA its parameter. -/
@[req "REQ-38214-6.3.1-010" "REQ-38214-6.3.1-011" "REQ-38214-6.3.1-012" "REQ-38214-6.3.1-013"]
def puschHopOffsetSource (rarOrTc msgA type1 dci02 : Bool) : HopOffsetSource :=
  if rarOrTc then .rarProcedure
  else if msgA then .msgAParameter
  else if type1 then .rrcGrant
  else if dci02 then .offsetListsDci02 else .offsetLists

@[req "REQ-38214-6.3.1-016" "REQ-38214-6.3.1-017"]
theorem puschHopOffsetSource_type1 :
    puschHopOffsetSource false false true false = .rrcGrant ∧
    puschHopOffsetSource false true false false = .msgAParameter := ⟨rfl, rfl⟩

/-- Hop 0 starts at `RB_start`, hop 1 at `(RB_start + RB_offset) mod N_BWP`. -/
def hopStartOfIndex (rbStart rbOffset bwpSize i : Nat) : Nat :=
  if i % 2 = 0 then rbStart else (rbStart + rbOffset) % bwpSize

/-- Intra slot and inter slot hopping follow the same alternation on the hop index. -/
@[req "REQ-38214-6.3.1-019" "REQ-38214-6.3.1-022" "REQ-38214-6.3.1-024" "REQ-38214-6.3.1-026"]
theorem hopStartOfIndex_lt (s o n i : Nat) (hs : s < n) : hopStartOfIndex s o n i < n := by
  unfold hopStartOfIndex
  split
  · exact hs
  · exact Nat.mod_lt _ (by omega)

/-- With DM-RS bundling the hop index is the slot number divided by
`pusch-FrequencyHoppingInterval`. -/
@[req "REQ-38214-6.3.1-027" "REQ-38214-6.3.1-028" "REQ-38214-6.3.1-035"]
def hopStartBundled (rbStart rbOffset bwpSize interval ns : Nat) : Nat :=
  hopStartOfIndex rbStart rbOffset bwpSize (ns / interval)

/-- The slots of one hopping interval share the start RB. -/
theorem hopStartBundled_interval (s o n f a b : Nat) (h : a / f = b / f) :
    hopStartBundled s o n f a = hopStartBundled s o n f b := by
  simp [hopStartBundled, h]

/-- Type B hopping is configured per DCI format, a Type 2 grant follows its
activation, in one of two modes. -/
@[req "REQ-38214-6.3.2-001" "REQ-38214-6.3.2-002" "REQ-38214-6.3.2-003" "REQ-38214-6.3.2-004"]
def typeBHopModes : List PuschHopMode := [.interRepetition, .interSlot]

@[req "REQ-38214-6.3.2-005" "REQ-38214-6.3.2-016"]
theorem typeBHopModes_allowed (m : Bool) :
    typeBHopModes.all (puschHopModeAllowed true m) = true := by
  cases m <;> rfl

/-- Type B hopping: one RB set, resource allocation type 1 with the DCI field or the
Type 1 grant parameter. -/
@[req "REQ-38214-6.3.2-006" "REQ-38214-6.3.2-007" "REQ-38214-6.3.2-008" "REQ-38214-6.3.2-013"]
def typeBHopPerformed (allocType1 dciFlag type1GrantProvided : Bool) : Bool :=
  allocType1 && (dciFlag || type1GrantProvided)

/-- The number of offsets indicated: two below 50 PRBs, else four, from the lists of
the DCI format. -/
@[req "REQ-38214-6.3.2-009" "REQ-38214-6.3.2-010" "REQ-38214-6.3.2-011" "REQ-38214-6.3.2-012"]
def typeBHopOffsets (bwpSize : Nat) : Nat := if bwpSize < 50 then 2 else 4

/-- The actual repetition of the `n`-th nominal one. -/
@[req "REQ-38214-6.3.2-015"]
def typeBHopStart (rbStart rbOffset bwpSize n : Nat) : Nat :=
  hopStartOfIndex rbStart rbOffset bwpSize n

/-! ### Frequency hopping in SBFD symbols (clause 6.3.3) -/

/-- The SBFD start of hop `i`: `RB_start` for even hops, else
`RB_ULSBstart + (RB_start − RB_ULSBstart + RB_offset) mod N_ULSB`. -/
def sbfdHopStart (ulsbStart nUlsb rbStart rbOffset i : Nat) : Nat :=
  if i % 2 = 0 then rbStart
  else ulsbStart + (rbStart - ulsbStart + rbOffset) % nUlsb

/-- Intra slot and inter slot SBFD hopping: the second hop stays in the UL subband. -/
@[req "REQ-38214-6.3.3-001" "REQ-38214-6.3.3-002" "REQ-38214-6.3.3-006" "REQ-38214-6.3.3-007"]
theorem sbfdHopStart_in (a n s o i : Nat) (hn : 0 < n) (hs : a ≤ s ∧ s < a + n) :
    a ≤ sbfdHopStart a n s o i ∧ sbfdHopStart a n s o i < a + n := by
  unfold sbfdHopStart
  split
  · exact hs
  · have := Nat.mod_lt (s - a + o) hn
    omega

/-- Inter slot across SBFD and non-SBFD with bundling: SBFD slots use the SBFD
formula on `n_s / N_FH`, others clause 6.3.1. -/
@[req "REQ-38214-6.3.3-011" "REQ-38214-6.3.3-012" "REQ-38214-6.3.3-013" "REQ-38214-6.3.3-017"]
def mixedBundledStart (sbfdSlot : Bool) (ulsbStart nUlsb bwpSize rbStart offSbfd off
    interval ns : Nat) : Nat :=
  if sbfdSlot then sbfdHopStart ulsbStart nUlsb rbStart offSbfd (ns / interval)
  else hopStartBundled rbStart off bwpSize interval ns

/-- Inter repetition hopping of type B in SBFD symbols. -/
@[req "REQ-38214-6.3.3-018" "REQ-38214-6.3.3-019" "REQ-38214-6.3.3-020" "REQ-38214-6.3.3-024"]
def sbfdRepetitionStart (sbfdRep : Bool) (ulsbStart nUlsb bwpSize rbStart offSbfd off n : Nat) :
    Nat :=
  if sbfdRep then sbfdHopStart ulsbStart nUlsb rbStart offSbfd n
  else typeBHopStart rbStart off bwpSize n

/-- `RB_start` follows the SBFD RB offset of clause 6.1.2.2.2 with
`sbfd-Config2-Transmission`, non-SBFD occasions use their own offset. -/
@[req "REQ-38214-6.3.3-025" "REQ-38214-6.3.3-026" "REQ-38214-6.3.3-027"]
def hopOffsetOfSymbols (sbfd : Bool) (offSbfd off : Nat) : Nat := if sbfd then offSbfd else off

/-- SBFD and non-SBFD offset lists have the same length; without the SBFD parameter
there is no hopping in SBFD symbols. -/
@[req "REQ-38214-6.3.3-028" "REQ-38214-6.3.3-029" "REQ-38214-6.3.3-031" "REQ-38214-6.3.3-032"]
def sbfdOffsetListsOk (sbfd nonSbfd : List Nat) : Bool := sbfd.length == nonSbfd.length

@[req "REQ-38214-6.3.3-030" "REQ-38214-6.3.3-033" "REQ-38214-6.3.3-034" "REQ-38214-6.3.3-035"]
def sbfdHoppingPerformed (sbfdParameterConfigured : Bool) : Bool := sbfdParameterConfigured

/-! ### PUSCH preparation time (clause 6.4) -/

/-- Table 6.4-1: `N2` symbols, capability 1. -/
@[req "REQ-38214-6.4-016" "REQ-38214-6.4-021" "REQ-38214-6.4-022" "REQ-38214-6.4-023"]
def n2Cap1 : Nat → Option Nat
  | 0 => some 10
  | 1 => some 12
  | 2 => some 23
  | 3 => some 36
  | 5 => some 144
  | 6 => some 288
  | _ => none

@[req "REQ-38214-6.4-024" "REQ-38214-6.4-025" "REQ-38214-6.4-026"]
theorem n2Cap1_high : [3, 5, 6].map n2Cap1 = [some 36, some 144, some 288] := rfl

/-- Table 6.4-2 in half symbols (capability 2): 5, 5.5 and, for FR1, 11. -/
@[req "REQ-38214-6.4-027" "REQ-38214-6.4-032" "REQ-38214-6.4-033" "REQ-38214-6.4-034"]
def n2Cap2Half : Nat → Bool → Option Nat
  | 0, _ => some 10
  | 1, _ => some 11
  | 2, fr1 => if fr1 then some 22 else none
  | _, _ => none

/-- The delays added to `N2`, in symbols. -/
structure Tproc2Delays where
  /-- The first PUSCH symbol is not DM-RS only. -/
  dmrsOnlyFirst : Bool
  d2 : Nat := 0
  d3 : Nat := 0
  d4 : Nat := 0
  deriving Repr

/-- `d2,1 = 0` when the first symbol is DM-RS only, else 1. -/
@[req "REQ-38214-6.4-005"]
def Tproc2Delays.d21 (d : Tproc2Delays) : Nat := if d.dmrsOnlyFirst then 0 else 1

/-- `d2`, `d3` and `d4` come from the UE report for a higher priority overlap, two
panel overlap and two TBs, else 0. -/
@[req "REQ-38214-6.4-008" "REQ-38214-6.4-012" "REQ-38214-6.4-013"]
def tprocExtraDelay (applies : Bool) (reported : Nat) : Nat := if applies then reported else 0

/-- `T_proc,2` in `T_c`, with `N2` in half symbols: the preparation symbols plus
`T_ext` and the switching gap, no smaller than the BWP switching time `d2,2`. -/
@[req "REQ-38214-6.4-003" "REQ-38214-6.4-004" "REQ-38214-6.4-007" "REQ-38214-6.4-011"]
def tproc2 (n2Half : Nat) (d : Tproc2Delays) (mu tExt tSwitch d22 : Nat) : Nat :=
  max ((n2Half + 2 * (d.d21 + d.d2 + d.d3 + d.d4)) * (2048 + 144) * 64 / 2 / 2 ^ mu
    + tExt + tSwitch) d22

theorem tproc2_ge_bwpSwitch (n : Nat) (d : Tproc2Delays) (mu e s d22 : Nat) :
    d22 ≤ tproc2 n d mu e s d22 := Nat.le_max_right _ _

theorem tproc2_mono_delay (n n' : Nat) (d : Tproc2Delays) (mu e s d22 : Nat) (h : n ≤ n') :
    tproc2 n d mu e s d22 ≤ tproc2 n' d mu e s d22 := by
  unfold tproc2
  have : (n + 2 * (d.d21 + d.d2 + d.d3 + d.d4)) * (2048 + 144) * 64 / 2 / 2 ^ mu
      ≤ (n' + 2 * (d.d21 + d.d2 + d.d3 + d.d4)) * (2048 + 144) * 64 / 2 / 2 ^ mu :=
    Nat.div_le_div_right (Nat.div_le_div_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right h _))))
  omega

/-- The PUSCH is sent when its first symbol is not before `L2`; else the UE may ignore
the DCI. With two PDCCH candidates the later ending one counts, and carrier timing
differences are included. -/
@[req "REQ-38214-6.4-001" "REQ-38214-6.4-002" "REQ-38214-6.4-006" "REQ-38214-6.4-014"]
def puschPrepared (firstUplinkStart l2 : Nat) : Bool := decide (l2 ≤ firstUplinkStart)

/-- Capability 2 applies with `processingType2Enabled`, the same value for both cyclic
prefixes, the TBs going on the PUCCH-overlapping or indicated PUSCH. -/
@[req "REQ-38214-6.4-009" "REQ-38214-6.4-010" "REQ-38214-6.4-015"]
def usesCap2 (supported processingType2Enabled : Bool) : Bool := supported && processingType2Enabled

/-! ### Checks -/

#guard hopStartOfIndex 90 20 100 1 = 10
#guard sbfdHopStart 40 20 50 15 1 = 45
#guard n2Cap1 4 = none
#guard tproc2 20 { dmrsOnlyFirst := true } 0 0 0 0 = 20 * 1096 * 64

end FiveGLean.TS38214
