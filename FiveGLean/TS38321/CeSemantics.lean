/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Ce
import FiveGLean.Core.Spec

/-!
# TS 38.321 clause 6.1.3: meaning of the bitmap fields

The codecs of `Ce` keep bitmaps as drawn (octet-wise fields, with `C7` the most
significant bit of the first field). This module reads individual bits: which
SCells are activated, which DRBs have PDCP duplication activated, which TCI
states are activated, which LCGs have a Buffer Size field.
-/

namespace FiveGLean.TS38321

open FiveGLean.Spec

/-- Bit `i` (0 = least significant) of a field value. -/
def bitAt (v i : Nat) : Bool := v / 2 ^ i % 2 == 1

/-- Number of bits set in the low `w` bits of `v`. -/
def popcount (v w : Nat) : Nat := (List.range w).countP (bitAt v)

/-- `C_i` of the one-octet SCell Activation/Deactivation CE (`1 ≤ i ≤ 7`): 1 means
that the SCell with `SCellIndex i` shall be activated, 0 that it shall be
deactivated. -/
@[req "REQ-38321-6.1.3.10-002" "REQ-38321-6.1.3.10-003"]
def SCellActivationDeactivationOneOctet.activated (x : SCellActivationDeactivationOneOctet) (i : Nat) : Bool :=
  1 ≤ i && i ≤ 7 && bitAt x.c (i - 1)

/-- `C_i` of the four-octet SCell Activation/Deactivation CE (`1 ≤ i ≤ 31`),
laid out as `C7..C1 R | C15..C8 | C23..C16 | C31..C24`. -/
@[req "REQ-38321-6.1.3.10-002" "REQ-38321-6.1.3.10-003"]
def SCellActivationDeactivationFourOctets.activated (x : SCellActivationDeactivationFourOctets) (i : Nat) : Bool :=
  if 1 ≤ i ∧ i ≤ 7 then bitAt x.c7to1 (i - 1)
  else if 8 ≤ i ∧ i ≤ 15 then bitAt x.c15to8 (i - 8)
  else if 16 ≤ i ∧ i ≤ 23 then bitAt x.c23to16 (i - 16)
  else if 24 ≤ i ∧ i ≤ 31 then bitAt x.c31to24 (i - 24)
  else false

/-- `D_i` (`0 ≤ i ≤ 7`) of the Duplication Activation/Deactivation CE: 1 activates
the PDCP duplication of DRB i, 0 deactivates it. -/
@[req "REQ-38321-6.1.3.11-001" "REQ-38321-6.1.3.11-002"]
def DuplicationActivationDeactivation.activated (x : DuplicationActivationDeactivation) (i : Nat) : Bool :=
  i ≤ 7 && bitAt x.d i

/-- `RLC_i` (`0 ≤ i ≤ 2`) of the Duplication RLC Activation/Deactivation CE. -/
@[req "REQ-38321-6.1.3.32-001" "REQ-38321-6.1.3.32-002"]
def DuplicationRlcActivationDeactivation.activated (x : DuplicationRlcActivationDeactivation) (i : Nat) : Bool :=
  match i with
  | 0 => x.rlc0 == 1
  | 1 => x.rlc1 == 1
  | 2 => x.rlc2 == 1
  | _ => false

/-- `D_i` of the PSI-Based SDU Discard Activation/Deactivation CE. -/
@[req "REQ-38321-6.1.3.73-001" "REQ-38321-6.1.3.73-002"]
def PsiBasedSduDiscardActivationDeactivation.activated (x : PsiBasedSduDiscardActivationDeactivation) (i : Nat) : Bool :=
  i ≤ 7 && bitAt x.d i

/-- `T_i` of the TCI States Activation/Deactivation for UE-specific PDSCH CE:
octet `k` of the bitmap holds `T_{8k+7} .. T_{8k}`; 1 activates the TCI state
`i`. -/
def TciStatesActivationDeactivationPdsch.activated (x : TciStatesActivationDeactivationPdsch) (i : Nat) : Bool :=
  match x.items[i / 8]? with
  | some o => bitAt o.t (i % 8)
  | none => false

/-- `T_i` of the Aperiodic CSI Trigger State Subselection CE. -/
def AperiodicCsiTriggerStateSubselection.selected (x : AperiodicCsiTriggerStateSubselection) (i : Nat) : Bool :=
  match x.items[i / 8]? with
  | some o => bitAt o.t (i % 8)
  | none => false

/-- `C_i` of the one-octet Enhanced SCell Activation/Deactivation CE: 1 means that
the SCell is activated and that a TRS ID field is included for it. -/
def EnhancedSCellActivationDeactivationOneOctet.activated (x : EnhancedSCellActivationDeactivationOneOctet) (i : Nat) : Bool :=
  1 ≤ i && i ≤ 7 && bitAt x.c (i - 1)

/-- The TRS ID field of SCell `i` in the one-octet Enhanced SCell Activation/Deactivation
CE: included when `C_i = 1` (the SCell is activated), absent when `C_i = 0` (the SCell is
deactivated); the fields follow the `C_i` set in ascending order of `i`. -/
@[req "REQ-38321-6.1.3.55-002" "REQ-38321-6.1.3.55-003"]
def EnhancedSCellActivationDeactivationOneOctet.trsIdOf
    (x : EnhancedSCellActivationDeactivationOneOctet) (i : Nat) : Option Nat :=
  if x.activated i then (x.items[popcount x.c (i - 1)]?).map (·.trsId) else none

/-- `C_i` of the Sidelink Configured Grant Confirmation CE, for the configured grant with index
`i` (`0 ≤ i ≤ 7`, the range of `sl-ConfigIndexCG`): bit `i` of the octet. The figure labels the
bits `C8` to `C1` (finding F38321-1); the field name follows the figure. -/
@[req "REQ-38321-6.1.3.34-002" "REQ-38321-6.1.3.34-003"]
def SidelinkConfiguredGrantConfirmation.confirmed (x : SidelinkConfiguredGrantConfirmation) (i : Nat) : Bool :=
  i ≤ 7 && bitAt x.c8to1 i

/-- Whether the Long BSR format reports the Buffer Size of LCG `i`
(`LCG_i = 1`). -/
def LongBsr.reported (x : LongBsr) (i : Nat) : Bool := i ≤ 7 && bitAt x.lcgBitmap i

/-- A Long BSR is consistent when it has one Buffer Size field per LCG bit set
(NOTE 3 of 6.1.3.1: the number can be zero). -/
def LongBsr.Consistent (x : LongBsr) : Prop := x.items.length = popcount x.lcgBitmap 8

instance (x : LongBsr) : Decidable x.Consistent := by unfold LongBsr.Consistent; infer_instance

/-- The Buffer Size of LCG `i` of a consistent Long BSR: the Buffer Size fields
follow in the order of the LCG bits set. -/
def LongBsr.bufferSize (x : LongBsr) (i : Nat) : Option Nat :=
  if x.reported i then (x.items[popcount x.lcgBitmap i]?).map (·.bufferSize) else none

end FiveGLean.TS38321
