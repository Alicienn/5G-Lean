/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clauses 6.3.1 and 6.3.2: PUSCH frequency hopping

Intra-slot, inter-slot and inter-repetition (repetition Type B) hopping of PUSCH with resource
allocation type 1: whether hopping is performed, the number of frequency offsets signalled, the
starting RB of each hop and the symbols per hop. The equations are missing from the converted text
and are written from the published specification (AMB-3838). The SBFD variants of clause 6.3.3 are
not modelled.
-/

namespace FiveGLean.TS38214

/-- PUSCH frequency hopping is performed only with resource allocation type 1 (and the DCI
hopping field set to 1, or for a Type 1 configured grant the hopping offset provided); with
resource allocation type 2 there is no hopping. -/
@[req "REQ-38214-6.3.1-008" "REQ-38214-6.3.1-009"]
def puschHoppingPerformed (allocType1 : Bool) (hoppingFieldOrOffsetProvided : Bool) : Bool :=
  allocType1 && hoppingFieldOrOffsetProvided

/-- Number of higher layer configured frequency offsets of which one is indicated in the UL grant:
2 for an active BWP of less than 50 PRBs, 4 otherwise. -/
@[req "REQ-38214-6.3.1-014" "REQ-38214-6.3.1-015"]
def puschHoppingNumOffsets (bwpSize : Nat) : Nat := if bwpSize < 50 then 2 else 4

/-- Intra-slot hopping: the starting RB of hop `i` (0 or 1) is `RB_start` for the first hop and
`(RB_start + RB_offset) mod N_size^BWP` for the second. -/
@[req "REQ-38214-6.3.1-018"]
def hopStartRbIntraSlot (rbStart rbOffset bwpSize i : Nat) : Nat :=
  if i = 0 then rbStart else (rbStart + rbOffset) % bwpSize

/-- Number of symbols of the first hop `⌊L/2⌋` and of the second hop `L − ⌊L/2⌋`. -/
@[req "REQ-38214-6.3.1-020"]
def hopSymbols (len : Nat) : Nat × Nat := (len / 2, len - len / 2)

theorem hopSymbols_sum (len : Nat) : (hopSymbols len).1 + (hopSymbols len).2 = len := by
  unfold hopSymbols; omega

theorem hopSymbols_second_ge (len : Nat) : (hopSymbols len).1 ≤ (hopSymbols len).2 := by
  unfold hopSymbols; omega

/-- Inter-slot hopping without DM-RS bundling (and for RAR UL grant and TC-RNTI DCI format 0_0):
the starting RB in slot `ns` is `RB_start` in even and `(RB_start + RB_offset) mod N_size^BWP` in
odd slots. -/
@[req "REQ-38214-6.3.1-021"]
def hopStartRbInterSlot (rbStart rbOffset bwpSize ns : Nat) : Nat :=
  if ns % 2 = 0 then rbStart else (rbStart + rbOffset) % bwpSize

/-- Inter-slot hopping with DM-RS bundling: the hop changes every `pusch-FrequencyHoppingInterval`
slots. -/
@[req "REQ-38214-6.3.1-023"]
def hopStartRbInterSlotBundling (rbStart rbOffset bwpSize interval ns : Nat) : Nat :=
  if (ns / interval) % 2 = 0 then rbStart else (rbStart + rbOffset) % bwpSize

/-- Inter-repetition hopping of repetition Type B: the starting RB of an actual repetition in the
`n`-th nominal repetition (from 0). -/
@[req "REQ-38214-6.3.2-014"]
def hopStartRbInterRepetition (rbStart rbOffset bwpSize n : Nat) : Nat :=
  if n % 2 = 0 then rbStart else (rbStart + rbOffset) % bwpSize

/-- The second hop stays inside the BWP. -/
theorem hopStartRbIntraSlot_lt (rbStart rbOffset bwpSize i : Nat) (hb : 0 < bwpSize)
    (hs : rbStart < bwpSize) : hopStartRbIntraSlot rbStart rbOffset bwpSize i < bwpSize := by
  unfold hopStartRbIntraSlot
  split
  · exact hs
  · exact Nat.mod_lt _ hb

theorem hopStartRbInterSlot_lt (rbStart rbOffset bwpSize ns : Nat) (hb : 0 < bwpSize)
    (hs : rbStart < bwpSize) : hopStartRbInterSlot rbStart rbOffset bwpSize ns < bwpSize := by
  unfold hopStartRbInterSlot
  split
  · exact hs
  · exact Nat.mod_lt _ hb

/-- Without an offset, hopping is a no-op when the start RB is inside the BWP. -/
theorem hopStartRbIntraSlot_zero_offset (rbStart bwpSize i : Nat) (hs : rbStart < bwpSize) :
    hopStartRbIntraSlot rbStart 0 bwpSize i = rbStart := by
  unfold hopStartRbIntraSlot
  split
  · rfl
  · simp [Nat.mod_eq_of_lt hs]

end FiveGLean.TS38214
