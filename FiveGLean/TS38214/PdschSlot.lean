/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.PdschRepetition

/-!
# TS 38.214 clause 5.1.2.1: the slot of a PDSCH and the redundancy versions of its repetitions

The slot formula is an image in the converted specification; it was read from a PDF rendering:

`K_s = ⌊n · 2^μPDSCH / 2^μPDCCH⌋ + K0 +
  ⌊(N_PDCCH / 2^μoffset,PDCCH - N_PDSCH / 2^μoffset,PDSCH) · 2^μPDSCH⌋`

where the last term is only present with `ca-SlotOffset`.
-/

namespace FiveGLean.TS38214.PdschSlot

/-- The numerology of the cells of the scheduling DCI and of the PDSCH. -/
structure Context where
  muPdsch : Nat
  muPdcch : Nat
  /-- `ca-SlotOffset` of the PDCCH and PDSCH cells: `(N^CA_slot,offset, μ_offset)`. -/
  caOffset : Option ((Int × Nat) × (Int × Nat)) := none
  deriving Repr

/-- The slot of the PDSCH, for a DCI in slot `n`. -/
@[req "REQ-38214-5.1.2.1-005" "REQ-38214-5.1.2.1-006"]
def pdschSlot (c : Context) (n k0 : Nat) : Int :=
  let base : Int := (n * 2 ^ c.muPdsch / 2 ^ c.muPdcch + k0 : Nat)
  match c.caOffset with
  | some ((nP, mP), (nD, mD)) =>
    base + Int.fdiv ((nP * 2 ^ mD - nD * 2 ^ mP) * 2 ^ c.muPdsch) (2 ^ mP * 2 ^ mD)
  | none => base

/-- Without `ca-SlotOffset` and with one numerology the offset counts slots from the DCI. -/
theorem pdschSlot_sameNumerology (mu n k0 : Nat) :
    pdschSlot ⟨mu, mu, none⟩ n k0 = (n + k0 : Nat) := by
  simp [pdschSlot, Nat.mul_div_cancel _ (Nat.two_pow_pos mu)]

/-- A larger `K0` moves the PDSCH by the same number of slots. -/
theorem pdschSlot_k0 (c : Context) (n k0 d : Nat) :
    pdschSlot c n (k0 + d) = pdschSlot c n k0 + d := by
  simp only [pdschSlot]
  split <;> omega

/-- Table 5.1.2.1-2, row by row: the redundancy versions of the first four occasions. -/
@[req "REQ-38214-5.1.2.1-060" "REQ-38214-5.1.2.1-061" "REQ-38214-5.1.2.1-062"
  "REQ-38214-5.1.2.1-063"]
theorem rvOf_table :
    (List.range 4).map (PdschRepetition.rvOf 0) = [0, 2, 3, 1] ∧
      (List.range 4).map (PdschRepetition.rvOf 2) = [2, 3, 1, 0] ∧
      (List.range 4).map (PdschRepetition.rvOf 3) = [3, 1, 0, 2] ∧
      (List.range 4).map (PdschRepetition.rvOf 1) = [1, 0, 2, 3] := by decide

/-! ### Tests -/

example : pdschSlot ⟨1, 0, none⟩ 3 1 = 7 := by decide
example : pdschSlot ⟨0, 0, some ((5, 0), (2, 0))⟩ 3 0 = 6 := by decide

end FiveGLean.TS38214.PdschSlot
