/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.HarqType1

/-!
# TS 38.213 clause 9.1.2.1: the bit loop of the Type-1 codebook

The branches of the loop over serving cells and occasions: time domain bundled rows, spatial
bundling, one or two transport blocks and code block groups.
-/

namespace FiveGLean.TS38213.Type1Loop

open FiveGLean.TS38213.Type1

/-- One PDSCH of a bundled row: results of both transport blocks and whether it overlaps an
uplink symbol. -/
structure Pdsch where
  tb1 : Bool
  tb2 : Bool
  uplink : Bool
  deriving Repr, DecidableEq

/-- The binary AND over the PDSCHs that do not overlap an uplink symbol. -/
def andOf (f : Pdsch → Bool) (l : List Pdsch) : Bool := (l.filter fun p => !p.uplink).all f

/-- A bundled row with two transport blocks and no spatial bundling: two bits, the AND of each
block when the PDSCH of the last SLIV is received, else two NACKs. -/
@[req "REQ-38213-9.1.2.1-224" "REQ-38213-9.1.2.1-225" "REQ-38213-9.1.2.1-227"
  "REQ-38213-9.1.2.1-229"]
def bundledTwoTb (lastReceived : Bool) (l : List Pdsch) : List Bool :=
  if lastReceived then [andOf (·.tb1) l, andOf (·.tb2) l] else [false, false]

@[req "REQ-38213-9.1.2.1-231" "REQ-38213-9.1.2.1-232" "REQ-38213-9.1.2.1-233"
  "REQ-38213-9.1.2.1-235"]
theorem bundledTwoTb_nack (l : List Pdsch) : bundledTwoTb false l = [false, false] := rfl

/-- With spatial bundling one bit: the AND of both blocks. -/
@[req "REQ-38213-9.1.2.1-236" "REQ-38213-9.1.2.1-237" "REQ-38213-9.1.2.1-240"
  "REQ-38213-9.1.2.1-241"]
def bundledSpatial (lastReceived : Bool) (l : List Pdsch) : List Bool :=
  [lastReceived && andOf (fun p => p.tb1 && p.tb2) l]

/-- With one transport block one bit. -/
@[req "REQ-38213-9.1.2.1-244" "REQ-38213-9.1.2.1-245" "REQ-38213-9.1.2.1-247"
  "REQ-38213-9.1.2.1-248"]
def bundledOneTb (lastReceived : Bool) (l : List Pdsch) : List Bool :=
  [lastReceived && andOf (·.tb1) l]

/-- The number of bits of a bundled row does not depend on what was received. -/
@[req "REQ-38213-9.1.2.1-243" "REQ-38213-9.1.2.1-250" "REQ-38213-9.1.2.1-251"]
theorem bundled_lengths (r : Bool) (l : List Pdsch) :
    (bundledTwoTb r l).length = 2 ∧ (bundledSpatial r l).length = 1 ∧
      (bundledOneTb r l).length = 1 := by
  cases r <;> simp [bundledTwoTb, bundledSpatial, bundledOneTb]

/-- A second transport block that was not received counts as ACK under spatial bundling. -/
@[req "REQ-38213-9.1.2.1-254" "REQ-38213-9.1.2.1-259" "REQ-38213-9.1.2.1-260"]
theorem spatial_missing_second_ack (a : Bool) :
    occasionBits ⟨true, true, none⟩ (some { tb1 := a }) = [a] := by
  cases a <;> decide

/-- Two transport blocks without bundling: the two bits of the occasion. -/
@[req "REQ-38213-9.1.2.1-255" "REQ-38213-9.1.2.1-257" "REQ-38213-9.1.2.1-261"]
theorem two_tb_bits (a b : Bool) :
    occasionBits ⟨true, false, none⟩ (some { tb1 := a, tb2 := some b }) = [a, b] := rfl

/-- CBG feedback: `N_max` bits per block, the second block after the first. -/
@[req "REQ-38213-9.1.2.1-263" "REQ-38213-9.1.2.1-264" "REQ-38213-9.1.2.1-265"
  "REQ-38213-9.1.2.1-266"]
def cbgOccasion (twoTb : Bool) (nMax : Nat) (first second : List Bool) : List Bool :=
  padCbg nMax first ++ (if twoTb then padCbg nMax second else [])

@[req "REQ-38213-9.1.2.1-267" "REQ-38213-9.1.2.1-268" "REQ-38213-9.1.2.1-269"
  "REQ-38213-9.1.2.1-271"]
theorem cbgOccasion_length (twoTb : Bool) (nMax : Nat) (a b : List Bool) :
    (cbgOccasion twoTb nMax a b).length = (if twoTb then 2 else 1) * nMax := by
  cases twoTb <;> simp [cbgOccasion, padCbg_length, Nat.two_mul]

/-- The bit loop over occasions, `m` from `0` to `M_c - 1`, and serving cells; `j` advances by
the bits of each occasion. -/
@[req "REQ-38213-9.1.2.1-219" "REQ-38213-9.1.2.1-222" "REQ-38213-9.1.2.1-223"
  "REQ-38213-9.1.2.1-277"]
def cellBits (c : CellCfg) (occasions : List (Option Rx)) : List Bool :=
  occasions.flatMap (occasionBits c)

@[req "REQ-38213-9.1.2.1-220" "REQ-38213-9.1.2.1-278" "REQ-38213-9.1.2.1-279"
  "REQ-38213-9.1.2.1-280"]
theorem codebook_cells (cells : List (CellCfg × List (Option Rx))) :
    codebook cells = cells.flatMap fun c => cellBits c.1 c.2 := rfl

/-- The cells are those where the UE receives unicast or multicast PDSCH, and `M_c` counts the
union of their occasions. -/
@[req "REQ-38213-9.1.2.1-282" "REQ-38213-9.1.2.1-283"]
def occasionCount (unicast multicast : List Nat) : Nat := (unicast ++ multicast).eraseDups.length

end FiveGLean.TS38213.Type1Loop
