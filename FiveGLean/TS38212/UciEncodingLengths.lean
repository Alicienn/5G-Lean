/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38212.UciMux

/-!
# TS 38.212 clause 6.3.1.4: what is encoded on a PUCCH and on how many bits

Tables 6.3.1.4.1-1 and 6.3.1.4.3-1 give, for each combination of UCI on a PUCCH, the
sequences that are encoded and the rate matching length `E_UCI` of each. The formulas of one
length are those of `UciMux.lean`; `UciEncodingLengthRows.lean` (generated) compares the rows
of the two tables with `encodings` and `eUci`.

Proved: in every combination the lengths add up to `E_tot`, with either value of `L`.
-/

namespace FiveGLean.TS38212.UciE

/-- The combinations of UCI for transmission on a PUCCH. -/
inductive Combo where
  | ack | ackSr | csi | ackCsi | ackSrCsi | csiTwo | ackCsiTwo | ackSrCsiTwo
  deriving DecidableEq, Repr

/-- The sequences that are encoded. -/
inductive Encoded where
  | ack | ackSr | csi | ackCsi | ackSrCsi | csiPart1 | ackCsiPart1 | ackSrCsiPart1 | csiPart2
  deriving DecidableEq, Repr

/-- The column "UCI for encoding" of Table 6.3.1.4.1-1: one sequence, or two when the CSI is
of two parts. -/
def encodings : Combo → List Encoded
  | .ack => [.ack]
  | .ackSr => [.ackSr]
  | .csi => [.csi]
  | .ackCsi => [.ackCsi]
  | .ackSrCsi => [.ackSrCsi]
  | .csiTwo => [.csiPart1, .csiPart2]
  | .ackCsiTwo => [.ackCsiPart1, .csiPart2]
  | .ackSrCsiTwo => [.ackSrCsiPart1, .csiPart2]

/-- `O^ACK`, `O^SR` and `O^CSI-part1`, the numbers of bits on the current PUCCH. -/
structure Sizes where
  oAck : Nat
  oSr : Nat
  oCsi1 : Nat

/-- `E_tot`, `Q_m` and the maximum coding rate `R^max = rNum / rDen`. -/
structure Rate where
  eTot : Nat
  qm : Nat
  rNum : Nat
  rDen : Nat

/-- `A`, the bits of the first sequence of a two-part combination (0 for the others, which
have a single sequence of `E_tot` bits). -/
def part1Bits (o : Sizes) : Combo → Nat
  | .csiTwo => o.oCsi1
  | .ackCsiTwo => o.oAck + o.oCsi1
  | .ackSrCsiTwo => o.oAck + o.oSr + o.oCsi1
  | _ => 0

/-- `L`: 11 CRC bits from `A = 360` on, otherwise those of clause 6.3.1.2.1. -/
def crcL (A : Nat) : Nat := if A ≥ 360 then 11 else uciCrcLen A

/-- The length of the first sequence of a two-part combination with `A` bits and `L` CRC
bits. -/
def firstLength (r : Rate) (A L : Nat) : Nat := ePart1Raw r.eTot r.qm r.rNum r.rDen A L

/-- The column "Value of `E_UCI`" of Table 6.3.1.4.1-1 for the sequence `e` of the combination
`c`, with `crc` giving `L` from `A`. -/
def eUciWith (crc : Nat → Nat) (r : Rate) (o : Sizes) (c : Combo) : Encoded → Nat
  | .csiPart1 | .ackCsiPart1 | .ackSrCsiPart1 =>
      firstLength r (part1Bits o c) (crc (part1Bits o c))
  | .csiPart2 => r.eTot - firstLength r (part1Bits o c) (crc (part1Bits o c))
  | _ => r.eTot

/-- `E_UCI` for Polar coding. -/
@[req "REQ-38212-6.3.1.4.1-047"]
def eUci : Rate → Sizes → Combo → Encoded → Nat := eUciWith crcL

/-- Clause 6.3.1.4.2: with a small block code, Table 6.3.1.4.1-1 applies with `L = 0`. -/
@[req "REQ-38212-6.3.1.4.2-002"]
def eUciSmall : Rate → Sizes → Combo → Encoded → Nat := eUciWith fun _ => 0

theorem firstLength_le (r : Rate) (A L : Nat) : firstLength r A L ≤ r.eTot := by
  unfold firstLength ePart1Raw
  exact Nat.min_le_left _ _

/-- The sequences of every combination share exactly the `E_tot` bits of the PUCCH. -/
theorem eUciWith_sum (crc : Nat → Nat) (r : Rate) (o : Sizes) (c : Combo) :
    ((encodings c).map (eUciWith crc r o c)).sum = r.eTot := by
  have := firstLength_le r (part1Bits o c) (crc (part1Bits o c))
  cases c <;> simp [encodings, eUciWith] <;> omega

/-! ## Different priority indexes -/

/-- The combinations of Table 6.3.1.4.3-1. -/
inductive PrioCombo where
  | ackAck | ackSrAck
  deriving DecidableEq, Repr

/-- The sequences of Table 6.3.1.4.3-1: the UCI of priority index 1, with or without SR, and
the HARQ-ACK of priority index 0. -/
inductive PrioEncoded where
  | ackHp | ackSrHp | ackLp
  deriving DecidableEq, Repr

def prioEncodings : PrioCombo → List PrioEncoded
  | .ackAck => [.ackHp, .ackLp]
  | .ackSrAck => [.ackSrHp, .ackLp]

/-- `O^ACK-HP` and `O^SR-HP`, the bits of priority index 1. -/
structure PrioSizes where
  oAckHp : Nat
  oSrHp : Nat

/-- `A` for different priority indexes. -/
def prioBits (o : PrioSizes) : PrioCombo → Nat
  | .ackAck => o.oAckHp
  | .ackSrAck => o.oAckHp + o.oSrHp

/-- `E_UCI` of Table 6.3.1.4.3-1; `r` carries `R_UCI^max-HP`. -/
@[req "REQ-38212-6.3.1.4.3-020"]
def eUciPrio (r : Rate) (o : PrioSizes) (c : PrioCombo) : PrioEncoded → Nat
  | .ackLp => r.eTot - firstLength r (prioBits o c) (crcL (prioBits o c))
  | _ => firstLength r (prioBits o c) (crcL (prioBits o c))

theorem eUciPrio_sum (r : Rate) (o : PrioSizes) (c : PrioCombo) :
    ((prioEncodings c).map (eUciPrio r o c)).sum = r.eTot := by
  have := firstLength_le r (prioBits o c) (crcL (prioBits o c))
  cases c <;> simp [prioEncodings, eUciPrio] <;> omega

end FiveGLean.TS38212.UciE
