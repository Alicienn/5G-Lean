/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.UciMux

/-!
# TS 38.212 clause 6.3.2.4.1: UCI on PUSCH, numbers of coded modulation symbols

The single-slot, non-repetition-Type-B case with UL-SCH (formulas for `Q'_ACK`,
`Q'_CSI-1`, `Q'_CSI-2`) and the CSI part 1 case without UL-SCH, as given in clause
6.3.2.4.1.1 to 6.3.2.4.1.3. `β` and `α` are rational numbers `num / den`.

`M_sc^UCI(l)` is given per OFDM symbol as `mUci : List Nat` (zero on DMRS symbols).
Coded bits: `E_UCI = N_L · Q' · Q_m`, rate matching `E_r = ⌊E_UCI / C_UCI⌋`
with `I_BIL = 1` (the encoder is that of `uciPolarEncode`).
-/

namespace FiveGLean.TS38212

/-- `⌈a / b⌉`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Number of CRC bits `L` of a UCI part of `O` bits (`L = 11` if `O ≥ 360`). -/
def puschUciCrcLen (O : Nat) : Nat := if O ≥ 360 then 11 else uciCrcLen O

/-- Common shape of the three formulas: `⌈(O + L) β Σ_l M(l) / Σ_r K_r⌉`. -/
def qBetaTerm (O bNum bDen : Nat) (mUci : List Nat) (sumK : Nat) : Nat :=
  ceilDiv ((O + puschUciCrcLen O) * bNum * mUci.foldl (· + ·) 0) (bDen * sumK)

/-- `⌈α Σ_{l ≥ l0} M(l)⌉` for `α = aNum / aDen`. -/
def qAlphaTerm (aNum aDen l0 : Nat) (mUci : List Nat) : Nat :=
  ceilDiv (aNum * ((mUci.drop l0).foldl (· + ·) 0)) aDen

/-- Clause 6.3.2.4.1.1: `Q'_ACK` with UL-SCH. `l0` is the first non-DMRS symbol after the first DMRS. -/
def qAck (O bNum bDen aNum aDen l0 : Nat) (mUci : List Nat) (sumK : Nat) : Nat :=
  min (qBetaTerm O bNum bDen mUci sumK) (qAlphaTerm aNum aDen l0 mUci)

/-- Clause 6.3.2.4.1.2: `Q'_CSI-1` with UL-SCH, `qAckCg = Q'_ACK/CG-UCI`. -/
def qCsi1 (O bNum bDen aNum aDen : Nat) (mUci : List Nat) (sumK qAckCg : Nat) : Nat :=
  min (qBetaTerm O bNum bDen mUci sumK) (qAlphaTerm aNum aDen 0 mUci - qAckCg)

/-- Clause 6.3.2.4.1.3: `Q'_CSI-2` with UL-SCH. -/
def qCsi2 (O bNum bDen aNum aDen : Nat) (mUci : List Nat) (sumK qAckCg qC1 : Nat) : Nat :=
  min (qBetaTerm O bNum bDen mUci sumK) (qAlphaTerm aNum aDen 0 mUci - qAckCg - qC1)

/-- Clause 6.3.2.4.1.2, without UL-SCH: `Q'_CSI-1` with a CSI part 2 present
(`R = rNum / rDen` is the PUSCH code rate); otherwise all remaining resource elements. -/
def qCsi1NoUlsch (hasPart2 : Bool) (O bNum bDen rNum rDen Qm : Nat) (mUci : List Nat) (qAck : Nat) : Nat :=
  let total := mUci.foldl (· + ·) 0 - qAck
  if hasPart2 then
    min ((O + puschUciCrcLen O) * bNum * rDen / (bDen * rNum * Qm)) total
  else total

/-- `E_UCI = N_L · Q' · Q_m`. -/
def eUciPusch (NL Q Qm : Nat) : Nat := NL * Q * Qm

/-- The polar-coded UCI of clause 6.3.2 (`A ≥ 12`): same chain as on PUCCH with `E_UCI` as above. -/
def uciPuschPolarEncode (a : Bits) (NL Q Qm : Nat) : Bits :=
  uciPolarEncode a (eUciPusch NL Q Qm)

end FiveGLean.TS38212
