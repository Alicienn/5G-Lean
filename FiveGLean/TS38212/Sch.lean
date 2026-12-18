/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.RateMatching

/-!
# TS 38.212 clauses 6.2 and 7.2: UL-SCH, DL-SCH and PCH

Transport block CRC attachment, LDPC base graph selection, code block
segmentation, LDPC coding, rate matching and code block concatenation. Data and
control multiplexing (6.2.7) is separate.
-/

namespace FiveGLean.TS38212

/-- Clauses 6.2.1 and 7.2.1: CRC24A if `A > 3824`, CRC16 otherwise. -/
def tbCrcAttach (a : Bits) : Bits :=
  if a.length > 3824 then crcAttach gCRC24A a else crcAttach gCRC16 a

/-- Clauses 6.2.2 and 7.2.2: the code rate `R` is `rNum / rDen`. Base graph 2 is
used if `A ≤ 292`, or `A ≤ 3824` and `R ≤ 0.67`, or `R ≤ 0.25`. -/
def selectBaseGraph (A rNum rDen : Nat) : BaseGraph :=
  if A ≤ 292 ∨ (A ≤ 3824 ∧ 100 * rNum ≤ 67 * rDen) ∨ 4 * rNum ≤ rDen then .bg2 else .bg1

/-- Parameters of the LDPC rate matching of a transport block. -/
structure SchParams where
  /-- Code rate `R = rNum / rDen` indicated by the MCS (for base graph selection). -/
  rNum : Nat
  rDen : Nat
  /-- Number of layers `N_L`, modulation order `Q_m`, total coded bits `G`. -/
  NL : Nat
  Qm : Nat
  G : Nat
  /-- Redundancy version. -/
  rv : Nat
  /-- Limited buffer rate matching: `some TBS_LBRM`, or `none` for `I_LBRM = 0`. -/
  lbrm : Option Nat
  deriving Repr

/-- Clauses 6.2 / 7.2 up to code block concatenation (no CBGTI: all code blocks
are scheduled). Returns `g₀ … g_{G-1}`, or `none` for an empty transport block. -/
def schEncode (a : Bits) (p : SchParams) : Option Bits := do
  let bg := selectBaseGraph a.length p.rNum p.rDen
  let b := tbCrcAttach a
  let s ← segmentLdpc bg b
  let encs := s.blocks.map (ldpcEncode bg s.Zc)
  let N := (bgCols bg - 2) * s.Zc
  let Ncb := ldpcNcb N (p.lbrm.map fun t => (t, s.C))
  let Er := ldpcEr p.NL p.Qm p.G s.C (fun _ => true)
  let fs := (encs.zip Er).map fun (d, E) => ldpcRateMatch bg s.Zc Ncb p.rv E p.Qm d
  some (concatBlocks fs)

/-- Clause 7.2.5: DL-SCH and PCH always use `I_LBRM = 1`, with `TBS_LBRM` of TS 38.214. -/
def dlSchEncode (a : Bits) (p : SchParams) (tbsLbrm : Nat) : Option Bits :=
  schEncode a { p with lbrm := some tbsLbrm }

end FiveGLean.TS38212
