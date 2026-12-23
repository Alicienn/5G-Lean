/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.CsiBits

/-!
# TS 38.212 clause 6.3: the RI, LI, CQI, CRI and measurement bitwidth tables

One function per table, giving the width of a field in a column of the table (`none` when the
table has no such row). Table 6.3.1.1.2-3 is built on the functions of `CsiBits.lean`.
`UciWidthCells.lean` (generated) compares the printed cells with these functions.

Proved: the columns of rank 5 to 8 are the only ones with fields for a second transport block,
and the Release 18 tables of multi-resource reports have the same rank and layer indicator widths
as Table -3B.
-/

namespace FiveGLean.TS38212.Csi.Widths

open FiveGLean.TS38214.Csi FiveGLean.TS38212.Csi

/-- The columns by number of antenna ports; above four ports, ranks 1 to 4 (`low`) and 5 to 8
(`high`) have their own column. A table with one column uses `all`. -/
inductive Col where
  | p1 | p2 | p4 | low | high | all
  deriving DecidableEq, Repr

/-- The row labels of the tables. -/
inductive Field where
  | ri | riCriRiCqi | rankCombination | li | li1 | li2 | cqiTb1 | cqiTb2 | cqi | sbCqiTb1
  | sbCqiTb2 | sbCqi | cri | criMultiPanel | criMultiPanelR19 | criMode1 | criMode2
  | criOneTrp | criFirst | criSecond | nonZeroCount | totalNonZero | rsPai | mri | ssbri | rsrp
  | diffRsrp | srsRsrp | configIndicator | conditionMet | sgcs1 | sgcs2
  deriving DecidableEq, Repr

/-- `⌈2βM1Lmax⌉` of Table 6.3.2.1.2-8A, with `β = betaNum / betaDen`: it bounds the number of
non-zero coefficients of a layer of `typeII-CJT`. -/
def typeIINonZeroBound (betaNum betaDen M1 Lmax : Nat) : Nat :=
  (2 * betaNum * M1 * Lmax + betaDen - 1) / betaDen

/-- `⌈βMK1,max⌉` of Table 6.3.2.1.2-9A, the bound of `typeII-CJT-PortSelection`. -/
def portSelectionNonZeroBound (betaNum betaDen M K1max : Nat) : Nat :=
  (betaNum * M * K1max + betaDen - 1) / betaDen

/-- The quantities that the formulas depend on. `nRI` is the number of allowed rank (or rank
combination) values, `v` the rank (`v1`, `v2` those of a resource pair), `m1`, `m2` and `n` the
numbers of resources `M1`, `M2` and resource pairs `N`, `k` a number of resources or report
configurations, `mR` is `M_R`, the number of resources configured to report their CSI without a
CRI (`mr-SelectedResources`; 0 if it is not configured), `mon` the number of monitoring occasions, `beams` is `L`, `k0` is `K0`, and
`nzMax` is the bound of the number of non-zero coefficients (`typeIINonZeroBound` or
`portSelectionNonZeroBound`). -/
structure Params where
  nRI : Nat := 1
  v : Nat := 1
  v1 : Nat := 1
  v2 : Nat := 1
  m1 : Nat := 1
  m2 : Nat := 1
  n : Nat := 1
  k : Nat := 1
  mR : Nat := 0
  mon : Nat := 1
  beams : Nat := 1
  k0 : Nat := 1
  nzMax : Nat := 1
  maxRankOne : Bool := false

/-- Table 6.3.1.1.2-3, `typeI-SinglePanel`: the column as a number of ports. -/
def ports : Col → Nat
  | .p1 => 1
  | .p2 => 2
  | .p4 => 4
  | _ => 8

/-- Table 6.3.1.1.2-3. -/
def t3 (f : Field) (c : Col) (x : Params) : Option Nat :=
  match f with
  | .ri => some (riBits (ports c) x.nRI)
  | .riCriRiCqi => some (riBitsCriRiCqi (ports c))
  | .li => some (liBits (ports c) x.v)
  | .cqiTb1 => some 4
  | .cqiTb2 => some (if c = .high then 4 else 0)
  | .sbCqiTb1 => some 2
  | .sbCqiTb2 => some (if c = .high then 2 else 0)
  | .cri => some (criBits x.k)
  | _ => none

/-- Table 6.3.1.1.2-3A, a CSI-RS resource pair; the column `p1` is one antenna port per resource
and `all` more than one. -/
def t3A (f : Field) (c : Col) (x : Params) : Option Nat :=
  match f with
  | .rankCombination => some (if c = .p1 then 0 else min 2 (ceilLog2 x.nRI))
  | .li1 => some (if c = .p1 then 0 else ceilLog2 x.v1)
  | .li2 => some (if c = .p1 then 0 else ceilLog2 x.v2)
  | .cqiTb1 => some 4
  | .sbCqiTb1 => some 2
  | .criMode1 => some (ceilLog2 x.n)
  | .criMode2 => some (ceilLog2 (x.m1 + x.m2 + x.n))
  | _ => none

/-- The rank indicator of one resource (tables -3B and 6.3.2.1.2-8C). -/
def singleRiBits (c : Col) (nRI : Nat) : Nat :=
  match c with
  | .p1 => 0
  | .p2 => min 1 (ceilLog2 nRI)
  | .p4 => min 2 (ceilLog2 nRI)
  | _ => ceilLog2 nRI

/-- The layer indicator of one resource (tables -3B and 6.3.2.1.2-8C). -/
def singleLiBits (c : Col) (v : Nat) : Nat :=
  match c with
  | .p1 => 0
  | .p2 => ceilLog2 v
  | _ => min 2 (ceilLog2 v)

/-- Table 6.3.1.1.2-3B, one CSI-RS resource with `csi-ReportMode` 1 or 2. -/
def t3B (f : Field) (c : Col) (x : Params) : Option Nat :=
  match f with
  | .ri => some (singleRiBits c x.nRI)
  | .li => some (singleLiBits c x.v)
  | .cqiTb1 => some 4
  | .cqiTb2 => some (if c = .high then 4 else 0)
  | .sbCqiTb1 => some 2
  | .sbCqiTb2 => some (if c = .high then 2 else 0)
  | .criOneTrp => some (ceilLog2 (x.m1 + x.m2))
  | .criFirst => some (ceilLog2 x.m1)
  | .criSecond => some (ceilLog2 x.m2)
  | .criMode2 => some (ceilLog2 (x.m1 + x.m2 + x.n))
  | _ => none

/-- Table 6.3.1.1.2-3C, `typeI-SinglePanel-r19`. -/
def t3C (f : Field) (c : Col) (x : Params) : Option Nat :=
  match f with
  | .ri => some (ceilLog2 x.nRI)
  | .li => some (min 2 (ceilLog2 x.v))
  | .cqiTb1 => some 4
  | .cqiTb2 => some (if c = .high then 4 else 0)
  | .sbCqiTb1 => some 2
  | .sbCqiTb2 => some (if c = .high then 2 else 0)
  | .cri => some 0
  | _ => none

/-- Table 6.3.1.1.2-4, multi-panel. -/
def t4 (f : Field) (x : Params) : Option Nat :=
  match f with
  | .ri => some (mpRiBits x.nRI)
  | .cqi => some 4
  | .sbCqi => some 2
  | .criMultiPanel => some (criBits x.k)
  | .criMultiPanelR19 => some 0
  | _ => none

/-- Table 6.3.1.1.2-5, Type II. -/
def t5 (f : Field) (x : Params) : Option Nat :=
  match f with
  | .ri => some (typeIIRiBits x.nRI)
  | .cqi => some 4
  | .sbCqi => some 2
  | .nonZeroCount => some (typeIIAmplitudeCountBits x.beams)
  | _ => none

/-- Table 6.3.1.1.2-6D. -/
def t6D (f : Field) (x : Params) : Option Nat :=
  match f with
  | .rsPai => some (ceilLog2 (x.mon + 1))
  | _ => none

/-- Table 6.3.2.1.2-2E. -/
def t2E (f : Field) (x : Params) : Option Nat :=
  match f with
  | .mri => some (ceilLog2 x.k)
  | .srsRsrp => some 7
  | .diffRsrp => some 4
  | _ => none

/-- Tables 6.3.2.1.2-8 and -9, and the first four rows of -8D. -/
def t8 (f : Field) (x : Params) : Option Nat :=
  match f with
  | .ri => some (min 2 (ceilLog2 x.nRI))
  | .cqi => some 4
  | .sbCqi => some 2
  | .totalNonZero => some (ceilLog2 (if x.maxRankOne then x.k0 else 2 * x.k0))
  | _ => none

/-- Tables 6.3.2.1.2-8A and -9A. -/
def t8A (f : Field) (x : Params) : Option Nat :=
  match f with
  | .ri => some (min 2 (ceilLog2 x.nRI))
  | .cqi => some 4
  | .sbCqi => some 2
  | .totalNonZero => some (ceilLog2 (if x.maxRankOne then x.nzMax else 2 * x.nzMax))
  | _ => none

/-- Table 6.3.2.1.2-8C, multi-resource reports with `typeI-SinglePanel`. -/
def t8C (f : Field) (c : Col) (x : Params) : Option Nat :=
  match f with
  | .ri => some (singleRiBits c x.nRI)
  | .li => some (singleLiBits c x.v)
  | .cqiTb1 => some 4
  | .cqiTb2 => some (if c = .high then 4 else 0)
  | .sbCqiTb1 => some 2
  | .sbCqiTb2 => some (if c = .high then 2 else 0)
  | .cri => some (ceilLog2 (x.k - x.mR))
  | _ => none

/-- Table 6.3.2.1.2-8D, multi-resource reports with `typeII-r16`. -/
def t8D (f : Field) (x : Params) : Option Nat :=
  match f with
  | .cri => some (ceilLog2 (x.k - x.mR))
  | f => t8 f x

/-- Table 6.3.2.1.2-14. -/
def t14 (f : Field) (x : Params) : Option Nat :=
  match f with
  | .cri | .ssbri | .configIndicator => some (ceilLog2 x.k)
  | .rsrp => some 7
  | .diffRsrp => some 4
  | .conditionMet => some 1
  | _ => none

/-- Table 6.3.2.1.2-15. -/
def t15 (f : Field) : Option Nat :=
  match f with
  | .sgcs1 | .sgcs2 => some 4
  | _ => none

/-! ## Properties -/

/-- In the tables by antenna ports, only the column of ranks 5 to 8 has fields for a second
transport block. -/
theorem second_block_only_high (c : Col) (x : Params) (h : c ≠ .high) :
    t3 .cqiTb2 c x = some 0 ∧ t3B .cqiTb2 c x = some 0 ∧ t3C .cqiTb2 c x = some 0 ∧
      t8C .cqiTb2 c x = some 0 := by
  simp [t3, t3B, t3C, t8C, h]

/-- Table 6.3.2.1.2-8C has the rank, layer and CQI widths of Table 6.3.1.1.2-3B. -/
theorem t8C_eq_t3B (f : Field) (c : Col) (x : Params)
    (hf : f = .ri ∨ f = .li ∨ f = .cqiTb1 ∨ f = .cqiTb2 ∨ f = .sbCqiTb1 ∨ f = .sbCqiTb2) :
    t8C f c x = t3B f c x := by
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The layer indicator of one resource is that of `typeI-SinglePanel` in Table -3B at the same
number of ports. -/
theorem singleLiBits_eq_liBits (c : Col) (v : Nat) (h : c ≠ .all) :
    singleLiBits c v = liBits (ports c) v := by
  cases c <;> first | rfl | exact absurd rfl h

theorem singleRiBits_eq_riBits (c : Col) (nRI : Nat) (h : c ≠ .all) :
    singleRiBits c nRI = riBits (ports c) nRI := by
  cases c <;> first | rfl | exact absurd rfl h

end FiveGLean.TS38212.Csi.Widths
