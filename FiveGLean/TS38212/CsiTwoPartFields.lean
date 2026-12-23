/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log

/-!
# TS 38.212 clauses 6.3.1.1.2 and 6.3.2.1.2: the field order of two-part CSI reports

The mapping order tables of CSI part 1 and CSI part 2 (PUCCH tables 6.3.1.1.2-9 to -11D, PUSCH
tables 6.3.2.1.2-3, -3A, -3B, -3D, -4 to -4C, -5, -5C, -5D, -5H and -5I) as lists of entries in
print order. Each entry says which field it is, which resource or CRI it belongs to, which width
table the row cites and under which conditions the field is present. The bit sequence of a report
is the sub-list of the entries whose conditions hold (`present`).

`CsiTwoPartRows.lean` (generated) compares the printed rows with these lists. The tables that
split PMI bits by priority group are not modelled here.

Proved: the fields of a second CRI are only present when `numberOfSingleTRP-CSI-Mode1` is 2, the
PUSCH tables of the two report modes list the same fields as the PUCCH tables, and the zero
padding makes the size of CSI part 1 independent of the reported rank.
-/

namespace FiveGLean.TS38212.Csi.TwoPart

/-- What a row of a mapping order table carries. `cqi1` and `cqi2` are the CQI of the first and
second transport block, `nonZero0` and `nonZero1` the numbers of non-zero wideband amplitude
coefficients `M0` and `M1`, `totalNonZero` the number `K^NZ`. `x2` also stands for the codebook
index for 2 antenna ports. -/
inductive Field where
  | cri | reportedCri | rank | rankCombination | layer | zeroPadding
  | x1 | x2 | x2Subband | cqi1 | cqi1Subband | cqi2 | cqi2Subband
  | nonZero0 | nonZero1 | resourceBitmap | combination | totalNonZero
  deriving DecidableEq, Repr

/-- The first and the last element of a printed `first, …, last` enumeration (`second` for the
CSI sub-reports). -/
inductive Which where
  | first | second | last
  deriving DecidableEq, Repr

/-- The resource, CRI or sub-report that a row belongs to. -/
inductive Owner where
  | any | pair | pairFirst | pairSecond | single
  | nonReported (k : Which)
  | reported (k : Which)
  | subReport (k : Which)
  deriving DecidableEq, Repr

/-- Which CRI of the single-TRP hypotheses, when a row says it. -/
inductive CriRef where
  | none | sole | first | second
  deriving DecidableEq, Repr

/-- All subbands, or the even or odd ones. -/
inductive Half where
  | all | even | odd
  deriving DecidableEq, Repr

/-- The width table or tables that a row cites (all in clause 6.3, named by their suffixes). -/
inductive Widths where
  | none | t3 | t34 | t346 | t3to5 | t33C4 | t33C | t3A | t3B | t5
  | pmi1 | pmi12 | pmi1to2A | pmiAll
  | pusch3 | t8to9A | t8C | t8D | t8C8D
  /-- Widths that the row gives itself: `N_TRP` bits, or `⌈log2 N_L⌉` bits. -/
  | bitmapTrp | logNL
  deriving DecidableEq, Repr

/-- The conditions of a row, listed in the order of this declaration. -/
inductive Cond where
  | pairInPart1 | singleInPart1 | widebandPmi | subbandPmi | subbandCqi | mode1 | mode2
  | twoLayersAllowed | severalTrps | severalCombinations | present | reported | needed
  deriving DecidableEq, Repr

/-- One row (or one sentence of a row) of a mapping order table. -/
structure Entry where
  field : Field
  widths : Widths
  conds : List Cond
  owner : Owner := .any
  cri : CriRef := .none
  half : Half := .all
  deriving DecidableEq, Repr

/-- The width that a row gives itself, for `nTrp` CSI-RS resources and `nL` value
combinations. -/
def Widths.ownBits (nTrp nL : Nat) : Widths → Option Nat
  | .bitmapTrp => Option.some nTrp
  | .logNL => Option.some (Nat.clog 2 nL)
  | _ => Option.none

/-- The subbands of one half. -/
def Half.covers : Half → Nat → Bool
  | .all, _ => true
  | .even, s => s % 2 == 0
  | .odd, s => s % 2 == 1

/-- The subbands whose values a subband field of the half `h` holds, in their order in the
field, out of the `configured` subbands: from the lowest subband number. -/
def Half.subbandOrder (h : Half) (configured : List Nat) : List Nat :=
  (configured.insertionSort (· ≤ ·)).filter h.covers

/-- A subband field of the half `h` has the values of the configured subbands of that half, in
increasing order of subband number. -/
def InSubbandOrder (h : Half) : Prop :=
  ∀ configured : List Nat,
    (h.subbandOrder configured).Pairwise (· ≤ ·) ∧
      ∀ s, s ∈ h.subbandOrder configured ↔ s ∈ configured ∧ h.covers s = true

theorem inSubbandOrder (h : Half) : InSubbandOrder h := by
  intro configured
  refine ⟨(List.pairwise_insertionSort _ _).filter _, fun s => ?_⟩
  simp [Half.subbandOrder]

/-- The field of row `k` of `t` has its subband values in increasing order of subband number. -/
def BySubbandNumber (t : List Entry) (k : Nat) : Prop :=
  ∀ e, t[k]? = some e → InSubbandOrder e.half

theorem bySubbandNumber (t : List Entry) (k : Nat) : BySubbandNumber t k :=
  fun e _ => inSubbandOrder e.half

/-- The bits of the field of row `e` when the reported rank is `rank` and the reported value is
`bits`: the number of non-zero coefficients of layer 1 is all zeros for rank 1. -/
def Entry.fieldBits (e : Entry) (rank : Nat) (bits : List Bool) : List Bool :=
  if e.field = .nonZero1 ∧ rank = 1 then List.replicate bits.length false else bits

/-- For rank one the field of row `k` of `t` keeps its size and is all zeros. -/
def ZeroForRankOne (t : List Entry) (k : Nat) : Prop :=
  ∀ e, t[k]? = some e → ∀ bits, e.fieldBits 1 bits = List.replicate bits.length false

theorem zeroForRankOne (t : List Entry) (k : Nat)
    (h : t[k]?.map Entry.field = some .nonZero1) : ZeroForRankOne t k := by
  intro e he bits
  rw [he] at h
  simp only [Option.map_some, Option.some.injEq] at h
  simp [Entry.fieldBits, h]

/-- The fields that are in the bit sequence, in order, when `holds` says which conditions hold. -/
def present (holds : Cond → Bool) (t : List Entry) : List Entry :=
  t.filter fun e => e.conds.all holds

/-! ## CSI part 1 -/

/-- Table 6.3.1.1.2-9. -/
def part1Pucch : List Entry :=
  [⟨.cri, .t34, [.reported], .any, .none, .all⟩,
    ⟨.rank, .t3to5, [.reported], .any, .none, .all⟩,
    ⟨.cqi1, .t3to5, [.reported], .any, .none, .all⟩,
    ⟨.cqi1Subband, .t3to5, [.reported], .any, .none, .all⟩,
    ⟨.nonZero0, .t5, [.reported], .any, .none, .all⟩,
    ⟨.nonZero1, .t5, [.twoLayersAllowed, .reported], .any, .none, .all⟩]

/-- Table 6.3.2.1.2-3. -/
def part1Pusch : List Entry :=
  [⟨.cri, .t346, [.reported], .any, .none, .all⟩,
    ⟨.rank, .pusch3, [.reported], .any, .none, .all⟩,
    ⟨.cqi1, .pusch3, [.reported], .any, .none, .all⟩,
    ⟨.cqi1Subband, .pusch3, [.reported], .any, .none, .all⟩,
    ⟨.nonZero0, .t5, [.reported], .any, .none, .all⟩,
    ⟨.nonZero1, .t5, [.twoLayersAllowed, .reported], .any, .none, .all⟩,
    ⟨.resourceBitmap, .bitmapTrp, [.severalTrps], .any, .none, .all⟩,
    ⟨.combination, .logNL, [.severalCombinations], .any, .none, .all⟩,
    ⟨.totalNonZero, .t8to9A, [.reported], .any, .none, .all⟩]

/-- The resource bitmap condition: more than one CSI-RS resource (`N_TRP > 1`) and
`restrictedCMR-Selection` configured to OFF. -/
def trpBitmapCondition (nTrp : Nat) (restrictedCmrOff : Bool) : Bool :=
  decide (1 < nTrp) && restrictedCmrOff

/-- Table 6.3.2.1.2-3, row 7: the indicator of the selected CSI-RS resources is a bitmap of
`N_TRP` bits, in CSI part 1 only if `N_TRP > 1` and `restrictedCMR-Selection` is configured to
OFF. -/
@[req "REQ-38212-6.3.2.1.2-1539"]
theorem resourceBitmap_row (holds : Cond → Bool) (nTrp : Nat) (restrictedCmrOff : Bool)
    (h : holds .severalTrps = trpBitmapCondition nTrp restrictedCmrOff) :
    (∀ nL, Widths.ownBits nTrp nL .bitmapTrp = some nTrp) ∧
    (⟨.resourceBitmap, .bitmapTrp, [.severalTrps], .any, .none, .all⟩ ∈ present holds part1Pusch ↔
      1 < nTrp ∧ restrictedCmrOff = true) := by
  refine ⟨fun _ => rfl, ?_⟩
  simp [present, part1Pusch, h, trpBitmapCondition]

/-- Tables -9A and -3A, `csi-ReportMode = Mode 1`: the resource pair, then the single-TRP
hypotheses of one or two CRIs. -/
def part1ModeOne : List Entry :=
  [⟨.cri, .t3A, [.reported], .pair, .none, .all⟩,
    ⟨.rankCombination, .t3A, [.reported], .any, .none, .all⟩,
    ⟨.cqi1, .t3A, [.reported], .any, .none, .all⟩,
    ⟨.cqi1Subband, .t3A, [.reported], .any, .none, .all⟩,
    ⟨.cri, .t3B, [.mode1, .reported], .single, .none, .all⟩,
    ⟨.cri, .t3B, [.mode2, .reported], .single, .first, .all⟩,
    ⟨.rank, .t3B, [.mode1, .reported], .any, .sole, .all⟩,
    ⟨.rank, .t3B, [.mode2, .reported], .any, .first, .all⟩,
    ⟨.cqi1, .t3B, [.mode1, .reported], .any, .sole, .all⟩,
    ⟨.cqi1, .t3B, [.mode2, .reported], .any, .first, .all⟩,
    ⟨.cqi1Subband, .t3B, [.mode1, .reported], .any, .sole, .all⟩,
    ⟨.cqi1Subband, .t3B, [.mode2, .reported], .any, .first, .all⟩,
    ⟨.cri, .t3B, [.mode2, .reported], .single, .second, .all⟩,
    ⟨.rank, .t3B, [.mode2, .reported], .any, .second, .all⟩,
    ⟨.cqi1, .t3B, [.mode2, .reported], .any, .second, .all⟩,
    ⟨.cqi1Subband, .t3B, [.mode2, .reported], .any, .second, .all⟩]

/-- Tables -9B and -3B, `csi-ReportMode = Mode 2`: one hypothesis, a pair or a single
resource. -/
def part1ModeTwo : List Entry :=
  [⟨.cri, .t3A, [.pairInPart1, .reported], .pair, .none, .all⟩,
    ⟨.cri, .t3B, [.singleInPart1, .reported], .single, .none, .all⟩,
    ⟨.rankCombination, .t3A, [.pairInPart1, .reported], .pair, .none, .all⟩,
    ⟨.rank, .t3B, [.singleInPart1, .reported], .single, .none, .all⟩,
    ⟨.zeroPadding, .none, [.needed], .any, .none, .all⟩,
    ⟨.cqi1, .t3A, [.pairInPart1, .reported], .pair, .none, .all⟩,
    ⟨.cqi1, .t3B, [.singleInPart1, .reported], .single, .none, .all⟩,
    ⟨.cqi1Subband, .t3A, [.pairInPart1, .reported], .pair, .none, .all⟩,
    ⟨.cqi1Subband, .t3B, [.singleInPart1, .reported], .single, .none, .all⟩]

/-- Table -9C: the block of one reported CRI of a report configured with `valueOfM`. -/
def part1CriBlock (k : Which) : List Entry :=
  [⟨.cri, .t3, [], .reported k, .none, .all⟩,
    ⟨.rank, .t3, [.reported], .reported k, .none, .all⟩,
    ⟨.zeroPadding, .none, [.needed], .reported k, .none, .all⟩,
    ⟨.cqi1, .t3, [.reported], .reported k, .none, .all⟩,
    ⟨.cqi1Subband, .t3, [.reported], .reported k, .none, .all⟩]

/-- Table -9C. -/
def part1Multi : List Entry := part1CriBlock .first ++ part1CriBlock .last

/-- Table 6.3.2.1.2-3D: a CRI that is not reported. -/
def part1NonReportedBlock (k : Which) : List Entry :=
  [⟨.rank, .t8C8D, [.reported], .nonReported k, .none, .all⟩,
    ⟨.cqi1, .t8C8D, [.reported], .nonReported k, .none, .all⟩,
    ⟨.cqi1Subband, .t8C8D, [.reported], .nonReported k, .none, .all⟩,
    ⟨.totalNonZero, .t8D, [.reported], .nonReported k, .none, .all⟩]

/-- Table 6.3.2.1.2-3D: a reported CRI. -/
def part1ReportedBlock (k : Which) : List Entry :=
  [⟨.reportedCri, .t8C8D, [.reported], .reported k, .none, .all⟩,
    ⟨.rank, .t8C8D, [.reported], .reported k, .none, .all⟩,
    ⟨.zeroPadding, .none, [.needed], .reported k, .none, .all⟩,
    ⟨.cqi1, .t8C8D, [.reported], .reported k, .none, .all⟩,
    ⟨.cqi1Subband, .t8C8D, [.reported], .reported k, .none, .all⟩,
    ⟨.totalNonZero, .t8D, [.reported], .reported k, .none, .all⟩]

/-- Table 6.3.2.1.2-3D. -/
def part1MultiPusch : List Entry :=
  part1NonReportedBlock .first ++ part1NonReportedBlock .last
    ++ part1ReportedBlock .first ++ part1ReportedBlock .last

/-! ## CSI part 2, wideband -/

/-- Tables -10 and -4. -/
def wideband (pmi : Widths) : List Entry :=
  [⟨.cqi2, .t3to5, [.present, .reported], .any, .none, .all⟩,
    ⟨.layer, .t3to5, [.reported], .any, .none, .all⟩,
    ⟨.x1, pmi, [.reported], .any, .none, .all⟩,
    ⟨.x2, pmi, [.widebandPmi, .reported], .any, .none, .all⟩]

/-- Tables -10A and -4A: the two precoders of the pair. -/
def widebandPair : List Entry :=
  [⟨.layer, .t3A, [.reported], .pairFirst, .none, .all⟩,
    ⟨.layer, .t3A, [.reported], .pairSecond, .none, .all⟩,
    ⟨.x1, .pmi1, [.reported], .pairFirst, .none, .all⟩,
    ⟨.x2, .pmi1, [.widebandPmi, .reported], .pairFirst, .none, .all⟩,
    ⟨.x1, .pmi1, [.reported], .pairSecond, .none, .all⟩,
    ⟨.x2, .pmi1, [.widebandPmi, .reported], .pairSecond, .none, .all⟩]

/-- Tables -10A and -4A: the block of the first single-TRP CRI, printed as alternatives for the
two values of `numberOfSingleTRP-CSI-Mode1`. -/
def widebandFirstCri : List Entry :=
  [⟨.cqi2, .t3B, [.mode1, .reported], .any, .sole, .all⟩,
    ⟨.cqi2, .t3B, [.mode2, .reported], .any, .first, .all⟩,
    ⟨.layer, .t3B, [.mode1, .reported], .any, .sole, .all⟩,
    ⟨.layer, .t3B, [.mode2, .reported], .any, .first, .all⟩,
    ⟨.x1, .pmi1, [.mode1, .reported], .any, .sole, .all⟩,
    ⟨.x1, .pmi1, [.mode2, .reported], .any, .first, .all⟩,
    ⟨.x2, .pmi1, [.widebandPmi, .mode1, .reported], .any, .sole, .all⟩,
    ⟨.x2, .pmi1, [.widebandPmi, .mode2, .reported], .any, .first, .all⟩]

/-- Tables -10A and -4A: the block of the second single-TRP CRI. -/
def widebandSecondCri : List Entry :=
  [⟨.cqi2, .t3B, [.mode2, .reported], .any, .second, .all⟩,
    ⟨.layer, .t3B, [.mode2, .reported], .any, .second, .all⟩,
    ⟨.x1, .pmi1, [.mode2, .reported], .any, .second, .all⟩,
    ⟨.x2, .pmi1, [.widebandPmi, .mode2, .reported], .any, .second, .all⟩]

/-- Tables -10A and -4A. -/
def widebandModeOne : List Entry := widebandPair ++ widebandFirstCri ++ widebandSecondCri

/-- Tables -10B and -4B. -/
def widebandModeTwo : List Entry :=
  [⟨.cqi2, .t3B, [.singleInPart1, .reported], .any, .none, .all⟩,
    ⟨.layer, .t3A, [.pairInPart1, .reported], .pairFirst, .none, .all⟩,
    ⟨.layer, .t3A, [.pairInPart1, .reported], .pairSecond, .none, .all⟩,
    ⟨.layer, .t3B, [.singleInPart1, .reported], .any, .none, .all⟩,
    ⟨.x1, .pmi1, [.pairInPart1, .reported], .pairFirst, .none, .all⟩,
    ⟨.x2, .pmi1, [.pairInPart1, .widebandPmi, .reported], .pairFirst, .none, .all⟩,
    ⟨.x1, .pmi1, [.pairInPart1, .reported], .pairSecond, .none, .all⟩,
    ⟨.x2, .pmi1, [.pairInPart1, .widebandPmi, .reported], .pairSecond, .none, .all⟩,
    ⟨.x1, .pmi1, [.singleInPart1, .reported], .any, .none, .all⟩,
    ⟨.x2, .pmi1, [.singleInPart1, .widebandPmi, .reported], .any, .none, .all⟩]

/-- Tables -10C and -4C: the block of one CRI of a report configured with `valueOfM`. -/
def widebandCriBlock (cqi : Widths) (o : Owner) : List Entry :=
  [⟨.cqi2, cqi, [.present, .reported], o, .none, .all⟩,
    ⟨.layer, cqi, [.reported], o, .none, .all⟩,
    ⟨.x1, .pmi1, [.reported], o, .none, .all⟩,
    ⟨.x2, .pmi1, [.widebandPmi, .reported], o, .none, .all⟩]

/-- Table -10C. -/
def widebandMulti : List Entry :=
  widebandCriBlock .t3 (.reported .first) ++ widebandCriBlock .t3 (.reported .last)

/-- Table -4C. -/
def widebandMultiPusch : List Entry :=
  [Owner.nonReported .first, .nonReported .last, .reported .first, .reported .last].flatMap
    (widebandCriBlock .t8C)

/-! ## CSI part 2, subband -/

/-- Tables -11 and -5. -/
def subband (pmi : Widths) : List Entry :=
  [⟨.cqi2Subband, .t3to5, [.subbandCqi, .reported], .any, .none, .even⟩,
    ⟨.x2Subband, pmi, [.subbandPmi, .reported], .any, .none, .even⟩,
    ⟨.cqi2Subband, .t3to5, [.subbandCqi, .reported], .any, .none, .odd⟩,
    ⟨.x2Subband, pmi, [.subbandPmi, .reported], .any, .none, .odd⟩]

/-- Tables -11A and -5C: the even or the odd subbands of a mode 1 report. -/
def subbandModeOneHalf (h : Half) : List Entry :=
  [⟨.x2Subband, .pmi1, [.subbandPmi, .reported], .pairFirst, .none, h⟩,
    ⟨.x2Subband, .pmi1, [.subbandPmi, .reported], .pairSecond, .none, h⟩,
    ⟨.cqi2Subband, .t3B, [.subbandCqi, .mode1, .reported], .any, .sole, h⟩,
    ⟨.cqi2Subband, .t3B, [.subbandCqi, .mode2, .reported], .any, .first, h⟩,
    ⟨.x2Subband, .pmi1, [.subbandPmi, .mode1, .reported], .any, .sole, h⟩,
    ⟨.x2Subband, .pmi1, [.subbandPmi, .mode2, .reported], .any, .first, h⟩,
    ⟨.cqi2Subband, .t3B, [.subbandCqi, .mode2, .reported], .any, .second, h⟩,
    ⟨.x2Subband, .pmi1, [.subbandPmi, .mode2, .reported], .any, .second, h⟩]

/-- Tables -11A and -5C. -/
def subbandModeOne : List Entry := subbandModeOneHalf .even ++ subbandModeOneHalf .odd

/-- Tables -11B and -5D: the pair, then the single resource. `last` is the width table cited by
the last row. -/
def subbandModeTwo (last : Widths) : List Entry :=
  [⟨.x2Subband, .pmi1, [.pairInPart1, .subbandPmi, .reported], .pairFirst, .none, .even⟩,
    ⟨.x2Subband, .pmi1, [.pairInPart1, .subbandPmi, .reported], .pairSecond, .none, .even⟩,
    ⟨.x2Subband, .pmi1, [.pairInPart1, .subbandPmi, .reported], .pairFirst, .none, .odd⟩,
    ⟨.x2Subband, .pmi1, [.pairInPart1, .subbandPmi, .reported], .pairSecond, .none, .odd⟩,
    ⟨.cqi2Subband, .t3B, [.singleInPart1, .subbandCqi, .reported], .single, .none, .even⟩,
    ⟨.x2Subband, .pmi1, [.singleInPart1, .subbandPmi, .reported], .single, .none, .even⟩,
    ⟨.cqi2Subband, .t3B, [.singleInPart1, .subbandCqi, .reported], .single, .none, .odd⟩,
    ⟨.x2Subband, last, [.singleInPart1, .subbandPmi, .reported], .single, .none, .odd⟩]

/-- Tables -11C and -5H: the CSI sub-reports, all even subbands first. -/
def subbandSubReports : List Entry :=
  [Half.even, .odd].flatMap fun h =>
    [Which.first, .second, .last].flatMap fun k =>
      [⟨.cqi2Subband, .t33C4, [.subbandCqi, .reported], .subReport k, .none, h⟩,
        ⟨.x2Subband, .pmi1to2A, [.subbandPmi, .reported], .subReport k, .none, h⟩]

/-- Tables -11D and -5I: the block of one CRI, even subbands then odd subbands. -/
def subbandCriBlock (cqi : Widths) (o : Owner) : List Entry :=
  [⟨.cqi2Subband, cqi, [.subbandCqi, .reported], o, .none, .even⟩,
    ⟨.x2Subband, .pmi1, [.subbandPmi, .reported], o, .none, .even⟩,
    ⟨.cqi2Subband, cqi, [.subbandCqi, .reported], o, .none, .odd⟩,
    ⟨.x2Subband, .pmi1, [.subbandPmi, .reported], o, .none, .odd⟩]

/-- Table -11D. -/
def subbandMulti : List Entry :=
  subbandCriBlock .t3 (.reported .first) ++ subbandCriBlock .t3 (.reported .last)

/-- Table -5I. -/
def subbandMultiPusch : List Entry :=
  [Owner.nonReported .first, .nonReported .last, .reported .first, .reported .last].flatMap
    (subbandCriBlock .t8C)

/-! ## Zero padding of CSI part 1 (tables -9B, -9C, -3B and -3D) -/

/-- The number `O_P` of zero padding bits: none for one CSI-RS port, otherwise the difference
between the largest RI field that is allowed to be reported (`allowed` lists the sizes `N(r)`) and
the size of the reported one. -/
def zeroPaddingBits (ports : Nat) (allowed : List Nat) (reported : Nat) : Nat :=
  if ports = 1 then 0 else allowed.foldr max 0 - reported

theorem le_foldr_max {n : Nat} {l : List Nat} (h : n ∈ l) : n ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- With more than one port, the RI field and its padding have the same size whatever the rank,
so the receiver can parse CSI part 1 before knowing the rank. -/
theorem rank_and_padding_size (ports : Nat) (allowed : List Nat) (n : Nat) (hp : ports ≠ 1)
    (h : n ∈ allowed) : n + zeroPaddingBits ports allowed n = allowed.foldr max 0 := by
  have := le_foldr_max h
  simp only [zeroPaddingBits, ite_eq_right hp]
  omega

/-! ## Properties of the tables -/

/-- All tables of this file. -/
def tables : List (List Entry) :=
  [part1Pucch, part1Pusch, part1ModeOne, part1ModeTwo, part1Multi, part1MultiPusch,
    wideband .pmi1to2A, wideband .pmiAll, widebandModeOne, widebandModeTwo, widebandMulti,
    widebandMultiPusch, subband .pmi1to2A, subband .pmiAll, subbandModeOne, subbandModeTwo .pmi1,
    subbandModeTwo .pmi12, subbandSubReports, subbandMulti, subbandMultiPusch]

/-- A field of a second CRI exists only when two single-TRP hypotheses are configured. -/
theorem second_cri_needs_mode2 :
    tables.all (fun t => t.all fun e => e.cri != .second || e.conds.contains .mode2) = true := by
  decide +kernel

theorem no_second_cri_without_mode2 {t : List Entry} (ht : t ∈ tables) (holds : Cond → Bool)
    (h : holds .mode2 = false) : ∀ e ∈ present holds t, e.cri ≠ .second := by
  intro e he hc
  obtain ⟨hm, hh⟩ := List.mem_filter.mp he
  have := List.all_eq_true.mp (List.all_eq_true.mp second_cri_needs_mode2 t ht) e hm
  simp only [hc, bne_self_eq_false, Bool.false_or, List.contains_iff_mem] at this
  have := List.all_eq_true.mp hh _ this
  simp [h] at this

/-- No subband row of the even subbands follows a row of the odd subbands. -/
def evenBeforeOdd (t : List Entry) : Bool :=
  (t.dropWhile fun e => e.half != .odd).all fun e => e.half != .even

/-- Within one report the even subbands come first, except in the tables of reports configured
with `valueOfM` (and mode 2), where they alternate CRI by CRI or resource by resource. -/
theorem even_first :
    evenBeforeOdd (subband .pmi1to2A) = true ∧ evenBeforeOdd (subband .pmiAll) = true ∧
      evenBeforeOdd subbandModeOne = true ∧ evenBeforeOdd subbandSubReports = true ∧
      evenBeforeOdd subbandMulti = false ∧ evenBeforeOdd (subbandModeTwo .pmi1) = false := by
  decide +kernel

end FiveGLean.TS38212.Csi.TwoPart
