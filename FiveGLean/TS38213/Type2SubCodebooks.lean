/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.HarqAck

/-!
# TS 38.213 clause 9.1.3.1: ordering, power control bit count and sub-codebooks

The order of the counter DAI, the number of HARQ-ACK bits used for PUCCH power control, and
the CBG, TBG and multi-PDSCH sub-codebooks. HARQ-ACK values are `true` for ACK.
-/

namespace FiveGLean.TS38213.Type2Sub

/-! ### Order of the counter DAI -/

/-- A {serving cell, PDCCH monitoring occasion} pair with the start time of its first
PDSCH. -/
structure Pair where
  pdschStart : Nat
  cell : Nat
  occasion : Nat
  deriving DecidableEq, Repr

/-- The counter DAI counts pairs in increasing PDSCH start time (same occasion and cell),
then cell index, then occasion index. -/
@[req "REQ-38213-9.1.3.1-010" "REQ-38213-9.1.3.1-011" "REQ-38213-9.1.3.1-012"]
def before (a b : Pair) : Bool :=
  decide (a.occasion < b.occasion ∨ (a.occasion = b.occasion ∧ (a.cell < b.cell ∨
    (a.cell = b.cell ∧ a.pdschStart < b.pdschStart))))

theorem before_irrefl (a : Pair) : before a a = false := by simp [before]

theorem before_total (a b : Pair) (h : a ≠ b) : before a b = true ∨ before b a = true := by
  cases a with
  | mk p c o =>
    cases b with
    | mk p' c' o' =>
      simp only [ne_eq, Pair.mk.injEq] at h
      simp only [before, decide_eq_true_eq]
      omega

/-- For DCI formats over several serving cells the smallest cell index replaces the cell
index, and the counter runs separately. -/
@[req "REQ-38213-9.1.3.1-013" "REQ-38213-9.1.3.1-015" "REQ-38213-9.1.3.1-016" "REQ-38213-9.1.3.1-008"]
def multiCellPair (pdschStart occasion : Nat) (cells : List Nat) : Option Pair :=
  cells.min?.map fun c => ⟨pdschStart, c, occasion⟩

/-- Monitoring occasions are the union over the serving cells, indexed by start time. -/
@[req "REQ-38213-9.1.3.1-005" "REQ-38213-9.1.3.1-006" "REQ-38213-9.1.3.1-007"]
def occasions (perCell : List (List Nat)) : List Nat :=
  (perCell.flatten.mergeSort (· ≤ ·)).eraseDups

/-- One value of the total DAI in an occasion. -/
@[req "REQ-38213-9.1.3.1-023"]
def totalDaiConsistent (values : List Nat) : Bool := values.eraseDups.length ≤ 1

/-- All counter DAI fields of one codebook have the same width. -/
@[req "REQ-38213-9.1.3.1-024"]
def widthsConsistent (widths : List Nat) : Bool := widths.eraseDups.length ≤ 1

/-! ### Number of HARQ-ACK bits for PUCCH power control -/

/-- `n_HARQ-ACK = ((V_last - Σ U_DAI,c) mod T_D) N_TB,max + Σ N_received`: the DCI formats
missed after the last detected one count as `N_TB,max` bits each. -/
@[req "REQ-38213-9.1.3.1-096" "REQ-38213-9.1.3.1-111" "REQ-38213-9.1.3.1-115"]
def nHarq (tD nTbMax vLast : Nat) (u received : List Nat) : Nat :=
  (((vLast : Int) - (u.sum : Nat)) % (tD : Int)).toNat * nTbMax + received.sum

/-- With no missed DCI format (`V_last` congruent to the number detected) the count is the
number of received bits. -/
theorem nHarq_complete (tD nTb vLast : Nat) (u r : List Nat)
    (h : (vLast : Int) % tD = (u.sum : Int) % tD) : nHarq tD nTb vLast u r = r.sum := by
  have h0 : ((vLast : Int) - (u.sum : Nat)) % (tD : Int) = 0 := by
    rw [Int.sub_emod, h, Int.sub_self]; rfl
  unfold nHarq
  rw [h0]
  simp

/-- `T_D` is `2^bits` of the counter DAI field, `N_TB,max` is 2 only for two transport
blocks without spatial bundling. -/
@[req "REQ-38213-9.1.3.1-103" "REQ-38213-9.1.3.1-112" "REQ-38213-9.1.3.1-104" "REQ-38213-9.1.3.1-113"]
def parameters (daiBits : Nat) (twoCodewords bundling : Bool) : Nat × Nat :=
  (2 ^ daiBits, if twoCodewords && !bundling then 2 else 1)

/-- `V_last`: with one cell the counter DAI of the last DCI; with several cells the total DAI
of the last occasion with a detected DCI, else the counter DAI of the last DCI; zero without
any DCI. -/
@[req "REQ-38213-9.1.3.1-105" "REQ-38213-9.1.3.1-108" "REQ-38213-9.1.3.1-109" "REQ-38213-9.1.3.1-110"]
def vLast (cells : Nat) (lastCounter lastTotal : Option Nat) : Nat :=
  if cells = 1 then lastCounter.getD 0 else (lastTotal.or lastCounter).getD 0

/-- An ACK is reported for a DCI format that has HARQ-ACK information without scheduling a
PDSCH and does not trigger a Type-3 report. -/
@[req "REQ-38213-9.1.3.1-085" "REQ-38213-9.1.3.1-117"]
def noPdschBits (count : Nat) : List Bool := List.replicate count true

/-! ### CBG, TBG and multi-PDSCH sub-codebooks -/

/-- NACK padding up to `width` bits. -/
def pad (width : Nat) (bits : List Bool) : List Bool :=
  bits ++ List.replicate (width - bits.length) false

theorem pad_length (w : Nat) (b : List Bool) : (pad w b).length = max w b.length := by
  simp [pad]; omega

/-- A serving cell's CBG bits are padded with NACK up to the maximum over cells. -/
@[req "REQ-38213-9.1.3.1-130" "REQ-38213-9.1.3.1-131"]
def cbgCellBits (maxBits : Nat) (cbgs : List Bool) : List Bool := pad maxBits cbgs

/-- The second sub-codebook (CBG or TBG based) follows the first one (TB based). -/
@[req "REQ-38213-9.1.3.1-134" "REQ-38213-9.1.3.1-175" "REQ-38213-9.1.3.1-194"]
def appendSub (first second : List Bool) : List Bool := first ++ second

/-- The cells split into a TB group and a CBG (or TBG) group: the first sub-codebook also
carries SPS, DCI without PDSCH and TCI state updates. -/
@[req "REQ-38213-9.1.3.1-120" "REQ-38213-9.1.3.1-121" "REQ-38213-9.1.3.1-123" "REQ-38213-9.1.3.1-128"]
def splitCells (cells : List Nat) (cbg : Nat → Bool) : List Nat × List Nat :=
  (cells.filter fun c => !cbg c, cells.filter cbg)

theorem splitCells_count (cells : List Nat) (cbg : Nat → Bool) :
    (splitCells cells cbg).1.length + (splitCells cells cbg).2.length = cells.length := by
  simp only [splitCells]
  induction cells with
  | nil => rfl
  | cons a t ih => cases h : cbg a <;> simp [h] <;> omega

/-- Bit of a group of PDSCHs (TBG or reception group): NACK when all of them overlap with
uplink symbols, else the AND over those that do not. -/
@[req "REQ-38213-9.1.3.1-145" "REQ-38213-9.1.3.1-146" "REQ-38213-9.1.3.1-149" "REQ-38213-9.1.3.1-150"]
def groupBit (pdschs : List (Bool × Bool)) : Bool :=
  let usable := pdschs.filter fun p => !p.1
  !usable.isEmpty && usable.all (·.2)

theorem groupBit_all_overlap (l : List (Bool × Bool)) (h : ∀ p ∈ l, p.1 = true) :
    groupBit l = false := by
  have h0 : (l.filter fun p => !p.1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp [h p hp]
  simp [groupBit, h0]

/-- Without bundling groups, one bit per PDSCH, NACK when it overlaps uplink symbols, padded
with NACK to the maximum number of PDSCHs. -/
@[req "REQ-38213-9.1.3.1-152" "REQ-38213-9.1.3.1-153" "REQ-38213-9.1.3.1-156" "REQ-38213-9.1.3.1-157"]
def multiPdschBits (maxPdsch : Nat) (pdschs : List (Bool × Bool)) : List Bool :=
  pad maxPdsch (pdschs.map fun p => !p.1 && p.2)

/-- Every codebook block of a serving cell has the maximum size. -/
@[req "REQ-38213-9.1.3.1-154" "REQ-38213-9.1.3.1-158"]
theorem multiPdschBits_length (m : Nat) (p : List (Bool × Bool)) (h : p.length ≤ m) :
    (multiPdschBits m p).length = m := by
  simp [multiPdschBits, pad_length, Nat.max_eq_left h]

/-- TBG cells are padded to the largest TBG or PDSCH count. -/
@[req "REQ-38213-9.1.3.1-171" "REQ-38213-9.1.3.1-172"]
def tbgCellBits (maxBits : Nat) (bits : List Bool) : List Bool := pad maxBits bits

/-- TBG generation covers the TBs in ascending order; the number of bits per group is the
configured maximum of groups. -/
@[req "REQ-38213-9.1.3.1-144" "REQ-38213-9.1.3.1-148"]
def groupBits (maxGroups : Nat) (groups : List (List (Bool × Bool))) : List Bool :=
  pad maxGroups (groups.map groupBit)

/-- The counter and total DAI apply separately to each sub-codebook. -/
@[req "REQ-38213-9.1.3.1-133" "REQ-38213-9.1.3.1-174"]
def perSubcodebook {α : Type} (dcis : List (Bool × α)) (second : Bool) : List α :=
  (dcis.filter (·.1 == second)).map (·.2)

/-- The CBG sub-codebook counts like the TB one, with `N_HARQ-ACK,max^CBG/TB` bits per missed
DCI format. -/
@[req "REQ-38213-9.1.3.1-136"]
def nHarqCbg (tD maxCbg vLast : Nat) (u received : List Nat) : Nat :=
  nHarq tD maxCbg vLast u received

/-- `n_HARQ-ACK` with two sub-codebooks is the sum over them. -/
@[req "REQ-38213-9.1.3.1-135"]
def nHarqTwo (tb cbg : Nat) : Nat := tb + cbg

end FiveGLean.TS38213.Type2Sub
