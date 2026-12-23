/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.PuschTbs
import FiveGLean.TS38214.SpsCg

/-!
# TS 38.214 clauses 5.1.2.3, 5.1.7.2 and 5.3: PDSCH layers, CBGs and processing time

Allocation limits with wideband precoding and repeated transmission occasions, the code
block group fields of DCI format 1_1, and the processing time rules that are not part of
`T_proc,1` itself.
-/

namespace FiveGLean.TS38214.PdschDecodingRules

/-! ### Precoding and layers -/

/-- With `wideband` precoding granularity the allocated PRBs (in increasing order) are
contiguous. -/
@[req "REQ-38214-5.1.2.3-005"]
def widebandAllocationOk (prbs : List Nat) : Bool :=
  prbs == List.range' (prbs.headD 0) prbs.length

theorem widebandAllocationOk_range (s n : Nat) :
    widebandAllocationOk (List.range' s n) = true := by
  cases n <;> simp [widebandAllocationOk, List.range'_succ]

/-- At most two layers per PDSCH transmission occasion. -/
@[req "REQ-38214-5.1.2.3-026"]
def occasionLayersOk (layers : List Nat) : Bool := layers.all (· ≤ 2)

/-! ### Code block group fields of DCI format 1_1 -/

/-- The CBGTI field has `N_TB · N` bits, `N_TB` being `maxNrofCodeWordsScheduledByDCI`. -/
@[req "REQ-38214-5.1.7.2-002"]
def pdschCbgtiLength (nTb n : Nat) : Nat := nTb * n

/-- With two transport blocks the field is as long as the two-TB field of DCI 0_1. -/
theorem pdschCbgtiLength_two (n : Nat) : pdschCbgtiLength 2 n = cbgtiLength n true := rfl

/-- The soft bits kept for a CBG: with `CBGFI = 0` the earlier instances of a
retransmitted CBG are discarded as possibly corrupted, with `CBGFI = 1` they are combined
with the new one. -/
@[req "REQ-38214-5.1.7.2-009"]
def softBuffer {α : Type} (combinable : Bool) (earlier : List α) (new : α) : List α :=
  if combinable then earlier ++ [new] else [new]

/-- The new instance is always kept. -/
theorem mem_softBuffer {α : Type} (c : Bool) (e : List α) (x : α) : x ∈ softBuffer c e x := by
  cases c <;> simp [softBuffer]

/-! ### Processing time -/

/-- `T_proc,1` of a PDSCH with disabled HARQ-ACK feedback: there is no `d3` and no uplink
switching gap. -/
@[req "REQ-38214-5.3-002"]
def tproc1NoHarq (n1 d11 d2 mu tExt : Nat) : Nat := pdschTproc1 n1 d11 d2 0 mu tExt 0

/-- The subcarrier spacing for `N1` among PDCCH, PDSCH and uplink: the one giving the
largest `T_proc,1`. -/
@[req "REQ-38214-5.3-003"]
def tprocMu (tproc : Nat → Nat) (muPdcch muPdsch muUl : Nat) : Nat :=
  let a := if tproc muPdcch < tproc muPdsch then muPdsch else muPdcch
  if tproc a < tproc muUl then muUl else a

theorem tprocMu_max (t : Nat → Nat) (a b c : Nat) :
    t a ≤ t (tprocMu t a b c) ∧ t b ≤ t (tprocMu t a b c) ∧ t c ≤ t (tprocMu t a b c) := by
  unfold tprocMu
  dsimp only
  split <;> split <;> omega

/-- A UE may skip decoding PDSCHs that end within 10 symbols before a capability 2 PDSCH
if one of them has more than 136 RBs at 30 kHz and follows capability 1. Each entry is
`(symbolsBefore, rbs, mu, capability1)`. -/
@[req "REQ-38214-5.3-026"]
def maySkipDecoding (earlier : List (Nat × Nat × Nat × Bool)) : Bool :=
  earlier.any fun p => decide (p.1 ≤ 10 ∧ 136 < p.2.1) && p.2.2.1 == 1 && p.2.2.2

/-- The channel carrying the HARQ-ACK. -/
inductive HarqChannel where
  | multiplexed | pucch
  deriving DecidableEq, Repr

/-- A PUCCH resource overlapping another PUCCH or PUSCH resource is multiplexed
(TS 38.213 clause 9.2.5), otherwise the HARQ-ACK is sent on PUCCH. -/
@[req "REQ-38214-5.3-029"]
def harqChannel (overlaps : Bool) : HarqChannel := if overlaps then .multiplexed else .pucch

/-- With an uplink switching gap the PUCCH starts no earlier than `T_switch + T_proc,1`
after the end of the PDSCH (times in `T_c`). -/
@[req "REQ-38214-5.3-030"]
def switchingGapOk (pdschEnd pucchStart tSwitch tproc : Nat) : Bool :=
  pdschEnd + (tSwitch + tproc) ≤ pucchStart

/-- The switching gap only tightens the HARQ-ACK timing. -/
theorem switchingGapOk_valid (e p s t : Nat) (h : switchingGapOk e p s t = true) :
    harqAckValid e p t = true := by
  simp only [switchingGapOk, harqAckValid, decide_eq_true_eq] at h ⊢
  omega

/-- With two transmission occasions in one slot, `d1,1` is that of the first one. -/
@[req "REQ-38214-5.3-033"]
def d11OfOccasions (d11 : List Nat) : Nat := d11.headD 0

/-- With two linked PDCCH candidates, the larger `d1,1` applies. -/
@[req "REQ-38214-5.3-034"]
def d11OfCandidates (first second : Nat) : Nat := max first second

/-! ### Tests -/

#guard widebandAllocationOk [4, 5, 6] && !widebandAllocationOk [4, 6]
#guard maySkipDecoding [(3, 200, 1, true)] && !maySkipDecoding [(3, 100, 1, true)]
#guard tprocMu (fun mu => 10 - mu) 2 0 1 == 0

end FiveGLean.TS38214.PdschDecodingRules
