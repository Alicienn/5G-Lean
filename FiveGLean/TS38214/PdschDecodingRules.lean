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
def tprocMu (tproc : Nat → Nat) (muPdcch muPdsch muUl : Nat) : Nat :=
  let a := if tproc muPdcch < tproc muPdsch then muPdsch else muPdcch
  if tproc a < tproc muUl then muUl else a

theorem tprocMu_max (t : Nat → Nat) (a b c : Nat) :
    t a ≤ t (tprocMu t a b c) ∧ t b ≤ t (tprocMu t a b c) ∧ t c ≤ t (tprocMu t a b c) := by
  unfold tprocMu
  dsimp only
  split <;> split <;> omega

/-- `T_proc,1` at subcarrier spacing configuration `μ`, with `N1` from Table 5.3-1 (capability 1)
or Table 5.3-2 (capability 2); `none` for a `μ` not in the table. -/
def pdschTprocAt (capability2 pos0 : Bool) (n10 : Nat) (fr1 : Bool) (d11 d2 d3 tExt mu : Nat) :
    Option Nat :=
  (if capability2 then pdschN1Cap2Half mu fr1 else (pdschN1Cap1 mu pos0 n10).map (2 * ·)).map
    fun n1Half => (n1Half + 2 * (d11 + d2 + d3)) * ((2048 + 144) * 64 / 2 ^ mu) / 2 + tExt

/-- The `T_proc,1` that applies: `N1` of the table of the processing capability, at the `μ` among
those of the PDCCH, the PDSCH and the uplink channel of the HARQ-ACK that gives the largest
`T_proc,1`. -/
@[req "REQ-38214-5.3-003"]
def pdschTprocLargest (capability2 pos0 : Bool) (n10 : Nat) (fr1 : Bool)
    (d11 d2 d3 tExt muPdcch muPdsch muUl : Nat) : Option Nat := do
  let t := pdschTprocAt capability2 pos0 n10 fr1 d11 d2 d3 tExt
  let a ← t muPdcch
  let b ← t muPdsch
  let c ← t muUl
  return max a (max b c)

/-- A PDSCH received earlier: symbols between its last symbol and the start of the later PDSCH,
allocated RBs, subcarrier spacing configuration, and whether it follows capability 1. -/
structure EarlierPdsch where
  symbolsBefore : Nat
  rbs : Nat
  mu : Nat
  capability1 : Bool
  deriving DecidableEq, Repr

/-- The PDSCHs whose decoding the UE may skip: when a PDSCH scheduled to follow capability 2 is
preceded, within 10 symbols, by a capability 1 PDSCH of more than 136 RBs at 30 kHz, those ending
within these 10 symbols. -/
@[req "REQ-38214-5.3-026"]
def skippablePdschs (laterFollowsCap2 : Bool) (earlier : List EarlierPdsch) : List EarlierPdsch :=
  let close := earlier.filter fun p => decide (p.symbolsBefore ≤ 10)
  if laterFollowsCap2 && close.any (fun p => decide (136 < p.rbs) && p.mu == 1 && p.capability1)
  then close else []

/-- The channel carrying the HARQ-ACK. -/
inductive HarqChannel where
  | multiplexed | pucch
  deriving DecidableEq, Repr

/-- A PUCCH resource overlapping another PUCCH or PUSCH resource is multiplexed
(TS 38.213 clause 9.2.5), otherwise the HARQ-ACK is sent on PUCCH. -/
@[req "REQ-38214-5.3-029"]
def harqChannel (overlaps : Bool) : HarqChannel := if overlaps then .multiplexed else .pucch

/-- A UE is not expected to be scheduled with a HARQ-ACK PUCCH for which an uplink switching gap
is triggered and whose first symbol starts earlier than `T_switch + T_proc,1` after the last symbol
of the scheduling PDCCH (times in `T_c`). -/
@[req "REQ-38214-5.3-030"]
def switchingGapOk (gapTriggered : Bool) (pdcchEnd pucchStart tSwitch tproc : Nat) : Bool :=
  !gapTriggered || decide (pdcchEnd + (tSwitch + tproc) ≤ pucchStart)

/-- With two transmission occasions in one slot, `d1,1` is that of the first one. -/
@[req "REQ-38214-5.3-033"]
def d11OfOccasions (d11 : List Nat) : Nat := d11.headD 0

/-- With two linked PDCCH candidates, the larger `d1,1` applies. -/
@[req "REQ-38214-5.3-034"]
def d11OfCandidates (first second : Nat) : Nat := max first second

/-! ### Tests -/

#guard widebandAllocationOk [4, 5, 6] && !widebandAllocationOk [4, 6]
#guard (skippablePdschs true [⟨3, 200, 1, true⟩, ⟨12, 50, 1, true⟩]).length == 1
#guard skippablePdschs true [⟨3, 100, 1, true⟩] == [] && skippablePdschs false [⟨3, 200, 1, true⟩] == []
#guard tprocMu (fun mu => 10 - mu) 2 0 1 == 0

end FiveGLean.TS38214.PdschDecodingRules
