/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 9: priority indexes, overlapping PUCCH and PUSCH, PUCCH-sSCell

The general part of clause 9:

* the priority index of a PUSCH or PUCCH and the order in which a UE resolves overlaps;
* cancellation and dropping of the smaller priority index, and the `T_proc,2` times with
  their `N_2` values;
* the UCI a PUSCH takes and the PUSCH chosen among several candidates;
* the slot offsets `K_cell,offset` / `K_UE,offset` and the PUCCH cell switching of a
  PUCCH-sSCell.

Times are symbol or slot indices.
-/

namespace FiveGLean.TS38213.Uci

/-! ### Priority index -/

/-- A transmission as far as its priority index goes. -/
inductive Source
  /-- PUSCH of a configured grant, with `phy-PriorityIndex` -/
  | configuredGrant (phyPriority : Option Nat)
  /-- HARQ-ACK PUCCH of an SPS PDSCH or SPS release, with `harq-CodebookID` -/
  | spsHarq (codebookId : Option Nat)
  /-- semi-persistent CSI PUSCH, with the priority field of the activating DCI format -/
  | spCsi (dciField : Option Nat)
  /-- any other PUSCH or PUCCH, with the priority indicator field of its DCI format -/
  | dci (field : Option Nat)
  deriving Repr, DecidableEq

/-- The priority index, 0 when none is provided. -/
@[req "REQ-38213-9-047" "REQ-38213-9-048" "REQ-38213-9-050" "REQ-38213-9-051"]
def priorityIndex : Source → Nat
  | .configuredGrant p => p.getD 0
  | .spsHarq c => c.getD 0
  | .spCsi f => f.getD 0
  | .dci f => f.getD 0

/-- A priority index is 0 or 1. -/
@[req "REQ-38213-9-046"]
def validPriority (p : Nat) : Bool := p == 0 || p == 1

/-- Every source of valid fields gives a valid priority index. -/
theorem priorityIndex_valid (s : Source)
    (h : ∀ v, (s = .configuredGrant (some v) ∨ s = .spsHarq (some v) ∨
      s = .spCsi (some v) ∨ s = .dci (some v)) → validPriority v = true) :
    validPriority (priorityIndex s) = true := by
  cases s with
  | configuredGrant p => cases p with
    | none => rfl
    | some v => exact h v (Or.inl rfl)
  | spsHarq p => cases p with
    | none => rfl
    | some v => exact h v (Or.inr (Or.inl rfl))
  | spCsi p => cases p with
    | none => rfl
    | some v => exact h v (Or.inr (Or.inr (Or.inl rfl)))
  | dci p => cases p with
    | none => rfl
    | some v => exact h v (Or.inr (Or.inr (Or.inr rfl)))

/-- A PUCCH or PUSCH takes the priority index of the UCI multiplexed in it. -/
@[req "REQ-38213-9-161"]
def channelPriority (ucis : List Nat) (own : Nat) : Nat := ucis.head?.getD own

/-- SPS activations: the first PUCCH or configured grant PUSCH after an activation is timed as
a response to a DCI format. -/
@[req "REQ-38213-9-035" "REQ-38213-9-036"]
def dciTimed (scheduledByDci firstAfterActivation : Bool) : Bool :=
  scheduledByDci || firstAfterActivation

/-- DCI formats that carry HARQ-ACK information without scheduling a PDSCH. -/
inductive NoPdschDci | spsRelease | scellDormancy | tciUpdate
  deriving Repr, DecidableEq

@[req "REQ-38213-9-060"]
def ackWithoutPdsch (release dormancyNoPdsch tciNoPdsch : Bool) : Option NoPdschDci :=
  if release then some .spsRelease
  else if dormancyNoPdsch then some .scellDormancy
  else if tciNoPdsch then some .tciUpdate
  else none

/-! ### Indexing detected DCI formats -/

/-- A detected DCI format: its monitoring occasion, scheduled cells and CORESET pool. -/
structure Dci where
  occasion : Nat
  cells : List Nat
  pool : Nat := 0
  deriving Repr, DecidableEq

/-- A DCI format with several scheduled cells counts as its smallest cell. -/
@[req "REQ-38213-9-032"]
def Dci.cell (d : Dci) : Nat := d.cells.min?.getD 0

/-- Order of indexing: monitoring occasion, then, with joint feedback, CORESET pool 0 before
pool 1, then scheduled cell. -/
@[req "REQ-38213-9-031" "REQ-38213-9-033"]
def dciLe (joint : Bool) (a b : Dci) : Bool :=
  let pa := if joint then a.pool else 0
  let pb := if joint then b.pool else 0
  decide (a.occasion < b.occasion) ||
    (a.occasion == b.occasion &&
      (decide (pa < pb) || (pa == pb && decide (a.cell ≤ b.cell))))

theorem dciLe_total (j : Bool) (a b : Dci) : dciLe j a b = true ∨ dciLe j b a = true := by
  simp only [dciLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

theorem dciLe_trans (j : Bool) (a b c : Dci) (hab : dciLe j a b = true)
    (hbc : dciLe j b c = true) : dciLe j a c = true := by
  simp only [dciLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    at hab hbc ⊢
  omega

/-- The indexed list of detected DCI formats; its last element is the last DCI format. -/
@[req "REQ-38213-9-030"]
def indexDcis (joint : Bool) (ds : List Dci) : List Dci := ds.mergeSort (dciLe joint)

theorem indexDcis_sorted (j : Bool) (ds : List Dci) :
    (indexDcis j ds).Pairwise (fun a b => dciLe j a b = true) := by
  unfold indexDcis
  exact List.pairwise_mergeSort (dciLe_trans j)
    (fun a b => by simpa using dciLe_total j a b) ds

theorem indexDcis_length (j : Bool) (ds : List Dci) : (indexDcis j ds).length = ds.length := by
  simp [indexDcis]

/-- `ackNackFeedbackMode = separate` with two CORESET pools keeps one codebook procedure per
pool. -/
@[req "REQ-38213-9-040" "REQ-38213-9-041"]
def codebookPools (separate : Bool) (ds : List Dci) : List (List Dci) :=
  if separate then [ds.filter (·.pool == 0), ds.filter (·.pool == 1)] else [ds]

/-! ### Overlapping transmissions -/

/-- The order in which overlaps of the same priority index are resolved: PUCCH repetitions,
PUCCHs without repetitions, then PUSCH with repeated PUCCH, then PUSCH with the other
PUCCHs. -/
inductive Step | pucchRepetitions | pucchs | puschRepeatedPucch | puschPucch
  deriving Repr, DecidableEq

@[req "REQ-38213-9-073" "REQ-38213-9-074" "REQ-38213-9-075" "REQ-38213-9-076"]
def samePrioritySteps : List Step := [.pucchRepetitions, .pucchs, .puschRepeatedPucch, .puschPucch]

/-- Different priority indexes with `uci-MuxWithDiffPrio`: first each priority alone, then the
PUCCHs of different priorities, then PUCCH and PUSCH of different priorities. -/
inductive DiffStep | samePriority | pucchPucch | pucchPusch
  deriving Repr, DecidableEq

@[req "REQ-38213-9-086" "REQ-38213-9-087" "REQ-38213-9-088" "REQ-38213-9-095"]
def diffPrioritySteps (muxDiffPrio : Bool) : List DiffStep :=
  if muxDiffPrio then [.samePriority, .pucchPucch, .pucchPusch] else [.samePriority]

/-- A UE that can transmit PUCCH and PUSCH on different cells simultaneously leaves the PUSCHs
out of the overlap resolution, and they need no timeline condition. -/
@[req "REQ-38213-9-079" "REQ-38213-9-081" "REQ-38213-9-083" "REQ-38213-9-085"]
def excludedFromResolution (simultaneousDiff simultaneousSame differentCell samePriority : Bool) :
    Bool :=
  differentCell && (if samePriority then simultaneousSame else simultaneousDiff)

/-- A PUCCH or PUSCH in a cell DRX non-active period is dropped, unless HARQ-ACK is multiplexed
in it (or, for PUSCH, a PDCCH scheduled it). -/
@[req "REQ-38213-9-077"]
def cellDrxDrops (nonActive carriesAck puschWithPdcch : Bool) : Bool :=
  nonActive && !carriesAck && !puschWithPdcch

/-- A PUSCH without UL-SCH overlapping a PUCCH with positive SR is not sent. -/
@[req "REQ-38213-9-164"]
def dropPuschWithoutUlSch (hasUlSch pucchPositiveSr : Bool) : Bool := !hasUlSch && pucchPositiveSr

/-- Smaller priority PUSCH overlapping a larger priority PUCCH with positive SR or with
repetitions is dropped before UCI is multiplexed. -/
@[req "REQ-38213-9-096" "REQ-38213-9-097"]
def dropLowPusch (pucchPositiveSr pucchRepeated overlap : Bool) : Bool :=
  overlap && (pucchPositiveSr || pucchRepeated)

/-- What a UE that multiplexes HARQ-ACK of different priorities keeps and drops. -/
structure Mixed where
  lowAck : Bool := false
  highAck : Bool := false
  highSr : Bool := false
  lowCsi : Bool := false
  lowSr : Bool := false
  deriving Repr, DecidableEq

/-- CSI and SR of the smaller priority are dropped; HARQ-ACK of both and SR of the larger
priority stay. -/
@[req "REQ-38213-9-104" "REQ-38213-9-105"]
def multiplexDiff (m : Mixed) : Mixed := { m with lowCsi := false, lowSr := false }

theorem multiplexDiff_keeps_ack (m : Mixed) :
    (multiplexDiff m).lowAck = m.lowAck ∧ (multiplexDiff m).highAck = m.highAck := ⟨rfl, rfl⟩

/-- A negative SR of the larger priority is dropped when its HARQ-ACK goes in a PUSCH of the
smaller priority. -/
@[req "REQ-38213-9-106"]
def dropNegativeSr (positive intoLowPusch : Bool) : Bool := !positive && intoLowPusch

/-- With CSI Part 1 and Part 2 of the larger priority in the PUSCH the smaller priority
HARQ-ACK is dropped; with CSI of the smaller priority its Part 2 is dropped. -/
@[req "REQ-38213-9-107" "REQ-38213-9-108" "REQ-38213-9-110"]
def puschDrops (highCsiTwoParts lowCsiTwoParts highAckPresent : Bool) : Bool × Bool :=
  (highCsiTwoParts, !highCsiTwoParts && lowCsiTwoParts && highAckPresent)

/-- A smaller priority HARQ-ACK is dropped when it would go in an `n1PUCCH-AN` resource of the
larger priority. -/
@[req "REQ-38213-9-109"]
def dropLowAckN1 (usesN1PucchAn : Bool) : Bool := usesN1PucchAn

/-- Without multiplexing of different priorities only the larger priority PUCCH or PUSCH is
sent. -/
@[req "REQ-38213-9-117" "REQ-38213-9-118"]
def keepHigher (txs : List (Nat × Nat)) : List (Nat × Nat) :=
  let top := (txs.map (·.1)).max?.getD 0
  txs.filter fun t => t.1 == top

theorem keepHigher_priority (txs : List (Nat × Nat)) (t : Nat × Nat) (h : t ∈ keepHigher txs) :
    t.1 = ((txs.map (·.1)).max?.getD 0) := by
  unfold keepHigher at h
  simpa using (List.mem_filter.1 h).2

/-- A repetition of the smaller priority is cancelled from its first symbol that overlaps the
larger priority transmission. -/
@[req "REQ-38213-9-121" "REQ-38213-9-122" "REQ-38213-9-147"]
def cancelledSymbols (low : List Nat) (highFirst highLast : Nat) : List Nat :=
  match low.find? fun s => decide (highFirst ≤ s) && decide (s ≤ highLast) with
  | some c => low.filter fun s => decide (c ≤ s)
  | none => []

/-- Every cancelled symbol is at or after the start of the larger priority transmission. -/
theorem cancelledSymbols_after (low : List Nat) (a b s : Nat) (h : s ∈ cancelledSymbols low a b) :
    a ≤ s := by
  unfold cancelledSymbols at h
  split at h
  · rename_i c hc
    have hp := List.find?_some hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have h2 := (List.mem_filter.1 h).2
    simp only [decide_eq_true_eq] at h2
    omega
  · cases h

/-- The larger priority transmission does not start before `T_proc,2` after its PDCCH. -/
@[req "REQ-38213-9-126" "REQ-38213-9-149"]
def highStartAllowed (pdcchLast highStart tProc2 : Nat) : Bool := decide (pdcchLast + tProc2 ≤ highStart)

/-- `N_2` of the `T_proc,2` of clause 9, in half symbols: with processing capability 2 for
`μ ≤ 2`, otherwise the capability 1 values. -/
@[req "REQ-38213-9-131" "REQ-38213-9-132" "REQ-38213-9-134" "REQ-38213-9-135"]
def n2Halves (cap2 : Bool) (mu : Nat) : Option Nat :=
  if cap2 then
    match mu with | 0 => some 10 | 1 => some 11 | 2 => some 22 | _ => none
  else
    match mu with
    | 0 => some 20 | 1 => some 24 | 2 => some 46 | 3 => some 72 | 5 => some 288 | 6 => some 576
    | _ => none

/-- Capability 2 is never slower than capability 1. -/
theorem n2Halves_cap2_faster (mu a b : Nat) (h2 : n2Halves true mu = some a)
    (h1 : n2Halves false mu = some b) : a ≤ b := by
  match mu, h2, h1 with
  | 0, h2, h1 => simp [n2Halves] at h2 h1; omega
  | 1, h2, h1 => simp [n2Halves] at h2 h1; omega
  | 2, h2, h1 => simp [n2Halves] at h2 h1; omega
  | _ + 3, h2, _ => simp [n2Halves] at h2

/-- `T_proc,2` uses the smallest SCS among the PDCCHs and the overlapping transmissions. -/
@[req "REQ-38213-9-129"]
def procMu (mus : List Nat) : Option Nat := mus.min?

/-- Without the DG/CG priority parameters a UE expects the larger priority to be on the DG or
CG as configured. -/
@[req "REQ-38213-9-145" "REQ-38213-9-146"]
def dgCgOverlapAllowed (prioLowDgHighCg prioHighDgLowCg : Bool) (dgPriority cgPriority : Nat) :
    Bool :=
  if dgPriority < cgPriority then prioLowDgHighCg
  else if cgPriority < dgPriority then prioHighDgLowCg
  else true

/-! ### UCI on PUSCH -/

/-- What of the UCI of an overlapping PUCCH moves to the PUSCH. -/
structure Uci where
  harqAck : Bool := false
  ueir : Bool := false
  csi : Bool := false
  deriving Repr, DecidableEq

/-- With aperiodic or semi-persistent CSI already in the PUSCH, only HARQ-ACK and UEIRI move;
otherwise CSI moves too. -/
@[req "REQ-38213-9-170" "REQ-38213-9-171" "REQ-38213-9-200"]
def toPusch (puschHasCsi : Bool) (u : Uci) : Uci :=
  { u with csi := u.csi && !puschHasCsi }

theorem toPusch_keeps_ack (b : Bool) (u : Uci) : (toPusch b u).harqAck = u.harqAck := rfl

/-- A Msg3 PUSCH takes no UCI. -/
@[req "REQ-38213-9-203"]
def takesUci (msg3 : Bool) : Bool := !msg3

/-- A candidate PUSCH for UCI multiplexing. -/
structure Candidate where
  cell : Nat
  start : Nat
  /-- scheduled by a DCI format (not a configured grant or semi-persistent CSI) -/
  dynamic : Bool := true
  aperiodicCsi : Bool := false
  pool : Nat := 0
  deriving Repr, DecidableEq

/-- With `sTx-2Panel` and separate feedback the candidates belong to the CORESET pool of the
HARQ-ACK PUCCH. -/
@[req "REQ-38213-9-205"]
def poolCandidates (separate : Bool) (pool : Nat) (cs : List Candidate) : List Candidate :=
  if separate then cs.filter (·.pool == pool) else cs

/-- Dynamically scheduled PUSCHs are preferred to configured ones. -/
@[req "REQ-38213-9-206"]
def preferDynamic (cs : List Candidate) : List Candidate :=
  if cs.any (·.dynamic) then cs.filter (·.dynamic) else cs

/-- The smaller serving cell index first, then the earlier PUSCH, then CORESET pool 0. -/
def candLe (a b : Candidate) : Bool :=
  decide (a.cell < b.cell) || (a.cell == b.cell &&
    (decide (a.start < b.start) || (a.start == b.start && decide (a.pool ≤ b.pool))))

/-- Without aperiodic CSI in any candidate: the smallest cell, the earliest PUSCH on it, and
among two starting together the one of CORESET pool 0. -/
@[req "REQ-38213-9-207" "REQ-38213-9-208" "REQ-38213-9-209"]
def choosePusch (cs : List Candidate) : Option Candidate := (cs.mergeSort candLe).head?

theorem choosePusch_mem (cs : List Candidate) (c : Candidate) (h : choosePusch cs = some c) :
    c ∈ cs := by
  unfold choosePusch at h
  exact List.mem_mergeSort.1 (List.mem_of_head? h)

/-- A PUSCH over several slots takes UCI only in the slots where a PUCCH would have been sent
without it. -/
@[req "REQ-38213-9-210" "REQ-38213-9-211"]
def uciSlots (puschSlots pucchSlots : List Nat) : List Nat :=
  puschSlots.filter (pucchSlots.contains ·)

theorem uciSlots_subset (p q : List Nat) (s : Nat) (h : s ∈ uciSlots p q) : s ∈ p ∧ s ∈ q := by
  unfold uciSlots at h
  rw [List.mem_filter] at h
  exact ⟨h.1, by simpa using h.2⟩

/-- HARQ-ACK with a configured grant PUSCH carrying CG-UCI: multiplexed with
`cg-UCI-Multiplexing`, otherwise the PUSCH is dropped when priorities are equal. -/
inductive CgOutcome | multiplex | dropPusch | other
  deriving Repr, DecidableEq

@[req "REQ-38213-9-215"]
def cgUciOutcome (cgUciMultiplexing samePriority : Bool) : CgOutcome :=
  if cgUciMultiplexing then .multiplex else if samePriority then .dropPusch else .other

/-- All PUSCHs overlapping a PUCCH in the slot are candidates. -/
@[req "REQ-38213-9-201"]
def candidateSet (overlapping : List Candidate) : List Candidate := overlapping

/-- UCI sent on PUCCHs in different slots of a smaller slot length is not combined in one
PUSCH slot. -/
@[req "REQ-38213-9-172"]
def samePuschSlotUci (mu1 mu2 : Nat) (pucchSlots : List Nat) : Bool :=
  decide (mu2 ≤ mu1) || decide (pucchSlots.eraseDups.length ≤ 1)

/-! ### Slot offsets -/

/-- With `K_cell,offset` or `K_UE,offset` a PUCCH or PUSCH slot `n + k` is moved by
`2^{μ − μ_Koffset} K_offset`. -/
@[req "REQ-38213-9-220" "REQ-38213-9-221"]
def shiftedSlot (n k mu muK : Nat) (kOffset : Option Nat) : Nat :=
  n + k + 2 ^ (mu - muK) * kOffset.getD 0

theorem shiftedSlot_no_offset (n k mu muK : Nat) : shiftedSlot n k mu muK none = n + k := by
  simp [shiftedSlot]

/-- The `K_UE,offset` in force is the one of the slot of the last PDCCH symbol, 0 for a PUCCH
or PUSCH scheduled with TC-RNTI. -/
@[req "REQ-38213-9-222" "REQ-38213-9-223"]
def ueOffset (tcRnti : Bool) (atPdcchEnd : Nat) : Nat := if tcRnti then 0 else atPdcchEnd

/-- A new `K_UE,offset` applies from the first slot after `k + 3 N_slot^{subframe,μ}`. -/
@[req "REQ-38213-9-224"]
def ueOffsetSlot (k nSlotSubframe : Nat) : Nat := k + 3 * nSlotSubframe + 1

/-! ### PUCCH-sSCell -/

/-- The cell of a PUCCH: the PCell (`false`) or the PUCCH-sSCell (`true`). -/
def PucchCell := Bool

/-- Bit `b` of `pucch-sSCellPattern` indicates the cell of each reference slot. -/
@[req "REQ-38213-9-228" "REQ-38213-9-229"]
def patternCell (pattern : List Bool) (slot : Nat) : Option Bool :=
  pattern[slot % pattern.length]?

/-- A UE transmits a PUCCH in a slot on a cell only when the pattern indicates that cell. -/
def pucchOnCell (pattern : List Bool) (slot : Nat) (sscell : Bool) : Bool :=
  patternCell pattern slot == some sscell

/-- A slot is assigned to exactly one of the two cells. -/
theorem pucchOnCell_exclusive (p : List Bool) (s : Nat) (h : p ≠ []) :
    pucchOnCell p s true ≠ pucchOnCell p s false := by
  unfold pucchOnCell patternCell
  have hl : s % p.length < p.length := Nat.mod_lt _ (List.length_pos_iff.2 h)
  rw [List.getElem?_eq_getElem hl]
  cases p[s % p.length] <;> decide

/-- The PUCCH-sSCell slot chosen when a PCell slot overlaps several. -/
@[req "REQ-38213-9-231"]
def firstOverlapping (slots : List Nat) : Option Nat := slots.min?

/-- The cell of a HARQ-ACK PUCCH: the PCell for SPS only, otherwise the PUCCH cell indicator
field of the DCI format when `pucch-sSCellDyn` is provided, else the PCell. -/
@[req "REQ-38213-9-232" "REQ-38213-9-233"]
def harqCell (dynProvided : Bool) (spsOnly : Bool) (indicator : Option Bool) : Bool :=
  if spsOnly then false else if dynProvided then indicator.getD false else false

theorem harqCell_sps (d : Bool) (i : Option Bool) : harqCell d true i = false := rfl

/-- The power of a PUCCH on the PUCCH-sSCell uses the `p0-PUCCH-Value`, path loss RS and
closed loop state `g_{b,0,c}(i,0)` configured for that cell. -/
@[req "REQ-38213-9-236" "REQ-38213-9-237" "REQ-38213-9-238"]
def sscellPowerParams {α : Type} (pcell sscell : α) (onSscell : Bool) : α :=
  if onSscell then sscell else pcell

end FiveGLean.TS38213.Uci
