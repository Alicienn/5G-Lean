/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Batteries.Data.List.Lemmas
import FiveGLean.Core.Spec
import FiveGLean.TS38213.Bwp

/-!
# TS 38.213 clauses 9.1.4 and 9.1.5: Type-3 HARQ-ACK codebook and HARQ-ACK retransmission

Clause 9.1.4 (one-shot feedback):

* enhanced Type-3 codebooks: the entry selected by `pdsch-HARQ-ACK-EnhType3Index`, the serving
  cells (`perCC`) and HARQ process numbers (`perHARQ`) it includes, the index from the MCS field
  when the DCI format has no enhanced Type 3 codebook indicator field;
* the bits of a HARQ process: per transport block the HARQ-ACK bits (one per CBG when CBG based
  one-shot feedback is configured, `N_CBG` repeated bits for SPS and for DCI formats without CBG),
  the NDI bit, spatial bundling by binary AND, NACK for HARQ-ACK information not obtained or
  already reported;
* a DCI format with a request and no scheduling (frequency domain resource assignment pattern).

Clause 9.1.5 (retransmission of a HARQ-ACK codebook): slot offset from the MCS field, priority,
CORESET pool association, appending the first codebook to the second and the deferred SPS
HARQ-ACK information, the earlier multi-slot PUCCH, number of bits for the PUCCH power.

The conditions and `else` values of the clause 9.1.4 pseudo-code, lost by the plain conversion
(AMB-3822), were compared with the rendered specification; fragments of the pseudo-code (`while`,
`end if`) are not linked.
-/

namespace FiveGLean.TS38213.HarqAckExtra

open FiveGLean.TS38213.Bwp (RaType allZero allOne)

/-! ### Enhanced Type-3 codebook (9.1.4) -/

/-- An entry of `pdsch-HARQ-ACK-EnhType3ToAddModList`: `perCC` (one bit per serving cell, MSB
first, ascending serving cell index) and `perHARQ` (per serving cell a bit string over the HARQ
process numbers, MSB first, ascending). -/
structure EnhType3Entry where
  perCC : List Bool
  perHARQ : List (List Bool)
  deriving Repr, DecidableEq

/-- The `pdsch-HARQ-ACK-EnhType3Index`: the value of the enhanced Type 3 codebook indicator field
and zero when the DCI format has no such field. -/
@[req "REQ-38213-9.1.4-005"]
def enhType3Index (field : Option Nat) : Nat := field.getD 0

/-- Indices of the entries of a bit string that are `1`, in ascending order. -/
def selectedIndices (mask : List Bool) : List Nat :=
  (List.range mask.length).filter fun i => mask.getD i false

/-- The serving cells included in the codebook: bit `1` of `perCC`. -/
@[req "REQ-38213-9.1.4-003"]
def selectedCells (e : EnhType3Entry) : List Nat := selectedIndices e.perCC

/-- The HARQ process numbers included for serving cell number `c` (position in the list of cells):
bit `1` of the bit string `perHARQ` of that cell. -/
@[req "REQ-38213-9.1.4-004"]
def selectedHarq (e : EnhType3Entry) (c : Nat) : List Nat :=
  selectedIndices (e.perHARQ.getD c [])

/-- The size of the set of indicated serving cells and of the set of indicated HARQ process numbers
of each indicated serving cell, from the entry selected by the index. -/
@[req "REQ-38213-9.1.4-002" "REQ-38213-9.1.4-078"]
def enhType3Sizes (entries : List EnhType3Entry) (idx : Nat) : Option (Nat × List Nat) :=
  (entries[idx]?).map fun e => ((selectedCells e).length, (selectedCells e).map (fun c => (selectedHarq e c).length))

/-- DCI formats that can trigger a Type-3 codebook. -/
inductive DciFmt
  | f1_1 | f1_2 | f1_3
  deriving Repr, DecidableEq

/-- Without the enhanced Type 3 codebook indicator field the index is the MCS field: of
transport block 1 for DCI format 1_1, the MCS field for DCI format 1_2, and the MCS field of
transport block 1 of the serving cell with the smallest index among the cells whose frequency domain
resource assignment is the special pattern for DCI format 1_3. Here `mcsOfCell` gives the MCS of
transport block 1 per cell index. -/
@[req "REQ-38213-9.1.4-079" "REQ-38213-9.1.4-080" "REQ-38213-9.1.4-081" "REQ-38213-9.1.4-082"]
def enhType3IndexFromMcs (fmt : DciFmt) (mcsTb1 : Nat) (specialCells : List Nat)
    (mcsOfCell : Nat → Nat) : Option Nat :=
  match fmt with
  | .f1_1 => some mcsTb1
  | .f1_2 => some mcsTb1
  | .f1_3 => (specialCells.min?).map mcsOfCell

/-! ### Parameters of the codebook (9.1.4) -/

/-- `N_HARQ,c`: `nrofHARQ-ProcessesForPDSCH` when provided, otherwise 8 (default of TS 38.331). -/
@[req "REQ-38213-9.1.4-007"]
def nHarqProcesses (provided : Option Nat) : Nat := provided.getD 8

/-- `N_TB,max`: the maximum `maxNrofCodeWordsScheduledByDCI` of the cell when spatial bundling is
not provided, or it is provided and NDI feedback is configured (`NDI_HARQ = 0`), or
`maxCodeBlockGroupsPerTransportBlock` is provided; otherwise 1. -/
@[req "REQ-38213-9.1.4-009"]
def nTbMax (maxCodeWords : Nat) (spatialBundling cbgConfigured ndiConfigured : Bool) : Nat :=
  if spatialBundling && !cbgConfigured && !ndiConfigured then 1 else maxCodeWords

/-- `N_CBG/TB`: the number of HARQ-ACK bits per transport block of clause 9.1.1 when
`maxCodeBlockGroupsPerTransportBlock` is provided and CBG based one-shot feedback is configured,
otherwise 1. -/
@[req "REQ-38213-9.1.4-010"]
def nCbgPerTb (maxCbgProvided cbgOneShot : Bool) (bitsPerTb : Nat) : Nat :=
  if maxCbgProvided && cbgOneShot then bitsPerTb else 1

/-- `N_NDI`: one NDI bit per transport block when NDI feedback is configured. -/
@[req "REQ-38213-9.1.4-012"]
def ndiBits (ndiConfigured : Bool) : Nat := if ndiConfigured then 1 else 0

/-- The UE does not expect different values of `maxCodeBlockGroupsPerTransportBlock` for different
priority indexes. -/
@[req "REQ-38213-9.1.4-011"]
def cbgConfigConsistent (maxCbgPerPriority : List Nat) : Bool :=
  match maxCbgPerPriority with
  | [] => true
  | x :: xs => xs.all (· == x)

/-! ### HARQ-ACK bits of a HARQ process (9.1.4) -/

/-- Parameters of the bits of one serving cell. -/
structure T3Params where
  /-- `N_TB,max` -/
  nTb : Nat
  /-- `N_CBG/TB` (1 when CBG based feedback is not configured) -/
  nCbg : Nat
  /-- NDI bit per transport block -/
  ndi : Bool
  /-- spatial bundling by binary AND of the two transport blocks -/
  bundling : Bool
  deriving Repr, DecidableEq

/-- What the UE holds for one HARQ process: whether feedback is enabled, the HARQ-ACK bits per
transport block (one bit per CBG), the NDI values, and whether the HARQ-ACK information was
already reported. An empty `acks` means no HARQ-ACK information was obtained. -/
structure HarqProc where
  enabled : Bool := true
  acks : List (List Bool) := []
  ndis : List Bool := []
  reported : Bool := false
  /-- The PDSCH is an SPS PDSCH or was scheduled by a DCI format that does not support CBG based
  receptions: its transport block carries a single HARQ-ACK bit, repeated `N_CBG` times. -/
  noCbgSupport : Bool := false
  deriving Repr, DecidableEq

/-- For an SPS PDSCH or a PDSCH scheduled by a DCI format without CBG support, when CBG based
one-shot feedback is configured, the HARQ-ACK bit of the transport block is repeated `N_CBG`
times. -/
@[req "REQ-38213-9.1.4-065"]
def repeatTbAck (nCbg : Nat) (bit : Bool) : List Bool := List.replicate nCbg bit

/-- The HARQ-ACK bits of transport block `t`, exactly `nCbg` bits (NACK for missing ones). For an
SPS PDSCH or a PDSCH of a DCI format without CBG support the HARQ-ACK bit of the transport block
(NACK if none) is repeated `N_CBG` times. -/
def tbAck (p : T3Params) (h : HarqProc) (t : Nat) : List Bool :=
  if h.noCbgSupport then repeatTbAck p.nCbg ((((h.acks[t]?).getD []).head?).getD false)
  else (((h.acks[t]?).getD []) ++ List.replicate p.nCbg false).take p.nCbg

/-- A spatially bundled HARQ-ACK bit: binary AND of the bits of the first and second transport
block; with one transport block the UE assumes ACK for the second one. -/
@[req "REQ-38213-9.1.4-053" "REQ-38213-9.1.4-054"]
def bundledAck (h : HarqProc) : Bool :=
  let b0 := (((h.acks[0]?).getD []).head?).getD false
  let b1 := match h.acks[1]? with
    | some l => (l.head?).getD false
    | none => true
  b0 && b1

/-- `HARQ-ACK` of the single transport block of a PDSCH with one transport block is associated
with the first transport block: the list of TB bits of a PDSCH with one TB is `[bits]`. -/
@[req "REQ-38213-9.1.4-064"]
def singleTbAssociation (bits : List Bool) : List (List Bool) := [bits]

def repeatBits (n : Nat) (f : Nat → List Bool) : List Bool := (List.range n).flatMap f

/-- The NDI bit of transport block `t` (zero when none was indicated). -/
def ndiOf (h : HarqProc) (t : Nat) : Bool := (h.ndis[t]?).getD false

/-- Bits of one HARQ process of a serving cell. With NDI: per transport block the HARQ-ACK bits
(NACK if there are none) followed by the NDI bit. Without NDI: HARQ-ACK information that was
obtained and not yet reported, NACK otherwise; per transport block, or, when bundled, the AND bit
once per `N_TB,max` (which is 1 unless CBG transmission is configured). Nothing for a process with
HARQ feedback disabled. -/
def procBits (p : T3Params) (h : HarqProc) : List Bool :=
  if !h.enabled then []
  else if p.ndi then
    repeatBits p.nTb fun t => tbAck p h t ++ [ndiOf h t]
  else
    let fresh := !h.acks.isEmpty && !h.reported
    if p.bundling && p.nCbg == 1 then
      repeatBits p.nTb fun _ => [if fresh then bundledAck h else false]
    else
      repeatBits p.nTb fun t => if fresh then tbAck p h t else List.replicate p.nCbg false

/-- Bits of a serving cell: its HARQ processes in ascending order. -/
def cellBits (p : T3Params) (procs : List HarqProc) : List Bool := procs.flatMap (procBits p)

/-- The Type-3 HARQ-ACK codebook: the serving cells in ascending order of serving cell index. -/
@[req "REQ-38213-9.1.4-001"]
def type3Codebook (cells : List (T3Params × List HarqProc)) : List Bool :=
  cells.flatMap fun c => cellBits c.1 c.2

/-- Keep the entries whose mask bit is `1` (used for `perCC` and `perHARQ`). -/
def selectByMask {α : Type} (mask : List Bool) (xs : List α) : List α :=
  (xs.zip mask).filterMap fun (x, m) => if m then some x else none

theorem repeatBits_length (n : Nat) (f : Nat → List Bool) (k : Nat) (hf : ∀ t, (f t).length = k) :
    (repeatBits n f).length = n * k := by
  unfold repeatBits
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf, Nat.succ_mul]

theorem tbAck_length (p : T3Params) (h : HarqProc) (t : Nat) : (tbAck p h t).length = p.nCbg := by
  unfold tbAck repeatTbAck
  split
  · simp
  · simp only [List.length_take, List.length_append, List.length_replicate]
    omega

/-- A HARQ process contributes `N_TB · (N_CBG + N_NDI)` bits (`N_TB` when bundled), or none when its
HARQ feedback is disabled. -/
theorem procBits_length (p : T3Params) (h : HarqProc) :
    (procBits p h).length =
      if !h.enabled then 0
      else if p.ndi then p.nTb * (p.nCbg + 1)
      else if p.bundling && p.nCbg == 1 then p.nTb else p.nTb * p.nCbg := by
  unfold procBits
  by_cases he : h.enabled = true
  · simp only [he, Bool.not_true, Bool.false_eq_true, ite_false]
    by_cases hn : p.ndi = true
    · simp only [hn, ite_true]
      rw [repeatBits_length _ _ (p.nCbg + 1)]
      intro t; simp [tbAck_length]
    · simp only [hn]
      by_cases hb : (p.bundling && p.nCbg == 1) = true
      · simp only [hb, ite_true, ite_false, Bool.false_eq_true]
        rw [repeatBits_length _ _ 1 (fun _ => rfl), Nat.mul_one]
      · simp only [hb, ite_false, Bool.false_eq_true]
        rw [repeatBits_length _ _ p.nCbg]
        intro t; split <;> simp [tbAck_length]
  · have : h.enabled = false := by simpa using he
    simp [this]

/-- A process with disabled HARQ feedback adds nothing to the codebook. -/
theorem procBits_disabled (p : T3Params) (h : HarqProc) (hd : h.enabled = false) :
    procBits p h = [] := by
  simp [procBits, hd]

/-- The codebook size is the sum of the sizes of its serving cells. -/
theorem type3Codebook_length (cells : List (T3Params × List HarqProc)) :
    (type3Codebook cells).length =
      (cells.map fun c => (cellBits c.1 c.2).length).sum := by
  unfold type3Codebook
  simp [List.length_flatMap]

/-- Without NDI, bundling or CBG a process whose HARQ-ACK information was not obtained (or was
already reported) contributes only NACKs. -/
theorem procBits_not_fresh (p : T3Params) (h : HarqProc) (he : h.enabled = true)
    (hn : p.ndi = false) (hb : p.bundling = false) (hr : h.reported = true) :
    ∀ b ∈ procBits p h, b = false := by
  intro b hb'
  simp only [procBits, he, hn, hb, hr, Bool.not_true, Bool.false_eq_true, ite_false, Bool.false_and] at hb'
  unfold repeatBits at hb'
  simp only [List.mem_flatMap, List.mem_range] at hb'
  obtain ⟨t, _, ht⟩ := hb'
  simp at ht
  exact ht.2

theorem selectedIndices_lt (mask : List Bool) (i : Nat) (h : i ∈ selectedIndices mask) :
    i < mask.length := by
  unfold selectedIndices at h
  simp only [List.mem_filter, List.mem_range] at h
  exact h.1

theorem selectByMask_length_le {α : Type} (mask : List Bool) (xs : List α) :
    (selectByMask mask xs).length ≤ xs.length := by
  unfold selectByMask
  refine Nat.le_trans (List.length_filterMap_le _ _) ?_
  rw [List.length_zip]
  exact Nat.min_le_left _ _

/-! ### Triggering a Type-3 report (9.1.4) -/

/-- One-shot request: when the DCI format has the One-shot HARQ-ACK request field `1`, only the
Type-3 codebook is multiplexed in the PUCCH or PUSCH of the slot. -/
@[req "REQ-38213-9.1.4-068"]
def multiplexedHarqAck (oneShotRequest : Bool) (other type3 : List Bool) : List Bool :=
  if oneShotRequest then type3 else other

/-- With enhanced Type-3 codebooks, the HARQ-ACK information of a Type-1 or Type-2 codebook in the
slot is associated with HARQ processes of the Type-3 codebook of that slot. -/
@[req "REQ-38213-9.1.4-069"]
def type12ProcessesInType3 (type12Procs type3Procs : List (Nat × Nat)) : Bool :=
  type12Procs.all (· ∈ type3Procs)

/-- A frequency domain resource assignment is the special pattern of a request without scheduling:
all zeros (type 0), all ones (type 1), all equal (dynamic switch). -/
@[req "REQ-38213-9.1.4-074" "REQ-38213-9.1.4-075" "REQ-38213-9.1.4-076"]
def fdraRequestPattern (ra : RaType) (block : List Bool) : Bool :=
  match ra with
  | .type0 => allZero block
  | .type1 => allOne block
  | .dynamicSwitch => allZero block || allOne block

/-- A DCI format with One-shot HARQ-ACK request `1` and a C-RNTI or MCS-C-RNTI CRC whose frequency
domain resource assignment is the special pattern for one or more serving cells requests a Type-3
report and schedules no PDSCH on those cells. Returns the cells without scheduling. -/
@[req "REQ-38213-9.1.4-071" "REQ-38213-9.1.4-072" "REQ-38213-9.1.4-077"]
def type3RequestOnlyCells (oneShot cOrMcsCRnti : Bool) (cells : List (Nat × RaType × List Bool)) :
    List Nat :=
  if oneShot && cOrMcsCRnti then
    (cells.filter fun c => fdraRequestPattern c.2.1 c.2.2).map (·.1)
  else []

/-- The UE is expected to provide the HARQ-ACK information not earlier than `n` symbols after the
last symbol of the PDCCH (`n` from clause 10.2, in symbols); here the check for a start symbol. -/
@[req "REQ-38213-9.1.4-083"]
def type3ResponseTimeOk (pdcchLastSymbol n startSymbol : Nat) : Bool :=
  pdcchLastSymbol + n ≤ startSymbol

/-- On a PUSCH the codebook is generated with `harq-ACK-SpatialBundlingPUSCH` in place of
`harq-ACK-SpatialBundlingPUCCH`. -/
@[req "REQ-38213-9.1.4-084"]
def spatialBundlingConfigured (onPusch pucchProvided puschProvided : Bool) : Bool :=
  if onPusch then puschProvided else pucchProvided

/-! ### Retransmission of a HARQ-ACK codebook (9.1.5) -/

/-- The retransmission slot `n + k` must be after the slot `m` of the original transmission. -/
@[req "REQ-38213-9.1.5-001"]
def retxSlotValid (origSlot dciSlot : Nat) (k : Int) : Bool :=
  decide ((origSlot : Int) < dciSlot + k)

/-- The offset `k`: one-to-one mapping in ascending order of the values `-7 .. 24` to the values
of the MCS field (`0 .. 31`). -/
@[req "REQ-38213-9.1.5-004"]
def retxOffset (mcsField : Nat) : Option Int :=
  if mcsField < 32 then some ((mcsField : Int) - 7) else none

/-- The MCS field that carries the offset: transport block 1 for DCI format 1_1, the MCS field for
DCI format 1_2. -/
@[req "REQ-38213-9.1.5-005" "REQ-38213-9.1.5-006"]
def retxOffsetFromDci (fmt : DciFmt) (mcsTb1 : Nat) : Option Int :=
  match fmt with
  | .f1_1 => retxOffset mcsTb1
  | .f1_2 => retxOffset mcsTb1
  | .f1_3 => none

/-- DCI format 1_3: the serving cell with the smallest index whose frequency domain resource
assignment block is the special pattern; its MCS field of transport block 1 gives the offset. -/
@[req "REQ-38213-9.1.5-007" "REQ-38213-9.1.5-008" "REQ-38213-9.1.5-009" "REQ-38213-9.1.5-010"]
def retxOffsetFormat13 (cells : List (Nat × RaType × List Bool)) (mcsOfCell : Nat → Nat) :
    Option Int :=
  ((cells.filter fun c => fdraRequestPattern c.2.1 c.2.2).map (·.1)).min?.bind
    fun c => retxOffset (mcsOfCell c)

/-- Priority of the first HARQ-ACK information: the priority indicator field value if present,
otherwise zero. -/
@[req "REQ-38213-9.1.5-011"]
def retxPriority (priorityField : Option Nat) : Nat := priorityField.getD 0

/-- `coresetPoolIndex`: not provided means pool 0. -/
@[req "REQ-38213-9.1.5-013"]
def poolIndex (provided : Option Nat) : Nat := provided.getD 0

/-- With `ackNackFeedbackMode = separate` the first HARQ-ACK codebook is associated with the
CORESET pool of the PDCCH that provided the DCI format. -/
@[req "REQ-38213-9.1.5-015" "REQ-38213-9.1.5-016"]
def codebookPool (separate : Bool) (pdcchPool : Nat) : Option Nat :=
  if separate then some pdcchPool else none

/-- Same priority: the first HARQ-ACK codebook is appended to the second. -/
@[req "REQ-38213-9.1.5-017"]
def appendFirstToSecond (first second : List Bool) : List Bool := second ++ first

/-- The total number of HARQ-ACK information bits. -/
@[req "REQ-38213-9.1.5-018"]
def totalHarqAckBits (first second : List Bool) : Nat := first.length + second.length

/-- Deferred SPS HARQ-ACK information (third) of the same priority is appended to the first
information; with a second codebook the order is second, first, third. -/
@[req "REQ-38213-9.1.5-019" "REQ-38213-9.1.5-020"]
def appendDeferred (first third : List Bool) (second : Option (List Bool)) : List Bool :=
  match second with
  | none => first ++ third
  | some s => s ++ first ++ third

/-- Two PUCCHs of the same priority with HARQ-ACK information over several slots overlap: the
UE multiplexes the information of the PUCCH that starts at the earlier slot. Returns `true` when
the first PUCCH is the one multiplexed. -/
@[req "REQ-38213-9.1.5-021" "REQ-38213-9.1.5-022" "REQ-38213-9.1.5-023"]
def firstPucchMultiplexed (startFirst startSecond : Nat) : Bool := startFirst < startSecond

/-- Number of HARQ-ACK information bits for the PUCCH transmission power: first, second and deferred
(third) HARQ-ACK information bits. -/
@[req "REQ-38213-9.1.5-024" "REQ-38213-9.1.5-025" "REQ-38213-9.1.5-026" "REQ-38213-9.1.5-027"]
def powerHarqAckBits (nFirst nSecond nThird : Nat) : Nat := nFirst + nSecond + nThird

theorem appendDeferred_length (f t : List Bool) (s : Option (List Bool)) :
    (appendDeferred f t s).length = f.length + t.length + (s.map List.length).getD 0 := by
  cases s <;> simp [appendDeferred]; omega

theorem appendFirstToSecond_length (f s : List Bool) :
    (appendFirstToSecond f s).length = totalHarqAckBits f s := by
  simp [appendFirstToSecond, totalHarqAckBits]; omega

/-- The offset `k` takes the values `-7` to `24`. -/
theorem retxOffset_range (m : Nat) (k : Int) (h : retxOffset m = some k) : -7 ≤ k ∧ k ≤ 24 := by
  unfold retxOffset at h
  split at h
  · simp at h; omega
  · simp at h

/-- The mapping is one-to-one and ascending. -/
theorem retxOffset_mono (a b : Nat) (ha : a < 32) (hb : b < 32) (h : a < b) :
    ∃ x y, retxOffset a = some x ∧ retxOffset b = some y ∧ x < y := by
  refine ⟨(a : Int) - 7, (b : Int) - 7, ?_, ?_, by omega⟩ <;> simp [retxOffset, ha, hb]

theorem firstPucchMultiplexed_antisymm (a b : Nat) :
    firstPucchMultiplexed a b = true → firstPucchMultiplexed b a = false := by
  simp [firstPucchMultiplexed]; omega

end FiveGLean.TS38213.HarqAckExtra
