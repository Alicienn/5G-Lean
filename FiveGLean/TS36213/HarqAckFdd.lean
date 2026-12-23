/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.Common
import Mathlib.Tactic.SplitIfs

/-!
# TS 36.213 clauses 7.3 and 7.3.1: HARQ-ACK reporting, FDD

The DAI-based HARQ-ACK codebook of the pseudo-code of clause 7.3.1, with the theorem that it
keeps every bit in its place when at most three consecutive downlink assignments are missed,
the resources used when HARQ-ACK and SR coincide, when HARQ-ACK is sent on PUSCH, multi-TB
bundling and the HARQ-ACK delay of BL/CE UEs.
-/

namespace FiveGLean.TS36213.HarqAck

/-! ### The DAI codebook (Table 7.3.1-1 and the pseudo-code) -/

/-- Table 7.3.1-1: the value of the counter or total DAI of the two bits (MSB, LSB). -/
@[req "REQ-36213-7.3.1-011"]
def daiValue (msb lsb : Bool) : Nat := 2 * msb.toNat + lsb.toNat + 1

/-- The DAI value of `n ≥ 1` PDSCH transmissions: `n` modulo 4, with 4 for multiples of 4. -/
def daiOf (n : Nat) : Nat := (n - 1) % 4 + 1

/-- The DAI field reads back every number of Table 7.3.1-1. -/
theorem daiOf_daiValue (msb lsb : Bool) (k : Nat) :
    daiOf (4 * k + daiValue msb lsb) = daiValue msb lsb := by
  cases msb <;> cases lsb <;> simp [daiOf, daiValue]

/-- The state of the pseudo-code: the last counter DAI `V_temp` and the number `j` of
completed groups of four. -/
structure CodebookState where
  vTemp : Nat
  j : Nat
deriving DecidableEq, Repr

/-- One detected PDSCH or SPS release, with its counter DAI if the DCI carries one (else
`V_temp mod 4 + 1`): the new state and the position of its bit (or bit pair, at twice the
position, when spatial bundling is off). -/
def codebookStep (s : CodebookState) (dai : Option Nat) : CodebookState × Nat :=
  let v := dai.getD (s.vTemp % 4 + 1)
  let j := if v ≤ s.vTemp then s.j + 1 else s.j
  (⟨v, j⟩, 4 * j + v - 1)

/-- The positions of the bits of the detected transmissions, in the order of the pseudo-code
(serving cells, then subframes, slots or subslots), and the final state. -/
def codebookRun (s : CodebookState) : List (Option Nat) → CodebookState × List Nat
  | [] => (s, [])
  | d :: ds =>
    let (s', p) := codebookStep s d
    let (s'', ps) := codebookRun s' ds
    (s'', p :: ps)

/-- The codebook size `O^ACK` for one bit per transmission: `4 j + V_T`, after one more group
when the total DAI is below the last counter DAI. -/
def codebookSize (s : CodebookState) (vTotal : Nat) : Nat :=
  4 * (if vTotal < s.vTemp then s.j + 1 else s.j) + vTotal

/-- The state after the transmission of index `k` (0 based) has been detected. -/
def stateAt (k : Nat) : CodebookState := ⟨k % 4 + 1, k / 4⟩

/-- Detecting transmission `k` after `k0`, with at most three missed in between, gives it
position `k`. -/
theorem codebookStep_stateAt (k0 k : Nat) (h : k0 < k) (h' : k ≤ k0 + 4) :
    codebookStep (stateAt k0) (some (k % 4 + 1)) = (stateAt k, k) := by
  unfold codebookStep stateAt
  simp only [Option.getD_some]
  have h1 := Nat.div_add_mod k 4
  have h2 := Nat.div_add_mod k0 4
  have h3 := Nat.mod_lt k (show 4 > 0 by omega)
  have h4 := Nat.mod_lt k0 (show 4 > 0 by omega)
  split <;> simp only [Prod.mk.injEq, CodebookState.mk.injEq, true_and] <;>
    refine ⟨?_, ?_⟩ <;> omega

/-- The first detected transmission, at most the fourth, gets its own position. -/
theorem codebookStep_first (k : Nat) (h : k < 4) :
    codebookStep ⟨0, 0⟩ (some (k % 4 + 1)) = (stateAt k, k) := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with h | h | h | h <;> subst h <;> rfl

/-- Indices of the detected transmissions, each at most four after the previous one. -/
def NoFourMissed : Nat → List Nat → Prop
  | _, [] => True
  | prev, k :: ks => prev < k ∧ k ≤ prev + 4 ∧ NoFourMissed k ks

/-- After a detected `k0`, every later detected transmission lands at its own position. -/
theorem codebookRun_stateAt (k0 : Nat) (ks : List Nat) (h : NoFourMissed k0 ks) :
    codebookRun (stateAt k0) (ks.map fun k => some (k % 4 + 1))
      = (stateAt ((k0 :: ks).getLast (by simp)), ks) := by
  induction ks generalizing k0 with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨h1, h2, h3⟩ := h
    simp [codebookRun, codebookStep_stateAt k0 k h1 h2, ih k h3, List.getLast_cons]

/-- Main property of the DAI codebook: if the eNB counts transmissions `0, 1, …, n - 1` and
the UE misses at most three in a row, also at the start and the end, then every detected bit is
at the position of its transmission and the codebook has exactly `n` bits. -/
@[req "REQ-36213-7.3.1-013"]
theorem codebook_aligned (k0 : Nat) (ks : List Nat) (n : Nat) (h0 : k0 < 4)
    (h : NoFourMissed k0 ks) (hl : (k0 :: ks).getLast (by simp) < n)
    (hn : n ≤ (k0 :: ks).getLast (by simp) + 4) :
    (codebookRun ⟨0, 0⟩ ((k0 :: ks).map fun k => some (k % 4 + 1))).2 = k0 :: ks ∧
      codebookSize (codebookRun ⟨0, 0⟩ ((k0 :: ks).map fun k => some (k % 4 + 1))).1 (daiOf n)
        = n := by
  have run : codebookRun ⟨0, 0⟩ ((k0 :: ks).map fun k => some (k % 4 + 1))
      = (stateAt ((k0 :: ks).getLast (by simp)), k0 :: ks) := by
    simp [codebookRun, codebookStep_first k0 h0, codebookRun_stateAt k0 ks h]
  rw [run]
  refine ⟨rfl, ?_⟩
  generalize (k0 :: ks).getLast (by simp) = m at hl hn
  unfold codebookSize stateAt daiOf
  simp only
  have h1 := Nat.div_add_mod m 4
  have h2 := Nat.div_add_mod (n - 1) 4
  have h3 := Nat.mod_lt m (show 4 > 0 by omega)
  have h4 := Nat.mod_lt (n - 1) (show 4 > 0 by omega)
  split <;> omega

/-- Four missed assignments in a row are not detected: transmission 4 is taken for
transmission 0 and the codebook loses four bits. -/
theorem codebook_four_missed :
    (codebookRun ⟨0, 0⟩ [some (4 % 4 + 1)]).2 = [0] ∧
      codebookSize (codebookRun ⟨0, 0⟩ [some (4 % 4 + 1)]).1 (daiOf 5) = 1 := by decide

/-- A DCI without a counter DAI is counted as the next one. -/
theorem codebookStep_noDai (k : Nat) : codebookStep (stateAt k) none
    = (stateAt (k + 1), k + 1) := by
  unfold codebookStep stateAt
  simp only [Option.getD_none]
  have h1 := Nat.div_add_mod k 4
  have h2 := Nat.div_add_mod (k + 1) 4
  have h3 := Nat.mod_lt k (show 4 > 0 by omega)
  have h4 := Nat.mod_lt (k + 1) (show 4 > 0 by omega)
  split <;> simp only [Prod.mk.injEq, CodebookState.mk.injEq] <;>
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

/-- The bits of one serving cell: with spatial bundling the AND of both codewords, else both,
and a NACK if nothing was detected. -/
def cellBits (bundled : Bool) (acks : List Bool) : List Bool :=
  if acks.isEmpty then [false] else if bundled then [acks.all id] else acks

/-- With bundling a cell always gives one bit, which is an ACK only if every detected
codeword was. -/
theorem cellBits_bundled (acks : List Bool) : (cellBits true acks).length = 1 ∧
    ((cellBits true acks) = [true] → ∀ a ∈ acks, a = true) := by
  cases acks <;> simp [cellBits]

/-- The codebook on PUSCH is that of PUCCH formats 3, 4 and 5 with
`spatialBundlingPUSCH` in place of `spatialBundlingPUCCH`. -/
@[req "REQ-36213-7.3.1-014"]
def codebookBundling (onPusch pucchBundling puschBundling : Bool) : Bool :=
  if onPusch then puschBundling else pucchBundling

/-- All DCIs of a subframe, slot or subslot carry the same total DAI. -/
@[req "REQ-36213-7.3.1-012"]
def sameTotalDai (totals : List Nat) : Bool := totals.all fun t => totals.head? == some t

/-- A consistent set of DCIs has one total DAI. -/
theorem sameTotalDai_eq (totals : List Nat) (h : sameTotalDai totals = true) (a b : Nat)
    (ha : a ∈ totals) (hb : b ∈ totals) : a = b := by
  simp only [sameTotalDai, List.all_eq_true, beq_iff_eq] at h
  have := (h a ha).symm.trans (h b hb)
  simpa using this

/-- With `codebooksizeDetermination = cc` the codebook is determined by the channel coding
specification: on PUCCH formats 4 and 5 in clauses 5.2.3.1 and 5.2.3.1A of TS 36.212, on PUSCH
in clause 5.2.2.6. -/
@[req "REQ-36213-7.3.1-015" "REQ-36213-7.3.1-016"]
def ccCodebookClause (onPusch slot : Bool) : String :=
  if onPusch then "5.2.2.6" else if slot then "5.2.3.1A" else "5.2.3.1"

/-! ### HARQ-ACK with SR on PUCCH (clause 7.3.1) -/

/-- The resource carrying HARQ-ACK when SR coincides. -/
inductive AckResource where
  | ackResource
  | srResource (index : Nat)
deriving DecidableEq, Repr

/-- Subframe or slot PUCCH format 1a/1b: the HARQ-ACK resource for a negative SR, the SR
resource for a positive one. -/
@[req "REQ-36213-7.3.1-001"]
def resourceWithSr (positiveSr : Bool) : AckResource :=
  if positiveSr then .srResource 0 else .ackResource

/-- Subslot format 1a/1b (Tables 7.3.1-0A and 7.3.1-0B): for a positive SR the bits select one
of the SR resources, counted from 0; `second = none` for format 1a. -/
def subslotResource (positiveSr : Bool) (first : Bool) (second : Option Bool) : AckResource :=
  if positiveSr then .srResource (first.toNat + 2 * (second.getD false).toNat)
  else .ackResource

/-- Table 7.3.1-0A: with a positive SR, NACK uses the first SR resource and ACK the second. -/
@[req "REQ-36213-7.3.1-002"]
theorem subslotResource_1a (a : Bool) :
    subslotResource true a none = .srResource a.toNat ∧
      subslotResource false a none = .ackResource := by
  cases a <;> exact ⟨rfl, rfl⟩

/-- Table 7.3.1-0B: with a positive SR, the eNB recovers both bits from the resource used. -/
@[req "REQ-36213-7.3.1-003"]
theorem subslotResource_1b_injective (a b c d : Bool)
    (h : subslotResource true a (some b) = subslotResource true c (some d)) :
    a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> revert h <;> decide

/-- Format 1b with channel selection and a positive SR: one bit per serving cell on the SR
resource, a bundled bit for two transport blocks and NACK if nothing was detected. -/
@[req "REQ-36213-7.3.1-004"]
def channelSelectionSrBits (detected : Nat → List Bool) (cells : Nat) : List Bool :=
  (List.range cells).flatMap fun c => cellBits true (detected c)

/-- One bit per cell. -/
theorem channelSelectionSrBits_length (d : Nat → List Bool) (n : Nat) :
    (channelSelectionSrBits d n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : channelSelectionSrBits d (n + 1)
        = channelSelectionSrBits d n ++ cellBits true (d n) := by
      simp [channelSelectionSrBits, List.range_succ, List.flatMap_append]
    rw [e, List.length_append, ih, (cellBits_bundled (d n)).1]

/-- A cell with no PDSCH and no SPS release gives NACK. -/
@[req "REQ-36213-7.3.1-005"]
theorem cellBits_nothing (b : Bool) : cellBits b [] = [false] := rfl

/-- How SR goes with a format 3, 4 or 5 HARQ-ACK: multiplexed on the HARQ-ACK resource, except
when all acknowledged transmissions are on the primary cell, where format 1a/1b rules apply. -/
@[req "REQ-36213-7.3.1-006"]
def srWithFormat345 (primaryOnly : Bool) : AckResource ⊕ Unit :=
  if primaryOnly then .inl (resourceWithSr true) else .inr ()

/-- With only a positive SR, format 1 on the SR resource; for slot and subslot PUCCH the first
configured one. -/
@[req "REQ-36213-7.3.1-009" "REQ-36213-7.3.1-010"]
def srOnlyResource (slotPucch : Bool) : String × Nat :=
  if slotPucch then ("format 1", 0) else ("format 1", 0)

/-! ### HARQ-ACK on PUSCH -/

/-- A UE without any PDSCH or SPS release in the window the PUSCH acknowledges sends no
HARQ-ACK on it: `received` lists the downlink times with a transmission, `window` those the
uplink time `n` acknowledges. -/
@[req "REQ-36213-7.3.1-007" "REQ-36213-7.3.1-008"]
def ackOnPusch (received window : List Nat) : Bool := window.any (received.contains ·)

/-- HARQ-ACK is on PUSCH exactly when some transmission falls in the window. -/
theorem ackOnPusch_iff (r w : List Nat) : ackOnPusch r w = true ↔ ∃ t ∈ w, t ∈ r := by
  simp [ackOnPusch]

/-! ### HARQ-ACK delay of BL/CE UEs -/

/-- Table 7.3.1-2: the HARQ-ACK delay `k` of the 3-bit field, for `ce-SchedulingEnhancement`
set to `range1` or otherwise. -/
def bundledAckDelay (range1 : Bool) (field : Fin 8) : Nat :=
  if range1 then [4, 5, 7, 9, 11, 13, 15, 17].getD field.val 0 else 4 + field.val

/-- Delays increase with the field value and are at least 4. -/
theorem bundledAckDelay_strictMono (r : Bool) (a b : Fin 8) (h : a < b) :
    bundledAckDelay r a < bundledAckDelay r b ∧ 4 ≤ bundledAckDelay r a := by
  revert a b r; decide

/-- The HARQ-ACK transmission subframe of a PDSCH ending in `pdsch` whose DCI indicates delay
`k`: `n` with `pdsch = n - k - K_offset`. -/
@[req "REQ-36213-7.3.1-017" "REQ-36213-7.3.1-018"]
def ackSubframe (pdsch k kOffset : Nat) : Nat := pdsch + k + kOffset

/-- One bit for a bundle: the AND over the downlink subframes sharing the transmission
subframe. -/
@[req "REQ-36213-7.3.1-019"]
def bundleBit (acks : List Bool) : Bool := acks.all id

/-- The bundled bit is an ACK exactly when every subframe was. -/
theorem bundleBit_iff (acks : List Bool) : bundleBit acks = true ↔ ∀ a ∈ acks, a = true := by
  simp [bundleBit]

/-- A NACK when the latest DCI announced a bundle of more blocks than were received. -/
@[req "REQ-36213-7.3.1-020"]
def bundleAck (announced received : Nat) (acks : List Bool) : Bool :=
  announced == received && bundleBit acks

/-- A missing block of the bundle gives a NACK. -/
theorem bundleAck_missing (a r : Nat) (h : r ≠ a) (acks : List Bool) :
    bundleAck a r acks = false := by simp [bundleAck, Ne.symm h]

/-- `W`, the number of PDSCH transmissions with pending HARQ-ACK beyond which no new one is
expected: the smaller of `W'` and the number of HARQ processes with feedback enabled. -/
def pendingAckLimit (tenProcesses fourteenHarq : Bool) (enabled : Nat) : Nat :=
  min (if fourteenHarq then 12 else if tenProcesses then 10 else 8) enabled

/-- Whether a new PDSCH is expected while `pending` transmissions await HARQ-ACK. -/
@[req "REQ-36213-7.3.1-021"]
def expectsNewPdsch (tenProcesses fourteenHarq : Bool) (enabled pending : Nat) : Bool :=
  decide (pending < pendingAckLimit tenProcesses fourteenHarq enabled)

/-- Never more than 12 pending. -/
theorem pendingAckLimit_le (a b : Bool) (e : Nat) : pendingAckLimit a b e ≤ 12 := by
  unfold pendingAckLimit
  split_ifs <;> omega

/-! ### General rules of clause 7.3 -/

/-- With a PUCCH-SCell the clause applies to the primary and the secondary PUCCH group, the
PUCCH-SCell being the primary cell of the secondary group. -/
@[req "REQ-36213-7.3-001"]
def groupPrimaryCell (secondaryGroup : Bool) (pcell pucchScell : Nat) : Nat :=
  if secondaryGroup then pucchScell else pcell

/-- The `harq-Offset` shifts the subframe index of the UL/DL configuration (10 subframes). -/
@[req "REQ-36213-7.3-002" "REQ-36213-7.3-003"]
def offsetSubframe (offset subframe : Nat) : Nat := (subframe + offset) % 10

/-- Offsetting permutes the ten subframes. -/
theorem offsetSubframe_injective (o a b : Nat) (ha : a < 10) (hb : b < 10)
    (h : offsetSubframe o a = offsetSubframe o b) : a = b := by
  unfold offsetSubframe at h
  omega

/-- A DCI in the common search space is taken to have DAI 1, for PDSCH and for PUSCH
scheduling. -/
@[req "REQ-36213-7.3-004" "REQ-36213-7.3-005"]
def assumedDai (commonSearchSpace : Bool) (signalled : Nat) : Nat :=
  if commonSearchSpace then 1 else signalled

/-- Whether a subframe PDSCH's HARQ-ACK goes on a slot or subslot uplink channel of a
`shortTTI` UE: with `codebooksizeDetermination = dai` when the UE received one, on the first
occurrence; with up to five cells or `cc` for all serving cells. -/
def subframeAckOnShortUplink (daiCodebook firstOccurrence receivedSubframePdsch : Bool)
    (cells : Nat) : Bool :=
  if daiCodebook then receivedSubframePdsch && firstOccurrence
  else decide (cells ≤ 5) || receivedSubframePdsch

/-- The `dai` case on PUCCH and on PUSCH: only the first occurrence, and only with a
subframe PDSCH received. -/
@[req "REQ-36213-7.3-006" "REQ-36213-7.3-008"]
theorem subframeAckOnShortUplink_dai (f r : Bool) (n : Nat) :
    subframeAckOnShortUplink true f r n = (r && f) := rfl

/-- With no more than five cells, or `cc`, every serving cell is reported whether or not a
subframe PDSCH was received. -/
@[req "REQ-36213-7.3-007" "REQ-36213-7.3-009"]
theorem subframeAckOnShortUplink_cc (f r : Bool) (n : Nat) (h : n ≤ 5) :
    subframeAckOnShortUplink false f r n = true := by
  simp [subframeAckOnShortUplink, h]

/-! ### NTN HARQ feedback disabling and multi-TB bundling -/

/-- HARQ-ACK of a BL/CE UE on an NTN FDD cell for a process: always when enabled by the
bitmap; when disabled, for the first SPS PDSCH after activation with
`harq-FeedbackEnablingforSPSactive`; in CEModeB with `downlinkHARQ-FeedbackDisabledDCI`,
unless the DCI field disables it. -/
def ntnProvidesAck (dciDisabling bitmapDisabled firstSpsEnabled ceModeB dciFieldDisables : Bool) :
    Bool :=
  if dciDisabling then !(ceModeB && dciFieldDisables) else !bitmapDisabled || firstSpsEnabled

/-- A process enabled by the bitmap is acknowledged. -/
@[req "REQ-36213-7.3-010"]
theorem ntnProvidesAck_enabled (s m f : Bool) : ntnProvidesAck false false s m f = true := rfl

/-- A disabled process is acknowledged for the first SPS PDSCH after activation. -/
@[req "REQ-36213-7.3-011"]
theorem ntnProvidesAck_firstSps (m f : Bool) : ntnProvidesAck false true true m f = true := rfl

/-- With DCI based disabling in CEModeB, unless the DCI field disables it. -/
@[req "REQ-36213-7.3-012"]
theorem ntnProvidesAck_dci (b s : Bool) : ntnProvidesAck true b s true false = true := rfl

/-- In a multi-TB bundle of which at least one block is reported, a block of a disabled process
counts as ACK. -/
@[req "REQ-36213-7.3-013"]
def multiTbAcks (disabled : List Bool) (acks : List Bool) : List Bool :=
  List.zipWith (fun d a => d || a) disabled acks

/-- Table 7.3-1: the sizes of the TB bundles for a 2-bit bundling size field and `N_TB`
scheduled blocks, bundles taking consecutive blocks. -/
def tbBundleSizes (field nTb : Nat) : Option (List Nat) :=
  match field, nTb with
  | 0, n => if n ∈ [1, 2, 4, 6, 8] then some (List.replicate n 1) else none
  | 1, 2 => some [2]
  | 1, 4 => some [2, 2]
  | 1, 6 => some [2, 2, 2]
  | 1, 8 => some [2, 2, 2, 2]
  | 2, 4 => some [2, 1, 1]
  | 2, 6 => some [3, 3]
  | 2, 8 => some [3, 3, 2]
  | 3, 4 => some [4]
  | 3, 6 => some [4, 2]
  | 3, 8 => some [4, 4]
  | _, _ => none

/-- Every entry of Table 7.3-1 splits all `N_TB` blocks into nonempty bundles, of at most
`field + 1` blocks. -/
theorem tbBundleSizes_partition : ∀ field < 4, ∀ n < 9, ∀ l, tbBundleSizes field n = some l →
    l.sum = n ∧ ∀ s ∈ l, 1 ≤ s ∧ s ≤ field + 1 := by
  intro field hf n hn l h
  have key : ∀ f : Fin 4, ∀ m : Fin 9, (tbBundleSizes f.val m.val).all
      (fun l => l.sum == m.val && l.all fun s => decide (1 ≤ s) && decide (s ≤ f.val + 1))
        = true := by decide
  have := key ⟨field, hf⟩ ⟨n, hn⟩
  simp only [h, Option.all_some, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at this
  exact this

/-- The `M` bits: one AND per bundle of consecutive blocks. -/
@[req "REQ-36213-7.3-014"]
def tbBundleBits : List Nat → List Bool → List Bool
  | [], _ => []
  | s :: rest, acks => (acks.take s).all id :: tbBundleBits rest (acks.drop s)

/-- There are `M` bits. -/
theorem tbBundleBits_length (sizes : List Nat) (acks : List Bool) :
    (tbBundleBits sizes acks).length = sizes.length := by
  induction sizes generalizing acks with
  | nil => rfl
  | cons s rest ih => simp [tbBundleBits, ih]

end FiveGLean.TS36213.HarqAck
