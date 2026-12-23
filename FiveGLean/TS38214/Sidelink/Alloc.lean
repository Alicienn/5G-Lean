/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.Sidelink.Pool

/-!
# TS 38.214 clauses 8.1.2, 8.1.5, 8.1.5A and 8.1.6: sidelink PSSCH resources

* Time and frequency allocation of a PSSCH (clause 8.1.2), including the cyclic
  prefix extension index of shared spectrum operation and the mode 1 DCI 3_0
  slot offset.
* The time resource indication value `TRIV` and the frequency resource
  indication value `FRIV` of SCI format 1-A, with round trip theorems for every
  pool size (clause 8.1.5), and the sets of preferred or non-preferred resources
  built from them (clause 8.1.5A).
* Congestion control limits (clause 8.1.6).
-/

namespace FiveGLean.TS38214.Sidelink

/-! ### Scheduling modes (clause 8.1.2) -/

/-- Sidelink grant types of resource allocation mode 1. -/
inductive SlGrantKind where
  | dynamicGrant
  | configuredType1
  | configuredType2
  deriving DecidableEq, Repr

/-- Grant types usable in mode 1 for PSSCH and PSCCH. -/
@[req "REQ-38214-8.1.2-001" "REQ-38214-8.1.2-002"]
def mode1GrantKinds : List SlGrantKind := [.dynamicGrant, .configuredType1, .configuredType2]

/-- A configured grant of type 2 is semi-persistently scheduled by an activation
DCI; only type 1 needs no DCI. -/
@[req "REQ-38214-8.1.2-003"]
def needsDci : SlGrantKind → Bool
  | .configuredType1 => false
  | _ => true

/-! ### Time domain (clause 8.1.2.1) -/

/-- Sidelink symbol configuration of a slot. -/
structure SlSymbols where
  /-- `sl-StartSymbol`. -/
  start : Nat
  /-- `sl-LengthSymbols`. -/
  length : Nat
  /-- `sl-StartingSymbolFirst` and `sl-StartingSymbolSecond`, when provided. -/
  firstSecond : Option (Nat × Nat) := none
  /-- Symbols configured for PSFCH in this slot (empty when none). -/
  psfch : List Nat := []
  deriving Repr

/-- First configured sidelink symbol: `sl-StartSymbol`, or
`sl-StartingSymbolFirst` when the two starting symbols are provided. -/
@[req "REQ-38214-8.1.2.1-005" "REQ-38214-8.1.2.1-006"]
def SlSymbols.first (c : SlSymbols) : Nat := firstSlSymbol c.start c.firstSecond

/-- Symbols configured for sidelink: `sl-LengthSymbols` consecutive symbols. -/
@[req "REQ-38214-8.1.2.1-005" "REQ-38214-8.1.2.1-006"]
def SlSymbols.isSidelink (c : SlSymbols) (s : Nat) : Bool :=
  decide (c.first ≤ s ∧ s < c.first + c.length)

/-- Candidate starting symbols of the sidelink transmission: both starting
symbols in a slot without PSFCH, only the first one in a slot with PSFCH. -/
@[req "REQ-38214-8.1.2.1-008"]
def candidateStarts (c : SlSymbols) : List Nat :=
  match c.firstSecond with
  | some (f, s) => if c.psfch.isEmpty then [f, s] else [f]
  | none => [c.start]

/-- The PSSCH starts at the symbol after the candidate starting symbol. -/
@[req "REQ-38214-8.1.2.1-007" "REQ-38214-8.1.2.1-009"]
def psschStarts (c : SlSymbols) : List Nat := (candidateStarts c).map (· + 1)

/-- The starting symbol used: the second candidate only if the channel access
before the first one failed. -/
@[req "REQ-38214-8.1.2.1-010"]
def chosenStart (first second : Nat) (accessBeforeFirst : Bool) : Nat :=
  if accessBeforeFirst then first else second

/-- A symbol may carry PSSCH when the transmission starts at `start`. -/
@[req "REQ-38214-8.1.2.1-004" "REQ-38214-8.1.2.1-011" "REQ-38214-8.1.2.1-012"
  "REQ-38214-8.1.2.1-013"]
def psschSymbolOk (c : SlSymbols) (start s : Nat) : Bool :=
  c.isSidelink s && decide (start + 1 ≤ s) && !c.psfch.contains s &&
    decide (s + 1 ≠ c.first + c.length) && !c.psfch.contains (s + 1)

/-- The PSSCH symbols of a slot: consecutive symbols, subject to the
restrictions of clause 8.1.2.1. -/
@[req "REQ-38214-8.1.2.1-003"]
def psschSymbols (c : SlSymbols) (start : Nat) : List Nat :=
  (List.range (c.first + c.length)).filter (psschSymbolOk c start)

/-- No PSSCH symbol is outside the sidelink symbols, in a PSFCH symbol or in the
last sidelink symbol. -/
theorem psschSymbols_spec (c : SlSymbols) (start s : Nat) (h : s ∈ psschSymbols c start) :
    c.isSidelink s = true ∧ s ∉ c.psfch ∧ s + 1 ∉ c.psfch ∧ s + 1 ≠ c.first + c.length := by
  simp only [psschSymbols, List.mem_filter, psschSymbolOk, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨_, ⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, ?_, ?_, h4⟩
  · simpa using h3
  · simpa using h5

/-! ### Cyclic prefix extension index (clause 8.1.2.1, shared spectrum) -/

/-- Situation of a shared spectrum PSSCH/PSCCH transmission. -/
inductive CpeContext where
  /-- First transmission initiating a channel occupancy; `noReservation` tells
  that no reservation was transmitted or detected for the slot on any RB set. -/
  | initiateCot (noReservation : Bool)
  /-- A transmission within a channel occupancy initiated by someone. -/
  | withinCot (noReservation : Bool)
  /-- A transmission following another of the same UE in the same occupancy,
  with a gap of `gap` symbols at subcarrier spacing `mu`. -/
  | follows (gap mu : Nat)
  deriving DecidableEq, Repr

/-- Configured CPE starting positions: the list for the priority, and the
default value. -/
structure CpeConfig where
  initiateList : List Nat
  initiateDefault : Nat
  withinList : List Nat
  withinDefault : Nat
  deriving Repr

/-- The allowed values of the CPE starting position index when initiating a
channel occupancy: chosen among the configured list if it has several values and
no reservation is seen, else the default. -/
@[req "REQ-38214-8.1.2.1-014" "REQ-38214-8.1.2.1-015"]
def cpeAllowedInitiate (c : CpeConfig) (noReservation : Bool) : List Nat :=
  if noReservation && decide (1 < c.initiateList.length) then c.initiateList
  else [c.initiateDefault]

/-- The allowed values within a channel occupancy: the default of
`…-WithinCOT-Default`, unless several positions are configured by the
`…-WithinCOT-List` and no reservation is seen. -/
@[req "REQ-38214-8.1.2.1-016"]
def cpeAllowedWithin (c : CpeConfig) (noReservation : Bool) : List Nat :=
  if noReservation && decide (1 < c.withinList.length) then c.withinList
  else [c.withinDefault]

/-- Following another own transmission: index 1 after a gap of one symbol,
index 3 (μ = 1) or 2 (μ = 2) after a gap of two symbols. -/
@[req "REQ-38214-8.1.2.1-018" "REQ-38214-8.1.2.1-019"]
def cpeIndexAfterOwn (gap mu : Nat) : Option Nat :=
  match gap, mu with
  | 1, _ => some 1
  | 2, 1 => some 3
  | 2, 2 => some 2
  | _, _ => none

/-- Allowed CPE indices in every context; after an own transmission the gap rule
overrides the configured within-COT values. -/
@[req "REQ-38214-8.1.2.1-017"]
def cpeAllowed (c : CpeConfig) : CpeContext → List Nat
  | .initiateCot r => cpeAllowedInitiate c r
  | .withinCot r => cpeAllowedWithin c r
  | .follows g mu => (cpeIndexAfterOwn g mu).toList

/-! ### Mode 1 slot determination (clause 8.1.2.1) -/

/-- Sources of a mode 1 PSSCH: a DCI format 3_0 for a dynamic grant or a type 2
activation; the higher layer configuration for type 1. -/
@[req "REQ-38214-8.1.2.1-020" "REQ-38214-8.1.2.1-021" "REQ-38214-8.1.2.1-022"
  "REQ-38214-8.1.2.1-023"]
def mode1UsesDci30 : SlGrantKind → Bool
  | .dynamicGrant | .configuredType2 => true
  | .configuredType1 => false

/-- A configured grant of type 1 follows the higher layer configuration for its
first transmission slot. -/
@[req "REQ-38214-8.1.2.1-028" "REQ-38214-8.1.2.1-029"]
def configuredType1Slot (higherLayerSlot : Nat) : Nat := higherLayerSlot

/-- The slot offset `K_SL` of a `Time gap` field value `m`: the value at index
`m + 1` (counting from 1) of `sl-DCI-ToSL-Trans`. -/
@[req "REQ-38214-8.1.2.1-024" "REQ-38214-8.1.2.1-025"]
def slotOffsetKsl (table : List Nat) (m : Nat) : Option Nat := table[m]?

/-- Times in a common unit (for example multiples of `T_c`). -/
structure Mode1Timing where
  /-- Start of the downlink slot carrying the DCI. -/
  tdl : Nat
  /-- Timing advance of the TAG of the serving cell of the DCI. -/
  tta : Nat
  /-- Sidelink slot duration. -/
  tslot : Nat
  deriving Repr

/-- The first sidelink slot of the pool (given by its increasing start times)
that starts no earlier than `T_DL − T_TA / 2 + K_SL · T_slot`, written without
division as `2 · start ≥ 2 · T_DL − T_TA + 2 · K_SL · T_slot`. -/
@[req "REQ-38214-8.1.2.1-026"]
def firstSlTransmissionSlot (t : Mode1Timing) (ksl : Nat) (slotStarts : List Nat) :
    Option Nat :=
  slotStarts.find? fun s => decide (2 * t.tdl + 2 * ksl * t.tslot ≤ 2 * s + t.tta)

/-- The chosen slot is not earlier than the bound. -/
theorem firstSlTransmissionSlot_ge (t : Mode1Timing) (k : Nat) (l : List Nat) (s : Nat)
    (h : firstSlTransmissionSlot t k l = some s) :
    2 * t.tdl + 2 * k * t.tslot ≤ 2 * s + t.tta := by
  unfold firstSlTransmissionSlot at h
  simpa using List.find?_some h

/-- The `Configuration index` field of DCI 3_0, when provided and not reserved,
names the sidelink configured grant of type 2. -/
@[req "REQ-38214-8.1.2.1-027"]
def configurationIndex (field : Option Nat) (reserved : Bool) : Option Nat :=
  if reserved then none else field

/-! ### Frequency domain (clause 8.1.2.2) -/

/-- The sub-channel assignment of a PSSCH comes from the frequency resource
assignment field of the associated SCI; its unit is the sub-channel and its
lowest sub-channel is that of the lowest PRB of the PSCCH. -/
structure PsschFreq where
  lowestSubch : Nat
  numSubch : Nat
  lowestRbSet : Nat
  numRbSets : Nat
  deriving DecidableEq, Repr

/-- The sub-channel containing the lowest PSCCH PRB of a contiguous pool. -/
@[req "REQ-38214-8.1.2.2-001" "REQ-38214-8.1.2.2-003"]
def lowestSubchOfPscch (p : ContigPool) (lowestPscchPrb : Nat) : Nat :=
  (lowestPscchPrb - p.startRb) / p.subchSize

/-- The sub-channel found contains the PRB. -/
theorem lowestSubchOfPscch_mem (p : ContigPool) (x : Nat) (hs : 0 < p.subchSize)
    (hx : p.startRb ≤ x) : x ∈ subchPrbs p (lowestSubchOfPscch p x) := by
  simp only [subchPrbs, lowestSubchOfPscch, List.mem_map, List.mem_range]
  refine ⟨(x - p.startRb) % p.subchSize, Nat.mod_lt _ hs, ?_⟩
  have := Nat.div_add_mod (x - p.startRb) p.subchSize
  rw [Nat.mul_comm] at this
  omega

/-- In shared spectrum operation the lowest RB set of the transmission is the
one holding the lowest PSCCH PRB. -/
@[req "REQ-38214-8.1.2.2-004"]
def lowestRbSetOfPscch (rbSets : List (Nat × Nat)) (lowestPscchPrb : Nat) : Option Nat :=
  rbSets.findIdx? fun r => decide (r.1 ≤ lowestPscchPrb ∧ lowestPscchPrb ≤ r.2)

/-- The frequency allocation is given by the `Frequency resource assignment`
field of the SCI, anchored at the PSCCH. -/
@[req "REQ-38214-8.1.2.2-002"]
def psschFreqOfSci (pscchSubch pscchRbSet numSubch numRbSets : Nat) : PsschFreq :=
  { lowestSubch := pscchSubch, numSubch, lowestRbSet := pscchRbSet, numRbSets }

/-- PSCCH resources, with their DM-RS, are not available for the PSSCH. -/
@[req "REQ-38214-8.1.2.2-005"]
def psschResources (allocated pscchAndDmrs : List (Nat × Nat)) : List (Nat × Nat) :=
  allocated.filter fun re => !pscchAndDmrs.contains re

/-- Guard band PRBs in the highest sub-channel(s) are not available: whether the
highest sub-channel overlaps one RB set and its highest PRB is a guard PRB, or
the highest sub-channels lie in guard bands only. -/
@[req "REQ-38214-8.1.2.2-006"]
def unavailableGuardPrbs (highestSubchPrbs guards : List Nat) : List Nat :=
  highestSubchPrbs.filter (guards.contains ·)

/-- With several RB sets the PSCCH is on the lowest sub-channel of the lowest RB
set of the PSSCH. -/
@[req "REQ-38214-8.1.2.2-007"]
def pscchPosition (f : PsschFreq) : Nat × Nat := (f.lowestRbSet, f.lowestSubch)

/-- With `interlaceRB` a dynamic grant indicates the lowest RB set of the initial
transmission in DCI 3_0; a type 1 configured grant in `sl-StartRBsetCG-Type1`. -/
@[req "REQ-38214-8.1.2.2-008" "REQ-38214-8.1.2.2-009" "REQ-38214-8.1.2.2-010"]
def startingRbSet (k : SlGrantKind) (dciField cgStartRbSet : Nat) : Nat :=
  if mode1UsesDci30 k then dciField else cgStartRbSet

/-! ### Time resource indication value (clause 8.1.5) -/

/-- `TRIV` of the time offsets of the later resources, in logical slots relative
to the first one: none (`N = 1`), `t₁` (`N = 2`) or `t₁ < t₂` (`N = 3`). -/
@[req "REQ-38214-8.1.5-004" "REQ-38214-8.1.5-006" "REQ-38214-8.1.5-009"
  "REQ-38214-8.1.5-011"]
def trivEncode : List Nat → Option Nat
  | [] => some 0
  | [t1] => if 1 ≤ t1 ∧ t1 ≤ 31 then some t1 else none
  | [t1, t2] =>
    if 1 ≤ t1 ∧ t1 ≤ 30 ∧ t1 < t2 ∧ t2 ≤ 31 then
      some (if t2 - t1 - 1 ≤ 15 then 30 * (t2 - t1 - 1) + t1 + 31
            else 30 * (31 - t2 + t1) + 62 - t1)
    else none
  | _ => none

/-- Decodes a `TRIV` into the offsets. -/
def trivDecode (v : Nat) : List Nat :=
  if v = 0 then []
  else if v ≤ 31 then [v]
  else
    let q := (v - 32) / 30
    let r := (v - 32) % 30
    if q + r < 30 then [r + 1, r + 1 + q + 1] else [30 - r, 30 - r + 31 - q]

/-- Round trip of `TRIV` for three resources: every valid pair is recovered. -/
@[req "REQ-38214-8.1.5-007" "REQ-38214-8.1.5-008" "REQ-38214-8.1.5-014"]
theorem trivDecode_encode_two : ∀ t1 < 31, ∀ t2 < 32, 1 ≤ t1 → t1 < t2 →
    trivDecode ((trivEncode [t1, t2]).getD 0) = [t1, t2] := by
  decide

/-- Round trip of `TRIV` for two resources. -/
@[req "REQ-38214-8.1.5-005" "REQ-38214-8.1.5-014"]
theorem trivDecode_encode_one : ∀ t1 < 32, 1 ≤ t1 →
    trivDecode ((trivEncode [t1]).getD 0) = [t1] := by
  decide

/-- Every `TRIV` fits in 9 bits. -/
@[req "REQ-38214-8.1.5-002" "REQ-38214-8.1.5-003"]
theorem triv_lt (l : List Nat) (v : Nat) (h : trivEncode l = some v) : v < 512 := by
  unfold trivEncode at h
  split at h
  · simp only [Option.some.injEq] at h; omega
  · split at h
    · simp only [Option.some.injEq] at h; omega
    · contradiction
  · split at h
    · simp only [Option.some.injEq] at h
      split at h <;> omega
    · contradiction
  · contradiction

/-- `sl-MaxNumPerReserve` is 2 or 3; `TRIV` then indicates that many resources at
most. -/
@[req "REQ-38214-8.1.5-002" "REQ-38214-8.1.5-003"]
def trivValid (maxNum : Nat) (offsets : List Nat) : Bool :=
  (maxNum == 2 || maxNum == 3) && decide (offsets.length < maxNum) &&
    (trivEncode offsets).isSome

/-! ### Frequency resource indication value (clause 8.1.5) -/

/-- Sum of the block sizes `w s + … + w (s + k − 1)`. -/
def blockSum (w : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | s, k + 1 => w s + blockSum w (s + 1) k

/-- Splits `v` into a block index (a length, starting at `s`) and a remainder. -/
def blockDecode (w : Nat → Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, v, s => if v < w s then some (s, v) else blockDecode w fuel (v - w s) (s + 1)

theorem blockDecode_blockSum (w : Nat → Nat) (fuel : Nat) :
    ∀ (k s r : Nat), r < w (s + k) →
      blockDecode w (k + fuel + 1) (blockSum w s k + r) s = some (s + k, r) := by
  intro k
  induction k with
  | zero =>
    intro s r h
    rw [Nat.zero_add]
    simp only [blockSum, Nat.zero_add, blockDecode, Nat.add_zero] at h ⊢
    exact ite_eq_left h
  | succ k ih =>
    intro s r h
    have e : k + 1 + fuel + 1 = (k + fuel + 1) + 1 := by omega
    rw [e, blockDecode]
    simp only [blockSum]
    have hge : ¬ w s + blockSum w (s + 1) k + r < w s := by omega
    simp only [hge, ite_false]
    have e2 : w s + blockSum w (s + 1) k + r - w s = blockSum w (s + 1) k + r := by omega
    have e3 : s + 1 + k = s + (k + 1) := by omega
    rw [e2, ih (s + 1) r (by rw [e3]; exact h), e3]

/-- Block size of length `l` for `sl-MaxNumPerReserve = 2`: `N + 1 − l`. -/
def frivWidth2 (n l : Nat) : Nat := n + 1 - l

/-- Block size of length `l` for `sl-MaxNumPerReserve = 3`: `(N + 1 − l)²`. -/
def frivWidth3 (n l : Nat) : Nat := (n + 1 - l) * (n + 1 - l)

/-- `FRIV = n_1 + Σ_{i=1}^{L−1} (N + 1 − i)` (two resources), with `N` the number
of sub-channels of the pool (of each RB set with `interlaceRB`, or the number of
RB sets for the RB set indication). -/
@[req "REQ-38214-8.1.5-017" "REQ-38214-8.1.5-018" "REQ-38214-8.1.5-022"
  "REQ-38214-8.1.5-024"]
def frivEncode2 (n l n1 : Nat) : Nat := blockSum (frivWidth2 n) 1 (l - 1) + n1

/-- `FRIV = n_1 + n_2 (N + 1 − L) + Σ_{i=1}^{L−1} (N + 1 − i)²` (three
resources). -/
@[req "REQ-38214-8.1.5-019" "REQ-38214-8.1.5-020" "REQ-38214-8.1.5-023"]
def frivEncode3 (n l n1 n2 : Nat) : Nat :=
  blockSum (frivWidth3 n) 1 (l - 1) + (n1 + n2 * (n + 1 - l))

/-- Decodes a two resource `FRIV` into the length and the starting sub-channel. -/
def frivDecode2 (n v : Nat) : Option (Nat × Nat) := blockDecode (frivWidth2 n) n v 1

/-- Decodes a three resource `FRIV` into the length and the two starts. -/
def frivDecode3 (n v : Nat) : Option (Nat × Nat × Nat) :=
  (blockDecode (frivWidth3 n) n v 1).map fun p =>
    (p.1, p.2 % (n + 1 - p.1), p.2 / (n + 1 - p.1))

/-- Round trip of the two resource `FRIV` for every pool size, length and
starting sub-channel that fits. -/
@[req "REQ-38214-8.1.5-016" "REQ-38214-8.1.5-021"]
theorem frivDecode2_encode2 (n l n1 : Nat) (hl : 1 ≤ l) (hln : l ≤ n) (h1 : n1 < n + 1 - l) :
    frivDecode2 n (frivEncode2 n l n1) = some (l, n1) := by
  have e : 1 + (l - 1) = l := by omega
  have key := blockDecode_blockSum (frivWidth2 n) (n - l) (l - 1) 1 n1
    (by rw [e]; exact h1)
  have ef : l - 1 + (n - l) + 1 = n := by omega
  rw [ef, e] at key
  exact key

/-- Round trip of the three resource `FRIV`. -/
@[req "REQ-38214-8.1.5-016" "REQ-38214-8.1.5-021"]
theorem frivDecode3_encode3 (n l n1 n2 : Nat) (hl : 1 ≤ l) (hln : l ≤ n)
    (h1 : n1 < n + 1 - l) (h2 : n2 < n + 1 - l) :
    frivDecode3 n (frivEncode3 n l n1 n2) = some (l, n1, n2) := by
  have e : 1 + (l - 1) = l := by omega
  have hr : n1 + n2 * (n + 1 - l) < frivWidth3 n l := by
    unfold frivWidth3
    have : (n2 + 1) * (n + 1 - l) ≤ (n + 1 - l) * (n + 1 - l) :=
      Nat.mul_le_mul_right _ h2
    rw [Nat.succ_mul] at this
    omega
  have key := blockDecode_blockSum (frivWidth3 n) (n - l) (l - 1) 1 _
    (by rw [e]; exact hr)
  have ef : l - 1 + (n - l) + 1 = n := by omega
  rw [ef, e] at key
  unfold frivDecode3 frivEncode3
  rw [key]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
  have hm : 0 < n + 1 - l := by omega
  constructor
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
  · rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt h1, Nat.zero_add]

/-! ### Resources indicated by an SCI format 1-A (clause 8.1.5) -/

/-- The indication fields of an SCI format 1-A (or a tuple of clause 8.1.5A). -/
structure ResourceIndication where
  triv : Nat
  friv : Nat
  /-- `FRIV` of the RB sets (`interlaceRB` only). -/
  frivRbSet : Option Nat := none
  deriving DecidableEq, Repr

/-- One indicated resource: slot offset, starting sub-channel, starting RB set. -/
structure IndicatedResource where
  offset : Nat
  startSubch : Nat
  startRbSet : Nat
  deriving DecidableEq, Repr

/-- Decoded contiguous sub-channel count and the starts of the second and third
resources. -/
def frivStarts (maxNum n friv : Nat) : Option (Nat × List Nat) :=
  if maxNum = 2 then (frivDecode2 n friv).map fun p => (p.1, [p.2])
  else (frivDecode3 n friv).map fun p => (p.1, [p.2.1, p.2.2])

/-- RB set count and starts of the later resources (`interlaceRB`); without RB
set indication there is one RB set starting at 0. -/
def rbSetStarts (maxNum nRbSet : Nat) (friv : Option Nat) : Option (Nat × List Nat) :=
  match friv with
  | none => some (1, [0, 0])
  | some f => frivStarts maxNum nRbSet f

/-- The first resource is the slot of the SCI, starting at the sub-channel (and
RB set) of clause 8.1.2.2; the later ones come from `TRIV`, `FRIV` and, with
`interlaceRB`, the RB set `FRIV`. Fields of resources beyond the `N` of `TRIV`
are not used. -/
@[req "REQ-38214-8.1.5-001" "REQ-38214-8.1.5-015" "REQ-38214-8.1.5-026"
  "REQ-38214-8.1.5-027"]
def indicatedResources (maxNum nSubch nRbSet first firstRbSet : Nat)
    (ind : ResourceIndication) : Option (Nat × Nat × List IndicatedResource) :=
  match frivStarts maxNum nSubch ind.friv, rbSetStarts maxNum nRbSet ind.frivRbSet with
  | some (l, starts), some (lr, rbStarts) =>
    let later := ((trivDecode ind.triv).zip (starts.zip rbStarts)).map
      fun p => (⟨p.1, p.2.1, p.2.2⟩ : IndicatedResource)
    some (l, lr, ⟨0, first, firstRbSet⟩ :: later)
  | _, _ => none

/-- The starting indices of the `sl-MaxNumPerReserve − N` last resources are not
used: the number of resources is the `N` of `TRIV`. -/
@[req "REQ-38214-8.1.5-041" "REQ-38214-8.1.5-042" "REQ-38214-8.1.5-043"]
theorem indicatedResources_length_le (maxNum nS nR f fr : Nat) (ind : ResourceIndication)
    (l lr : Nat) (rs : List IndicatedResource)
    (h : indicatedResources maxNum nS nR f fr ind = some (l, lr, rs)) :
    rs.length ≤ (trivDecode ind.triv).length + 1 := by
  unfold indicatedResources at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    simp only [List.length_cons, List.length_map, List.length_zip]
    omega
  · contradiction

/-- The RB set `FRIV` is encoded like the sub-channel `FRIV`, with the number of
RB sets of the pool as `N`, RB sets numbered from the lowest frequency. -/
@[req "REQ-38214-8.1.5-029" "REQ-38214-8.1.5-032" "REQ-38214-8.1.5-037"
  "REQ-38214-8.1.5-039"]
def frivRbSetEncode (maxNum nRbSet l n1 n2 : Nat) : Nat :=
  if maxNum = 2 then frivEncode2 nRbSet l n1 else frivEncode3 nRbSet l n1 n2

/-- With `interlaceRB`, the same interlaces are used in every RB set and the
resource is the intersection of the interlaces of the sub-channels with the
indicated RB sets and the guard bands between them. -/
@[req "REQ-38214-8.1.5-025" "REQ-38214-8.1.5-040"]
def interlacedPrbs (interlacePrbs rbSetPrbs guardPrbs : List Nat) : List Nat :=
  interlacePrbs.filter fun p => rbSetPrbs.contains p || guardPrbs.contains p

/-- Number of slots of the transmission opportunities: `10 ·
SL_RESOURCE_RESELECTION_COUNTER` if configured, else 1. -/
@[req "REQ-38214-8.1.5-044"]
def cResel (counter : Option Nat) : Nat :=
  match counter with
  | some c => 10 * c
  | none => 1

/-- The logical slots `t'_{m + j · P'}` of a periodic grant, `j = 0 … C_resel − 1`,
where `P'` is `P_rsvp_TX` converted to logical slots (clause 8.1.7). -/
@[req "REQ-38214-8.1.5-045" "REQ-38214-8.1.5-046"]
def periodicSlots (m periodSlots cresel : Nat) : List Nat :=
  (List.range cresel).map fun j => m + j * periodSlots

theorem periodicSlots_length (m p c : Nat) : (periodicSlots m p c).length = c := by
  simp [periodicSlots]

/-! ### Preferred and non-preferred resource sets (clause 8.1.5A) -/

/-- One tuple of the `Resource combination` field, with the first resource
location and the lowest sub-channel and RB set of that tuple. -/
structure ResourceCombination where
  ind : ResourceIndication
  /-- Slot offset `t_m` of the first resource location from the reference slot. -/
  firstLocation : Nat
  lowestSubch : Nat
  lowestRbSet : Nat
  /-- Reservation period in logical slots, if present. -/
  period : Option Nat
  deriving Repr

/-- The reference slot: DFN index in the 10 MSBs, slot index in the other bits
(`slotBits` bits). -/
@[req "REQ-38214-8.1.5A-004"]
def referenceSlotOf (slotBits value : Nat) : Nat × Nat :=
  (value / 2 ^ slotBits, value % 2 ^ slotBits)

/-- The resources of one tuple: `TRIV`, `FRIV` and `FRIV_RBset` are interpreted as
in clause 8.1.5 with `sl-MaxNumPerReserve = 3`, the SCI slot replaced by the first
resource location of the tuple, and the first starting sub-channel (and RB set)
indicated separately. The first location of tuple 1 is offset 0. -/
@[req "REQ-38214-8.1.5A-005" "REQ-38214-8.1.5A-006" "REQ-38214-8.1.5A-008"
  "REQ-38214-8.1.5A-009"]
def tupleResources (nSubch nRbSet tRef : Nat) (c : ResourceCombination) :
    List IndicatedResource :=
  match indicatedResources 3 nSubch nRbSet c.lowestSubch c.lowestRbSet c.ind with
  | some (_, _, rs) => rs.map fun r => { r with offset := tRef + c.firstLocation + r.offset }
  | none => []

/-- The set of preferred or non-preferred resources: the union of the subsets of
every tuple. -/
@[req "REQ-38214-8.1.5A-001" "REQ-38214-8.1.5A-002" "REQ-38214-8.1.5A-015"
  "REQ-38214-8.1.5A-016"]
def coordinationSet (nSubch nRbSet tRef : Nat) (tuples : List ResourceCombination) :
    List IndicatedResource :=
  tuples.flatMap (tupleResources nSubch nRbSet tRef)

/-- The location fields of a tuple: the slot offset of its first resource (0 for
the first tuple), its lowest sub-channel and its lowest RB set. -/
@[req "REQ-38214-8.1.5A-007" "REQ-38214-8.1.5A-010" "REQ-38214-8.1.5A-011"
  "REQ-38214-8.1.5A-012"]
def tupleLocationsValid (tuples : List ResourceCombination) : Bool :=
  match tuples with
  | [] => false
  | t :: _ => t.firstLocation == 0

/-- A set conveyed by SCI format 2-C has two tuples; `TRIV` takes the 9 most
significant bits of each tuple. -/
@[req "REQ-38214-8.1.5A-002" "REQ-38214-8.1.5A-003" "REQ-38214-8.1.5A-013"
  "REQ-38214-8.1.5A-014"]
def sci2cTupleCountOk (tuples : List ResourceCombination) : Bool :=
  tuples.length == 2 && tuples.all fun t => decide (t.ind.triv < 512)

/-! ### Congestion control (clause 8.1.6) -/

/-- A channel occupancy ratio, in units of `1/10000`. -/
abbrev Cr := Nat

/-- `Σ_{i ≥ k} CR(i)` over the priorities 1 to 8. -/
def crFrom (cr : Nat → Cr) (k : Nat) : Nat :=
  ((List.range 9).filter (fun i => decide (k ≤ i ∧ 1 ≤ i))).foldl (fun a i => a + cr i) 0

/-- The limit of `sl-CR-Limit`: for every priority `k`, the CR of priorities `≥ k`
does not exceed `CR_Limit(k)` of the CBR range measured in slot `n − N`. -/
@[req "REQ-38214-8.1.6-001" "REQ-38214-8.1.6-002" "REQ-38214-8.1.6-003"]
def crLimitsMet (crAt : Nat → Cr) (limitAt : Nat → Cr) : Bool :=
  (List.range 9).all fun k => k == 0 || decide (crFrom crAt k ≤ limitAt k)

/-- Congestion control processing capability (capability 3 is for dedicated SL PRS
pools). -/
inductive CongestionCap where
  | cap1
  | cap2
  | cap3
  deriving DecidableEq, Repr

/-- Tables 8.1.6-1, 8.1.6-2 and 8.2.4.3-1: processing time `N` in slots. -/
@[req "REQ-38214-8.1.6-004"]
def congestionN : CongestionCap → Fin 4 → Nat
  | .cap1, 0 => 2
  | .cap1, 1 => 2
  | .cap1, 2 => 4
  | .cap1, 3 => 8
  | .cap2, 0 => 2
  | .cap2, 1 => 4
  | .cap2, 2 => 8
  | .cap2, 3 => 16
  | .cap3, 0 => 3
  | .cap3, 1 => 6
  | .cap3, 2 => 12
  | .cap3, 3 => 24

/-- Rows of Table 8.1.6-1. -/
@[req "REQ-38214-8.1.6-008" "REQ-38214-8.1.6-009" "REQ-38214-8.1.6-010" "REQ-38214-8.1.6-011"]
theorem congestionN_cap1 : [0, 1, 2, 3].map (congestionN .cap1) = [2, 2, 4, 8] := by decide

/-- Rows of Table 8.1.6-2. -/
@[req "REQ-38214-8.1.6-014" "REQ-38214-8.1.6-015" "REQ-38214-8.1.6-016" "REQ-38214-8.1.6-017"]
theorem congestionN_cap2 : [0, 1, 2, 3].map (congestionN .cap2) = [2, 4, 8, 16] := by decide

/-! ### SL PRS resources (clauses 8.2.4.2A and 8.2.4.3) -/

/-- Rows of Table 8.2.4.3-1. -/
@[req "REQ-38214-8.2.4.3-008" "REQ-38214-8.2.4.3-009" "REQ-38214-8.2.4.3-010"
  "REQ-38214-8.2.4.3-011"]
theorem congestionN_cap3 : [0, 1, 2, 3].map (congestionN .cap3) = [3, 6, 12, 24] := by decide

/-- A dedicated SL PRS pool applies the congestion control of clause 8.1.6 with
`PSSCH` replaced by `SL PRS` and `sl-CR-Limit` by `sl-PRS-CR-Limit`; one of the
three processing capabilities is used. -/
@[req "REQ-38214-8.2.4.3-001" "REQ-38214-8.2.4.3-004"]
def prsCongestion (cap : CongestionCap) (mu : Fin 4) (crAt limitAt : Nat → Cr) :
    Nat × Bool :=
  (congestionN cap mu, crLimitsMet crAt limitAt)

/-- `PRIV = r₁` with two reservations. -/
@[req "REQ-38214-8.2.4.2A-006" "REQ-38214-8.2.4.2A-007" "REQ-38214-8.2.4.2A-008"
  "REQ-38214-8.2.4.2A-012"]
def privEncode2 (r1 : Nat) : Nat := r1

/-- `PRIV = r₂ · N_SL-PRS + r₁` with three reservations. -/
@[req "REQ-38214-8.2.4.2A-009" "REQ-38214-8.2.4.2A-010" "REQ-38214-8.2.4.2A-013"
  "REQ-38214-8.2.4.2A-014"]
def privEncode3 (nPrs r1 r2 : Nat) : Nat := r2 * nPrs + r1

/-- Round trip of the three resource `PRIV`. -/
theorem privEncode3_decode (nPrs r1 r2 : Nat) (h1 : r1 < nPrs) :
    privEncode3 nPrs r1 r2 % nPrs = r1 ∧ privEncode3 nPrs r1 r2 / nPrs = r2 := by
  unfold privEncode3
  have hp : 0 < nPrs := by omega
  constructor
  · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1]
  · rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt h1, Nat.add_zero]

/-- The first SL PRS resource has the index of the sub-channel of the PSCCH; the
later ones come from `PRIV`, and resources beyond the `N` of `TRIV` are unused. -/
@[req "REQ-38214-8.2.4.2A-001" "REQ-38214-8.2.4.2A-005" "REQ-38214-8.2.4.2A-011"
  "REQ-38214-8.2.4.2A-015"]
def prsResources (maxNum nPrs pscchSubch triv priv : Nat) : List (Nat × Nat) :=
  let ids := if maxNum = 2 then [priv] else [priv % nPrs, priv / nPrs]
  (0, pscchSubch) :: (trivDecode triv).zip ids

/-- SL PRS slots are determined as for PSSCH, with SCI 1-B and
`sl-MaxNumPerReserveDedicatedSL-PRS-RP`, and repeat with the period. -/
@[req "REQ-38214-8.2.4.2A-002" "REQ-38214-8.2.4.2A-016" "REQ-38214-8.2.4.2A-017"]
def prsPeriodicSlots (m periodSlots : Nat) (counter : Option Nat) : List Nat :=
  periodicSlots m periodSlots (cResel counter)

/-! ### Checks -/

#guard psschSymbols { start := 0, length := 14 } 0 = (List.range 12).map (· + 1)
#guard psschSymbols { start := 0, length := 14, psfch := [11, 12] } 0 =
  (List.range 9).map (· + 1)
#guard candidateStarts { start := 0, length := 14, firstSecond := some (0, 7) } = [0, 7]
#guard trivEncode [1, 2] = some 32 ∧ trivDecode 32 = [1, 2]
#guard trivEncode [3, 25] = some 329
#guard trivDecode 329 = [3, 25]
#guard frivDecode2 10 (frivEncode2 10 4 5) = some (4, 5)
#guard frivEncode2 10 2 0 = 10
#guard frivDecode3 6 (frivEncode3 6 3 1 2) = some (3, 1, 2)
#guard crLimitsMet (fun _ => 0) (fun _ => 0)

end FiveGLean.TS38214.Sidelink
