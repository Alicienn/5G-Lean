/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.CellGroups
import FiveGLean.TS38214.CsiCommon

/-!
# TS 36.213 clause 6: random access procedure (physical layer)

* The parameters layer 1 receives before a non-synchronised preamble transmission (6).
* Timing after a preamble: the subframe of the Msg3 PUSCH, the deadline for a new preamble and
  the PDCCH order (6.1.1), for non-BL/CE and BL/CE UEs with their NTN offset.
* The random access response grant (6.2): field layout of the 20-bit grant and of the BL/CE
  grants, hopping, the fixed size resource block assignment and the TPC command (Table 6.2-1).

"First available UL subframe" is a parameter: `ulSubframe` tells which subframes are uplink
(or BL/CE uplink) subframes; the searched window is bounded by `horizon`.
-/

namespace FiveGLean.TS36213.RandomAccess

open FiveGLean.TS38214.Csi (ceilLog2)

/-! ### Information from higher layers (clause 6) -/

/-- The set type of the preamble sequence set. -/
inductive PreambleSet where
  | unrestricted
  | restricted
deriving DecidableEq, Repr

/-- What layer 1 receives from higher layers before a non-synchronised physical random access
procedure: the PRACH configuration and frequency position, and, for the primary cell, the
parameters that determine the root sequences and cyclic shifts of the preamble set. -/
@[req "REQ-36213-6-002" "REQ-36213-6-003" "REQ-36213-6-004"]
structure PrachParams where
  configIndex : Nat
  frequencyOffset : Nat
  logicalRootIndex : Nat
  cyclicShift : Nat
  setType : PreambleSet
deriving Repr

/-! ### Timing (clause 6.1.1) -/

/-- The first uplink subframe in `[from, from + horizon)`. -/
def firstUl (ulSubframe : Nat → Bool) (horizon first : Nat) : Option Nat :=
  ((List.range horizon).map (first + ·)).find? ulSubframe

/-- The first uplink subframe found is an uplink subframe not earlier than `first`. -/
theorem firstUl_spec (ul : Nat → Bool) (h first s : Nat) (hs : firstUl ul h first = some s) :
    ul s = true ∧ first ≤ s := by
  refine ⟨List.find?_some hs, ?_⟩
  have hm := List.mem_of_find?_eq_some hs
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hm
  omega

/-- The smallest value of `k_1`: 5 with reduced control plane latency enabled and supported,
6 otherwise. -/
def minK1 (reducedCpLatency : Bool) : Nat := if reducedCpLatency then 5 else 6

/-- Non-BL/CE Msg3: the PUSCH goes in the first uplink subframe `n + k_1` with `k_1` at least
`minK1`, when the UL delay field is 0, and in the next uplink subframe after it when the field
is 1. -/
@[req "REQ-36213-6.1.1-001" "REQ-36213-6.1.1-002"]
def msg3Subframe (ul : Nat → Bool) (horizon n : Nat) (reduced ulDelay : Bool) : Option Nat :=
  match firstUl ul horizon (n + minK1 reduced) with
  | none => none
  | some s => if ulDelay then firstUl ul horizon (s + 1) else some s

/-- The Msg3 subframe is an uplink subframe at least `minK1` after the response, and the UL
delay field moves it strictly later. -/
theorem msg3Subframe_spec (ul : Nat → Bool) (h n s : Nat) (reduced delay : Bool)
    (hs : msg3Subframe ul h n reduced delay = some s) :
    ul s = true ∧ n + minK1 reduced ≤ s := by
  unfold msg3Subframe at hs
  cases h1 : firstUl ul h (n + minK1 reduced) with
  | none => rw [h1] at hs; simp at hs
  | some t =>
    rw [h1] at hs
    have ht := firstUl_spec _ _ _ _ h1
    cases delay with
    | false =>
      simp at hs; subst hs; exact ht
    | true =>
      simp at hs
      have hs' := firstUl_spec _ _ _ _ hs
      exact ⟨hs'.1, by omega⟩

/-- The deadline, as a subframe number, for being ready to send a new preamble when the
response in subframe `n` does not answer the transmitted preamble (`n + 5`). -/
@[req "REQ-36213-6.1.1-003"]
def readyAfterOtherResponse (n : Nat) : Nat := n + 5

/-- The deadline when no response was received by the last subframe `n` of the response
window (`n + 4`); no deadline for a TDD serving cell not configured for PUSCH or PUCCH. -/
@[req "REQ-36213-6.1.1-004"]
def readyAfterNoResponse (n : Nat) (tddWithoutUplink : Bool) : Option Nat :=
  if tddWithoutUplink then none else some (n + 4)

/-- The value of `K_offset` of clause 6.1.1 for a BL/CE UE: the cell offset minus the UE
specific differential offset, zero when `k-Offset` is not configured. -/
def kOffset (cellOffset ueOffset : Nat) : Nat := cellOffset - ueOffset

/-- BL/CE Msg3 subframe: the first (BL/CE) uplink subframe from `n + k_1 + K_offset` when the
Msg3 repetition number is greater than one, with `k_1 = 6` for FDD when it is one. -/
@[req "REQ-36213-6.1.1-005"]
def msg3SubframeBlCe (ul : Nat → Bool) (horizon n k1 kOff : Nat) : Option Nat :=
  firstUl ul horizon (n + k1 + kOff)

/-- BL/CE Msg3 with the UL delay field set: the next uplink subframe after
`n + k_1 + K_offset + Δ` (the clause does not define `Δ`, see AMB-3621301). -/
@[req "REQ-36213-6.1.1-006" "REQ-36213-6.1.1-007"]
def msg3SubframeBlCeDelayed (ul : Nat → Bool) (horizon n k1 kOff delta : Nat) : Option Nat :=
  firstUl ul horizon (n + k1 + kOff + delta + 1) -- see AMB-3621301

/-- The delayed subframe is later than the undelayed one. -/
theorem delayed_lt (ul : Nat → Bool) (h n k1 kOff delta s t : Nat)
    (hs : msg3SubframeBlCe ul h n k1 kOff = some s)
    (ht : msg3SubframeBlCeDelayed ul h n k1 kOff delta = some t) :
    n + k1 + kOff + delta < t ∧ n + k1 + kOff ≤ s := by
  have h1 := firstUl_spec _ _ _ _ hs
  have h2 := firstUl_spec _ _ _ _ ht
  exact ⟨by omega, h1.2⟩

/-- The PRACH coverage enhancement level. -/
abbrev CeLevel := Fin 4

/-- BL/CE deadline after a response, ending in subframe `n`, that does not answer the
transmitted preamble: `n + 5 + K_offset`. -/
@[req "REQ-36213-6.1.1-008"]
def readyAfterOtherResponseBlCe (n kOff : Nat) : Nat := n + 5 + kOff

/-- Why a BL/CE UE gives up waiting for the response. -/
inductive RarFailure where
  /-- No response received by the last subframe `n` of the window. -/
  | noResponse
  /-- No MPDCCH scheduling a response received by subframe `n`. -/
  | noMpdcch
  /-- An MPDCCH with RA-RNTI was detected but the transport block ending in `n` failed. -/
  | decodeFailed
deriving DecidableEq, Repr

/-- BL/CE deadline: levels 0 and 1 react to a missing response; levels 2 and 3 react to a
missing MPDCCH or an undecodable transport block; all with `n + 4 + K_offset`. -/
@[req "REQ-36213-6.1.1-009" "REQ-36213-6.1.1-010" "REQ-36213-6.1.1-011"]
def readyAfterFailureBlCe (level : CeLevel) (f : RarFailure) (n kOff : Nat) : Option Nat :=
  if level.val ≤ 1 then
    if f = .noResponse then some (n + 4 + kOff) else none
  else
    if f = .noResponse then none else some (n + 4 + kOff)

/-- A deadline is always 4 subframes plus the offset after the failure. -/
theorem readyAfterFailureBlCe_eq (level : CeLevel) (f : RarFailure) (n kOff d : Nat)
    (h : readyAfterFailureBlCe level f n kOff = some d) : d = n + 4 + kOff := by
  unfold readyAfterFailureBlCe at h
  split at h <;> split at h <;> simp at h <;> omega

/-- A PDCCH order received in subframe `n`: the preamble goes in the first subframe from
`n + k_2` (`k_2 ≥ 6`) that has a PRACH resource. -/
@[req "REQ-36213-6.1.1-012"]
def pdcchOrderSubframe (prach : Nat → Bool) (horizon n : Nat) : Option Nat :=
  firstUl prach horizon (n + 6)

/-- The BL/CE PDCCH order adds the cell offset `K_cell_offset`. -/
@[req "REQ-36213-6.1.1-013"]
def pdcchOrderSubframeBlCe (prach : Nat → Bool) (horizon n kCellOffset : Nat) : Option Nat :=
  firstUl prach horizon (n + 6 + kCellOffset)

/-- The serving cell of the preamble of a PDCCH order: the carrier indicator value when the
UE has several TAGs and the carrier indicator field configured, the scheduling cell
otherwise. -/
@[req "REQ-36213-6.1.1-014"]
def pdcchOrderCell (multipleTags cifConfigured : Bool) (cif schedulingCell : Nat) : Nat :=
  if multipleTags ∧ cifConfigured then cif else schedulingCell

/-! ### Random access response grant (clause 6.2) -/

/-- The fields of the 20-bit grant of a non-BL/CE UE, most significant first. With
non-contention based random access and `pusch-EnhancementsConfig` the 3 bits carry the Msg3
repetition number instead of the TPC command. -/
def rarGrantFields (ncbraEnhanced : Bool) : List (String × Nat) :=
  [("hopping", 1), ("rbAssignment", 10), ("truncatedMcs", 4),
   (if ncbraEnhanced then "repetition" else "tpc", 3), ("ulDelay", 1), ("csiRequest", 1)]

/-- The grant of a non-BL/CE UE has 20 bits. -/
theorem rarGrantFields_length (b : Bool) : ((rarGrantFields b).map Prod.snd).sum = 20 := by
  cases b <;> rfl

/-- The narrowband count `⌊N_RB^UL / 6⌋` and the index width `⌈log₂ N_NB⌉`. -/
def narrowbandBits (nRbUl : Nat) : Nat := ceilLog2 (nRbUl / 6)

/-- Table 6-2 for CEModeA: the sizes of the grant fields, with `b` the narrowband index
width. -/
def rarGrantCeA (b : Nat) : List Nat := [b, 4, 2, 3, 0, 3, 1, 1, 2, 4 - b]

/-- Table 6-2 for CEModeB. -/
def rarGrantCeB : List Nat := [2, 3, 3, 0, 2, 0, 0, 0, 2, 0]

/-- The CEModeA grant has 20 bits for every index width of at most 4, and the CEModeB grant
12 bits. -/
theorem rarGrantCe_length (b : Nat) (hb : b ≤ 4) :
    (rarGrantCeA b).sum = 20 ∧ rarGrantCeB.sum = 12 := by
  unfold rarGrantCeA rarGrantCeB
  simp only [List.sum_cons, List.sum_nil]
  omega

/-- Table 6.2-F for CEModeA early data transmission. -/
def rarGrantEdtA (b : Nat) : List Nat := [b, 5, 2, 3, 1, 1, b, 8 - 2 * b]

/-- Table 6.2-F for CEModeB early data transmission. -/
def rarGrantEdtB : List Nat := [3, 3, 3, 0, 0, 0, 3, 0]

/-- The early data transmission grants also have 20 and 12 bits. -/
theorem rarGrantEdt_length (b : Nat) (hb : b ≤ 4) :
    (rarGrantEdtA b).sum = 20 ∧ rarGrantEdtB.sum = 12 := by
  unfold rarGrantEdtA rarGrantEdtB
  simp only [List.sum_cons, List.sum_nil]
  omega

/-- A UE using the random access response grant transmits Msg3 (and retransmits the same
transport block) with the single antenna port scheme. -/
inductive UplinkScheme where
  | singleAntennaPort
  | closedLoopSpatialMultiplexing
deriving DecidableEq, Repr

/-- See `UplinkScheme`. -/
@[req "REQ-36213-6.2-001"]
def msg3Scheme : UplinkScheme := .singleAntennaPort

/-- Msg3 uses PUSCH frequency hopping exactly when the hopping bit is 1 and the uplink
resource allocation is type 0. -/
@[req "REQ-36213-6.2-002"]
def msg3Hopping (fhBit : Bool) (allocationType : Nat) : Bool := fhBit && allocationType == 0

/-- Hopping is never applied to an allocation of another type. -/
theorem msg3Hopping_type0 (fh : Bool) (t : Nat) (h : msg3Hopping fh t = true) :
    fh = true ∧ t = 0 := by
  unfold msg3Hopping at h
  simpa using h

/-- The fixed size (10 bit) resource block assignment of the grant: `b = ⌈log₂ (N (N+1) / 2)⌉`
least significant bits for a bandwidth of at most 44 resource blocks, and otherwise the 10
bits with `b - 10` zero bits inserted after the hopping bits; the result is read as a DCI
format 0 resource block assignment. -/
def rbAssignmentBits (nRb : Nat) : Nat := ceilLog2 (nRb * (nRb + 1) / 2)

/-- The field interpreted as a DCI format 0 assignment (value of the RIV bits). -/
@[req "REQ-36213-6.2-003"]
def expandAssignment (nRb hopBits field : Nat) : Nat :=
  if nRb ≤ 44 then field % 2 ^ rbAssignmentBits nRb
  else
    let low := field % 2 ^ (10 - hopBits)
    let high := field / 2 ^ (10 - hopBits)
    low + high * 2 ^ (10 - hopBits + (rbAssignmentBits nRb - 10))

/-- With a narrow bandwidth the expanded value fits in `b` bits. -/
theorem expandAssignment_narrow (nRb hop field : Nat) (h : nRb ≤ 44) :
    expandAssignment nRb hop field < 2 ^ rbAssignmentBits nRb := by
  unfold expandAssignment
  rw [ite_eq_left h]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- A 44 resource block uplink still has a 10 bit assignment, so no bit is discarded. -/
theorem rbAssignmentBits_44 : rbAssignmentBits 44 = 10 := by decide

/-- Table 6.2-1: the TPC command `δ_msg2` of the grant, in dB. -/
@[req "REQ-36213-6.2-004"]
def tpcMsg2 (field : Fin 8) : Int := 2 * (field.val : Int) - 6

/-- Table 6.2-1 covers -6 dB to 8 dB in steps of 2 dB. -/
theorem tpcMsg2_table : (List.finRange 8).map tpcMsg2 = [-6, -4, -2, 0, 2, 4, 6, 8] := by decide

/-- A BL/CE UE in CEModeB interpreting the response treats the UL delay field as 0. -/
@[req "REQ-36213-6.2-005"]
def ulDelayOf (ceModeB field : Bool) : Bool := if ceModeB then false else field

end FiveGLean.TS36213.RandomAccess
