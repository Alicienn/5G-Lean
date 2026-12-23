/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.PdschSchemes

/-!
# TS 36.213 clause 7.1: general PDSCH reception rules

Repetition of a PDSCH over subframes, slots or subslots, the resource blocks and control
fields that stay the same across the repetitions, the eIMTA and NTN restrictions, the presence
of the carrier indicator field, and the decode and skip rules of the clause. The DCI and
scheme combinations of the clause are in `FiveGLean.TS36213.PdschSchemes`.
-/

namespace FiveGLean.TS36213.Pdsch

/-! ### Repetitions -/

/-- The `k` subframes, slots or subslots a repeated PDSCH occupies from `n`: the first `k`
downlink units at or after `n`, in the increasing order in which `dl` lists them. -/
def repetitionUnits (dl : List Nat) (n k : Nat) : List Nat := (dl.filter (n ≤ ·)).take k

/-- There are at most `k` repetitions, all at or after `n` and all in downlink units. -/
theorem repetitionUnits_spec (dl : List Nat) (n k : Nat) :
    (repetitionUnits dl n k).length ≤ k ∧ ∀ u ∈ repetitionUnits dl n k, n ≤ u ∧ u ∈ dl := by
  refine ⟨List.length_take_le _ _, fun u hu => ?_⟩
  have h := List.mem_filter.mp (List.mem_of_mem_take hu)
  exact ⟨of_decide_eq_true h.2, h.1⟩

/-- A downlink unit of clause 7.1 repetitions on an FDD or TDD cell. An MBSFN subframe is left
out in transmission modes 1 to 8, an uplink subframe always. -/
def isRepetitionSubframe (tmAtMost8 mbsfn dlOrSpecial : Bool) : Bool :=
  dlOrSpecial && !(tmAtMost8 && mbsfn)

/-- Subframes of the repetition of a subframe PDSCH: the `k` consecutive downlink units from
`n`, `k` given by the repetition number field. -/
@[req "REQ-36213-7.1-002" "REQ-36213-7.1-015"]
def subframeRepetitions (tmAtMost8 : Bool) (mbsfn dlOrSpecial : Nat → Bool) (horizon n k : Nat) :
    List Nat :=
  repetitionUnits ((List.range horizon).filter fun u =>
    isRepetitionSubframe tmAtMost8 (mbsfn u) (dlOrSpecial u)) n k

/-- No uplink subframe, and no MBSFN subframe in modes 1 to 8, carries a repetition. -/
theorem subframeRepetitions_subframe (tm8 : Bool) (mbsfn dls : Nat → Bool) (h n k u : Nat)
    (hu : u ∈ subframeRepetitions tm8 mbsfn dls h n k) :
    n ≤ u ∧ dls u = true ∧ (tm8 = true → mbsfn u = false) := by
  obtain ⟨h1, h2⟩ := (repetitionUnits_spec _ n k).2 u hu
  have h3 := (List.mem_filter.mp h2).2
  simp only [isRepetitionSubframe, Bool.and_eq_true] at h3
  refine ⟨h1, h3.1, fun htm => ?_⟩
  cases hm : mbsfn u
  · rfl
  · simp [htm, hm] at h3

/-- Slots or subslots of the repetition of a slot or subslot PDSCH. On an FDD cell subslot 0 of a
subframe is not counted when the CFI is 2 or 3. -/
@[req "REQ-36213-7.1-006"]
def slotRepetitions (skipSubslot0 : Nat → Bool) (dl : Nat → Bool) (horizon n k : Nat) :
    List Nat :=
  repetitionUnits ((List.range horizon).filter fun u => dl u && !skipSubslot0 u) n k

/-- Under repetition at most two layers are expected. -/
def repetitionLayersExpected (k layers : Nat) : Bool := !(1 < k) || layers ≤ 2

/-- With the repetition restriction set, the truncated field names MCS indices 0 to 15. -/
@[req "REQ-36213-7.1-003" "REQ-36213-7.1-008"]
def mcsFromTruncated (restriction : Bool) (field : Nat) : Option Nat :=
  if restriction ∧ field < 16 then some field else none

/-- A restricted MCS index is at most 15. -/
theorem mcsFromTruncated_le (r : Bool) (f i : Nat) (h : mcsFromTruncated r f = some i) :
    i ≤ 15 := by
  unfold mcsFromTruncated at h
  split at h
  · rename_i hc; simp only [Option.some.injEq] at h; omega
  · simp at h

/-- The value used for each of the `k` repetitions of a field sent once: resource blocks,
the DMRS position and quasi co-location indicator, the precoding information and the TPMI. -/
@[req "REQ-36213-7.1-004" "REQ-36213-7.1-012" "REQ-36213-7.1-009" "REQ-36213-7.1-010"]
def acrossRepetitions {α : Type} (value : α) (k : Nat) : List α := List.replicate k value

/-- The same as `acrossRepetitions`, for the transmit precoder matrix indication of format
7-1D. -/
@[req "REQ-36213-7.1-011"]
def tpmiAcrossRepetitions (tpmi : Nat) (k : Nat) : List Nat := acrossRepetitions tpmi k

/-- All repetitions see one value. -/
theorem acrossRepetitions_const {α : Type} (v x : α) (k : Nat)
    (h : x ∈ acrossRepetitions v k) : x = v :=
  (List.mem_replicate.mp h).2

/-- The DMRS position indicator a UE assumes for formats 7-1F and 7-1G under repetition. -/
@[req "REQ-36213-7.1-007"]
def assumedDmrsPositionIndicator (format : DlFormat) (received : Nat) : Nat :=
  if format = .f7_1F ∨ format = .f7_1G then 0 else received

/-- Formats 7-1F and 7-1G are read as if the DMRS position indicator were 0. -/
theorem assumedDmrsPositionIndicator_71F (v : Nat) :
    assumedDmrsPositionIndicator .f7_1F v = 0 ∧ assumedDmrsPositionIndicator .f7_1G v = 0 := by
  constructor <;> rfl

/-- Whether two repetitions may be assumed to use the same precoder: always on an FDD cell,
and on a TDD cell only within one interval between the guard periods of two adjacent special
subframes. -/
@[req "REQ-36213-7.1-013" "REQ-36213-7.1-014"]
def mayAssumeSamePrecoder (fdd : Bool) (intervalOf : Nat → Nat) (a b : Nat) : Bool :=
  fdd || intervalOf a == intervalOf b

/-- The assumption is an equivalence on the repetitions, as a precoder equality must be. -/
theorem mayAssumeSamePrecoder_equiv (fdd : Bool) (iv : Nat → Nat) :
    Equivalence (fun a b => mayAssumeSamePrecoder fdd iv a b = true) := by
  cases fdd
  · refine ⟨fun _ => ?_, fun h => ?_, fun h1 h2 => ?_⟩
    · simp [mayAssumeSamePrecoder]
    · simp only [mayAssumeSamePrecoder, Bool.false_or, beq_iff_eq] at h ⊢; exact h.symm
    · simp only [mayAssumeSamePrecoder, Bool.false_or, beq_iff_eq] at h1 h2 ⊢
      exact h1.trans h2
  · exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-! ### Restrictions on what is received -/

/-- Kind of a subframe according to an UL/DL configuration. -/
inductive TddKind where
  | downlink
  | uplink
  | special
deriving DecidableEq, Repr

/-- Under eIMTA a repeated grant in a subframe that is uplink or special by the SIB
configuration but downlink by the eIMTA-RNTI configuration is discarded. -/
@[req "REQ-36213-7.1-005"]
def discardRepeatedGrant (eimta : Bool) (k : Nat) (bySib byEimta : TddKind) : Bool :=
  eimta && decide (1 < k) && (bySib != .downlink) && (byEimta == .downlink)

/-- Grants without repetition are never discarded by this rule. -/
theorem discardRepeatedGrant_single (e : Bool) (s d : TddKind) :
    discardRepeatedGrant e 1 s d = false := by
  simp [discardRepeatedGrant]

/-- On an NTN FDD cell with disabled HARQ feedback, no new assignment for the same HARQ process
is expected in the three subframes after the PDSCH ending in `n`. -/
@[req "REQ-36213-7.1-016"]
def ntnSameProcessExpected (feedbackDisabled : Bool) (n u : Nat) : Bool :=
  !(feedbackDisabled && decide (n + 1 ≤ u ∧ u ≤ n + 3))

/-- From subframe `n + 4` on the process may be used again. -/
theorem ntnSameProcessExpected_after (d : Bool) (n u : Nat) (h : n + 4 ≤ u) :
    ntnSameProcessExpected d n u = true := by
  have : ¬ (n + 1 ≤ u ∧ u ≤ n + 3) := by omega
  simp [ntnSameProcessExpected, this]

/-- A BL/CE UE decoding SystemInformationBlockType2 treats the subframes where it is scheduled
as non-MBSFN subframes. -/
@[req "REQ-36213-7.1-017"]
def assumedMbsfnForSib2 (sib2Scheduled mbsfn : Bool) : Bool := mbsfn && !sib2Scheduled

/-- No positioning reference signals are assumed in resource blocks of a PDSCH for SI-RNTI or
P-RNTI with format 1A or 1C. -/
@[req "REQ-36213-7.1-018"]
def mayAssumeNoPrs (siOrPRnti : Bool) (format : DlFormat) : Bool :=
  siOrPRnti && (format == .f1A || format == .f1C)

/-- Whether the carrier indicator field is present, for a UE configured with it: never in the
common search space, and in the UE-specific search space when the CRC is scrambled by C-RNTI
or SPS C-RNTI. -/
@[req "REQ-36213-7.1-019" "REQ-36213-7.1-020"]
def cifPresent (space : SearchSpace) (cOrSpsRnti : Bool) : Option Bool :=
  if space = .common then some false
  else if space = .ueSpecific ∧ cOrSpsRnti then some true
  else none

/-- The common search space never carries the carrier indicator field. -/
theorem cifPresent_common (r : Bool) : cifPresent .common r = some false := rfl

/-- The serving cell whose PDSCH is decoded follows the carrier indicator value of the
control channel. -/
@[req "REQ-36213-7.1-048"]
def pdschCell (cifConfigured : Bool) (scheduling cif : Nat) : Nat :=
  if cifConfigured then cif else scheduling

/-- A format 1A assignment in transmission modes 3, 4, 8, 9 or 10 is for transport block 1 and
disables transport block 2. -/
@[req "REQ-36213-7.1-049"]
def format1AEnabledTbs (mode : Nat) : Option (Bool × Bool) :=
  if mode = 3 ∨ mode = 4 ∨ mode = 8 ∨ mode = 9 ∨ mode = 10 then some (true, false) else none

/-- What a detected control channel or configured grant makes the UE decode, and when. -/
structure Assignment where
  format : DlFormat
  crcSps : Bool
  channelEpdcch : Bool
  channelSpdcch : Bool
  ueSpecificSpace : Bool

/-- A PDSCH assigned by C-RNTI is decoded in the subframe of the assignment, for the MBSFN
subframe cases of transmission modes 9 and 10. -/
@[req "REQ-36213-7.1-050"]
def cRntiDecodeFormat (a : Assignment) : Bool :=
  !a.crcSps && !a.channelSpdcch && (a.format == .f1A || a.format == .f2C || a.format == .f2D)

/-- SPS C-RNTI grants that make the UE decode in the same subframe, slot or subslot. -/
@[req "REQ-36213-7.1-054"]
def spsDecodes (shortProcessing : Bool) (a : Assignment) : Bool :=
  let f := a.format
  let is1A := f == .f1A || f == .f2C || f == .f2D
  let is71 := f == .f7_1F || f == .f7_1G
  a.crcSps &&
    if a.channelSpdcch then is71
    else if a.channelEpdcch then is1A
    else (is1A || is71) && !(shortProcessing && is1A && a.ueSpecificSpace)

/-- With short processing time, a format 1A in the UE-specific search space is not decoded from
a PDCCH. -/
theorem spsDecodes_shortProcessing (a : Assignment) (h : a.channelSpdcch = false)
    (he : a.channelEpdcch = false) (hf : a.format = .f1A) (hu : a.ueSpecificSpace = true) :
    spsDecodes true a = false := by
  simp [spsDecodes, h, he, hf, hu]

/-- The activation DCI of format 2D or 7-1G gives the scrambling identity and `n_SCID` of the
later PDSCH without a control channel. -/
structure SpsScrambling where
  nScid : Fin 2
  nId : Nat

/-- A configured PDSCH reuses the values of the activation DCI. -/
@[req "REQ-36213-7.1-055"]
def spsWithoutPdcchScrambling (activation : SpsScrambling) (occasion : Nat) : SpsScrambling :=
  let _ := occasion
  activation

/-- HARQ-ACK is reported for both the subframe PDSCH and the slot or subslot PDSCH, whether or
not the UE can decode them together. -/
@[req "REQ-36213-7.1-033"]
def harqAckFor (subframePdsch slotPdsch : Bool) : List Bool :=
  [subframePdsch, slotPdsch]

/-- A subframe PDSCH may be skipped in the last `wDl` subframes of a short TTI UE that detected
a slot or subslot assignment, when the skipping capability indicates it. -/
@[req "REQ-36213-7.1-034"]
def maySkipSubframePdsch (capability slotAssignment : Bool) (wDl ago : Nat) : Bool :=
  capability && slotAssignment && decide (ago < wDl)

/-- The skip window is empty when `W_DL` is 0. -/
theorem maySkipSubframePdsch_zero (c s : Bool) (ago : Nat) :
    maySkipSubframePdsch c s 0 ago = false := by
  simp [maySkipSubframePdsch]

/-- With formats 7-1F and 7-1G that indicate no reference signal in subslot `n`, the reference
signals of subslot `n - 1` are assumed present in the PRGs where the PDSCH is mapped. -/
@[req "REQ-36213-7.1-035"]
def mayAssumeUeRsInPreviousSubslot (rsAbsentInN : Bool) (prgs : List Nat) : List Nat :=
  if rsAbsentInN then prgs else []

/-- HARQ-ACK for subslot `n` is still sent when no format 7-1F or 7-1G arrived in the subslot
before, even though the assignment cannot be used. -/
@[req "REQ-36213-7.1-036"]
def harqAckForUnusableGrant (previousSubslotGrant : Bool) : Bool := !previousSubslotGrant

/-- With short processing time, common and UE-specific search space assignments whose HARQ-ACK
is due in the same subframe are not expected together. -/
@[req "REQ-36213-7.1-037"]
def shortProcessingExpected (commonAckAt ueAckAt : Nat) : Bool := commonAckAt != ueAckAt

/-- Under an EN-DC or NE-DC TDM pattern, common and UE-specific space PDSCH whose HARQ-ACK is
in the same subframe are not expected. -/
@[req "REQ-36213-7.1-040"]
def tdmPatternExpected (tdmPattern : Bool) (commonAckAt ueAckAt : Nat) : Bool :=
  !tdmPattern || shortProcessingExpected commonAckAt ueAckAt

/-- Without a TDM pattern the rule restricts nothing. -/
theorem tdmPatternExpected_false (a b : Nat) : tdmPatternExpected false a b = true := rfl

/-- A UE that did not receive all assigned resource blocks may skip decoding, unless it can
receive the blocks of an assignment that partly collides with PBCH or synchronization signals
and has indicated that capability. -/
@[req "REQ-36213-7.1-038" "REQ-36213-7.1-039"]
def maySkipPartiallyReceived (missingBlocks collidesWithSsb capability : Bool) : Bool :=
  missingBlocks && !(collidesWithSsb && capability)

/-- A UE with the collision handling capability decodes an assignment that partly collides. -/
theorem maySkipPartiallyReceived_capable (m : Bool) :
    maySkipPartiallyReceived m true true = false := by
  cases m <;> rfl

/-! ### MUST interference (clause 7.1) -/

/-- Assumptions about MUST interference when the DCI indicates it: the same starting symbol as
the PDSCH and, in transmission modes 8 to 10, the same `n_SCID` and scrambling identity. -/
structure MustAssumption where
  startSymbol : Nat
  scrambling : Option SpsScrambling

/-- The assumptions a UE may make for the interference of a PDSCH in transmission mode
`mode`. -/
@[req "REQ-36213-7.1-061" "REQ-36213-7.1-062"]
def mustAssumption (mode startSymbol : Nat) (scrambling : SpsScrambling) : MustAssumption :=
  { startSymbol, scrambling := if 8 ≤ mode ∧ mode ≤ 10 then some scrambling else none }

/-- The scrambling assumption exists only in modes 8 to 10. -/
theorem mustAssumption_modes (mode s : Nat) (c : SpsScrambling)
    (h : (mustAssumption mode s c).scrambling.isSome = true) : 8 ≤ mode ∧ mode ≤ 10 := by
  unfold mustAssumption at h
  split at h
  · rename_i hm; exact hm
  · simp at h

/-! ### Which assignments are decoded (clause 7.1) -/

/-- The downlink control channels. -/
inductive ControlChannel where
  | pdcch
  | epdcch
  | spdcch
deriving DecidableEq, Repr

/-- Whether a DCI format detected on a channel assigns a PDSCH decoded in the same subframe,
slot or subslot: PDCCH carries formats 1 to 2D and 7-1, EPDCCH the same without 1C and 7-1,
SPDCCH only 7-1. MBSFN and LAA configured subframes are excluded. -/
@[req "REQ-36213-7.1-001"]
def decodesAssignment (excludedSubframe : Bool) (ch : ControlChannel) (f : DlFormat) : Bool :=
  let unicast := f == .f1 || f == .f1A || f == .f1B || f == .f1D || f == .f2 || f == .f2A
    || f == .f2B || f == .f2C || f == .f2D
  let short := f == .f7_1A || f == .f7_1B || f == .f7_1C || f == .f7_1D || f == .f7_1E
    || f == .f7_1F || f == .f7_1G
  !excludedSubframe && match ch with
    | .pdcch => unicast || f == .f1C || short
    | .epdcch => unicast
    | .spdcch => short

/-- SPDCCH assignments are never for subframe formats, and EPDCCH ones never for slot
formats. -/
theorem decodesAssignment_disjoint (x : Bool) (f : DlFormat) :
    (decodesAssignment x .spdcch f && decodesAssignment x .epdcch f) = false := by
  cases x <;> cases f <;> rfl

end FiveGLean.TS36213.Pdsch
