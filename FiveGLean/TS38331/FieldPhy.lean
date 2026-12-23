/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 6.3.2: physical layer configuration fields

Bandwidth parts, common downlink and uplink configuration, PDCCH, PUCCH,
PUSCH, SRS, SPS and NTN fields.
-/

namespace FiveGLean.TS38331.FieldPhy

open FiveGLean.Spec

/-! ## Bandwidth parts and carriers -/

/-- A resource indicator value in a grid of 275 resource blocks
(TS 38.214), giving start and length. -/
@[req "REQ-38331-6.3.2-011" "REQ-38331-6.3.2-419" "REQ-38331-6.3.2-420" "REQ-38331-6.3.2-421"]
def decodeRiv (riv : Nat) : Nat × Nat :=
  let q := riv / 275
  let r := riv % 275
  if q + r < 275 then (r, q + 1) else (274 - r, 275 - q + 1)

/-- The encoder the decoding inverts, for allocations that fit the grid. -/
def encodeRiv (start length : Nat) : Nat :=
  if length - 1 ≤ 137 then 275 * (length - 1) + start
  else 275 * (275 - length + 1) + (275 - 1 - start)

theorem decode_encode_short (s l : Nat) (hl : 1 ≤ l) (hs : l - 1 ≤ 137) (h : s + l ≤ 275) :
    decodeRiv (encodeRiv s l) = (s, l) := by
  have e : encodeRiv s l = 275 * (l - 1) + s := by simp [encodeRiv, hs]
  have hq : (275 * (l - 1) + s) / 275 = l - 1 := by omega
  have hr : (275 * (l - 1) + s) % 275 = s := by omega
  unfold decodeRiv
  rw [e]
  dsimp only
  rw [hq, hr]
  have : l - 1 + s < 275 := by omega
  rw [ite_eq_left this]
  have : l - 1 + 1 = l := by omega
  rw [this]

/-- With a 12 or 20 resource block transmission bandwidth: the
`carrierBandwidth` that the network configures, and the bandwidth that the UE
uses. -/
@[req "REQ-38331-6.3.2-418"]
def reducedBandwidth (twelve : Bool) : Nat × Nat := if twelve then (15, 12) else (25, 20)

/-! ## Downlink dedicated and common -/

/-- At most eight failure detection resources for cell and beam link
failure. -/
@[req "REQ-38331-6.3.2-016"]
def failureDetectionValid (resources : Nat) : Bool := decide (resources ≤ 8)

@[req "REQ-38331-6.3.2-496" "REQ-38331-6.3.2-497" "REQ-38331-6.3.2-498"]
def spsSettings (table : Nat) (lowSe : Bool) (lowSeTable harq : Nat) (extended : Option Nat) :
    Nat × Nat :=
  (if lowSe then lowSeTable else table, extended.getD harq)

/-- `enableRA-PrioritizationForSlicing` chooses which of the two random access
prioritisations applies. -/
@[req "REQ-38331-6.3.2-018" "REQ-38331-6.3.2-019" "REQ-38331-6.3.2-020"]
def prioritisation {α : Type} (slicingOverrides : Bool) (slicing accessIdentity : α) : α :=
  if slicingOverrides then slicing else accessIdentity

/-- The MCS indices and repetition numbers for Msg3 repetition, with the values
that apply when the fields are absent. -/
@[req "REQ-38331-6.3.2-021" "REQ-38331-6.3.2-022"]
def msg3Repetition (mcs repetitions : Option (List Nat)) : List Nat × List Nat :=
  (mcs.getD [0, 1, 2, 3, 4, 5, 6, 7], repetitions.getD [1, 2, 3, 4])

/-- A UE indicated to use SBFD random access for CFRA derives the second PRACH
occasions from `sbfd-RACH-Config`. -/
@[req "REQ-38331-6.3.2-023"]
def secondPrachOccasions {α : Type} (indicatedSbfdCfra : Bool) (sbfdRachConfig : Option α) :
    Option α :=
  if indicatedSbfdCfra then sbfdRachConfig else none

/-- The number of paging occasions mapping to one PEI is a multiple of Ns when
larger. -/
@[req "REQ-38331-6.3.2-127"]
def peiValid (perPei ns : Nat) : Bool := decide (perPei ≤ ns) || perPei % ns == 0

/-- The EPRE ratios of LP-WUS and LP-SS, in dB. -/
@[req "REQ-38331-6.3.2-128" "REQ-38331-6.3.2-129" "REQ-38331-6.3.2-130" "REQ-38331-6.3.2-131"]
def epreValid (wusLarger ssLarger : Bool) (wus ss : Int) : Bool :=
  if wusLarger == ssLarger then decide (wus - ss ≤ 3 ∧ ss - wus ≤ 3)
  else if !wusLarger then decide (-6 ≤ ss - wus ∧ ss - wus ≤ 0) else true

@[req "REQ-38331-6.3.2-132"]
def overlaidSequencePresent (fr1 : Bool) (overlaid m : Nat) (present : Bool) : Bool :=
  !(fr1 && overlaid == 16 / m) || present

/-! ## Frequency information -/

/-- Without the SSB frequency, the SSB related parameters are absent. -/
@[req "REQ-38331-6.3.2-143"]
def ssbParametersValid (ssbFrequency ssbParameters : Bool) : Bool := ssbFrequency || !ssbParameters

@[req "REQ-38331-6.3.2-144"]
def referenceCellValid (isSCell activated : Bool) : Bool := !isSCell || activated

/-- The extended band list has one entry per entry of the original, in the
same order. -/
@[req "REQ-38331-6.3.2-145" "REQ-38331-6.3.2-150"]
def bandListsValid (base extended : List Nat) : Bool := base.length == extended.length

structure UlCarrierNs where
  /-- NS_55 or NS_57 is applicable for this carrier. -/
  applicable : Bool
  ns : Nat
  deriving Repr, DecidableEq

/-- Band n77: when NS_55 or NS_57 applies for some uplink carrier, such a carrier
is configured with NS_55, NS_57 or NS_01 and the others with NS_01. -/
@[req "REQ-38331-6.3.2-146"]
def nsValid (carriers : List UlCarrierNs) : Bool :=
  !carriers.any (·.applicable)
    || carriers.all fun c => if c.applicable then [55, 57, 1].contains c.ns else c.ns == 1

/-- The first listed band that the UE supports. -/
@[req "REQ-38331-6.3.2-149" "REQ-38331-6.3.2-151"]
def bandFor (listed supported : List Nat) : Option Nat := listed.find? supported.contains

/-- The maximum power on a serving cell: in FR2 that of the RF requirements,
`p-Max` being ignored; in FR1 also limited by `p-Max` and by `p-NR-FR1` and
`p-UE-FR1`. -/
@[req "REQ-38331-6.3.2-147" "REQ-38331-6.3.2-148" "REQ-38331-6.3.2-152"]
def maximumPower (fr2 : Bool) (pMax : Option Int) (rfLimit : Int) (fr1Limits : List Int) : Int :=
  if fr2 then rfLimit else fr1Limits.foldl min ((pMax.map (min rfLimit)).getD rfLimit)

/-- In FR2 `p-Max` has no effect. -/
theorem fr2_ignores_pmax (p q : Option Int) (l : Int) (o : List Int) :
    maximumPower true p l o = maximumPower true q l o := rfl

/-! ## NTN -/

inductive NtnField where
  | ephemerisInfo
  | epochTime
  | ulSyncValidity
  | taCommon
  | taCommonDrift
  | taCommonDriftVariant
  | other
  deriving Repr, DecidableEq

/-- Changes to these fields are neither notified nor change the value tag. -/
@[req "REQ-38331-6.3.2-227" "REQ-38331-6.3.2-228" "REQ-38331-6.3.2-229" "REQ-38331-6.3.2-231"]
def countsForSiChange (f : NtnField) : Bool := f == .other

@[req "REQ-38331-6.3.2-232" "REQ-38331-6.3.2-233"]
theorem ta_changes_not_notified :
    countsForSiChange .taCommonDrift = false ∧ countsForSiChange .taCommonDriftVariant = false :=
  ⟨rfl, rfl⟩

/-- The UE may include a TA report in a CG-SDT procedure when `ta-Report` is
configured. -/
@[req "REQ-38331-6.3.2-234"]
def mayIncludeTaReport (configured cgSdt : Bool) : Bool := configured && cgSdt

/-! ## PDCCH and search spaces -/

/-- The state of an (e)RedCap UE that is not connected, as far as paging
matters. -/
structure RedCapState where
  idle : Bool
  sdtOngoing : Bool := false
  t319aRunning : Bool := false
  cgSdtSelected : Bool := false
  extendedCgSdtPeriodicity : Bool := false
  deriving Repr, DecidableEq

/-- When the RedCap initial BWP lacks the CD-SSB and CORESET#0, whether the UE
has to monitor paging in the initial BWP that includes CORESET#0. -/
@[req "REQ-38331-6.3.2-248" "REQ-38331-6.3.2-249"]
def monitorsPagingInInitialBwp (redCapBwpHasCdSsbAndCoreset0 : Bool) (s : RedCapState) : Bool :=
  !redCapBwpHasCdSsbAndCoreset0 &&
    (if s.sdtOngoing then
      !s.idle && !s.t319aRunning && s.cgSdtSelected && s.extendedCgSdtPeriodicity
    else true)

inductive DlBwp where
  | redCapInitial
  | initial
  deriving Repr, DecidableEq

/-- The BWP where an (e)RedCap UE that is not connected receives MCCH, MTCH,
other system information and SIB1: the initial BWP when the RedCap one lacks the
CD-SSB or CORESET#0. -/
@[req "REQ-38331-6.3.2-250" "REQ-38331-6.3.2-251" "REQ-38331-6.3.2-252"
  "REQ-38331-6.3.2-253"]
def broadcastBwp (redCapBwpHasCdSsbAndCoreset0 : Bool) : DlBwp :=
  if redCapBwpHasCdSsbAndCoreset0 then .redCapInitial else .initial

@[req "REQ-38331-6.3.2-423"]
def coresetId (base : Nat) (r16 : Option Nat) : Nat := r16.getD base

/-- With extended cyclic prefix the last two bits of the symbol bitmap are
ignored. -/
@[req "REQ-38331-6.3.2-425"]
def symbolBitmap (extendedCp : Bool) (bits : List Bool) : List Bool :=
  if extendedCp then bits.take (bits.length - 2) else bits

/-- Search space 0 is that of the MIB and is not used in `SearchSpace`. -/
@[req "REQ-38331-6.3.2-426"]
def searchSpaceIdValid (id : Nat) : Bool := id != 0

/-- The two search spaces of intra-slot repetition have the same monitoring
pattern. -/
structure SearchSpaceSet where
  periodicity : Nat
  offset : Nat
  duration : Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-427" "REQ-38331-6.3.2-428"]
def repetitionValid (a b : SearchSpaceSet) : Bool :=
  a.periodicity == b.periodicity && a.offset == b.offset && a.duration == b.duration

theorem repetition_same_set (a b : SearchSpaceSet) (h : repetitionValid a b = true) : a = b := by
  obtain ⟨p, o, d⟩ := a
  obtain ⟨q, r, e⟩ := b
  simp only [repetitionValid, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp [h1, h2, h3]

/-! ## PUCCH -/

@[req "REQ-38331-6.3.2-290"]
def dlDataToUlAck (base : List Nat) (extended : Option (List Nat)) : List Nat := extended.getD base

/-- `nrofPRBs` of PUCCH format 3 is ignored with `format-v1610`. -/
@[req "REQ-38331-6.3.2-294"]
def format3Prbs (nrofPrbs : Nat) (formatV1610Configured : Bool) : Option Nat :=
  if formatV1610Configured then none else some nrofPrbs

/-- The two spatial settings of a repeated resource alternate cyclically or in
two halves. -/
@[req "REQ-38331-6.3.2-291" "REQ-38331-6.3.2-305"]
def spatialIndex (cyclical : Bool) (repetition : Nat) : Nat :=
  if cyclical then repetition % 2 else repetition / 2 % 2

theorem spatial_two (c : Bool) (r : Nat) : spatialIndex c r < 2 := by
  unfold spatialIndex
  split <;> omega

@[req "REQ-38331-6.3.2-295"]
def interlaceValid (interlace0 interlace1 : Nat) : Bool :=
  [1, 9, 5].any fun x => interlace1 == (interlace0 + x) % 10

/-- A PUCCH resource set holds 1 to 32 resources, each up to a payload. -/
@[req "REQ-38331-6.3.2-296" "REQ-38331-6.3.2-297"]
def resourceSetValid (resources payload maxPayload : Nat) : Bool :=
  decide (1 ≤ resources ∧ resources ≤ 32 ∧ payload ≤ maxPayload)

/-! ## PUSCH -/

structure DmRs where
  dmrsType : Nat
  additionalPosition : Nat
  maxLength : Nat
  /-- The other fields of the DM-RS configuration. -/
  others : Nat
  deriving Repr, DecidableEq

/-- The DM-RS configurations of mapping types A and B differ at most in
`dmrs-Type`, `dmrs-AdditionalPosition` and `maxLength`. -/
@[req "REQ-38331-6.3.2-303" "REQ-38331-6.3.2-304"]
def mappingTypesConsistent (a b : DmRs) : Bool := a.others == b.others

@[req "REQ-38331-6.3.2-306" "REQ-38331-6.3.2-307"]
def puschMcsTable (transformPrecoding : Bool) (table : Nat) (precoded : Option Nat) : Nat :=
  if transformPrecoding then precoded.getD 64 else table

/-- Bits of the priority indicator and beta offset indicator fields of DCI: an
absent priority indicator and semi static beta offsets take none, dynamic ones
one or two. -/
@[req "REQ-38331-6.3.2-308" "REQ-38331-6.3.2-309" "REQ-38331-6.3.2-310"]
def betaOffsetBits (priorityPresent dynamic twoBits : Bool) : Nat × Nat :=
  (if priorityPresent then 1 else 0, if dynamic then (if twoBits then 2 else 1) else 0)

/-! ## SRS -/

@[req "REQ-38331-6.3.2-501" "REQ-38331-6.3.2-502" "REQ-38331-6.3.2-505"]
def srsField {α : Type} (base : α) (extended : Option α) : α := extended.getD base

inductive SrsMapping where
  | base
  | r16
  /-- Release 17, using only symbol counts multiple of 4. -/
  | r17
  deriving Repr, DecidableEq

/-- The resource mapping that applies: a release suffixed field replaces the one
without suffix. -/
@[req "REQ-38331-6.3.2-503" "REQ-38331-6.3.2-504"]
def srsResourceMapping (r16 r17 : Bool) : SrsMapping :=
  if r17 && !r16 then .r17 else if r16 then .r16 else .base

/-- With `resourceMapping-r17`, `resourceMapping-r16` is absent and the number of
symbols is a multiple of the repetition factor. -/
@[req "REQ-38331-6.3.2-504"]
def srsR17Valid (r16 r17 : Bool) (nrofSymbols repetitionFactor : Nat) : Bool :=
  !r17 || (!r16 && nrofSymbols % repetitionFactor == 0)

@[req "REQ-38331-6.3.2-506" "REQ-38331-6.3.2-507"]
def triggersSrs (codepoint : Nat) (additional : List Nat) (configured : Nat) : Bool :=
  codepoint == configured || additional.contains codepoint

/-! ## Examples -/

#guard decodeRiv (encodeRiv 10 100) = (10, 100)
#guard decodeRiv (encodeRiv 5 260) = (5, 260)
#guard searchSpaceIdValid 1
#guard epreValid false false 0 3
#guard maximumPower false (some 20) 23 [21] = 20

end FiveGLean.TS38331.FieldPhy
