/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38213.PrachOccasions
import FiveGLean.TS38213.PucchRepetition
import FiveGLean.TS38213.PucchUci
import FiveGLean.TS38214.McsSelect
import FiveGLean.TS38331.ListRules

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
def decodeRiv (riv : Nat) : Nat × Nat :=
  let q := riv / 275
  let r := riv % 275
  if q + r < 275 then (r, q + 1) else (274 - r, 275 - q + 1)

/-- The frequency location and bandwidth (start and length) of the SBFD
subbands. -/
structure SbfdSubbands where
  firstDl : Nat × Nat
  secondDl : Nat × Nat
  ul : Nat × Nat
  deriving Repr, DecidableEq

/-- The `locationAndBandwidth` values of the first DL, second DL and UL
subbands are resource indicator values in a grid of 275 resource blocks. -/
@[req "REQ-38331-6.3.2-419" "REQ-38331-6.3.2-420" "REQ-38331-6.3.2-421"]
def sbfdSubbands (firstDlSubbandLocationAndBandwidth secondDlSubbandLocationAndBandwidth
    ulSubbandLocationAndBandwidth : Nat) : SbfdSubbands :=
  { firstDl := decodeRiv firstDlSubbandLocationAndBandwidth,
    secondDl := decodeRiv secondDlSubbandLocationAndBandwidth,
    ul := decodeRiv ulSubbandLocationAndBandwidth }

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

/-- The `carrierBandwidth` that the network configures and the transmission
bandwidth that the UE uses, in resource blocks. -/
structure ReducedBandwidth where
  carrierBandwidth : Nat
  transmissionBandwidth : Nat
  deriving Repr, DecidableEq

/-- The two bandwidths with a 12 (`twelve`) or 20 resource block transmission
bandwidth. -/
@[req "REQ-38331-6.3.2-418" "REQ-38331-6.3.1-029"]
def reducedBandwidth (twelve : Bool) : ReducedBandwidth :=
  if twelve then { carrierBandwidth := 15, transmissionBandwidth := 12 }
  else { carrierBandwidth := 25, transmissionBandwidth := 20 }

/-! ## Downlink dedicated and common -/

/-- The MCS table and index of a DL SPS occasion: `mcs-Table` of `SPS-Config`
(`none` if absent) goes into the selection of TS 38.214 clause 5.1.3.1, for a
PDSCH without PDCCH activated by a DCI of format `activatedBy`. -/
@[req "REQ-38331-6.3.2-496" "REQ-38331-6.3.2-497"]
def spsMcsSelect (pdsch : TS38214.PdschMcsCfg) (spsMcsTable : Option TS38214.McsSel)
    (activatedBy : TS38214.PdschDci) (imcs : Nat) : TS38214.PdschMcsTable × Nat :=
  TS38214.pdschMcsSelect { pdsch with spsMcsTable := spsMcsTable }
    { source := .sps activatedBy, imcs := imcs }

/-- With the field present, the low spectral efficiency 64QAM table is used,
whatever `PDSCH-Config` says. -/
theorem spsMcsSelect_lowSe (pdsch : TS38214.PdschMcsCfg) (activatedBy : TS38214.PdschDci)
    (imcs : Nat) :
    spsMcsSelect pdsch (some .qam64LowSE) activatedBy imcs = (.qam64LowSE, imcs) := by
  simp [spsMcsSelect, TS38214.pdschMcsSelect, TS38214.pdschRules, TS38214.PdschSource.fmt?,
    TS38214.PdschSource.rnti?]

/-- The number of HARQ processes of a DL SPS configuration: the extended field
replaces the one without suffix. -/
@[req "REQ-38331-6.3.2-498"]
def spsHarqProcesses (harq : Nat) (extended : Option Nat) : Nat := extended.getD harq

/-- `enableRA-PrioritizationForSlicing` chooses which of the two random access
prioritisations applies. -/
@[req "REQ-38331-6.3.2-018" "REQ-38331-6.3.2-019" "REQ-38331-6.3.2-020"]
def prioritisation {α : Type} (slicingOverrides : Bool) (slicing accessIdentity : α) : α :=
  if slicingOverrides then slicing else accessIdentity

/-- The MCS indices and repetition numbers for Msg3 repetition, with the values
that apply when the fields are absent. -/
@[req "REQ-38331-6.3.2-021" "REQ-38331-6.3.2-022"]
def msg3Repetition (repetitionSetsConfigured : Bool) (mcs repetitions : Option (List Nat)) :
    Option (List Nat × List Nat) :=
  if repetitionSetsConfigured then
    some (mcs.getD [0, 1, 2, 3, 4, 5, 6, 7], repetitions.getD [1, 2, 3, 4])
  else none

/-- The values of `sbfd-RACH-Config`. -/
inductive SbfdRachConfig where
  | single
  | dual
  deriving Repr, DecidableEq

/-- The second PRACH occasions that a UE derives from the `sbfd-RACH-Config` of
a BWP (`configBwp`) when it is indicated to use SBFD random access operation for
CFRA in that BWP (`cfraSbfdBwp`): the candidates that are second occasions with
that configuration type (TS 38.213 clause 8). `ulOrFlex`, `onlySbfd` and
`sbfdDl` describe the symbols of a candidate. `none` when the field is absent or
the UE is not so indicated in the same BWP. -/
@[req "REQ-38331-6.3.2-023"]
def secondPrachOccasions {α : Type} (cfraSbfdBwp : Option Nat) (configBwp : Nat)
    (config : Option SbfdRachConfig) (ulOrFlex onlySbfd sbfdDl : α → Bool)
    (candidates : List α) : Option (List α) :=
  if cfraSbfdBwp == some configBwp then
    config.map fun c => candidates.filter fun o =>
      TS38213.Prach.occasionKind (ulOrFlex o) (onlySbfd o) (sbfdDl o) (c == .single)
        (c == .dual) == some .second
  else none

#guard secondPrachOccasions (some 1) 1 (some .single) (fun o => o == 0) (fun o => o == 1)
  (fun _ => true) [0, 1] = some [1]
#guard secondPrachOccasions (some 1) 1 (some .dual) (fun _ => true) (fun _ => false)
  (fun _ => false) [0] = some [0]

/-- The number of paging occasions mapping to one PEI is a multiple of Ns when
larger. -/
@[req "REQ-38331-6.3.2-127"]
def peiValid (perPei ns : Nat) : Bool := decide (perPei ≤ ns) || perPei % ns == 0

/-- With the same class of M for LP-WUS and LP-SS (both 1, or both above 1),
their EPRE ratios differ by no more than 3 dB. -/
@[req "REQ-38331-6.3.2-128" "REQ-38331-6.3.2-130"]
def lpEpreDifferenceValid (lpwusMAbove1 lpssMAbove1 : Bool)
    (lpwusEpreRatio lpssEpreRatio : Int) : Bool :=
  decide (lpwusMAbove1 = lpssMAbove1 →
    lpwusEpreRatio - lpssEpreRatio ≤ 3 ∧ lpssEpreRatio - lpwusEpreRatio ≤ 3)

/-- With M equal to 1 for LP-WUS and above 1 for LP-SS, the LP-SS ratio minus
the LP-WUS ratio is recommended to lie between -6 dB and 0 dB. -/
@[req "REQ-38331-6.3.2-129" "REQ-38331-6.3.2-131"]
def lpEpreDifferenceAsRecommended (lpwusMAbove1 lpssMAbove1 : Bool)
    (lpwusEpreRatio lpssEpreRatio : Int) : Bool :=
  decide (lpwusMAbove1 = false → lpssMAbove1 = true →
    -6 ≤ lpssEpreRatio - lpwusEpreRatio ∧ lpssEpreRatio - lpwusEpreRatio ≤ 0)

@[req "REQ-38331-6.3.2-132"]
def root2Valid (fr1 : Bool) (lpwusOverlaidSeqNum mValue : Nat) (root2Present : Bool) : Bool :=
  !(fr1 && ((mValue == 1 && lpwusOverlaidSeqNum == 16) || (mValue == 2 && lpwusOverlaidSeqNum == 8)
    || (mValue == 4 && lpwusOverlaidSeqNum == 4))) || root2Present

/-! ## Frequency information -/

/-- Without the SSB frequency, the SSB related parameters are absent. -/
@[req "REQ-38331-6.3.2-143"]
def ssbParametersValid (ssbFrequency ssbParameters : Bool) : Bool := ssbFrequency || !ssbParameters

/-- A reference cell that is an SCell or the PSCell should be activated. -/
@[req "REQ-38331-6.3.2-144"]
def referenceCellValid (isSCell isPSCell activated : Bool) : Bool :=
  !(isSCell || isPSCell) || activated

/-- The extended band list has one entry per entry of the original, in the
same order. -/
@[req "REQ-38331-6.3.2-145" "REQ-38331-6.3.2-150"]
def bandEntries {α : Type} (frequencyBandList : List Nat) (v1760 : Option (List α)) :
    Option (List (Nat × Option α)) :=
  ListRules.paired frequencyBandList v1760

/-- What the network may configure as `additionalSpectrumEmission` on an uplink
carrier of band n77 when NS_55 or NS_57 applies for at least one uplink carrier:
NS_55, NS_57 or NS_01 on a carrier for which they apply, NS_01 on the others.
`none` when they apply for no carrier. -/
@[req "REQ-38331-6.3.2-146"]
def n77NsChoices (ns55Or57ApplicableForSomeCarrier applicableForThisCarrier : Bool) :
    Option (List Nat) :=
  if ns55Or57ApplicableForSomeCarrier then
    some (if applicableForThisCarrier then [55, 57, 1] else [1])
  else none

/-- The first listed band that the UE supports. -/
@[req "REQ-38331-6.3.2-149"]
def bandFor (frequencyBandList supported : List Nat) : Option Nat :=
  frequencyBandList.find? supported.contains

/-- An aerial UE takes the band from `frequencyBandListAerial` when that field
is present. -/
@[req "REQ-38331-6.3.2-151"]
def aerialAwareBandFor (aerialUe : Bool) (frequencyBandList : List Nat)
    (frequencyBandListAerial : Option (List Nat)) (supported : List Nat) : Option Nat :=
  match aerialUe, frequencyBandListAerial with
  | true, some bands => bandFor bands supported
  | _, _ => bandFor frequencyBandList supported

#guard aerialAwareBandFor true [1, 2] (some [3]) [1, 3] = some 3

/-- The maximum power on a serving cell: in FR2 that of the RF requirements,
`p-Max` being ignored; in FR1 limited by `p-Max` and, additionally, by
`p-NR-FR1` of the cell group and by `p-UE-FR1`. -/
@[req "REQ-38331-6.3.2-147"]
def maximumPower (fr2 : Bool) (pMax : Option Int) (rfLimit : Int) (pNrFr1 pUeFr1 : Option Int) :
    Int :=
  if fr2 then rfLimit
  else (pNrFr1.toList ++ pUeFr1.toList).foldl min ((pMax.map (min rfLimit)).getD rfLimit)

/-- In FR2 `p-Max` has no effect. -/
theorem fr2_ignores_pmax (p q cg ue : Option Int) (l : Int) :
    maximumPower true p l cg ue = maximumPower true q l cg ue := rfl

/-! ## NTN -/

inductive NtnField where
  | ephemerisInfo
  | epochTime
  | ulSyncValidity
  | taCommon
  | taCommonDrift
  | taCommonDriftVariant
  | taCommonIot
  | taCommonDriftIot
  | taCommonDriftVariantIot
  | other
  deriving Repr, DecidableEq

/-- Changes to these fields are neither notified nor change the value tag. -/
@[req "REQ-38331-6.3.2-227" "REQ-38331-6.3.2-228"]
def countsForSiChange (f : NtnField) : Bool := f == .other

/-- The time that `ta-CommonIoT` gives, in units of 1e-8 μs: the field counts
steps of 32.55208e-3 μs, and is 0 when absent. -/
def taCommonIotDelay (field : Option Nat) : Nat := field.getD 0 * 3255208

/-- What a change of a field leads to in the system information. -/
structure SiChangeEffects where
  notification : Bool
  valueTagModification : Bool
  deriving Repr, DecidableEq

/-- A change that does not count for system information change is neither
notified nor changes `valueTag` in SIB1. -/
def siChangeEffects (f : NtnField) : SiChangeEffects :=
  { notification := countsForSiChange f, valueTagModification := countsForSiChange f }

/-- Changes of `ta-Common` or `ta-CommonIoT` are neither notified nor change the
value tag; `ta-CommonIoT` is a time in steps of 32.55208e-3 μs. -/
@[req "REQ-38331-6.3.2-231"]
theorem ta_common_not_si_change :
    siChangeEffects .taCommon = { notification := false, valueTagModification := false } ∧
      siChangeEffects .taCommonIot = { notification := false, valueTagModification := false } ∧
      taCommonIotDelay (some 1) = 3255208 :=
  ⟨rfl, rfl, rfl⟩

/-- Whether an update of the NTN assistance information is consistent:
`ntn-UlSyncValidityDuration` changes only together with `epochTime`, `ta-Info`
or `ephemerisInfo`. -/
def validityUpdateValid (duration epochTime taInfo ephemeris : Bool) : Bool :=
  !duration || epochTime || taInfo || ephemeris

/-- A change of `ntn-UlSyncValidityDuration` is not a change of system
information, and it comes only with a change of `epochTime`, `ta-Info` or
`ephemerisInfo`. -/
@[req "REQ-38331-6.3.2-229"]
theorem validity_duration_rule (epochTime taInfo ephemeris : Bool) :
    countsForSiChange .ulSyncValidity = false ∧
      validityUpdateValid true epochTime taInfo ephemeris = (epochTime || taInfo || ephemeris) :=
  ⟨rfl, by simp [validityUpdateValid]⟩

@[req "REQ-38331-6.3.2-232" "REQ-38331-6.3.2-233"]
theorem ta_changes_not_notified :
    countsForSiChange .taCommonDrift = false ∧ countsForSiChange .taCommonDriftIot = false ∧
      countsForSiChange .taCommonDriftVariant = false ∧
      countsForSiChange .taCommonDriftVariantIot = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Whether the UE may include a TA report during the SDT procedure for CG-SDT:
when `ta-Report` is configured. `none` outside CG-SDT, where the same field
governs TA reporting by other rules. -/
@[req "REQ-38331-6.3.2-234"]
def mayIncludeTaReport (configured cgSdt : Bool) : Option Bool :=
  if cgSdt then some configured else none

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

/-- Whether an (e)RedCap UE that is not connected has to monitor paging in the
initial DL BWP that includes CORESET#0, because the RedCap initial BWP lacks the
CD-SSB or CORESET#0. -/
@[req "REQ-38331-6.3.2-248" "REQ-38331-6.3.2-249"]
def redCapPagingMonitoredInInitialBwp (redCapOrERedCapUe redCapBwpHasCdSsbAndCoreset0 : Bool)
    (s : RedCapState) : Bool :=
  redCapOrERedCapUe && !redCapBwpHasCdSsbAndCoreset0 &&
    (if s.sdtOngoing then
      !s.idle && !s.t319aRunning && s.cgSdtSelected && s.extendedCgSdtPeriodicity
    else true)

inductive DlBwp where
  | redCapInitial
  | initial
  deriving Repr, DecidableEq

/-- What an (e)RedCap UE that is not connected receives by broadcast. -/
inductive Broadcast where
  | mcch
  | mtch
  | otherSystemInformation
  | sib1
  deriving Repr, DecidableEq

def Broadcast.searchSpace : Broadcast → String
  | .mcch => "searchSpaceMCCH"
  | .mtch => "searchSpaceMTCH"
  | .otherSystemInformation => "searchSpaceOtherSystemInformation"
  | .sib1 => "searchSpaceSIB1"

/-- The search space and the BWP where an (e)RedCap UE in RRC_IDLE or
RRC_INACTIVE receives MCCH, MTCH, other system information and SIB1 when the
RedCap initial BWP lacks the CD-SSB or CORESET#0: the initial BWP. -/
@[req "REQ-38331-6.3.2-250" "REQ-38331-6.3.2-251" "REQ-38331-6.3.2-252"
  "REQ-38331-6.3.2-253"]
def redCapBroadcastReception (redCapOrERedCapUe idleOrInactive redCapBwpHasCdSsbAndCoreset0 : Bool)
    (what : Broadcast) : Option (String × DlBwp) :=
  if redCapOrERedCapUe && idleOrInactive && !redCapBwpHasCdSsbAndCoreset0 then
    some (what.searchSpace, .initial)
  else none

@[req "REQ-38331-6.3.2-423"]
def coresetId (controlResourceSetId : Nat) (controlResourceSetIdR16 : Option Nat) : Nat :=
  controlResourceSetIdR16.getD controlResourceSetId

/-- With extended cyclic prefix the last two bits of the symbol bitmap are
ignored. -/
@[req "REQ-38331-6.3.2-425"]
def symbolBitmap (bwpExtendedCp : Bool) (monitoringSymbolsWithinSlot : List Bool) : List Bool :=
  if bwpExtendedCp then monitoringSymbolsWithinSlot.take (monitoringSymbolsWithinSlot.length - 2)
  else monitoringSymbolsWithinSlot

/-- What a `SearchSpaceId` identifies. -/
inductive SearchSpaceSource where
  | searchSpaceZeroOfPbchOrServingCellConfigCommon
  | searchSpaceIe (id : Nat)
  deriving Repr, DecidableEq

def searchSpaceOfId (id : Nat) : SearchSpaceSource :=
  if id = 0 then .searchSpaceZeroOfPbchOrServingCellConfigCommon else .searchSpaceIe id

/-- `SearchSpaceId` 0 identifies `searchSpaceZero`, so a `SearchSpace` IE does
not use it. -/
@[req "REQ-38331-6.3.2-426"]
def searchSpaceIdValid (searchSpaceIeId : Nat) : Bool :=
  searchSpaceOfId searchSpaceIeId != .searchSpaceZeroOfPbchOrServingCellConfigCommon

/-- The monitoring pattern of a search space set. -/
structure SearchSpaceSet where
  periodicity : Nat
  offset : Nat
  duration : Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-427" "REQ-38331-6.3.2-428"]
def repetitionValid (intraSlot : Bool) (a b : SearchSpaceSet) : Bool :=
  !intraSlot
    || (a.periodicity == b.periodicity && a.offset == b.offset && a.duration == b.duration)

theorem repetition_same_set (a b : SearchSpaceSet) (h : repetitionValid true a b = true) :
    a = b := by
  obtain ⟨p, o, d⟩ := a
  obtain ⟨q, r, e⟩ := b
  simp only [repetitionValid, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp [h1, h2, h3]

/-! ## PUCCH -/

/-- The `dl-DataToUL-ACK` timing that the UE uses: the list without suffix is
ignored when its r16, r17, v1700 or r18 extension is signalled; `-1` stands for
the inapplicable value. -/
@[req "REQ-38331-6.3.2-290"]
def usedDlDataToUlAck (dlDataToUlAck : List Int)
    (dlDataToUlAckR16 dlDataToUlAckR17 dlDataToUlAckV1700 dlDataToUlAckR18 : Option (List Int)) :
    List Int :=
  (dlDataToUlAckR18.or <| dlDataToUlAckV1700.or <| dlDataToUlAckR17.or dlDataToUlAckR16).getD
    dlDataToUlAck

/-- `nrofPRBs` of PUCCH format 3 is ignored with `format-v1610`. -/
@[req "REQ-38331-6.3.2-294"]
def format3Prbs (nrofPrbs : Nat) (formatV1610Configured : Bool) : Option Nat :=
  if formatV1610Configured then none else some nrofPrbs

/-- The two spatial settings of a repeated resource alternate cyclically or in
two halves. -/
def spatialIndex (cyclical : Bool) (repetition : Nat) : Nat :=
  if cyclical then repetition % 2 else repetition / 2 % 2

/-- The spatial setting, or set of power control parameters (0 = first, 1 =
second), of repetition `repetition` of a PUCCH transmission with `repetitions`
repetitions, with the mapping pattern that the field selects (TS 38.213 clause
9.2.6). `none` unless the resource has a first and a second spatial setting (FR2)
or a first and a second set of power control parameters (FR1). -/
@[req "REQ-38331-6.3.2-291"]
def pucchSpatialIndex (twoSpatialSettingsFr2 twoPowerControlParameterSetsFr1 cyclical : Bool)
    (repetitions repetition : Nat) : Option Nat :=
  if twoSpatialSettingsFr2 || twoPowerControlParameterSetsFr1 then
    some (TS38213.spatialSetting repetitions cyclical repetition)
  else none

#guard pucchSpatialIndex true false false 2 1 = some 1
#guard pucchSpatialIndex true false false 4 1 = some 0

/-- The SRS resource set, as a position in the pattern, of PUSCH transmission
occasion `occasion` out of `occasions`: with two occasions they use one set
each whatever the mapping, with more the mapping is cyclical or sequential
(TS 38.214 clause 6.1.2.1). -/
def puschSrsSetIndex (cyclical : Bool) (occasions occasion : Nat) : Nat :=
  if occasions ≤ 2 then occasion % 2 else spatialIndex cyclical occasion

/-- The SRS resource set of a PUSCH transmission occasion under the pattern that
`mappingPattern` selects, when two SRS resource sets with usage `codebook` or
`noncodebook` are configured for PUSCH and the occasions are associated with
both; `none` otherwise. -/
@[req "REQ-38331-6.3.2-305"]
def puschMappingPatternSet (twoSrsResourceSetsForPusch occasionsUseBothSets cyclical : Bool)
    (occasions occasion : Nat) : Option Nat :=
  if twoSrsResourceSetsForPusch && occasionsUseBothSets then
    some (puschSrsSetIndex cyclical occasions occasion)
  else none

#guard puschSrsSetIndex false 2 1 = 1
#guard puschSrsSetIndex false 4 1 = 0

theorem spatial_two (c : Bool) (r : Nat) : spatialIndex c r < 2 := by
  unfold spatialIndex
  split <;> omega

/-- For 15 kHz the second interlace is the first one plus 1, -1 or 5,
modulo 10. -/
@[req "REQ-38331-6.3.2-295"]
def interlaceValid (scs15kHz : Bool) (interlace0 interlace1 : Nat) : Bool :=
  !scs15kHz || [1, 9, 5].any fun x => interlace1 == (interlace0 + x) % 10

/-- The first PUCCH resource set (`pucch-ResourceSetId` 0) holds 1 to 32
resources and every other set 1 to 8. -/
@[req "REQ-38331-6.3.2-297"]
def resourceSetValid (setId resources : Nat) : Bool :=
  decide (1 ≤ resources ∧ resources ≤ (if setId = 0 then 32 else 8))

/-- The PUCCH resource set that carries `o` UCI bits, by the selection of
TS 38.213 clause 9.2.1 with `maxPayloadSize` as the largest size of each set.
`sets i` is `none` if set `i` is not configured, else its optional
`maxPayloadSize`. -/
@[req "REQ-38331-6.3.2-296"]
def pucchResourceSet (sets : Nat → Option (Option Nat)) (o : Nat) : Option Nat :=
  TS38213.PucchUci.selectSet sets o

/-- The UE never transmits more bits with a set than its `maxPayloadSize`. -/
theorem pucchResourceSet_maxPayload (sets : Nat → Option (Option Nat)) (o m i : Nat)
    (hi : i = 1 ∨ i = 2) (hm : sets i = some (some m))
    (h : pucchResourceSet sets o = some i) : o ≤ m := by
  have hb := (TS38213.PucchUci.selectSet_spec sets o i h).2.2
  rcases hi with rfl | rfl <;> simpa [TS38213.PucchUci.setBound, hm] using hb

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
def mappingTypesConsistent (mappingTypeA mappingTypeB : DmRs) : Bool :=
  mappingTypeA.others == mappingTypeB.others

/-- The MCS table of a PUSCH: `mcs-Table` (without transform precoding) and
`mcs-TableTransformPrecoder` (with it) of `PUSCH-Config`, `none` if absent, go
into the selection of TS 38.214 clause 6.1.4.1. -/
@[req "REQ-38331-6.3.2-306" "REQ-38331-6.3.2-307"]
def puschMcsTable (cfg : TS38214.PuschMcsCfg)
    (mcsTable mcsTableTransformPrecoder : Option TS38214.McsSel) (transformPrecoding : Bool)
    (src : TS38214.PuschSource) : TS38214.PuschMcsRule :=
  TS38214.puschMcsSelect
    { cfg with mcsTable := mcsTable, mcsTableTp := mcsTableTransformPrecoder }
    transformPrecoding src

/-- With both fields absent and nothing else configured, a PUSCH scheduled with
C-RNTI uses a 64QAM table. -/
theorem puschMcsTable_absent (transformPrecoding : Bool) :
    puschMcsTable {} none none transformPrecoding (.pdcch .f0_1 .cRnti true) =
      .field (if transformPrecoding then .tp1 else .table1) := by
  cases transformPrecoding <;> decide

/-- Bits of "Priority indicator" in DCI formats 0_1 and 0_2. -/
structure PriorityIndicatorBits where
  dci01 : Nat
  dci02 : Nat
  deriving Repr, DecidableEq

/-- An absent priority indicator field takes no bit in its DCI format. -/
@[req "REQ-38331-6.3.2-308"]
def priorityIndicatorBits (priorityIndicatorDci01 priorityIndicatorDci02 : Bool) :
    PriorityIndicatorBits :=
  { dci01 := if priorityIndicatorDci01 then 1 else 0,
    dci02 := if priorityIndicatorDci02 then 1 else 0 }

/-- The choice of `betaOffsetsDCI-0-2`. -/
inductive BetaOffsetsDci02 where
  | semiStatic
  | dynamicOneBit
  | dynamicTwoBits
  deriving Repr, DecidableEq

/-- Bits of the beta offset indicator of DCI format 0_2: none with semi static
beta offsets, one or two with dynamic ones. -/
@[req "REQ-38331-6.3.2-309" "REQ-38331-6.3.2-310"]
def betaOffsetIndicatorBitsDci02 : BetaOffsetsDci02 → Nat
  | .semiStatic => 0
  | .dynamicOneBit => 1
  | .dynamicTwoBits => 2

/-! ## SRS -/

/-- The periodicity and offset of a periodic SRS resource: the field without
suffix is ignored when `periodicityAndOffset-p-Ext` is present. -/
@[req "REQ-38331-6.3.2-501"]
def usedPeriodicityAndOffsetP {PeriodicityAndOffset : Type}
    (periodicityAndOffsetP : PeriodicityAndOffset)
    (periodicityAndOffsetPExt : Option PeriodicityAndOffset) : PeriodicityAndOffset :=
  periodicityAndOffsetPExt.getD periodicityAndOffsetP

/-- The same for a semi-persistent SRS resource. -/
@[req "REQ-38331-6.3.2-502"]
def usedPeriodicityAndOffsetSp {PeriodicityAndOffset : Type}
    (periodicityAndOffsetSp : PeriodicityAndOffset)
    (periodicityAndOffsetSpExt : Option PeriodicityAndOffset) : PeriodicityAndOffset :=
  periodicityAndOffsetSpExt.getD periodicityAndOffsetSp

/-- `repetitionFactor-r17` is ignored when `repetitionFactor-v1730` is
signalled. -/
@[req "REQ-38331-6.3.2-505"]
def usedRepetitionFactor (repetitionFactorR17 repetitionFactorV1730 : Option Nat) : Option Nat :=
  repetitionFactorV1730.or repetitionFactorR17

inductive SrsMapping where
  | base
  | r16
  /-- Release 17, with a number of symbols multiple of the repetition factor. -/
  | r17
  deriving Repr, DecidableEq

/-- The resource mapping that applies: a release suffixed field replaces the one
without suffix. -/
@[req "REQ-38331-6.3.2-503"]
def srsResourceMapping (r16 r17 : Bool) : SrsMapping :=
  if r17 && !r16 then .r17 else if r16 then .r16 else .base

/-- With `resourceMapping-r17`, `resourceMapping-r16` is absent and the number of
symbols is a multiple of the repetition factor. -/
def srsR17Valid (r16 r17 : Bool) (nrofSymbols repetitionFactor : Nat) : Bool :=
  !r17 || (!r16 && nrofSymbols % repetitionFactor == 0)

/-- A valid configuration with `resourceMapping-r17` has no
`resourceMapping-r16`, ignores the mapping without suffix and has a number of
symbols that is a multiple of the repetition factor. -/
@[req "REQ-38331-6.3.2-504"]
theorem srs_r17_rules (r16 : Bool) (nrofSymbols repetitionFactor : Nat)
    (h : srsR17Valid r16 true nrofSymbols repetitionFactor = true) :
    r16 = false ∧ srsResourceMapping r16 true = .r17 ∧ nrofSymbols % repetitionFactor = 0 := by
  cases r16
  · exact ⟨rfl, rfl, by simpa [srsR17Valid] using h⟩
  · simp [srsR17Valid] at h

@[req "REQ-38331-6.3.2-506" "REQ-38331-6.3.2-507"]
def triggersSrs (dciCodepoint : Nat) (aperiodicSrsResourceTriggerList : List Nat)
    (aperiodicSrsResourceTrigger : Nat) : Bool :=
  dciCodepoint == aperiodicSrsResourceTrigger
    || aperiodicSrsResourceTriggerList.contains dciCodepoint

/-! ## Examples -/

#guard decodeRiv (encodeRiv 10 100) = (10, 100)
#guard decodeRiv (encodeRiv 5 260) = (5, 260)
#guard searchSpaceIdValid 1
#guard lpEpreDifferenceValid false false 0 3
#guard maximumPower false (some 20) 23 (some 21) none = 20

end FiveGLean.TS38331.FieldPhy
