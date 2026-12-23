/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Fields.Basic

/-!
# TS 36.331: parallel lists and other constraints on reported capabilities

A release adds information to a list by sending a second list with one entry
per entry of the first, in the same order. The capability descriptions and some
measurement reports state this for each pair of lists. The other constraints of
clause 6.3.6 on what a UE reports are here too.
-/

namespace FiveGLean.TS36331.Fields.CapabilityLists

open FiveGLean.TS36331.Fields

/-! ## Parallel lists -/

/-- The lists that have to be parallel to another one. -/
inductive ListId where
  | bandCombinationParametersR10 | bandCombinationParametersV1090 | bandCombinationParametersV1130
  | bandParameterList | bandParameterListV1380
  | supportedBandCombinationR10 | supportedBandCombinationExt | supportedBandCombinationV1610
  | supportedBandCombinationAddR11 | supportedBandCombinationAddV11d0 | supportedBandCombinationAddV1610
  | supportedBandCombinationReducedR13 | supportedBandCombinationReducedV1320
  | supportedBandCombinationReducedV1610
  | supportedBandListEutra | supportedBandListEutraV9e0
  | supportedBandListEnDcR15 | sharedSpectrumMeasNrEnDc
  | supportedBandListNrSaR15 | sharedSpectrumMeasNrSa | supportedBand3MhzCbwListNrSa
  | mbmsSupportedBandInfoListR16 | mbmsSupportedBandInfoListV1700 | mbmsSupportedBandInfoListV1900
  | sttiSptBandParameters | supportedCsiProc | sttiSupportedCsiProc
  | naicsCapabilityList | supportedNaics2CrsAp
  | supportedBandListNbR13 | supportedBandListNbV1710
  | measResultListEutraR9 | measResultListEutraV9e0
  | measResultListEutraR10 | measResultListEutraV1090
  | measResultListEutraR11 | measResultListEutraV1130
  | rlfMeasResultListEutraV1250 | logMeasResultListEutraV1250 | connFailMeasResultListEutraV1250
  | slCarrierFreqInfoListR12 | slCarrierFreqInfoListV1310
  | slCbrPpppTxConfigListR14 | slCbrPpppTxConfigListV1530
  deriving Repr, DecidableEq

/-- An extension list and the list it is parallel to. -/
structure Parallel where
  ext : ListId
  base : ListId
  deriving Repr, DecidableEq

/-- The number of entries of each list that is included. -/
abbrev Lengths := ListId → Option Nat

/-- Whether the lengths respect one pair: an included extension list has as
many entries as its base list. -/
def Parallel.holds (p : Parallel) (n : Lengths) : Bool :=
  match n p.ext with
  | none => true
  | some k => n p.base == some k

@[req "REQ-36331-6.3.6-007"]
def bandCombinationV1090 : Parallel := ⟨.bandCombinationParametersV1090, .bandCombinationParametersR10⟩

@[req "REQ-36331-6.3.6-008"]
def bandCombinationV1130 : Parallel := ⟨.bandCombinationParametersV1130, .bandCombinationParametersR10⟩

@[req "REQ-36331-6.3.6-010"]
def bandParametersV1380 : Parallel := ⟨.bandParameterListV1380, .bandParameterList⟩

@[req "REQ-36331-6.3.6-094"]
def combinationAddV11d0 : Parallel :=
  ⟨.supportedBandCombinationAddV11d0, .supportedBandCombinationAddR11⟩

@[req "REQ-36331-6.3.6-095"]
def combinationAddV1610 : Parallel :=
  ⟨.supportedBandCombinationAddV1610, .supportedBandCombinationAddR11⟩

@[req "REQ-36331-6.3.6-096"]
def combinationExt : Parallel := ⟨.supportedBandCombinationExt, .supportedBandCombinationR10⟩

@[req "REQ-36331-6.3.6-097"]
def combinationV1610 : Parallel := ⟨.supportedBandCombinationV1610, .supportedBandCombinationR10⟩

@[req "REQ-36331-6.3.6-099"]
def reducedV1320 : Parallel :=
  ⟨.supportedBandCombinationReducedV1320, .supportedBandCombinationReducedR13⟩

@[req "REQ-36331-6.3.6-100"]
def reducedV1610 : Parallel :=
  ⟨.supportedBandCombinationReducedV1610, .supportedBandCombinationReducedR13⟩

@[req "REQ-36331-6.3.6-102"]
def bandListEutraV9e0 : Parallel := ⟨.supportedBandListEutraV9e0, .supportedBandListEutra⟩

@[req "REQ-36331-6.3.6-059"]
def mbmsBandsV1700 : Parallel := ⟨.mbmsSupportedBandInfoListV1700, .mbmsSupportedBandInfoListR16⟩

@[req "REQ-36331-6.3.6-060"]
def mbmsBandsV1900 : Parallel := ⟨.mbmsSupportedBandInfoListV1900, .mbmsSupportedBandInfoListR16⟩

@[req "REQ-36331-6.3.6-080"]
def sharedSpectrumEnDc : Parallel := ⟨.sharedSpectrumMeasNrEnDc, .supportedBandListEnDcR15⟩

@[req "REQ-36331-6.3.6-081"]
def sharedSpectrumSa : Parallel := ⟨.sharedSpectrumMeasNrSa, .supportedBandListNrSaR15⟩

@[req "REQ-36331-6.3.6-092"]
def cbw3MhzSa : Parallel := ⟨.supportedBand3MhzCbwListNrSa, .supportedBandListNrSaR15⟩

/-- `supportedCSI-Proc` follows `BandParameters`, and `sTTI-SupportedCSI-Proc`
follows `STTI-SPT-BandParameters`. -/
@[req "REQ-36331-6.3.6-104"]
def csiProcLists : List Parallel :=
  [⟨.supportedCsiProc, .bandParameterList⟩, ⟨.sttiSupportedCsiProc, .sttiSptBandParameters⟩]

@[req "REQ-36331-6.3.6-107"]
def naics2CrsAp : Parallel := ⟨.supportedNaics2CrsAp, .naicsCapabilityList⟩

@[req "REQ-36331-6.7.3.6-013"]
def nbBandsV1710 : Parallel := ⟨.supportedBandListNbV1710, .supportedBandListNbR13⟩

/-- The extension measurement lists of a report follow the list of the release
of their base entries. -/
@[req "REQ-36331-6.2.2-081"]
def measResultExtensions : List Parallel :=
  [⟨.measResultListEutraV9e0, .measResultListEutraR9⟩,
    ⟨.measResultListEutraV1090, .measResultListEutraR10⟩,
    ⟨.measResultListEutraV1130, .measResultListEutraR11⟩]

@[req "REQ-36331-6.2.2-082"]
def rlfMeasResultV1250 : Parallel := ⟨.rlfMeasResultListEutraV1250, .measResultListEutraR9⟩

@[req "REQ-36331-6.2.2-083"]
def logMeasResultV1250 : Parallel := ⟨.logMeasResultListEutraV1250, .measResultListEutraR10⟩

@[req "REQ-36331-6.2.2-084"]
def connFailMeasResultV1250 : Parallel :=
  ⟨.connFailMeasResultListEutraV1250, .measResultListEutraR11⟩

@[req "REQ-36331-6.3.1-035"]
def slCarrierFreqV1310 : Parallel := ⟨.slCarrierFreqInfoListV1310, .slCarrierFreqInfoListR12⟩

@[req "REQ-36331-6.3.8-001"]
def slCbrTxConfigV1530 : Parallel := ⟨.slCbrPpppTxConfigListV1530, .slCbrPpppTxConfigListR14⟩

/-- Every pair of this module. -/
def allPairs : List Parallel :=
  [bandCombinationV1090, bandCombinationV1130, bandParametersV1380, combinationAddV11d0,
    combinationAddV1610, combinationExt, combinationV1610, reducedV1320, reducedV1610,
    bandListEutraV9e0, mbmsBandsV1700, mbmsBandsV1900, sharedSpectrumEnDc, sharedSpectrumSa,
    cbw3MhzSa, naics2CrsAp, nbBandsV1710, rlfMeasResultV1250,
    logMeasResultV1250, connFailMeasResultV1250, slCarrierFreqV1310, slCbrTxConfigV1530] ++
  measResultExtensions ++ csiProcLists

/-- Whether all the included extension lists are parallel to their base
lists. -/
def parallelListsOk (n : Lengths) : Bool := allPairs.all (·.holds n)

/-- Attaches the entries of a parallel list to the entries of the base list. -/
def merge {α β : Type} (base : List α) (ext : List β) : List (α × β) := base.zip ext

/-- A parallel list loses no entry when merged. -/
theorem merge_length {α β : Type} (base : List α) (ext : List β) (h : base.length = ext.length) :
    (merge base ext).length = base.length := by
  simp [merge, List.length_zip, h]

theorem included_extension_has_base_length (n : Lengths) (h : parallelListsOk n = true)
    (p : Parallel) (hp : p ∈ allPairs) (k : Nat) (he : n p.ext = some k) : n p.base = some k := by
  have := List.all_eq_true.mp h p hp
  simpa [Parallel.holds, he] using this

/-! ## Entries per band of a band combination (SRS switching) -/

/-- The number of entries of `srs-CapabilityPerBandPairList` of the band at
position `i` (from 0) of a band combination of `n` bands: every band after it,
itself included for the first band, one fewer for each following band. -/
@[req "REQ-36331-6.3.6-074" "REQ-36331-6.3.6-075" "REQ-36331-6.3.6-076" "REQ-36331-6.3.6-125"]
def srsPairEntries (n i : Nat) : Nat := n - i

theorem srsPairEntries_first (n : Nat) : srsPairEntries n 0 = n := rfl

theorem srsPairEntries_decreases (n i : Nat) (h : i < n) :
    srsPairEntries n (i + 1) + 1 = srsPairEntries n i := by
  simp only [srsPairEntries]
  omega

/-! ## Feature sets and settings -/

/-- A feature set per component carrier list has an identifier for every
carrier of the bandwidth class, unless the UE uses a smaller feature set to
indicate more functionality. -/
@[req "REQ-36331-6.3.6-035"]
def featureSetsDlOk (carriers entries : Nat) (reducedForExtraFunctionality : Bool) : Bool :=
  reducedForExtraFunctionality || carriers ≤ entries

/-- The same in the uplink. -/
@[req "REQ-36331-6.3.6-037"]
def featureSetsUlOk (carriers entries : Nat) (reducedForExtraFunctionality : Bool) : Bool :=
  featureSetsDlOk carriers entries reducedForExtraFunctionality

/-- Any carrier may be configured according to any entry of the list, so the
order of the entries does not matter. -/
@[req "REQ-36331-6.3.6-036" "REQ-36331-6.3.6-038"]
def configurableFeatureSet (list : List Nat) (id : Nat) : Bool := list.contains id

theorem featureSet_order_irrelevant {l l' : List Nat} (h : l.Perm l') (id : Nat) :
    configurableFeatureSet l id = configurableFeatureSet l' id := by
  simp only [configurableFeatureSet, List.contains_eq_mem, h.mem_iff]

/-- The UE supports the setting of each entry of a list, whatever the order. -/
@[req "REQ-36331-6.3.6-115"]
def supportedSetting {α : Type} [BEq α] (list : List α) (setting : α) : Bool :=
  list.contains setting

/-- `intraBandContiguousCC-InfoList`: the UE supports the setting of every entry,
and includes the field only with 4 layers in TM3/4 for a subset of the carriers,
or more layers than `supportedMIMO-CapabilityDL-r10`, or more CSI processes than
`supportedCSI-Proc-r11` for at least one carrier. -/
@[req "REQ-36331-6.3.6-046"]
def intraBandContiguousInfoOk {α : Type} (list : List α) (supports : α → Bool)
    (fourLayerSubset moreLayers moreCsiProcesses : Bool) : Bool :=
  list.all supports && (list.isEmpty || fourLayerSubset || moreLayers || moreCsiProcesses)

/-- NAICS: every combination of carriers and resource blocks the UE supports is
indicated. -/
@[req "REQ-36331-6.3.6-063"]
def naicsIndicatedAll (supported indicated : List (Nat × Nat)) : Bool :=
  supported.all indicated.contains

/-- The NCSG patterns a UE that includes `ncsg` supports. -/
@[req "REQ-36331-6.3.6-064" "REQ-36331-6.3.6-065"]
def ncsgPatterns (asynchronousDc : Bool) : List Nat :=
  if asynchronousDc then [0, 1, 2, 3] else [0, 1]

theorem async_dc_supports_more : ∀ p ∈ ncsgPatterns false, p ∈ ncsgPatterns true := by decide

/-- `n-MaxList`: for a maximum of `k` above 1, `k - 1` bits are signalled. -/
@[req "REQ-36331-6.3.6-066"]
def nMaxListBits (kMax : Nat) : Option Nat := if 1 < kMax then some (kMax - 1) else none

/-- For a TDD-TDD band pair whose retuning time exceeds one OFDM symbol, one of
`srs-FlexibleTiming` and `srs-HARQ-ReferenceConfig` is included. -/
@[req "REQ-36331-6.3.6-084" "REQ-36331-6.3.6-085"]
def srsSwitchingFieldsOk (tddTddPair : Bool) (retuningDlSymbols retuningUlSymbols : Nat)
    (flexibleTiming harqReference : Bool) : Bool :=
  !(tddTddPair && (1 < retuningDlSymbols || 1 < retuningUlSymbols)) ||
    flexibleTiming || harqReference

/-- A UE indicating a 3 MHz uplink in the asymmetric bandwidth combination set
indicates the feature for the band. -/
@[req "REQ-36331-6.3.6-091"]
def asymmetric3MhzOk (bandsWithAsymmetric3MhzUl featureBands : List Nat) : Bool :=
  bandsWithAsymmetric3MhzUl.all featureBands.contains

/-- `supportedBandCombination` lists every band that the band parameters
mention. -/
@[req "REQ-36331-6.3.6-101"]
def bandListCovers (bandList combinationBands : List Nat) : Bool :=
  combinationBands.all bandList.contains

/-- `supportedBandCombinationSet` is left out for a non carrier aggregation
combination and when only set 0 is supported. -/
@[req "REQ-36331-6.3.6-103"]
def bandwidthCombinationSetField (carrierAggregation : Bool) (sets : List Nat) :
    Option (List Nat) :=
  if carrierAggregation && sets != [0] then some sets else none

theorem only_set_zero_is_omitted (ca : Bool) : bandwidthCombinationSetField ca [0] = none := by
  cases ca <;> rfl

/-- A UE with at least one CSI process on some carrier includes the number of
CSI processes in every band of every band combination. -/
@[req "REQ-36331-6.3.6-105"]
def csiProcInAllBands (maxProcesses : Nat) (bandFields : List Bool) : Bool :=
  maxProcesses == 0 || bandFields.all id

/-- The same for the feature set of a component carrier. -/
@[req "REQ-36331-6.3.6-106"]
def csiProcInFeatureSet (maxProcesses : Nat) (field : Bool) : Bool := maxProcesses == 0 || field

/-- A UE with an operator defined dictionary reports its version and the PLMN
it belongs to. -/
@[req "REQ-36331-6.3.6-108"]
def operatorDictionaryReport (supports : Bool) (version plmn : Option Nat) : Bool :=
  !supports || (version.isSome && plmn.isSome)

/-- `tdd-FDD-CA-PCellDuplex`, a bitmap: at least one bit is set. -/
@[req "REQ-36331-6.3.6-111"]
def pcellDuplexBits (bits : List Bool) : Bool := bits.any id

/-- UE categories: a UE of DL category 0, M1 or M2 also indicates a category
1 to 5; category 1bis also indicates category 1, category M2 also category
M1. -/
structure Categories where
  categoriesDl : List Nat
  dlZeroM1M2 : Bool
  oneBis : Bool
  m1 : Bool
  m2 : Bool

@[req "REQ-36331-6.3.6-113"]
def Categories.consistent (c : Categories) : Bool :=
  (!c.dlZeroM1M2 || c.categoriesDl.any fun x => 1 ≤ x && x ≤ 5) &&
  (!c.oneBis || c.categoriesDl.contains 1) && (!c.m2 || c.m1)

/-- A UL 64QAM field present for one band is present for all of them, downlink
only bands included. -/
@[req "REQ-36331-6.3.6-114"]
def ul64QamAllOrNone (perBand : List Bool) : Bool := perBand.all id || perBand.all (!·)

/-- With `interRAT-BandListNR-EN-DC` and `interRAT-BandListNR-SA` both included,
the gap and interruption needs of a band are equal in both. A band list gives
the pair for each NR band. -/
@[req "REQ-36331-6.3.6-044" "REQ-36331-6.3.6-045"]
def nrNeedForGapsAgree (enDc sa : List (Nat × Nat × Option Nat)) : Bool :=
  enDc.all fun (band, gaps, interruption) =>
    sa.all fun (band', gaps', interruption') =>
      band != band' || (gaps == gaps' && interruption == interruption')

/-- A UE that includes a BandEUTRA extension sets the original value to
`maxFBI`. -/
def maxFbi : Nat := 64

@[req "REQ-36331-6.3.6-009"]
def originalBandValue (band : Nat) (extensionUsed : Bool) : Nat :=
  if extensionUsed then maxFbi else band

theorem extended_band_marked (b : Nat) : originalBandValue b true = 64 := rfl

/-- The Mobile station classmark 2 element: identifier 0x33 and length 3. -/
@[req "REQ-36331-6.3.6-005" "REQ-36331-6.3.6-006"]
def classmark2Valid (octets : List Nat) : Bool :=
  octets.take 2 == [0x33, 3] && octets.length == 5

example : classmark2Valid [0x33, 3, 1, 2, 3] = true := by decide

/-! ## Fields a UE does not send or always sends -/

/-- A field that "shall not be sent by the UE". -/
def neverSent {α : Type} (field : Option α) : Bool := field.isNone

@[req "REQ-36331-6.3.6-028"]
def dummyCapabilityAbsent {α : Type} (field : Option α) : Bool := neverSent field

@[req "REQ-36331-6.7.3.6-001"]
def nbDummyCapabilityAbsent {α : Type} (field : Option α) : Bool := neverSent field

@[req "REQ-36331-6.2.2-047"]
def connectTo5gcAbsent {α : Type} (field : Option α) : Bool := neverSent field

@[req "REQ-36331-6.2.2-080"]
def ueInformationDummyAbsent {α : Type} (field : Option α) : Bool := neverSent field

/-- The NB-IoT capability always carries `ue-Category-NB-r13`. -/
@[req "REQ-36331-6.7.3.6-014"]
def nbCapabilityHasCategory (categoryR13 : Option Nat) : Bool := categoryR13.isSome

/-- The NB-IoT radio paging information always carries `ue-Category-NB-r13`. -/
@[req "REQ-36331-6.7.3.6-015"]
def nbPagingInfoHasCategory (categoryR13 : Option Nat) : Bool := categoryR13.isSome

/-- A UE supports any mix of RLC AM and UM entities on its configured DRBs:
the AM and UM counts only have to add up to the number of DRBs. -/
@[req "REQ-36331-6.3.6-034"]
def rlcMixSupported (maxDrbs am um : Nat) : Bool := am + um ≤ maxDrbs

theorem any_split_supported (maxDrbs am : Nat) (h : am ≤ maxDrbs) :
    rlcMixSupported maxDrbs am (maxDrbs - am) = true := by
  simp [rlcMixSupported, Nat.add_sub_cancel' h]

/-- With dual connectivity on a band entry of a band combination, the serving
cells of that entry belong to one cell group. `groups` is the cell group (`true`
for MCG) of each serving cell of the entry. -/
@[req "REQ-36331-6.3.6-024"]
def bandEntryInOneGroup (groups : List Bool) : Bool := groups.all id || groups.all (!·)

/-- `discInterFreqTx` may be `supported` with a separate transmitter or when the
UE can request sidelink discovery transmission gaps. -/
@[req "REQ-36331-6.3.6-027"]
def mayIndicateDiscInterFreqTx (separateTransmitter requestsGaps : Bool) : Bool :=
  separateTransmitter || requestsGaps

/-- The duration of stay in a visited cell saturates at 4095 s. -/
@[req "REQ-36331-6.3.6-121"]
def timeSpentSeconds (seconds : Nat) : Nat := min seconds 4095

theorem timeSpent_saturates (s : Nat) : timeSpentSeconds s ≤ 4095 := Nat.min_le_right _ _

/-- The capability `ailc-BitConfig` applies only to DRBs with a 12 bit PDCP
sequence number. -/
@[req "REQ-36331-6.3.6-001"]
def ailcAppliesTo (configured : Bool) (pdcpSnBits : Nat) : Bool := configured && pdcpSnBits == 12

/-- Semi-persistent scheduling configured for V2X sidelink inside an NR message
comes with `sps-AssistanceInfoReport` set to TRUE. -/
@[req "REQ-36331-6.3.6-003"]
def v2xSpsInNrOk (slV2xSpsEmbeddedInNr : Bool) (spsAssistanceInfoReport : Option Bool) : Bool :=
  !slV2xSpsEmbeddedInNr || spsAssistanceInfoReport == some true

/-- The threshold of a WLAN offload rule that the UE applies and forwards to
upper layers: exactly one of those present. -/
@[req "REQ-36331-6.3.6-122"]
def wlanThresholdHigh (onAllSymbolsWb onAllSymbols wb narrow : Option Int) : Option Int :=
  onAllSymbolsWb <|> onAllSymbols <|> wb <|> narrow

@[req "REQ-36331-6.3.6-123"]
def wlanThresholdLow (onAllSymbolsWb onAllSymbols wb narrow : Option Int) : Option Int :=
  wlanThresholdHigh onAllSymbolsWb onAllSymbols wb narrow

theorem wlanThreshold_is_one_of_those_present (a b c d : Option Int) (x : Int)
    (h : wlanThresholdHigh a b c d = some x) : a = some x ∨ b = some x ∨ c = some x ∨
    d = some x := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [wlanThresholdHigh]

/-- `t-SteeringWLAN`: the rules hold for this long before traffic is steered. -/
@[req "REQ-36331-6.3.6-124"]
def steeringAllowed (tSteeringSeconds rulesHeldSeconds : Nat) : Bool :=
  tSteeringSeconds ≤ rulesHeldSeconds

end FiveGLean.TS36331.Fields.CapabilityLists
