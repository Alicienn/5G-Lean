/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Fields.Basic

/-!
# TS 36.331 clauses 6.3.6 and 6.7.3.6: consistency of UE capabilities

The capability descriptions tie fields together: a UE that indicates one has to
indicate another, or must not include both. A UE capability is modelled as the
set of fields it includes; every sentence of this kind is one rule, and
`valid` checks all of them.
-/

namespace FiveGLean.TS36331.Fields.Capability

/-- The capability fields and facts that the rules mention. -/
inductive Cap where
  | cchRefRecTypeA | cchRefRecTypeB | cchMaxNumCCs
  | crsInterfMitigationTm10 | crsInterfMitigationTm1To9 | crsInterfHandl | crsInterfHandlR11
  | csiReportingAdvanced | csiReportingAdvancedMaxPorts
  | csiRsDiscoverySignalsMeas | crsDiscoverySignalsMeas
  | csiSubframeSet2ForDormantSCell | dormantSCellStateR15
  | directScgSCellActivationNeDc | neDc
  | ehc | rohcProfile | ehcAndRohcOnDifferentDrbs
  | gaplessMeasFr2MaxCC | enDc | independentGapConfig
  | reportCgiNrEnDc | gnbIdLengthNrEnDc | reportCgiNrNoEnDc | gnbIdLengthNrNoEnDc
  | hardwareSharingInd | laa
  | interFreqDaps | intraFreqDaps | syncDaps | singleUlInterFreqDaps | singleUlIntraFreqDaps
  | loggedMbsfnMeasurements | loggedMeasurementsIdle
  | lwa | lwip | lwipAggregationDl | lwipAggregationUl | interRatParametersWlanR13
  | mbmsAsyncDc | mbmsSCell | mbmsNonServingCell
  | mbmsMaxBw | scs1dot25 | scs7dot5 | scalingFactor1dot25 | scalingFactor7dot5
  | scs0dot37 | scs2dot5 | scalingFactor0dot37 | scalingFactor2dot5
  | multipleUplinkSps | v2xUu
  | ntnConnectivityEpc | ntnEssentialFeatures
  | overheatingIndForScg | overheatingInd
  | pdcpVersionChangeWithoutHo | pdcpParametersV1610
  | rclwi | wlanIwRanRules | applyRclwiWlanIdentifiers
  | recommendedBitRateMultiplier | recommendedBitRateQuery | recommendedBitRate
  | scptmAsyncDc | scptmSCell | scptmNonServingCell
  | simultaneousRxTx | dcSupport | differentUlDlConfigPCellPsCell
  | ssp10TddOnly | tddSpecialSubframeR14 | tddSpecialSubframeR11 | ssp7 | ssp9 | ssp10
  | sttiOrSpt | sttiSptSupported
  | support12PrbCoreset0 | support12PrbCoreset0Gscn41637 | support3MhzSymmetricR18
  | tddTtiBundling
  | nrSaOperation | eventB2 | extendedFreqPriorities
  | extendedBandN77 | ns55 | extendedBandN772 | ns57
  | maxNumberRohcContextSessions | maxNumberRohcContextSessionsR14
  | wakeUpSignalMinGap | wus | gwus
  | ueCategoryM2 | ueCategoryDlV1310
  | multiTbHarqAckBundling | npdschMultiTbInterleaving | npdschMultiTb | npuschMultiTb | twoHarqProcesses
  | powerClassNb20 | powerClassNb14 | powerClassNbNdBm
  | purCpL1Ack | purNrsrpValidation | purCpEpc | purCp5gc | purUpEpc
  | slotSymbolResvDl | slotSymbolResvUl | subframeResvDl | subframeResvUl
  deriving Repr, DecidableEq

/-- A rule: whenever the premise holds of the capability, the conclusion does. -/
structure Rule where
  premise : (Cap → Bool) → Bool
  conclusion : (Cap → Bool) → Bool

/-- Whether the capability `u` respects a rule. -/
def Rule.holds (r : Rule) (u : List Cap) : Bool :=
  !r.premise u.contains || r.conclusion u.contains

/-- A rule that a field requires all of the listed ones. -/
def needs (a : Cap) (bs : List Cap) : Rule := ⟨fun h => h a, fun h => bs.all h⟩

/-- A rule that two fields are not both included. -/
def exclusive (a b : Cap) : Rule := ⟨fun h => h a, fun h => !h b⟩

theorem needs_sound {a : Cap} {bs : List Cap} {u : List Cap}
    (h : (needs a bs).holds u = true) (ha : u.contains a = true) :
    ∀ b ∈ bs, u.contains b = true := by
  intro b hb
  have h' : bs.all u.contains = true := by
    unfold Rule.holds needs at h
    simpa only [ha, Bool.not_true, Bool.false_or] using h
  exact List.all_eq_true.mp h' b hb

theorem exclusive_sound {a b : Cap} {u : List Cap} (h : (exclusive a b).holds u = true)
    (ha : u.contains a = true) : u.contains b = false := by
  unfold Rule.holds exclusive at h
  simpa only [ha, Bool.not_true, Bool.false_or, Bool.not_eq_true'] using h

/-! ## LTE: interference mitigation -/

/-- Type B reference receiver support implies type A support. -/
@[req "REQ-36331-6.3.6-011"]
def cchTypeBNeedsA : Rule := needs .cchRefRecTypeB [.cchRefRecTypeA]

/-- Either type needs the number of carriers; without either type the number of
carriers is not included. -/
@[req "REQ-36331-6.3.6-012" "REQ-36331-6.3.6-013"]
def cchMaxCcsIff : Rule :=
  ⟨fun _ => true, fun h => h .cchMaxNumCCs == (h .cchRefRecTypeA || h .cchRefRecTypeB)⟩

/-- The downlink carriers on which CCH interference mitigation may be counted
on: one, on a CA configuration of at most `cch-InterfMitigation-MaxNumCCs`
downlink carriers, and none otherwise. The parameter bounds the configuration
size, not the number of carriers that mitigate. -/
@[req "REQ-36331-6.3.6-014"]
def cchImCarriers (maxNumCcs : Option Nat) (configuredCcs : Nat) : Nat :=
  if (maxNumCcs.map fun m => decide (configuredCcs ≤ m)).getD false then 1 else 0

/-- CRS interference mitigation in TM10 comes with CRS interference handling. -/
@[req "REQ-36331-6.3.6-015"]
def crsTm10NeedsHandling : Rule := needs .crsInterfMitigationTm10 [.crsInterfHandl]

/-- A UE includes `crs-InterfMitigationTM1toTM9` only if it supports CRS
interference mitigation in transmission modes 1 to 9. -/
@[req "REQ-36331-6.3.6-016"]
def crsTm1To9Field (supports : Bool) (maxCarriers : Nat) : Option Nat :=
  if supports then some maxCarriers else none

/-- The value of the field is the largest carrier aggregation the UE may apply
CRS interference mitigation to. -/
@[req "REQ-36331-6.3.6-017"]
def crsTm1To9Applies (indicated : Option Nat) (configuredCarriers : Nat) : Bool :=
  (indicated.map fun m => decide (configuredCarriers ≤ m)).getD false

/-- CRS interference mitigation in transmission modes 1 to 9 comes with
`crs-InterfHandl-r11`. -/
@[req "REQ-36331-6.3.6-018"]
def crsTm1To9NeedsHandling : Rule := needs .crsInterfMitigationTm1To9 [.crsInterfHandlR11]

/-! ## CSI, mobility and MIMO -/

/-- `csi-ReportingAdvanced` and `csi-ReportingAdvancedMaxPorts` are not both
included: within a band of a band combination. -/
@[req "REQ-36331-6.3.6-019"]
def csiAdvancedInBand : Rule := exclusive .csiReportingAdvanced .csiReportingAdvancedMaxPorts

/-- The same for the per transmission mode parameters. -/
@[req "REQ-36331-6.3.6-020" "REQ-36331-6.3.6-021"]
def csiAdvancedPerMode : Rule := exclusive .csiReportingAdvancedMaxPorts .csiReportingAdvanced

theorem csiAdvanced_symmetric (u : List Cap) :
    csiAdvancedInBand.holds u = csiAdvancedPerMode.holds u := by
  simp only [Rule.holds, csiAdvancedInBand, csiAdvancedPerMode, exclusive]
  cases u.contains .csiReportingAdvanced <;> cases u.contains .csiReportingAdvancedMaxPorts <;> rfl

@[req "REQ-36331-6.3.6-022"]
def csiRsDiscoveryNeedsCrs : Rule := needs .csiRsDiscoverySignalsMeas [.crsDiscoverySignalsMeas]

@[req "REQ-36331-6.3.6-023"]
def dormantCsiNeedsDormantState : Rule :=
  needs .csiSubframeSet2ForDormantSCell [.dormantSCellStateR15]

@[req "REQ-36331-6.3.6-026"]
def directScgActivationNeedsNeDc : Rule := needs .directScgSCellActivationNeDc [.neDc]

/-- Ethernet header compression with at least one ROHC profile implies
simultaneous configuration of both on different DRBs. -/
@[req "REQ-36331-6.3.6-029"]
def ehcWithRohc : Rule :=
  ⟨fun h => h .ehc && h .rohcProfile, fun h => h .ehcAndRohcOnDifferentDrbs⟩

/-! ## NR standalone and band features -/

/-- A UE supporting NR SA operation sets `eventB2` to supported. -/
@[req "REQ-36331-6.3.6-030"]
def nrSaNeedsEventB2 : Rule := needs .nrSaOperation [.eventB2]

/-- A UE supporting NR SA operation sets `extendedFreqPriorities` to
supported. -/
@[req "REQ-36331-6.3.6-033"]
def nrSaNeedsExtendedPriorities : Rule := needs .nrSaOperation [.extendedFreqPriorities]

@[req "REQ-36331-6.3.6-031"]
def extendedN77NeedsNs55 : Rule := needs .extendedBandN77 [.ns55]

@[req "REQ-36331-6.3.6-032"]
def extendedN77b2NeedsNs57 : Rule := needs .extendedBandN772 [.ns57]

/-- Gapless FR2 measurement with (NG)EN-DC excludes `independentGapConfig`. -/
@[req "REQ-36331-6.3.6-039"]
def gaplessFr2ExcludesIndependentGap : Rule :=
  ⟨fun h => h .gaplessMeasFr2MaxCC && h .enDc, fun h => !h .independentGapConfig⟩

@[req "REQ-36331-6.3.6-040"]
def cgiEnDcNeedsIdLength : Rule := needs .reportCgiNrEnDc [.gnbIdLengthNrEnDc]

@[req "REQ-36331-6.3.6-041"]
def cgiNoEnDcNeedsIdLength : Rule := needs .reportCgiNrNoEnDc [.gnbIdLengthNrNoEnDc]

@[req "REQ-36331-6.3.6-042"]
def hardwareSharingNeedsLaa : Rule := needs .hardwareSharingInd [.laa]

/-- Inter-frequency DAPS comes with synchronous DAPS and single uplink
transmission. -/
@[req "REQ-36331-6.3.6-043"]
def interFreqDapsNeeds : Rule := needs .interFreqDaps [.syncDaps, .singleUlInterFreqDaps]

/-- The same for intra-frequency DAPS. -/
@[req "REQ-36331-6.3.6-048"]
def intraFreqDapsNeeds : Rule := needs .intraFreqDaps [.syncDaps, .singleUlIntraFreqDaps]

/-! ## Measurement logging, WLAN, MBMS -/

@[req "REQ-36331-6.3.6-049"]
def loggedMbsfnNeedsIdle : Rule := needs .loggedMbsfnMeasurements [.loggedMeasurementsIdle]

@[req "REQ-36331-6.3.6-050"]
def lwaNeedsWlan : Rule := needs .lwa [.interRatParametersWlanR13]

@[req "REQ-36331-6.3.6-051"]
def lwipNeedsWlan : Rule := needs .lwip [.interRatParametersWlanR13]

/-- LWIP aggregation in either direction comes with `lwip`. -/
@[req "REQ-36331-6.3.6-052"]
def lwipAggregationNeedsLwip : Rule :=
  ⟨fun h => h .lwipAggregationDl || h .lwipAggregationUl, fun h => h .lwip⟩

@[req "REQ-36331-6.3.6-054"]
def mbmsAsyncDcNeeds : Rule := needs .mbmsAsyncDc [.mbmsSCell, .mbmsNonServingCell]

@[req "REQ-36331-6.3.6-056"]
def mbmsNonServingNeedsSCell : Rule := needs .mbmsNonServingCell [.mbmsSCell]

/-- With `mbms-MaxBW` and a 1.25 or 7.5 kHz numerology the matching scaling
factor is included. -/
@[req "REQ-36331-6.3.6-057"]
def mbmsScalingLow : Rule :=
  ⟨fun h => h .mbmsMaxBw && (h .scs1dot25 || h .scs7dot5),
    fun h => (!h .scs1dot25 || h .scalingFactor1dot25) &&
      (!h .scs7dot5 || h .scalingFactor7dot5)⟩

/-- With a 0.37 or 2.5 kHz numerology on some band the matching scaling factor
is included. -/
@[req "REQ-36331-6.3.6-058"]
def mbmsScalingHigh : Rule :=
  ⟨fun h => h .scs0dot37 || h .scs2dot5,
    fun h => (!h .scs0dot37 || h .scalingFactor0dot37) &&
      (!h .scs2dot5 || h .scalingFactor2dot5)⟩

@[req "REQ-36331-6.3.6-062"]
def multipleSpsNeedsV2x : Rule := needs .multipleUplinkSps [.v2xUu]

/-! ## Other LTE capabilities -/

@[req "REQ-36331-6.3.6-067"]
def ntnNeedsEssential : Rule := needs .ntnConnectivityEpc [.ntnEssentialFeatures]

@[req "REQ-36331-6.3.6-068"]
def scgOverheatingNeedsOverheating : Rule := needs .overheatingIndForScg [.overheatingInd]

@[req "REQ-36331-6.3.6-069"]
def pdcpVersionChangeSignals : Rule := needs .pdcpVersionChangeWithoutHo [.pdcpParametersV1610]

@[req "REQ-36331-6.3.6-070"]
def rclwiNeedsWlan : Rule := needs .rclwi [.interRatParametersWlanR13]

/-- With RCLWI and WLAN interworking rules the UE also applies the WLAN
identifiers of `rclwi-Configuration` in RRC_IDLE. -/
@[req "REQ-36331-6.3.6-071"]
def rclwiAppliesIdentifiers : Rule :=
  ⟨fun h => h .rclwi && h .wlanIwRanRules, fun h => h .applyRclwiWlanIdentifiers⟩

@[req "REQ-36331-6.3.6-072"]
def bitRateMultiplierNeeds : Rule := needs .recommendedBitRateMultiplier [.recommendedBitRate]

@[req "REQ-36331-6.3.6-073"]
def bitRateQueryNeeds : Rule := needs .recommendedBitRateQuery [.recommendedBitRate]

@[req "REQ-36331-6.3.6-077"]
def scptmAsyncDcNeeds : Rule := needs .scptmAsyncDc [.scptmSCell, .scptmNonServingCell]

@[req "REQ-36331-6.3.6-079"]
def scptmNonServingNeedsSCell : Rule := needs .scptmNonServingCell [.scptmSCell]

/-- Simultaneous reception and transmission with dual connectivity implies
different UL/DL configurations between PCell and PSCell. -/
@[req "REQ-36331-6.3.6-082"]
def differentTddConfigs : Rule :=
  ⟨fun h => h .simultaneousRxTx && h .dcSupport, fun h => h .differentUlDlConfigPCellPsCell⟩

@[req "REQ-36331-6.3.6-086"]
def ssp10TddOnlyExcludesR14 : Rule := exclusive .ssp10TddOnly .tddSpecialSubframeR14

@[req "REQ-36331-6.3.6-088"]
def sttiNeedsSupported : Rule := needs .sttiOrSpt [.sttiSptSupported]

@[req "REQ-36331-6.3.6-089"]
def coreset0NeedsSymmetric : Rule := needs .support12PrbCoreset0 [.support3MhzSymmetricR18]

@[req "REQ-36331-6.3.6-090"]
def coreset0GscnNeedsSymmetric : Rule :=
  needs .support12PrbCoreset0Gscn41637 [.support3MhzSymmetricR18]

/-- Special subframes `ssp7` and `ssp9` need `tdd-SpecialSubframe-r11`. -/
@[req "REQ-36331-6.3.6-109"]
def ssp7And9 : Rule := ⟨fun h => h .ssp7 && h .ssp9, fun h => h .tddSpecialSubframeR11⟩

/-- Special subframe `ssp10` needs `tdd-SpecialSubframe-r14`, unless
`ssp10-TDD-Only` is included. -/
@[req "REQ-36331-6.3.6-110"]
def ssp10Needs : Rule :=
  ⟨fun h => h .ssp10 && !h .ssp10TddOnly, fun h => h .tddSpecialSubframeR14⟩

/-- TTI bundling needs `tdd-SpecialSubframe-r14` or `ssp10-TDD-Only`. -/
@[req "REQ-36331-6.3.6-112"]
def ttiBundlingNeeds : Rule :=
  ⟨fun h => h .tddTtiBundling, fun h => h .tddSpecialSubframeR14 || h .ssp10TddOnly⟩

/-- Both ROHC context session numbers, when both included, are equal. -/
@[req "REQ-36331-6.3.6-053"]
def rohcSessionNumbers (r10 r14 : Option Nat) : Bool :=
  match r10, r14 with
  | some a, some b => a == b
  | _, _ => true

@[req "REQ-36331-6.3.6-116"]
def m2NeedsDlCategory : Rule := needs .ueCategoryM2 [.ueCategoryDlV1310]

/-- Including a wake-up signal gap implies support of WUS or GWUS. -/
@[req "REQ-36331-6.3.6-117"]
def wakeUpGapNeedsWus : Rule := ⟨fun h => h .wakeUpSignalMinGap, fun h => h .wus || h .gwus⟩

/-! ## NB-IoT -/

@[req "REQ-36331-6.7.3.6-002"]
def bundlingNeedsInterleaving : Rule :=
  needs .multiTbHarqAckBundling [.npdschMultiTbInterleaving]

@[req "REQ-36331-6.7.3.6-003"]
def npdschMultiTbNeedsTwoHarq : Rule := needs .npdschMultiTb [.twoHarqProcesses]

@[req "REQ-36331-6.7.3.6-004"]
def npuschMultiTbNeedsTwoHarq : Rule := needs .npuschMultiTb [.twoHarqProcesses]

@[req "REQ-36331-6.7.3.6-005"]
def nbNtnNeedsEssential : Rule := needs .ntnConnectivityEpc [.ntnEssentialFeatures]

/-- A 20 dBm power class excludes the 14 dBm one. -/
@[req "REQ-36331-6.7.3.6-006"]
def nb20Excludes14 : Rule := exclusive .powerClassNb20 .powerClassNb14

/-- The 14 dBm and NdBm classes exclude the 20 dBm one. -/
@[req "REQ-36331-6.7.3.6-007"]
def nbLowPowerExcludes20 : Rule :=
  ⟨fun h => h .powerClassNb14 || h .powerClassNbNdBm, fun h => !h .powerClassNb20⟩

@[req "REQ-36331-6.7.3.6-008"]
def nb20ExcludesNdBm : Rule := exclusive .powerClassNb20 .powerClassNbNdBm

@[req "REQ-36331-6.7.3.6-009"]
def purL1AckNeeds : Rule := ⟨fun h => h .purCpL1Ack, fun h => h .purCpEpc || h .purCp5gc⟩

@[req "REQ-36331-6.7.3.6-010"]
def purValidationNeeds : Rule :=
  ⟨fun h => h .purNrsrpValidation, fun h => h .purCpEpc || h .purCp5gc || h .purUpEpc⟩

@[req "REQ-36331-6.7.3.6-011"]
def slotResvDlNeeds : Rule := needs .slotSymbolResvDl [.subframeResvDl]

@[req "REQ-36331-6.7.3.6-012"]
def slotResvUlNeeds : Rule := needs .slotSymbolResvUl [.subframeResvUl]

@[req "REQ-36331-6.7.3.6-016"]
def nbWakeUpGapNeedsWus : Rule := wakeUpGapNeedsWus

/-! ## The whole capability -/

/-- Every rule of the LTE capability. -/
def lteRules : List Rule :=
  [cchTypeBNeedsA, cchMaxCcsIff, crsTm10NeedsHandling, crsTm1To9NeedsHandling,
    csiAdvancedInBand, csiAdvancedPerMode, csiRsDiscoveryNeedsCrs, dormantCsiNeedsDormantState,
    directScgActivationNeedsNeDc, ehcWithRohc, nrSaNeedsEventB2, nrSaNeedsExtendedPriorities,
    extendedN77NeedsNs55, extendedN77b2NeedsNs57, gaplessFr2ExcludesIndependentGap,
    cgiEnDcNeedsIdLength, cgiNoEnDcNeedsIdLength, hardwareSharingNeedsLaa, interFreqDapsNeeds,
    intraFreqDapsNeeds, loggedMbsfnNeedsIdle, lwaNeedsWlan, lwipNeedsWlan,
    lwipAggregationNeedsLwip, mbmsAsyncDcNeeds, mbmsNonServingNeedsSCell, mbmsScalingLow,
    mbmsScalingHigh, multipleSpsNeedsV2x, ntnNeedsEssential, scgOverheatingNeedsOverheating,
    pdcpVersionChangeSignals, rclwiNeedsWlan, rclwiAppliesIdentifiers, bitRateMultiplierNeeds,
    bitRateQueryNeeds, scptmAsyncDcNeeds, scptmNonServingNeedsSCell, differentTddConfigs,
    ssp10TddOnlyExcludesR14, sttiNeedsSupported, coreset0NeedsSymmetric,
    coreset0GscnNeedsSymmetric, ssp7And9, ssp10Needs, ttiBundlingNeeds, m2NeedsDlCategory,
    wakeUpGapNeedsWus]

/-- Every rule of the NB-IoT capability. -/
def nbRules : List Rule :=
  [bundlingNeedsInterleaving, npdschMultiTbNeedsTwoHarq, npuschMultiTbNeedsTwoHarq,
    nbNtnNeedsEssential, nb20Excludes14, nbLowPowerExcludes20, nb20ExcludesNdBm, purL1AckNeeds,
    purValidationNeeds, slotResvDlNeeds, slotResvUlNeeds, nbWakeUpGapNeedsWus]

/-- Whether an LTE capability respects all the rules. -/
def validLte (u : List Cap) : Bool := lteRules.all (·.holds u)

/-- Whether an NB-IoT capability respects all the rules. -/
def validNb (u : List Cap) : Bool := nbRules.all (·.holds u)

theorem validLte_holds (u : List Cap) (h : validLte u = true) (r : Rule) (hr : r ∈ lteRules) :
    r.holds u = true := List.all_eq_true.mp h r hr

theorem validLte_lwa (u : List Cap) (h : validLte u = true) (hl : u.contains .lwa = true) :
    u.contains .interRatParametersWlanR13 = true :=
  needs_sound (validLte_holds u h lwaNeedsWlan (by simp [lteRules])) hl _ (by simp)

theorem validNb_power_classes (u : List Cap) (h : validNb u = true)
    (h20 : u.contains .powerClassNb20 = true) : u.contains .powerClassNb14 = false :=
  exclusive_sound
    (List.all_eq_true.mp h nb20Excludes14 (by simp [nbRules])) h20

/-- A UE with no optional field is consistent. -/
example : validLte [] = true := by decide
example : validNb [] = true := by decide
/-- LWA without the WLAN parameters is not a legal capability. -/
example : validLte [.lwa] = false := by decide
example : validLte [.lwa, .interRatParametersWlanR13] = true := by decide
example : validNb [.powerClassNb20, .powerClassNb14] = false := by decide

end FiveGLean.TS36331.Fields.Capability
