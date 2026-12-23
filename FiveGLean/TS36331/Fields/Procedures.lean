/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Fields.Basic

/-!
# TS 36.331 clauses 6.2.2 and 6.3.4: fields of the RRC messages and mobility

What the fields of the connection control and mobility messages ask the UE to
do.
-/

namespace FiveGLean.TS36331.Fields.Procedures

open FiveGLean.TS36331.Fields

/-! ## Segmented messages -/

/-- The network sends the segments of a dedicated message with continuously
increasing `segmentNumber`. -/
@[req "REQ-36331-6.2.2-001"]
def segmentsInOrder (first : Nat) (numbers : List Nat) : Bool :=
  numbers == (List.range numbers.length).map (first + ·)

theorem segmentsInOrder_increase (a : Nat) : segmentsInOrder a [a, a + 1, a + 2] = true := by
  simp [segmentsInOrder, List.range_succ]

/-- The encoded message carrying a segment fits in the PDCP SDU size limit
(octets). -/
@[req "REQ-36331-6.2.2-002" "REQ-36331-6.2.2-076"]
def segmentFits (encodedOctets pdcpSduLimit : Nat) : Bool := encodedOctets ≤ pdcpSduLimit

/-! ## Handover and mobility -/

/-- The preparation for handover to CDMA2000 HRPD requested with enhanced CS
fallback to 1xRTT. -/
@[req "REQ-36331-6.2.2-004"]
def preparations (concurrPrepHrpd : Bool) : List String :=
  "1xRTT" :: (if concurrPrepHrpd then ["HRPD"] else [])

/-- The type of mobility to CDMA2000 HRPD. -/
inductive HrpdMobility where
  | handover
  | redirection
  deriving Repr, DecidableEq

/-- What the UE performs with CDMA2000: always the enhanced CS fallback to
1xRTT, and HRPD mobility only when the field says which type. -/
@[req "REQ-36331-6.2.2-015"]
def cdmaMobility (hrpd : Option HrpdMobility) : List String :=
  "1xRTT" :: (hrpd.map fun
    | .handover => ["HRPD handover"]
    | .redirection => ["HRPD redirection"]).getD []

theorem cdmaMobility_without_field : cdmaMobility none = ["1xRTT"] := rfl

/-- What the release of the DAPS source PCell involves. -/
inductive DapsSourceRelease where
  | releaseSourceResources
  | reconfigurePdcpWithoutDaps
  deriving Repr, DecidableEq

/-- `daps-SourceRelease` (one shot): the UE releases the source PCell resources,
including the DAPS configuration of PDCP. -/
@[req "REQ-36331-6.2.2-019"]
def releaseDapsSource (dapsSourceReleaseReceived : Bool) : List DapsSourceRelease :=
  if dapsSourceReleaseReceived then [.releaseSourceResources, .reconfigurePdcpWithoutDaps] else []

/-- `measConfig` is for a UE without NE-DC, `measConfigSN` for one with it. -/
@[req "REQ-36331-6.2.2-021" "REQ-36331-6.2.2-022"]
def measConfigsValid (neDc measConfig measConfigSn : Bool) : Bool :=
  (!measConfig || !neDc) && (!measConfigSn || neDc)

/-- What the complete message carries for `perCC-GapIndicationRequest`. -/
structure GapContent where
  /-- The UE shall include these. -/
  shall : List String := []
  /-- The UE may include these. -/
  may : List String := []
  deriving Repr, DecidableEq

/-- With `perCC-GapIndicationRequest` the complete message carries the per
component carrier list and the effective number of frequencies; the reduced
number may be added when frequencies are configured for reduced measurement
performance. -/
@[req "REQ-36331-6.2.2-024"]
def completeIncludes (request reducedPerformanceConfigured : Bool) : GapContent :=
  if request then
    ⟨["perCC-GapIndicationList", "numFreqEffective"],
      if reducedPerformanceConfigured then ["numFreqEffectiveReduced"] else []⟩
  else {}

/-- Frequencies with reduced measurement performance are not counted in
`numFreqEffective`. -/
@[req "REQ-36331-6.2.2-031"]
def numFreqEffective (frequencies reduced : List Nat) : Nat :=
  (frequencies.filter fun f => !reduced.contains f).length

/-- The maximum transmit power may be limited further by `p-MaxUE-FR1`, on
cell or cell group level (dBm). -/
@[req "REQ-36331-6.2.2-025"]
def maxPowerReconfiguration (configured : Int) (pMaxUeFr1 : Option Int) : Int :=
  min configured (pMaxUeFr1.getD configured)

@[req "REQ-36331-6.2.2-043"]
def maxPowerResume (configured : Int) (pMaxUeFr1 : Option Int) : Int :=
  maxPowerReconfiguration configured pMaxUeFr1

theorem maxPower_not_above (c : Int) (p : Option Int) : maxPowerReconfiguration c p ≤ c := by
  unfold maxPowerReconfiguration
  omega

/-- The state an SCell is configured in by the one shot field `sCellState`. -/
inductive SCellState where
  | activated
  | dormant
  | deactivated
  deriving Repr, DecidableEq

@[req "REQ-36331-6.2.2-027"]
def sCellStateOnConfiguration (field : Option SCellState) : SCellState := field.getD .deactivated

/-- The serving cell whose uplink the UE may suspend while it transmits SRS on
a PUSCH-less cell: the one `srs-SwitchFromServCellIndex` indicates, if it has
PUSCH and is in the same cell group. -/
@[req "REQ-36331-6.2.2-028" "REQ-36331-6.2.2-029"]
def suspendableCell (srsSwitchFromServCellIndex : Nat) (srsOnPuschLess : Bool)
    (sameCellGroup hasPusch : Nat → Bool) : Option Nat :=
  if srsOnPuschLess && sameCellGroup srsSwitchFromServCellIndex &&
      hasPusch srsSwitchFromServCellIndex then
    some srsSwitchFromServCellIndex
  else none

/-- A PUSCH-less cell is a TDD cell. -/
@[req "REQ-36331-6.2.2-030"]
def puschLessCellValid (duplex : Duplex) : Bool := duplex == .tdd

/-- A UE stores a deprioritisation request for up to 8 frequencies: a further
frequency replaces none of the stored ones. -/
@[req "REQ-36331-6.2.2-032"]
def deprioritise (stored : List Nat) (frequency : Nat) : List Nat :=
  if stored.contains frequency || 8 ≤ stored.length then stored else frequency :: stored

theorem deprioritise_at_most_eight (s : List Nat) (f : Nat) (h : s.length ≤ 8) :
    (deprioritise s f).length ≤ 8 := by
  unfold deprioritise
  split
  · exact h
  · next hc =>
    simp only [Bool.or_eq_true, decide_eq_true_iff, not_or, Nat.not_le] at hc
    simp only [List.length_cons]
    omega

/-- A UE can store at least 3 `FreqsPriorityGERAN` entries. -/
@[req "REQ-36331-6.2.2-037"]
def storesGeranPriorities (capacity count : Nat) : Bool := 3 ≤ capacity && count ≤ capacity

/-- `rrc-SuspendIndication` in a reject: the UE stays suspended and does not
release its context. -/
@[req "REQ-36331-6.2.2-033"]
def releasesContextOnReject (suspendIndication releaseRequested : Bool) : Bool :=
  releaseRequested && !suspendIndication

theorem suspend_indication_keeps_context (r : Bool) : releasesContextOnReject true r = false := by
  simp [releasesContextOnReject]

/-- `altFreqPriorities`: the alternative cell reselection priorities apply when
available. -/
@[req "REQ-36331-6.2.2-034"]
def reselectionPriorities {α : Type} (useAlternative : Bool) (alternative : Option α)
    (normal : α) : α :=
  if useAlternative then alternative.getD normal else normal

/-- The cell list of a redirection has the same radio access technology as
`redirectedCarrierInfo`. -/
@[req "REQ-36331-6.2.2-035"]
def cellInfoMatches (redirectionRat : String) (cellInfoRat : Option String) : Bool :=
  (cellInfoRat.map (· == redirectionRat)).getD true

/-- `noLastCellUpdate`: the last cell used for wake-up signals is not
updated. -/
@[req "REQ-36331-6.2.2-038"]
def lastUsedCell (noUpdate : Bool) (stored current : Nat) : Nat :=
  if noUpdate then stored else current

/-- The same in NB-IoT. -/
@[req "REQ-36331-6.7.2-004"]
def nbLastUsedCell (noUpdate : Bool) (stored current : Nat) : Nat :=
  lastUsedCell noUpdate stored current

/-- `releaseIdleMeasConfig`: stored idle and inactive measurement
configurations are released. -/
@[req "REQ-36331-6.2.2-041"]
def idleMeasConfig {α : Type} (release : Bool) (stored : Option α) : Option α :=
  if release then none else stored

/-- With `idleModeMeasurementReq`, the resume complete message carries the idle
and inactive measurements. -/
@[req "REQ-36331-6.2.2-042"]
def reportsIdleMeasOnResume (requested available : Bool) : Bool := requested && available

/-- What the UE restores from its stored AS context. -/
@[req "REQ-36331-6.2.2-044"]
def restoredSCells {α : Type} (restoreMcg : Bool) (stored : List α) : List α :=
  if restoreMcg then stored else []

@[req "REQ-36331-6.2.2-045"]
def restoredScg {α : Type} (restoreScg : Bool) (stored : Option α) : Option α :=
  if restoreScg then stored else none

/-- `RRCConnectionReestablishment-NB` with `dl-NAS-MAC`:
`nextHopChainingCount` is ignored. -/
@[req "REQ-36331-6.7.2-002"]
def nextHopChainingCount (dlNasMac : Option Nat) (field : Nat) : Option Nat :=
  if dlNasMac.isSome then none else some field

/-- The NB-IoT reject with `rrc-SuspendIndication`. -/
@[req "REQ-36331-6.7.2-003"]
def nbReleasesContextOnReject (suspendIndication releaseRequested : Bool) : Bool :=
  releasesContextOnReject suspendIndication releaseRequested

/-! ## UE information -/

/-- The UE reports random access information when requested. -/
@[req "REQ-36331-6.2.2-077"]
def includesRachReport (requested stored : Bool) : Bool := requested && stored

@[req "REQ-36331-6.2.2-078"]
def includesNrRachReport (requested stored : Bool) : Bool := includesRachReport requested stored

@[req "REQ-36331-6.7.2-016"]
def includesAnrReport (requested available : Bool) : Bool := requested && available

@[req "REQ-36331-6.7.2-017"]
def includesNbRachReport (requested available : Bool) : Bool := requested && available

@[req "REQ-36331-6.7.2-018"]
def includesRlfReport (requested available : Bool) : Bool := requested && available

/-- The UE sets the ARFCN of a proximity indication in a band it considered
suitable for accessing a CSG member cell. -/
@[req "REQ-36331-6.2.2-017"]
def proximityArfcnOk (arfcnBand : Nat) (suitableBands : List Nat) : Bool :=
  suitableBands.contains arfcnBand

/-! ## Capability enquiry -/

/-- A band combination offered in capability signalling: its identity, its
capabilities and whether it is a fallback or an intra-band non-contiguous one. -/
structure Combination where
  id : Nat
  capabilities : Nat
  fallbackOf : Option Nat := none
  intraBandNonContiguous : Bool := false
  deriving Repr, DecidableEq

/-- With `requestDiffFallbackCombList`, a fallback with the same capabilities
as a listed combination is left out. -/
@[req "REQ-36331-6.2.2-073"]
def withoutSameFallbacks (listed : List Combination) (offered : List Combination) :
    List Combination :=
  offered.filter fun c =>
    !listed.any fun l => c.fallbackOf == some l.id && c.capabilities == l.capabilities

/-- With `requestSkipFallbackComb`, fallback combinations are left out. -/
@[req "REQ-36331-6.2.2-074"]
def withoutFallbacks (skip : Bool) (offered : List Combination) : List Combination :=
  if skip then offered.filter (·.fallbackOf.isNone) else offered

/-- With `requestReducedIntNonContComb`, intra-band non-contiguous combinations
are left out unless otherwise included. -/
@[req "REQ-36331-6.2.2-075"]
def withoutNonContiguous (requested : Bool) (keep : List Nat) (offered : List Combination) :
    List Combination :=
  if requested then
    offered.filter fun c => !c.intraBandNonContiguous || keep.contains c.id
  else offered

theorem skipping_fallbacks_keeps_only_full (l : List Combination) (c : Combination)
    (h : c ∈ withoutFallbacks true l) : c.fallbackOf = none := by
  simp only [withoutFallbacks, ite_true, List.mem_filter] at h
  exact Option.isNone_iff_eq_none.mp h.2

/-! ## Mobility control information (6.3.4) -/

/-- The UE performs conditional reconfiguration after a failure when the
selected cell is a candidate and it is the first cell selection. -/
@[req "REQ-36331-6.3.4-008"]
def attemptsConditionalReconfiguration (attemptCondReconf targetCandidate firstSelection : Bool) :
    Bool :=
  attemptCondReconf && targetCandidate && firstSelection

/-- The additional spectrum emission applied: the value signalled for the PCell
when no SCell has uplink in the PCell band (or all of them are released after
the handover), otherwise the system information value. -/
@[req "REQ-36331-6.3.4-010" "REQ-36331-6.3.4-011"]
def emissionApplied (sameBandUlSCells releasedAfterHandover : Nat) (pCellValue sibValue : Nat) :
    Nat :=
  if sameBandUlSCells ≤ releasedAfterHandover then pCellValue else sibValue

theorem no_same_band_scell_uses_pcell_value (p s : Nat) : emissionApplied 0 0 p s = p := rfl

/-- What a handover with `keepLWA-Config` does with LWA. -/
structure LwaHandover where
  retainsConfig : Bool
  usesEndMarker : Bool
  deriving Repr, DecidableEq

/-- With `keepLWA-Config` no LWA end marker is used and the UE only retains the
LWA configuration. `none` is a handover without the value. -/
@[req "REQ-36331-6.3.4-012"]
def lwaAfterHandover (keepLwaConfig : Bool) : Option LwaHandover :=
  if keepLwaConfig then some ⟨true, false⟩ else none

/-- The events that end the source cell transmission with make before break. -/
inductive MakeBeforeBreakEnd where
  | firstPrachToTarget
  | initialPuschWithRachSkip
  deriving Repr, DecidableEq

/-- The UE continues uplink and downlink with the source PCell until its first
PRACH to the target, or its initial PUSCH when RACH is skipped. -/
@[req "REQ-36331-6.3.4-013"]
def keepsSourceCell (makeBeforeBreak : Bool) (ended : Option MakeBeforeBreakEnd) : Bool :=
  makeBeforeBreak && ended.isNone

/-- The same for the PSCell with `rach-SkipSCG`. -/
@[req "REQ-36331-6.3.4-014"]
def keepsSourcePsCell (makeBeforeBreakScg : Bool) (ended : Option MakeBeforeBreakEnd) : Bool :=
  keepsSourceCell makeBeforeBreakScg ended

/-- `numberOfConfUL-Processes` only counts with asynchronous HARQ. -/
@[req "REQ-36331-6.3.4-016"]
def confUlProcesses (asynchronousHarq : Bool) (field : Option Nat) : Option Nat :=
  if asynchronousHarq then field else none

/-- With `sameSFN-Indication` present and `schedulingInfoSIB1-BR` absent, the UE
assumes that the SIB1-BR scheduling of the target may differ from that of the
source. -/
@[req "REQ-36331-6.3.4-017"]
def targetSib1MayDiffer (sameSfnIndication : Bool) (schedulingInfo : Option Nat) : Bool :=
  sameSfnIndication && schedulingInfo.isNone

/-- The source of the timing advance value of the target (`targetTA`). -/
inductive TargetTa where
  | ta0
  | mcgPtag
  | scgPtag
  | mcgStag (id : Nat)
  | scgStag (id : Nat)
  deriving Repr, DecidableEq

/-- The `N_TA` the UE uses for the target: zero, or the latest value of the
named timing advance group. -/
@[req "REQ-36331-6.3.4-018"]
def targetNta (ta : TargetTa) (mcgP scgP : Nat) (mcgS scgS : Nat → Nat) : Nat :=
  match ta with
  | .ta0 => 0
  | .mcgPtag => mcgP
  | .scgPtag => scgP
  | .mcgStag i => mcgS i
  | .scgStag i => scgS i

theorem ta0_is_zero (a b : Nat) (c d : Nat → Nat) : targetNta .ta0 a b c d = 0 := rfl

/-- The UE pre-registers with CDMA2000 when told to and it has no valid
pre-registration. -/
@[req "REQ-36331-6.3.4-005"]
def preRegisters1x (indicated hasValid : Bool) : Bool := indicated && !hasValid

@[req "REQ-36331-6.3.4-025"]
def preRegistersHrpd (allowed hasValid : Bool) : Bool := preRegisters1x allowed hasValid

end FiveGLean.TS36331.Fields.Procedures
