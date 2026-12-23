/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Fields.PresenceDedicated

/-!
# TS 36.331 clause 6.3.2: what the UE does with dedicated configuration fields

The behaviour that a field description attaches to the value of a field, or to
the conditions under which the UE ignores it.
-/

namespace FiveGLean.TS36331.Fields.Behaviour

open FiveGLean.TS36331.Fields
open FiveGLean.TS36331.Fields.PresenceDedicated (SetupRelease)

/-- The kind of serving cell a field configures. -/
inductive CellKind where
  | pCell
  | psCell
  | pucchSCell
  | sCell
  deriving Repr, DecidableEq

/-- An SCell other than the PSCell and the PUCCH SCell. -/
def CellKind.plainSCell : CellKind → Bool
  | .sCell => true
  | _ => false

/-! ## CQI and CSI -/

/-- The situation a CQI report configuration is read in. -/
structure CqiContext where
  transmissionMode : Nat
  dlBandwidthRbs : Nat
  cell : CellKind

/-- Whether `cqi-ReportModeAperiodic-r10` is ignored: transmission mode 10, or a
PCell or PSCell of 6 resource blocks. -/
def aperiodicModeIgnored (c : CqiContext) : Bool :=
  c.transmissionMode == 10 ||
    ((c.cell == .pCell || c.cell == .psCell) && c.dlBandwidthRbs == 6)

/-- The aperiodic report mode in use in `CQI-ReportBoth`. -/
@[req "REQ-36331-6.3.2-006" "REQ-36331-6.3.2-007"]
def aperiodicModeBoth (c : CqiContext) (field : Option Nat) : Option Nat :=
  if aperiodicModeIgnored c then none else field

/-- The same in `CQI-ReportConfig`. -/
@[req "REQ-36331-6.3.2-010" "REQ-36331-6.3.2-011"]
def aperiodicModeConfig (c : CqiContext) (field : Option Nat) : Option Nat :=
  aperiodicModeBoth c field

/-- The same in `CQI-ReportPeriodic`. -/
@[req "REQ-36331-6.3.2-017" "REQ-36331-6.3.2-018"]
def aperiodicModePeriodic (c : CqiContext) (field : Option Nat) : Option Nat :=
  aperiodicModeBoth c field

/-- `pmi-RI-Report-r9` and `-r10` are ignored in transmission mode 10. -/
@[req "REQ-36331-6.3.2-008"]
def pmiRiReportBoth (transmissionMode : Nat) (field : Option Nat) : Option Nat :=
  if transmissionMode == 10 then none else field

@[req "REQ-36331-6.3.2-012"]
def pmiRiReportConfig (transmissionMode : Nat) (field : Option Nat) : Option Nat :=
  pmiRiReportBoth transmissionMode field

theorem tm10_ignores_pmi_ri (f : Option Nat) : pmiRiReportBoth 10 f = none := rfl

/-- `simultaneousAckNackAndCQI`, not applicable to an SCell other than the
PSCell and the PUCCH SCell. -/
@[req "REQ-36331-6.3.2-021"]
def simultaneousAckNackCqi (cell : CellKind) (field : Bool) : Bool :=
  !cell.plainSCell && field

/-- The same for PUCCH format 3: with the field TRUE the UE sends HARQ
feedback and periodic CQI together on format 3. -/
@[req "REQ-36331-6.3.2-022" "REQ-36331-6.3.2-023"]
def harqCqiOnFormat3 (cell : CellKind) (field : Bool) : Bool := simultaneousAckNackCqi cell field

/-- The same for PUCCH formats 4 and 5 and periodic CSI. -/
@[req "REQ-36331-6.3.2-024" "REQ-36331-6.3.2-025"]
def harqCsiOnFormat4or5 (cell : CellKind) (field : Bool) : Bool :=
  simultaneousAckNackCqi cell field

theorem plain_scell_never_multiplexes (f : Bool) : simultaneousAckNackCqi .sCell f = false := rfl

/-- `ackNackSRS-SimultaneousTransmission` is ignored for an SCell without
PUCCH. -/
@[req "REQ-36331-6.3.2-184"]
def ackNackSrsSimultaneous (scellWithoutPucch field : Bool) : Bool := !scellWithoutPucch && field

/-- The codebook the UE uses with `advancedCodebookEnabled`. -/
inductive Codebook where
  | legacy
  | advanced
  deriving Repr, DecidableEq

@[req "REQ-36331-6.3.2-029"]
def processCodebook (advancedCodebookEnabled : Bool) : Codebook :=
  if advancedCodebookEnabled then .advanced else .legacy

@[req "REQ-36331-6.3.2-035"]
def csiRsCodebook (advancedCodebookEnabled : Bool) : Codebook :=
  processCodebook advancedCodebookEnabled

/-- When `p-C` applies although eMIMO is configured: a beamformed type with
alternative codebook disabled and without the extended identity list. -/
def pcApplies (eMimoConfigured beamformed alternativeCodebook idListExt : Bool) : Bool :=
  !eMimoConfigured || (beamformed && !alternativeCodebook && !idListExt)

/-- `p-C-AndCBSRList-r11`. -/
@[req "REQ-36331-6.3.2-034"]
def pcAndCbsrList {α : Type} (eMimo beamformed altCb idListExt : Bool) (field : Option α) :
    Option α :=
  if pcApplies eMimo beamformed altCb idListExt then field else none

/-- `p-C-r10`. -/
@[req "REQ-36331-6.3.2-037"]
def pcValue {α : Type} (eMimo beamformed altCb idListExt : Bool) (field : Option α) : Option α :=
  pcAndCbsrList eMimo beamformed altCb idListExt field

theorem without_eMimo_pc_applies {α : Type} (b a i : Bool) (f : Option α) :
    pcValue false b a i f = f := rfl

/-- `subframeConfig` is ignored for the entries of the aperiodic CSI-RS list. -/
@[req "REQ-36331-6.3.2-038"]
def apListSubframeConfig {α : Type} (_field : Option α) : Option α := none

/-- `subframeConfig` is used only where the zero power CSI-RS configuration is
not in the aperiodic list. -/
@[req "REQ-36331-6.3.2-092"]
def zpSubframeConfig {α : Type} (inApList : Bool) (field : Option α) : Option α :=
  if inApList then none else field

/-- The older codebook subset restrictions are ignored once the Release 13 one
is configured. -/
@[req "REQ-36331-6.3.2-066"]
def codebookRestriction {α : Type} (r13 older : Option α) : Option α :=
  match r13 with
  | some r => some r
  | none => older

/-! ## Dummy fields -/

/-- A field "not used in the specification" has no effect on the UE state. -/
def ignoreDummy {σ α : Type} (state : σ) (_dummy : Option α) : σ := state

@[req "REQ-36331-6.3.2-033"]
def csiProcessDummy {σ α : Type} := @ignoreDummy σ α

@[req "REQ-36331-6.3.2-036"]
def csiRsDummy {σ α : Type} := @ignoreDummy σ α

@[req "REQ-36331-6.3.2-094"]
def physicalConfigDummy {σ α : Type} := @ignoreDummy σ α

@[req "REQ-36331-6.3.2-116"]
def pucchDummy {σ α : Type} := @ignoreDummy σ α

@[req "REQ-36331-6.3.2-130"]
def commonConfigDummy {σ α : Type} := @ignoreDummy σ α

@[req "REQ-36331-6.3.2-156"]
def dedicatedConfigDummy {σ α : Type} := @ignoreDummy σ α

@[req "REQ-36331-6.3.2-192"]
def spucchDummy {σ α : Type} := @ignoreDummy σ α

theorem ignoreDummy_independent {σ α : Type} (s : σ) (a b : Option α) :
    ignoreDummy s a = ignoreDummy s b := rfl

/-! ## MAC -/

/-- The channel access priority class to use: the lowest class, that is the
highest signalled value, among the logical channels in the MAC PDU. -/
@[req "REQ-36331-6.3.2-051"]
def channelAccessPriority (priorities : List Nat) : Nat := priorities.foldl max 0

theorem foldl_max_ge (l : List Nat) (a : Nat) :
    a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons b t ih =>
    obtain ⟨h1, h2⟩ := ih (max a b)
    refine ⟨by simp only [List.foldl_cons]; omega, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [List.foldl_cons]; omega
    · simpa only [List.foldl_cons] using h2 x hx

/-- Every multiplexed channel is at most as high as the chosen value. -/
theorem priority_covers_channels (l : List Nat) (x : Nat) (h : x ∈ l) :
    x ≤ channelAccessPriority l := (foldl_max_ge l 0).2 x h

/-- ETWS and CMAS notification monitoring on the shared data channel in
RRC_CONNECTED. -/
@[req "REQ-36331-6.3.2-052"]
def monitorsPwsOnSharedChannel (configured connected : Bool) : Bool := configured && connected

/-- The power headroom report format in use. -/
inductive PhrFormat where
  | legacy
  | extended
  | extended2
  | dualConnectivity
  deriving Repr, DecidableEq

/-- `dualConnectivityPHR` set up selects the dual connectivity report. -/
@[req "REQ-36331-6.3.2-054"]
def phrFormat (dualConnectivity extended2 extended : SetupRelease) : PhrFormat :=
  if dualConnectivity == .setup then .dualConnectivity
  else if extended2 == .setup then .extended2
  else if extended == .setup then .extended
  else .legacy

/-- `extendedPHR` alone selects the extended report. -/
@[req "REQ-36331-6.3.2-055"]
theorem phr_extended : phrFormat .absent .absent .setup = .extended := rfl

/-- `extendedPHR2` set up selects its report. -/
@[req "REQ-36331-6.3.2-057"]
theorem phr_extended2 : phrFormat .absent .setup .absent = .extended2 := rfl

/-- With `skipUplinkTxSPS`, `implicitReleaseAfter` is ignored. -/
@[req "REQ-36331-6.3.2-188"]
def implicitReleaseAfter (skipUplinkTxSps : Bool) (field : Option Nat) : Option Nat :=
  if skipUplinkTxSps then none else field

/-- An SPS interval in subframes: in TDD the UE rounds it down to a multiple of
10. -/
def tddRounded (sf : Nat) : Nat := sf / 10 * 10

@[req "REQ-36331-6.3.2-189"]
def spsIntervalDl (duplex : Duplex) (sf : Nat) : Nat :=
  if duplex == .tdd then tddRounded sf else sf

/-- Uplink: only intervals of at least 10 subframes are rounded. -/
@[req "REQ-36331-6.3.2-190"]
def spsIntervalUl (duplex : Duplex) (sf : Nat) : Nat :=
  if duplex == .tdd && 10 ≤ sf then tddRounded sf else sf

example : spsIntervalDl .tdd 32 = 30 ∧ spsIntervalDl .tdd 128 = 120 ∧
    spsIntervalDl .tdd 10 = 10 := by decide

theorem sps_tdd_multiple_of_ten (sf : Nat) : spsIntervalDl .tdd sf % 10 = 0 := by
  have h : tddRounded sf % 10 = 0 := by simp [tddRounded]
  simpa [spsIntervalDl] using h

/-! ## PDCP, RLC -/

/-- The UDC dictionary that fills the buffer. -/
inductive Dictionary where
  | sipSdp
  | operator
  deriving Repr, DecidableEq

@[req "REQ-36331-6.3.2-068"]
def prefillBuffer (value : Dictionary) (standard operatorDefined : List Nat) : List Nat :=
  match value with
  | .sipSdp => standard
  | .operator => operatorDefined

/-- The configured header compression profiles apply in uplink and downlink. -/
@[req "REQ-36331-6.3.2-070"]
def rohcDirections (profiles : Option (List Nat)) : List Nat × List Nat :=
  (profiles.getD [], profiles.getD [])

theorem rohc_same_both_ways (p : Option (List Nat)) : (rohcDirections p).1 = (rohcDirections p).2 :=
  rfl

/-- Uplink only ROHC: the configured profiles apply in the uplink only. -/
@[req "REQ-36331-6.3.2-081"]
def uplinkOnlyRohcDirections (profiles : List Nat) : List Nat × List Nat := (profiles, [])

/-- The status report mode of `statusFeedback`. -/
inductive StatusReportTrigger where
  | periodic (periodMs : Nat)
  | polling
  deriving Repr, DecidableEq

@[req "REQ-36331-6.3.2-075"]
def sendsStatusReport (mode : StatusReportTrigger) (timeMs : Nat) (polled : Bool) : Bool :=
  match mode with
  | .periodic p => p != 0 && timeMs % p == 0
  | .polling => polled

/-- The events after which `statusReportRequired` asks for a status report. -/
inductive PdcpEvent where
  | reestablishment
  | dataRecovery
  | dapsUplinkSwitch
  | dapsSourceRelease
  | other
  deriving Repr, DecidableEq

@[req "REQ-36331-6.3.2-077"]
def statusReportAfter (required : Bool) (e : PdcpEvent) : Bool := required && e != .other

/-- RN integrity protection on the DRB: applied to every later packet. -/
@[req "REQ-36331-6.3.2-076"]
def integrityOnPacket (rnIntegrityProtection : Bool) (afterConfiguration : Bool) : Bool :=
  rnIntegrityProtection && afterConfiguration

/-- The path of uplink PDCP PDUs of a split or LWA bearer. -/
inductive UlPath where
  | mcg
  | scg
  | wlan
  deriving Repr, DecidableEq

@[req "REQ-36331-6.3.2-078"]
def splitDrbPath (viaScg : Bool) : UlPath := if viaScg then .scg else .mcg

@[req "REQ-36331-6.3.2-079"]
def lwaDrbPath (viaWlan : Bool) : UlPath := if viaWlan then .wlan else .mcg

/-- The uplink data compression configuration the UE applies is the signalled
one. -/
@[req "REQ-36331-6.3.2-080"]
def udcConfig {α : Type} (signalled stored : Option α) : Option α := signalled <|> stored

/-- RLC AM length indicator field size in bits. -/
@[req "REQ-36331-6.3.2-169"]
def rlcLiBits (extendedLiField : Bool) : Nat := if extendedLiField then 15 else 11

/-- RLC AM sequence number and segment offset length in bits. -/
@[req "REQ-36331-6.3.2-176" "REQ-36331-6.3.2-177"]
def rlcSnSoBits (extended : Bool) : Nat × Nat := if extended then (16, 16) else (10, 15)

/-- `reestablishRLC` present: the RLC entity is re-established. -/
@[req "REQ-36331-6.3.2-170"]
def rlcReestablishes (reestablishRlc : Option Unit) : Bool := reestablishRlc.isSome

/-! ## Physical layer and measurement requirements -/

/-- The paging is received with wake-up signals where the cell uses them and the
UE supports them. -/
@[req "REQ-36331-6.3.2-203"]
def wusAttemptsPaging (supports used : Bool) : Bool := supports && used

@[req "REQ-36331-6.3.2-048"]
def gwusAttemptsPaging (supports used : Bool) : Bool := wusAttemptsPaging supports used

/-- The PUCCH SCell that carries the feedback of an SCell: it stays when the
field is not modified, also on a change of PUCCH SCell. -/
@[req "REQ-36331-6.3.2-096"]
def pucchCellOf (stored signalled : Option Nat) : Option Nat := signalled <|> stored

theorem unchanged_pucch_cell (s : Option Nat) : pucchCellOf s none = s := by simp [pucchCellOf]

/-- PUSCH enhancement mode: exactly while the configuration is set up. -/
@[req "REQ-36331-6.3.2-098"]
def puschEnhancementMode (config : SetupRelease) : Bool := config == .setup

/-- `rsrp-ThresholdsPrachInfoList` is ignored when only CE level 0 is
configured. -/
@[req "REQ-36331-6.3.2-112"]
def prachThresholds {α : Type} (ceLevels : Nat) (thresholds : Option α) : Option α :=
  if ceLevels ≤ 1 then none else thresholds

/-- With the field TRUE the UE may assume at least two cell-specific antenna
ports in the neighbouring cells. -/
@[req "REQ-36331-6.3.2-115"]
def minNeighbourAntennaPorts (field : Bool) : Nat := if field then 2 else 1

/-- The high speed measurement and demodulation flags of `HighSpeedConfig` and
the common configuration. -/
structure HighSpeedFlags where
  measFlag : Bool := false
  demodulationFlag : Bool := false
  demodFlag2 : Bool := false
  measFlag2 : Bool := false
  measFlagSCell : Bool := false
  interRatNr : Bool := false
  measGapCeModeA : Bool := false

/-- UE capabilities that change which flags count. -/
structure HighSpeedUe where
  measurementEnhancements2 : Bool := false
  demodulationEnhancements2 : Bool := false
  ceModeA : Bool := false

@[req "REQ-36331-6.3.2-131" "REQ-36331-6.3.2-132"]
def usesHighSpeed350Meas (u : HighSpeedUe) (f : HighSpeedFlags) : Bool :=
  f.measFlag && !(f.measFlag2 && u.measurementEnhancements2)

@[req "REQ-36331-6.3.2-133" "REQ-36331-6.3.2-134"]
def usesSfnReceiver350 (u : HighSpeedUe) (f : HighSpeedFlags) : Bool :=
  f.demodulationFlag && !(f.demodFlag2 && u.demodulationEnhancements2)

@[req "REQ-36331-6.3.2-135"]
def usesHstSfnReceiver500 (u : HighSpeedUe) (f : HighSpeedFlags) : Bool :=
  f.demodFlag2 && u.demodulationEnhancements2

@[req "REQ-36331-6.3.2-136"]
def usesHighSpeed500Meas (u : HighSpeedUe) (f : HighSpeedFlags) : Bool :=
  f.measFlag2 && u.measurementEnhancements2

@[req "REQ-36331-6.3.2-137"]
def usesHighSpeedSCellMeas (f : HighSpeedFlags) : Bool := f.measFlagSCell

@[req "REQ-36331-6.3.2-138"]
def usesHighSpeedInterRatNr (f : HighSpeedFlags) : Bool := f.interRatNr

@[req "REQ-36331-6.3.2-139"]
def usesHighVelocityGapTable (u : HighSpeedUe) (f : HighSpeedFlags) : Bool :=
  f.measGapCeModeA && u.ceModeA

/-- A UE indicating the second demodulation enhancement never runs the 350 km/h
receiver when `highSpeedEnhDemodFlag2` is present. -/
theorem demod2_supersedes (u : HighSpeedUe) (f : HighSpeedFlags)
    (hu : u.demodulationEnhancements2 = true) (hf : f.demodFlag2 = true) :
    usesSfnReceiver350 u f = false ∧ usesHstSfnReceiver500 u f = true := by
  simp [usesSfnReceiver350, usesHstSfnReceiver500, hu, hf]

/-- A preconfigured uplink resource transmission may carry the timing advance
report when configured. -/
@[req "REQ-36331-6.3.2-142"]
def mayIncludeTaReport (configured usingPur : Bool) : Bool := configured && usingPur

/-- Slot or symbol level resource reservation bitmaps are ignored by a UE that
only supports subframe level reservation. -/
@[req "REQ-36331-6.3.2-168"]
def symbolBitmaps {α : Type} (slotSymbolSupported : Bool) (bitmaps : Option α) : Option α :=
  if slotSymbolSupported then bitmaps else none

/-- `ce-PDSCH`/`PUSCH` HARQ bits of processes that are not configured are
ignored. -/
def ignoreUnconfigured (configured : List Nat) (bitmap : Nat → Bool) (process : Nat) : Bool :=
  configured.contains process && bitmap process

@[req "REQ-36331-6.3.2-085"]
def pdschHarqFeedbackDisabled := ignoreUnconfigured

@[req "REQ-36331-6.3.2-125"]
def puschHarqMode := ignoreUnconfigured

theorem unconfigured_bit_ignored (c : List Nat) (a b : Nat → Bool) (p : Nat)
    (h : p ∉ c) : ignoreUnconfigured c a p = ignoreUnconfigured c b p := by
  simp [ignoreUnconfigured, h]

/-- Preference reports of the per component carrier measurement gap: equal for
equal carrier aggregation and measurement configurations in one connection. -/
@[req "REQ-36331-6.3.2-091"]
def gapPreferencesConsistent (reports : List (Nat × Nat × Nat)) : Bool :=
  reports.all fun (ca, meas, pref) =>
    reports.all fun (ca', meas', pref') => ca != ca' || meas != meas' || pref == pref'

/-- `drb-TypeLWIP` condition: present for a configured type other than
`eutran`, otherwise deleted. -/
@[req "REQ-36331-6.3.2-167"]
def lwipDrbTypeField (drbTypeLwipConfigured isEutran : Bool) : Presence :=
  optionalElseDelete (drbTypeLwipConfigured && !isEutran) .on

/-! ## Time reference -/

/-- In an NTN cell the indicated time is that at the uplink time
synchronisation reference point: the time at the UE adds the propagation delay
(in the units of the time). -/
@[req "REQ-36331-6.3.2-197"]
def timeAtUe (timeAtReferencePoint propagationDelay : Nat) : Nat :=
  timeAtReferencePoint + propagationDelay

/-- A time field that accompanies `SystemInformationBlockType16` time does not
count as a change of system information. -/
@[req "REQ-36331-6.3.2-198"]
def timeCountsAsChange (timeFieldInSib16 : Bool) : Bool := !timeFieldInSib16

/-! ## Power control -/

/-- The downlink used as pathloss reference of a serving cell uplink. -/
@[req "REQ-36331-6.3.2-200"]
def pathlossReference (usePCell : Bool) (pCell sCell : Nat) : Nat := if usePCell then pCell else sCell

/-- The CQI bits used to derive `BPRE` for slot or subslot PUSCH: the actual
value of `O_CQI`, or the largest over all rank values. -/
@[req "REQ-36331-6.3.2-201"]
def bpreCqiBits (useActual : Bool) (actual : Nat) (perRank : List Nat) : Nat :=
  if useActual then actual else perRank.foldl max 0

theorem bpre_largest_bounds (actual : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) :
    x ≤ bpreCqiBits false actual l := (foldl_max_ge l 0).2 x h

/-- Whether the UE reports a successful connection to WLAN. -/
@[req "REQ-36331-6.3.2-202"]
def reportsWlanSuccess (successReportRequested connected : Bool) : Bool :=
  successReportRequested && connected

end FiveGLean.TS36331.Fields.Behaviour
