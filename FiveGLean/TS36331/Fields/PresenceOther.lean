/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Fields.PresenceDedicated

/-!
# TS 36.331: conditional presence outside the dedicated radio configuration

Conditions of the messages (6.2.2), system information (6.3.1), measurement
(6.3.5) and other (6.3.4, 6.3.6) information elements, and of the NB-IoT
information elements (6.7).
-/

namespace FiveGLean.TS36331.Fields.PresenceOther

open FiveGLean.TS36331.Fields
open FiveGLean.TS36331.Fields.PresenceDedicated (SetupRelease)

/-- `maxEARFCN`: the value an original carrier frequency field takes when the
extended frequency is used. -/
def maxEarfcn : Nat := 65535

/-! ## Messages and system information -/

/-- A presence that the specification only recommends. -/
inductive Recommended where
  | shouldBePresent
  | notPresent
  deriving Repr, DecidableEq

/-- Condition `GERAN`: the field should be present on a handover to GERAN. -/
@[req "REQ-36331-6.2.2-016"]
def geranField (purposeHandover targetGeran : Bool) : Recommended :=
  if purposeHandover && targetGeran then .shouldBePresent else .notPresent

/-- SIB1 condition `RSRQ2`. -/
@[req "REQ-36331-6.2.2-067"]
def sib1Rsrq2 (rsrqOnAllSymbolsInSib3 : Bool) : Presence :=
  mandatoryElseDelete rsrqOnAllSymbolsInSib3

/-- SIB1 condition `TDD`. -/
@[req "REQ-36331-6.2.2-068"]
def sib1Tdd (duplex : Duplex) : Presence := mandatoryElseDelete (duplex == .tdd)

/-- SIB4 condition `RSS`. -/
@[req "REQ-36331-6.3.1-011"]
def sib4Rss (rssMeasConfigInSib2 : Bool) : Presence :=
  optionalElseDelete rssMeasConfigInSib2 .op

/-- SIB5 condition `RSS`. -/
@[req "REQ-36331-6.3.1-017"]
def sib5Rss (rssMeasConfigInSib2 : Bool) : Presence :=
  optionalElseDelete rssMeasConfigInSib2 .op

/-- SIB5 condition `RSRQ2`: mandatory for every E-UTRA carrier of SIB5 as soon
as SIB3 uses RSRQ on all symbols. `carriers` says which entries carry the
field. -/
@[req "REQ-36331-6.3.1-016"]
def sib5Rsrq2Valid (rsrqOnAllSymbolsInSib3 : Bool) (carriers : List Bool) : Bool :=
  carriers.all (Presence.admits (mandatoryElseDelete rsrqOnAllSymbolsInSib3))

theorem sib5_every_carrier_has_field (carriers : List Bool)
    (h : sib5Rsrq2Valid true carriers = true) : ∀ c ∈ carriers, c = true := by
  intro c hc
  exact List.all_eq_true.mp h c hc

/-- SIB19 condition `ThreshHigh`: with `threshHigh` in the corresponding IE. -/
@[req "REQ-36331-6.3.1-037"]
def threshHigh (threshHighIncluded : Bool) : Presence := mandatoryElseDelete threshHighIncluded

/-- SIB19 condition `ThreshLow`. -/
@[req "REQ-36331-6.3.1-038"]
def threshLow (threshLowIncluded : Bool) : Presence := mandatoryElseDelete threshLowIncluded

/-- `PreRegistrationInfoHRPD` condition `PreRegAllowed`. -/
@[req "REQ-36331-6.3.4-028"]
def preRegAllowed (preRegistrationAllowed : Bool) : Presence :=
  mandatoryElseDelete preRegistrationAllowed

/-! ## Measurements -/

/-- Condition `WB-RSRQ`: only for a measurement bandwidth of 50 resource blocks
or more. -/
@[req "REQ-36331-6.3.5-021"]
def wbRsrq (allowedMeasBandwidthRbs : Nat) : Presence :=
  optionalElseDelete (50 ≤ allowedMeasBandwidthRbs) .on

/-- `MeasObjectToAddModList` condition `eutra`: a `measObjectEUTRA` whose
`carrierFreq` is `maxEARFCN`. -/
@[req "REQ-36331-6.3.5-027"]
def eutraExtendedCarrier (measObjectEutra : Bool) (carrierFreq : Nat) : Presence :=
  optionalElseDelete (measObjectEutra && carrierFreq == maxEarfcn) .or

/-- `ReportConfigEUTRA` condition `reportCGI`. -/
@[req "REQ-36331-6.3.5-045"]
def reportCgi (purposeReportCgi : Bool) : Presence := optionalElseDelete purposeReportCgi .or

/-- Events `A3`, `A4` and `A5`. -/
@[req "REQ-36331-6.3.5-046"]
def eventA3A4A5 (event : Nat) : Presence := optionalElseDelete ([3, 4, 5].contains event) .or

/-- Events `A4` and `A5`. -/
@[req "REQ-36331-6.3.5-047"]
def eventA4A5 (event : Nat) : Presence := optionalElseDelete ([4, 5].contains event) .or

theorem a4a5_implies_a3a4a5 (e : Nat) (h : eventA4A5 e = .optional .or) :
    eventA3A4A5 e = .optional .or := by
  unfold eventA4A5 optionalElseDelete at h
  unfold eventA3A4A5 optionalElseDelete
  split at h
  · rename_i hc
    have : e = 4 ∨ e = 5 := by simpa using hc
    rcases this with rfl | rfl <;> decide
  · cases h

/-- `ReportConfigInterRAT` condition `reportCGI`. -/
@[req "REQ-36331-6.3.5-065"]
def interRatReportCgi (purposeReportCgi : Bool) : Presence :=
  optionalElseDelete purposeReportCgi .or

/-- `ReportConfigInterRAT` condition `reportCGI-NR`: also needs an NR
measurement object. -/
@[req "REQ-36331-6.3.5-066"]
def interRatReportCgiNr (purposeReportCgi linkedToMeasObjectNr : Bool) : Presence :=
  optionalElseDelete (purposeReportCgi && linkedToMeasObjectNr) .or

/-! ## Other configuration -/

/-- `OtherConfig` condition `overheating`: present only when configured with
overheating assistance; releasing that configuration deletes the field. -/
@[req "REQ-36331-6.3.6-004"]
def overheating (configured : Bool) (overheatingAssistanceConfig : SetupRelease) : Presence :=
  if overheatingAssistanceConfig == .release then .notPresent true
  else if configured then .optional .on else .notPresent false

/-- `UE-TimersAndConstants` condition `EDTorPUR`. -/
@[req "REQ-36331-6.3.6-120"]
def timersEdtOrPur (edtParametersInSib2 purConfigured : Bool) : Presence :=
  optionalElseDelete (edtParametersInSib2 || purConfigured) .or

/-! ## NB-IoT system information -/

/-- SIB1-NB condition: mandatory for TDD. -/
@[req "REQ-36331-6.7.2-014"]
def sib1NbTdd (duplex : Duplex) : Presence := mandatoryElseDelete (duplex == .tdd)

/-- SIB1-NB condition: mandatory for TDD when `si-CarrierInfo` is non-anchor. -/
@[req "REQ-36331-6.7.2-015"]
def sib1NbTddNonAnchor (duplex : Duplex) (siCarrierNonAnchor : Bool) : Presence :=
  mandatoryElseDelete (duplex == .tdd && siCarrierNonAnchor)

/-- SIB2-NB condition `TDD`. -/
@[req "REQ-36331-6.7.3.1-001"]
def sib2NbTdd (duplex : Duplex) : Presence := mandatoryElseDelete (duplex == .tdd)

/-- SIB4-NB condition `NSSS-RRM`. -/
@[req "REQ-36331-6.7.3.1-003"]
def sib4NbNsssRrm (nsssRrmConfigInSib4 : Bool) : Presence :=
  optionalElseDelete nsssRrmConfigInSib4 .or

/-- SIB5-NB condition `NSSS-RRM`. -/
@[req "REQ-36331-6.7.3.1-007"]
def sib5NbNsssRrm (nsssRrmConfigInCarrierInfo : Bool) : Presence :=
  optionalElseDelete nsssRrmConfigInCarrierInfo .or

/-- SIB22-NB condition `EDT`. -/
@[req "REQ-36331-6.7.3.1-016"]
def sib22NbEdt (edtParametersInSib2 : Bool) : Presence :=
  optionalElseDelete edtParametersInSib2 .or

/-- SIB22-NB condition `pcch-config2`. -/
@[req "REQ-36331-6.7.3.1-017"]
def pcchConfig2 (pcchConfigR14Present coverageBasedPaging : Bool) : Presence :=
  optionalElseDelete (!pcchConfigR14Present && coverageBasedPaging) .or

/-- SIB23-NB condition `EDT`. -/
@[req "REQ-36331-6.7.3.1-018"]
def sib23NbEdt (edtParametersInSib2 : Bool) : Presence :=
  optionalElseDelete edtParametersInSib2 .or

/-! ## NB-IoT radio configuration -/

/-- `CarrierConfigDedicated-NB` condition `TDD`. -/
@[req "REQ-36331-6.7.3.2-003"]
def carrierDedicatedTdd (duplex : Duplex) : Presence := mandatoryElseDelete (duplex == .tdd)

/-- `CarrierConfigDedicated-NB` condition `TDD1`. -/
@[req "REQ-36331-6.7.3.2-004"]
def carrierDedicatedTdd1 (duplex : Duplex) : Presence :=
  optionalElseDelete (duplex == .tdd) .or

/-- `DL-CarrierConfigCommon-NB` condition `TDD`. -/
@[req "REQ-36331-6.7.3.2-011"]
def dlCarrierCommonTdd (duplex : Duplex) : Presence :=
  optionalElseDelete (duplex == .tdd) .or

/-- `GWUS-Config-NB` condition `probabilityBased`. -/
@[req "REQ-36331-6.7.3.2-017"]
def gwusNbProbabilityBased (groupSelectionByPagingProbability : Bool) : Presence :=
  mandatoryElseDelete groupSelectionByPagingProbability

/-- `GWUS-Config-NB` condition `timeOffset`. -/
@[req "REQ-36331-6.7.3.2-018"]
def gwusNbTimeOffset (timeOffsetEDrxLongPresent : Bool) : Presence :=
  optionalElseDelete timeOffsetEDrxLongPresent .op

/-- `NPDSCH-Config-NB` condition `InBand`. -/
@[req "REQ-36331-6.7.3.2-023"]
def npdschInBand (carrierInBand : Bool) : Presence := mandatoryElseDelete carrierInBand

/-- `NPDSCH-Config-NB` condition `interleaved`. -/
@[req "REQ-36331-6.7.3.2-024"]
def npdschInterleaved (multiTbInterleaved : Bool) : Presence :=
  optionalElseDelete multiTbInterleaved .or

/-- `NPDSCH-Config-NB` condition `twoHARQ`. -/
@[req "REQ-36331-6.7.3.2-025"]
def npdschTwoHarq (twoHarqProcessesConfigured : Bool) : Presence :=
  optionalElseDelete twoHarqProcessesConfigured .or

/-- `NPRACH-ConfigSIB-NB` condition `EDT1`: any of the four early data
transmission indications of SIB2-NB. -/
@[req "REQ-36331-6.7.3.2-031"]
def nprachEdt1 (cpEdt cpEdt5gc upEdt upEdt5gc : Bool) : Presence :=
  mandatoryElseDelete (cpEdt || cpEdt5gc || upEdt || upEdt5gc)

/-- `NPRACH-ConfigSIB-NB` condition `EDT2`. -/
@[req "REQ-36331-6.7.3.2-032"]
def nprachEdt2 (edtParametersPresent : Bool) : Presence :=
  optionalElseDelete edtParametersPresent .or

/-- `NPRACH-ConfigSIB-NB` condition `TDD`. -/
@[req "REQ-36331-6.7.3.2-033"]
def nprachTdd (duplex : Duplex) : Presence := mandatoryElseDelete (duplex == .tdd)

/-- `PDCP-Config-NB` condition `ConnectedTo5GC`. -/
@[req "REQ-36331-6.7.3.2-040"]
def pdcpConnectedTo5gc (connectedTo5gc : Bool) : Presence :=
  optionalElseDelete connectedTo5gc .or

/-- `PhysicalConfigDedicated-NB` condition `dl-NonAnchor`. -/
@[req "REQ-36331-6.7.3.2-041"]
def dlNonAnchor (dlNonAnchorCarrier : Bool) : Presence :=
  optionalElseDelete dlNonAnchorCarrier .on

/-- `PhysicalConfigDedicated-NB` condition `npusch-16QAM`. -/
@[req "REQ-36331-6.7.3.2-042"]
def npusch16Qam (npusch16QamConfig : Bool) : Presence := mandatoryElseDelete npusch16QamConfig

/-- `PhysicalConfigDedicated-NB` condition `NTN`: not for the IoT NTN TDD mode. -/
@[req "REQ-36331-6.7.3.2-043"]
def nbNtn (ntnCell iotNtnTdd : Bool) : Presence :=
  optionalElseDelete (ntnCell && !iotNtnTdd) .on

/-- `PhysicalConfigDedicated-NB` condition `TDD`. -/
@[req "REQ-36331-6.7.3.2-044"]
def physicalNbTdd (duplex : Duplex) : Presence := optionalElseDelete (duplex == .tdd) .or

/-- `PhysicalConfigDedicated-NB` condition `twoHARQ`. -/
@[req "REQ-36331-6.7.3.2-045"]
def physicalNbTwoHarq (twoHarqProcessesConfigured : Bool) : Presence :=
  optionalElseDelete twoHarqProcessesConfigured .or

/-- `PhysicalConfigDedicated-NB` condition `ul-NonAnchor`. -/
@[req "REQ-36331-6.7.3.2-046"]
def ulNonAnchor (ulNonAnchorCarrier : Bool) : Presence :=
  optionalElseDelete ulNonAnchorCarrier .on

/-- `RACH-ConfigCommon-NB` condition `EDT`. -/
@[req "REQ-36331-6.7.3.2-052"]
def rachNbEdt (edtParametersPresent : Bool) : Presence :=
  optionalElseDelete edtParametersPresent .or

/-- `RadioResourceConfigCommonSIB-NB` condition `TDD`. -/
@[req "REQ-36331-6.7.3.2-055"]
def commonNbTdd (duplex : Duplex) : Presence := optionalElseDelete (duplex == .tdd) .or

/-- `RadioResourceConfigCommonSIB-NB` condition `TDD1`. -/
@[req "REQ-36331-6.7.3.2-056"]
def commonNbTdd1 (duplex : Duplex) : Presence := mandatoryElseDelete (duplex == .tdd)

/-- `UE-TimersAndConstants-NB` condition `EDTorPUR`: early data transmission
parameters or any of the four PUR indications of SIB2-NB. -/
@[req "REQ-36331-6.7.3.6-019"]
def timersNbEdtOrPur (edtParameters cpPur5gc cpPurEpc upPur5gc upPurEpc : Bool) : Presence :=
  optionalElseDelete (edtParameters || cpPur5gc || cpPurEpc || upPur5gc || upPurEpc) .or

end FiveGLean.TS36331.Fields.PresenceOther
