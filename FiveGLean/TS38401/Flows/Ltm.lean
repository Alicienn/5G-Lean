/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38401.Flows.Common

/-!
# Lower layer triggered mobility (TS 38.401 clauses 8.2.1.4 to 8.2.1.8)

Each "may" of the text is an entry of the set of optional information a message
can carry, or an optional step of the flow.
-/

namespace FiveGLean.TS38401

private abbrev src := Node.du
private abbrev tgt := Node.tDu

/-- Optional information exchanged during LTM configuration. -/
inductive LtmInfo where
  | configIdMappingList | prachResourceRequest | referenceConfiguration
  | intraDuL2Reset | csiRsConfigRequest | csiRsConfig | updatedCsiResource
  | updatedLowerLayer | ltmSecurity | subsequentLtm | candidateUpdate
  | earlyCsiReportConfig | taValues
  deriving DecidableEq, Repr

/-- The UE reports L3 measurements and the gNB-CU decides to configure LTM. -/
def ltmStart (d : Node) : Flow :=
  ulRrc d .cu "MeasurementReport" ++ [act .cu "decide LTM configuration"]

def ltmRrcConfiguration (d : Node) : Flow :=
  dlRrc .cu d "RRCReconfiguration" ++ ulRrc d .cu "RRCReconfigurationComplete"

/-- L3 measurement based triggering through the gNB-CU. -/
def l3Trigger (d : Node) : Flow := [(f1 .cu d "CUDUMobilityInitiationRequest").o]

/-! ## Intra-gNB-DU LTM (8.2.1.4) -/

@[req "REQ-38401-8.2.1.4-001" "REQ-38401-8.2.1.4-002" "REQ-38401-8.2.1.4-003"
  "REQ-38401-8.2.1.4-004"]
def intraLtmRequestMay : List LtmInfo :=
  [.configIdMappingList, .prachResourceRequest, .referenceConfiguration, .intraDuL2Reset]

@[req "REQ-38401-8.2.1.4-005" "REQ-38401-8.2.1.4-006"]
def intraLtmCsiRsMay : List LtmInfo := [.csiRsConfigRequest, .csiRsConfig]

@[req "REQ-38401-8.2.1.4-007" "REQ-38401-8.2.1.4-008" "REQ-38401-8.2.1.4-009"]
def intraLtmUpdateMay : List LtmInfo :=
  [.configIdMappingList, .updatedCsiResource, .intraDuL2Reset, .updatedLowerLayer]

/-- Early TA acquisition and release of prepared cells are optional. -/
@[req "REQ-38401-8.2.1.4-010"]
def intraLtmEarlyTa : Flow := [(radio .ue src "early TA acquisition").o]

@[req "REQ-38401-8.2.1.4-011"]
def intraLtmReleasePrepared : Flow := optional (ctxMod .cu src)

def intraDuLtm : Flow :=
  ltmStart src ++ ctxMod .cu src ++ ctxMod .cu src ++ ltmRrcConfiguration src ++
  l3Trigger src ++ intraLtmEarlyTa ++
  [(radio .ue src "L1 measurement result").o, act src "decide LTM execution",
   radio src .ue "Cell Switch Command", f1 src .cu "DUCUCellSwitchNotification",
   act src "detect UE access", f1 src .cu "AccessSuccess"] ++
  ulRrc src .cu "RRCReconfigurationComplete" ++ intraLtmReleasePrepared

/-- The gNB-CU learns of a successful access only after the DU sent the cell
switch command. -/
theorem intraDuLtm_success_after_command {t : List Msg} (h : accepts intraDuLtm t = true)
    (hr : (f1 .du .cu "AccessSuccess").msg ∈ t) :
    [(radio .du .ue "Cell Switch Command").msg, (f1 .du .cu "AccessSuccess").msg].Sublist t :=
  before_of_precedes (f := intraDuLtm) (by decide) h hr

/-! ## Inter-gNB-DU LTM (8.2.1.5) -/

@[req "REQ-38401-8.2.1.5-001" "REQ-38401-8.2.1.5-002" "REQ-38401-8.2.1.5-003"
  "REQ-38401-8.2.1.5-004"]
def interLtmRequestMay : List LtmInfo :=
  [.configIdMappingList, .prachResourceRequest, .referenceConfiguration, .csiRsConfigRequest]

@[req "REQ-38401-8.2.1.5-005" "REQ-38401-8.2.1.5-006" "REQ-38401-8.2.1.5-007"
  "REQ-38401-8.2.1.5-008"]
def interLtmSourceMay : List LtmInfo :=
  [.csiRsConfig, .updatedCsiResource, .intraDuL2Reset, .ltmSecurity]

@[req "REQ-38401-8.2.1.5-009" "REQ-38401-8.2.1.5-010" "REQ-38401-8.2.1.5-011"
  "REQ-38401-8.2.1.5-012"]
def interLtmCandidateUpdateMay : List LtmInfo :=
  [.subsequentLtm, .candidateUpdate, .referenceConfiguration, .intraDuL2Reset, .ltmSecurity]

/-- A candidate DU may report an early CSI configuration, and may itself ask for
an update of the LTM configuration. -/
@[req "REQ-38401-8.2.1.5-013" "REQ-38401-8.2.1.5-014"]
def interLtmCandidateUpdate : Flow :=
  optional (ctxMod .cu tgt) ++
  optional [f1 tgt .cu "UEContextModificationRequired",
    f1 .cu tgt "UEContextModificationConfirm"]

@[req "REQ-38401-8.2.1.5-015" "REQ-38401-8.2.1.5-016"]
def interLtmEarlyTa : Flow :=
  [(radio .ue tgt "early TA acquisition").o] ++
  optional [f1 tgt .cu "DUCUTAInformationTransfer", f1 .cu src "CUDUTAInformationTransfer"]

@[req "REQ-38401-8.2.1.5-017"]
def interLtmReleaseSource : Flow := optional (ctxRelease .cu src)

/-- Cell switch decided by the source DU, relayed by the CU to the target. -/
def ltmCellSwitch : Flow :=
  [(radio .ue src "L1 measurement result").o, act src "decide LTM execution",
   radio src .ue "Cell Switch Command", f1 src .cu "DUCUCellSwitchNotification",
   f1 .cu tgt "CUDUCellSwitchNotification", act tgt "detect UE access",
   f1 tgt .cu "AccessSuccess"]

def interDuLtm : Flow :=
  ltmStart src ++ ctxSetup .cu tgt ++ ctxMod .cu src ++ interLtmCandidateUpdate ++
  ltmRrcConfiguration src ++ l3Trigger src ++ interLtmEarlyTa ++ ltmCellSwitch ++
  ulRrc tgt .cu "RRCReconfigurationComplete" ++ interLtmReleaseSource

theorem interDuLtm_target_informed {t : List Msg} (h : accepts interDuLtm t = true)
    (hr : (f1 .tDu .cu "AccessSuccess").msg ∈ t) :
    [(f1 .cu .tDu "CUDUCellSwitchNotification").msg, (f1 .tDu .cu "AccessSuccess").msg].Sublist t :=
  before_of_precedes (f := interDuLtm) (by decide) h hr

/-! ## LTM with gNB-CU-UP change (8.2.1.6) -/

/-- The source CU-UP stops packet delivery and may report PDCP status and data
forwarding addresses. -/
@[req "REQ-38401-8.2.1.6-001"]
def ltmStopSourceCuUp : Flow := bearerMod .cucp .cuup

@[req "REQ-38401-8.2.1.6-002" "REQ-38401-8.2.1.6-003"]
def ltmForwardAndRelease : Flow :=
  [(up .cuup .tCuup "data forwarding").o] ++ optional (bearerRelease .cucp .cuup)

def ltmCuUpChange : Flow :=
  ulRrc src .cucp "MeasurementReport" ++ [act .cucp "decide LTM configuration"] ++
  bearerSetup .cucp .tCuup ++ ctxSetup .cucp tgt ++ ctxMod .cucp src ++
  dlRrc .cucp src "RRCReconfiguration" ++ ulRrc src .cucp "RRCReconfigurationComplete" ++
  [(f1 .cucp src "CUDUMobilityInitiationRequest").o,
   (radio .ue src "L1 measurement result").o, act src "decide LTM execution",
   f1 src .cucp "DUCUCellSwitchNotification", f1 .cucp tgt "CUDUCellSwitchNotification"] ++
  ltmStopSourceCuUp ++ bearerMod .cucp .tCuup ++
  [act tgt "detect UE access", f1 tgt .cucp "AccessSuccess",
   up tgt .tCuup "DL Data Delivery Status", ng .cucp .amf "PathSwitchRequest",
   ng .amf .cucp "PathSwitchRequestAcknowledge"] ++ ltmForwardAndRelease

/-! ## Conditional intra-CU LTM, intra-gNB-DU (8.2.1.7) -/

@[req "REQ-38401-8.2.1.7-001" "REQ-38401-8.2.1.7-002" "REQ-38401-8.2.1.7-003"
  "REQ-38401-8.2.1.7-004"]
def intraCltmRequestMay : List LtmInfo :=
  [.configIdMappingList, .prachResourceRequest, .referenceConfiguration, .intraDuL2Reset]

@[req "REQ-38401-8.2.1.7-005" "REQ-38401-8.2.1.7-006"]
def intraCltmCsiRsMay : List LtmInfo := [.csiRsConfigRequest, .csiRsConfig]

@[req "REQ-38401-8.2.1.7-007" "REQ-38401-8.2.1.7-008" "REQ-38401-8.2.1.7-009"]
def intraCltmUpdateMay : List LtmInfo :=
  [.configIdMappingList, .updatedCsiResource, .intraDuL2Reset, .updatedLowerLayer]

@[req "REQ-38401-8.2.1.7-010" "REQ-38401-8.2.1.7-011"]
def intraCltmEarlySync : Flow := l3Trigger src ++ [(radio .ue src "early TA acquisition").o]

/-- Lost downlink data is sent again, and prepared cells may be released. -/
@[req "REQ-38401-8.2.1.7-012" "REQ-38401-8.2.1.7-013"]
def intraCltmAfterAccess : Flow :=
  [(up src .cu "DL Data Delivery Status").o, (up .cu src "downlink PDCP PDUs").o]

def intraDuConditionalLtm : Flow :=
  ltmStart src ++ ctxMod .cu src ++ ctxMod .cu src ++ ltmRrcConfiguration src ++
  intraCltmEarlySync ++
  [radio src .ue "LTM Candidate Timing Advance Command MAC CE",
   act .ue "execution condition fulfilled", act src "detect UE access",
   f1 src .cu "AccessSuccess"] ++ intraCltmAfterAccess ++
  ulRrc src .cu "RRCReconfigurationComplete" ++ optional (ctxMod .cu src)

/-! ## Conditional intra-CU LTM, inter-gNB-DU (8.2.1.8) -/

@[req "REQ-38401-8.2.1.8-001" "REQ-38401-8.2.1.8-002" "REQ-38401-8.2.1.8-003"
  "REQ-38401-8.2.1.8-004"]
def interCltmRequestMay : List LtmInfo :=
  [.configIdMappingList, .prachResourceRequest, .referenceConfiguration, .csiRsConfigRequest]

@[req "REQ-38401-8.2.1.8-005" "REQ-38401-8.2.1.8-006" "REQ-38401-8.2.1.8-007"]
def interCltmSourceMay : List LtmInfo := [.csiRsConfig, .updatedCsiResource, .intraDuL2Reset]

@[req "REQ-38401-8.2.1.8-008" "REQ-38401-8.2.1.8-009" "REQ-38401-8.2.1.8-010"
  "REQ-38401-8.2.1.8-011"]
def interCltmCandidateUpdateMay : List LtmInfo :=
  [.subsequentLtm, .candidateUpdate, .referenceConfiguration, .intraDuL2Reset,
   .earlyCsiReportConfig]

@[req "REQ-38401-8.2.1.8-012" "REQ-38401-8.2.1.8-013"]
def interCltmEarlySync : Flow :=
  l3Trigger src ++ [(radio .ue tgt "early TA acquisition").o] ++
  optional [f1 tgt .cu "DUCUTAInformationTransfer", f1 .cu src "CUDUTAInformationTransfer"]

/-- The source stops, TA information may be moved to the target and prepared
cells released. -/
@[req "REQ-38401-8.2.1.8-014" "REQ-38401-8.2.1.8-015" "REQ-38401-8.2.1.8-016"
  "REQ-38401-8.2.1.8-017"]
def interCltmAfterAccess : Flow :=
  [f1 .cu src "UEContextModificationRequest", (up src .cu "DL Data Delivery Status").o,
   (up .cu tgt "downlink PDCP PDUs").o, f1 src .cu "UEContextModificationResponse"] ++
  optional (ctxMod .cu tgt) ++ optional (ctxRelease .cu src)

def interDuConditionalLtm : Flow :=
  ltmStart src ++ ctxSetup .cu tgt ++ ctxMod .cu src ++ optional (ctxMod .cu tgt) ++
  ltmRrcConfiguration src ++ interCltmEarlySync ++
  [radio src .ue "LTM Candidate Timing Advance Command MAC CE",
   act .ue "execution condition fulfilled", act tgt "detect UE access",
   f1 tgt .cu "AccessSuccess", up tgt .cu "DL Data Delivery Status"] ++
  ulRrc tgt .cu "RRCReconfigurationComplete" ++ interCltmAfterAccess

/-- The source DU is told to stop only after the target reported the access. -/
theorem interDuConditionalLtm_stop_after_access {t : List Msg}
    (h : accepts interDuConditionalLtm t = true)
    (hr : (up .du .cu "DL Data Delivery Status").msg ∈ t) :
    [(f1 .tDu .cu "AccessSuccess").msg, (up .du .cu "DL Data Delivery Status").msg].Sublist t :=
  before_of_precedes (f := interDuConditionalLtm) (by decide) h hr

end FiveGLean.TS38401
