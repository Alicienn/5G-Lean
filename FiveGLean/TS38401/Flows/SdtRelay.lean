/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38401.Flows.Common

/-!
# Small data transmission, L2 UE-to-Network relay and multi-path
(TS 38.401 clauses 8.18, 8.19, 8.22)
-/

namespace FiveGLean.TS38401

/-! ## Small data transmission (8.18) -/

/-- How the gNB-CU-CP may terminate an ongoing SDT procedure. -/
inductive SdtTermination where
  | resume | releaseToInactive | releaseWithResumeIndication
  deriving DecidableEq, Repr

/-- Events during an SDT procedure. -/
inductive SdtEvent where
  | inactivity (volumeThresholdCrossed : Bool)
  | dlNonSdtData
  | dlSdtData (amount : Nat)
  deriving DecidableEq, Repr

/-- Actions of the network. -/
inductive SdtAction where
  | releaseCommand | mayTerminate | terminate | dlDataNotification (sizeCrossed : Bool)
  deriving DecidableEq, Repr

/-- The gNB-CU-CP side of an SDT procedure. `decideTerminate` is its choice on an
inactivity report without the volume threshold indication. -/
@[req "REQ-38401-8.18.1-002" "REQ-38401-8.18.1-004" "REQ-38401-8.18.1-005"
  "REQ-38401-8.18.1-006"]
def sdtReaction (threshold : Nat) (decideTerminate : Bool) : SdtEvent → List SdtAction
  | .inactivity false => if decideTerminate then [.terminate, .releaseCommand] else []
  | .inactivity true => [.mayTerminate]
  | .dlNonSdtData => [.dlDataNotification false, .terminate]
  | .dlSdtData n => if threshold < n then [.dlDataNotification true, .mayTerminate] else []

/-- Non-SDT downlink data always ends the SDT procedure. -/
theorem sdt_terminates_on_non_sdt (t : Nat) (d : Bool) :
    .terminate ∈ sdtReaction t d .dlNonSdtData := by simp [sdtReaction]

@[req "REQ-38401-8.18.2-001" "REQ-38401-8.18.2-002" "REQ-38401-8.18.2-004"
  "REQ-38401-8.18.2-005"]
def cgSdtReaction := sdtReaction

@[req "REQ-38401-8.18.1-007" "REQ-38401-8.18.1-008" "REQ-38401-8.18.2-006"
  "REQ-38401-8.18.2-007"]
def dlSdtReaction (threshold amount : Nat) : List SdtAction :=
  sdtReaction threshold false (.dlSdtData amount)

/-- Optional information of the SDT messages: DU assistance information, and
keeping the CG-SDT configuration. -/
@[req "REQ-38401-8.18.1-001" "REQ-38401-8.18.1-003" "REQ-38401-8.18.2-003"]
structure SdtOptions where
  assistanceInformation : Bool
  keepCgSdt : Bool

/-- Initial UL message of an access with CG-SDT configuration (8.18.3). -/
@[req "REQ-38401-8.18.3-001"]
def cgSdtFallbackInitialUl (newDuId : Nat) (raSdt : Bool) : Nat × Bool := (newDuId, raSdt)

/-- MT-SDT indication of the paging, forwarded when received; the UE may then
indicate MT-SDT in its resume request. -/
@[req "REQ-38401-8.18.4-001" "REQ-38401-8.18.4-002"]
def mtSdtPaging (receivedByDu : Bool) : Flow :=
  [f1 .cucp .du "Paging", radio .du .ue (if receivedByDu then "Paging with MT-SDT indicator" else "Paging"),
   rrc .ue .du "RRCResumeRequest"]

/-! ## Relayed initial access, reestablishment and resume (8.19.1 to 8.19.3) -/

/-- RRC state of a relay UE. -/
inductive RrcState where
  | idle | inactive | connected
  deriving DecidableEq, Repr

/-- A relay UE not in RRC_CONNECTED first enters it when it receives the remote
UE's message. -/
@[req "REQ-38401-8.19.1-001" "REQ-38401-8.19.5-001" "REQ-38401-8.19.5-002"]
def relayNeedsConnection (s : RrcState) : Bool := s != .connected

/-- The relay UE configuration: the local ID and the relay RLC channels for SRB0
of the remote UE, through the context modification and the RRC reconfiguration. -/
@[req "REQ-38401-8.19.1-002" "REQ-38401-8.19.1-003"]
def relaySrb0Setup : Flow :=
  [rrc .ue .relayUe "RRCSetupRequest", rrc .relayUe .du "SidelinkUEInformationNR",
   f1 .du .cu "ULRRCMessageTransfer"] ++ ctxMod .cu .du ++
  dlRrc .cu .du "RRCReconfiguration" ++ ulRrc .du .cu "RRCReconfigurationComplete"

def relayInitialAccess : Flow :=
  relaySrb0Setup ++
  [f1 .du .cu "InitialULRRCMessageTransfer", f1 .cu .du "DLRRCMessageTransfer",
   rrc .du .ue "RRCSetup", rrc .ue .du "RRCSetupComplete", f1 .du .cu "ULRRCMessageTransfer",
   ng .cu .amf "InitialUEMessage", ng .amf .cu "InitialContextSetupRequest",
   f1 .cu .du "UEContextSetupRequest", rrc .du .ue "SecurityModeCommand",
   f1 .du .cu "UEContextSetupResponse", rrc .ue .du "SecurityModeComplete",
   f1 .du .cu "ULRRCMessageTransfer"] ++ dlRrc .cu .du "RRCReconfiguration" ++
  ulRrc .du .cu "RRCReconfigurationComplete" ++ [ng .cu .amf "InitialContextSetupResponse"]

theorem relayInitialAccess_remote_after_relay_configured {t : List Msg}
    (h : accepts relayInitialAccess t = true)
    (hr : (f1 .du .cu "InitialULRRCMessageTransfer").msg ∈ t) :
    [(rrc .ue .du "RRCReconfigurationComplete").msg,
      (f1 .du .cu "InitialULRRCMessageTransfer").msg].Sublist t :=
  before_of_precedes (f := relayInitialAccess) (by decide) h hr

@[req "REQ-38401-8.19.1-004" "REQ-38401-8.19.1-005"]
def relayDrbSetupMay : List String :=
  ["PC5 Relay RLC channels for SRB2 and DRBs", "bearer mapping"]

/-- PC5 discovery and connection may be omitted when already established. -/
@[req "REQ-38401-8.19.2-001" "REQ-38401-8.19.3-001"]
def pc5Setup (established : Bool) : Flow :=
  if established then [] else [radio .ue .relayUe "PC5 connection establishment"]

@[req "REQ-38401-8.19.2-002" "REQ-38401-8.19.2-003" "REQ-38401-8.19.3-002"
  "REQ-38401-8.19.3-003"]
def relayResumeMay : List String :=
  ["PC5 Relay RLC channels for SRB1, SRB2 and DRBs", "bearer mapping"]

/-! ## Multi-hop initial access (8.19.5) -/

@[req "REQ-38401-8.19.5-003" "REQ-38401-8.19.5-004"]
def multiHopLastRelaySetup : Flow := ctxMod .cu .du ++ dlRrc .cu .du "RRCReconfiguration"

/-- The intermediate and first relays may then set up their PC5 channels. -/
@[req "REQ-38401-8.19.5-005" "REQ-38401-8.19.5-006"]
def multiHopOtherRelays : Flow :=
  [(rrc .du .midRelayUe "RRCReconfiguration").o, (rrc .du .relayUe "RRCReconfiguration").o]

@[req "REQ-38401-8.19.5-007" "REQ-38401-8.19.5-008"]
def multiHopDrbSetupMay : List String := relayDrbSetupMay

/-! ## Path switch from direct to indirect (8.19.4) -/

/-- The remote UE may report candidate relays; the CU decides. -/
def relayMeasurement : Flow := [(rrc .ue .cu "MeasurementReport").o, act .cu "decide path switch"]

@[req "REQ-38401-8.19.4.1-001" "REQ-38401-8.19.4.1-002"]
def switchToRelayInterDu : Flow :=
  relayMeasurement ++ [(rrc .cu .relayUe "RRCReconfiguration").o] ++ ctxSetup .cu .tDu ++
  [f1 .cu .du "UEContextModificationRequest", rrc .du .ue "RRCReconfiguration",
   f1 .du .cu "UEContextModificationResponse", radio .ue .relayUe "PC5 connection establishment"] ++
  ulRrc .tDu .cu "RRCReconfigurationComplete" ++ ctxRelease .cu .du

@[req "REQ-38401-8.19.4.2-001" "REQ-38401-8.19.4.2-002"]
def switchToRelayIntraDu : Flow :=
  relayMeasurement ++ [(rrc .cu .relayUe "RRCReconfiguration").o] ++ ctxMod .cu .du ++
  dlRrc .cu .du "RRCReconfiguration" ++ [radio .ue .relayUe "PC5 connection establishment"] ++
  ulRrc .du .cu "RRCReconfigurationComplete"

@[req "REQ-38401-8.19.4.3-001" "REQ-38401-8.19.4.3-002" "REQ-38401-8.19.4.3-003"]
def switchToRelayInterCu : Flow :=
  relayMeasurement ++ [xn .cu .tCu "HandoverRequest"] ++
  [(rrc .tCu .relayUe "RRCReconfiguration").o] ++ ctxSetup .tCu .tDu ++
  [xn .tCu .cu "HandoverRequestAcknowledge"] ++ ctxMod .cu .du ++
  [rrc .du .ue "RRCReconfiguration", xn .cu .tCu "SNStatusTransfer",
   (up .cu .tCu "data forwarding").o, radio .ue .relayUe "PC5 connection establishment"] ++
  ulRrc .tDu .tCu "RRCReconfigurationComplete" ++
  [ng .tCu .amf "PathSwitchRequest", xn .tCu .cu "UEContextRelease"] ++ ctxRelease .cu .du

theorem switchToRelayInterCu_release_after_access {t : List Msg}
    (h : accepts switchToRelayInterCu t = true)
    (hr : (f1 .cu .du "UEContextReleaseCommand").msg ∈ t) :
    [(rrc .ue .tDu "RRCReconfigurationComplete").msg,
      (f1 .cu .du "UEContextReleaseCommand").msg].Sublist t :=
  before_of_precedes (f := switchToRelayInterCu) (by decide) h hr

/-! ## Multi-path (8.22) -/

/-- The link between the multi-path remote UE and its relay. -/
inductive MpLink where
  | pc5 | n3c
  deriving DecidableEq, Repr

/-- Direct path addition applies to PC5 only. -/
def directPathAdditionApplies : MpLink → Bool
  | .pc5 => true
  | .n3c => false

@[req "REQ-38401-8.22.1-001" "REQ-38401-8.22.1-002" "REQ-38401-8.22.1-003"
  "REQ-38401-8.22.1-004"]
def addDirectPathInterDu : Flow :=
  [(rrc .ue .cu "MeasurementReport").o] ++ ctxSetup .cu .tDu ++
  [(rrc .cu .relayUe "RRCReconfiguration").o] ++ optional (ctxMod .cu .du) ++
  [f1 .cu .du "UEContextModificationRequest", rrc .du .ue "RRCReconfiguration",
   f1 .du .cu "UEContextModificationResponse", radio .ue .tDu "random access"] ++
  ulRrc .tDu .cu "RRCReconfigurationComplete" ++ optional (ulRrc .du .cu "RRCReconfigurationComplete")

/-- On an N3C link the reconfiguration carries no PC5 channel configuration. -/
@[req "REQ-38401-8.22.2-003" "REQ-38401-8.22.2-004" "REQ-38401-8.22.4-002"
  "REQ-38401-8.22.4-003"]
def indirectPathConfigurationMay (link : MpLink) : List String :=
  ["indirect path addition", "bearer mapping", "radio bearers"] ++
  (if link = .pc5 then ["PC5 Relay RLC channel"] else [])

@[req "REQ-38401-8.22.2-001" "REQ-38401-8.22.2-002"]
def addIndirectPathInterDu (link : MpLink) : Flow :=
  [(rrc .ue .cu "MeasurementReport").o, (rrc .cu .relayUe "RRCReconfiguration").o] ++
  ctxSetup .cu .tDu ++ optional (ctxMod .cu .du) ++ dlRrc .cu .du "RRCReconfiguration" ++
  (if link = .pc5 then [radio .ue .relayUe "PC5 connection establishment"] else []) ++
  ulRrc .du .cu "RRCReconfigurationComplete" ++ optional (ulRrc .tDu .cu "RRCReconfigurationComplete")

@[req "REQ-38401-8.22.3-001" "REQ-38401-8.22.3-002"]
def addDirectPathIntraDu : Flow :=
  [(rrc .ue .cu "MeasurementReport").o] ++ ctxMod .cu .du ++
  [(rrc .cu .relayUe "RRCReconfiguration").o] ++ dlRrc .cu .du "RRCReconfiguration" ++
  [radio .ue .du "random access"] ++ ulRrc .du .cu "RRCReconfigurationComplete"

@[req "REQ-38401-8.22.4-001"]
def addIndirectPathIntraDu (link : MpLink) : Flow :=
  [(rrc .ue .cu "MeasurementReport").o, (rrc .cu .relayUe "RRCReconfiguration").o] ++
  ctxMod .cu .du ++ dlRrc .cu .du "RRCReconfiguration" ++
  (if link = .pc5 then [radio .ue .relayUe "PC5 connection establishment"] else []) ++
  ulRrc .du .cu "RRCReconfigurationComplete"

end FiveGLean.TS38401
