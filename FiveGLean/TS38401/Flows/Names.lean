/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38401.Flows.Access
import FiveGLean.TS38401.Flows.DualConnectivity
import FiveGLean.TS38401.Flows.InterCu
import FiveGLean.TS38401.Flows.Iab
import FiveGLean.TS38401.Flows.Ltm
import FiveGLean.TS38401.Flows.Mbs
import FiveGLean.TS38401.Flows.Mdt
import FiveGLean.TS38401.Flows.Mobility
import FiveGLean.TS38401.Flows.Other
import FiveGLean.TS38401.Flows.SdtRelay
import FiveGLean.RanAp.E1.Messages
import FiveGLean.RanAp.F1.Messages
import FiveGLean.RanAp.Xn.Messages
import FiveGLean.TS38413.Procedure

/-!
# Consistency of the flows with the application protocols

Every F1AP, E1AP and XnAP message named in a flow of TS 38.401 is a message of
the formalized protocol (tables generated from the ASN.1). NGAP messages are
checked against the initiating messages of TS38413 plus the listed outcomes.
-/

namespace FiveGLean.TS38401

/-- The flows of clauses 8 and 12, with every variant. -/
def allFlows : List Flow :=
  [initialAccess, initialAccessE1, connectedToInactive, inactiveToActive, connectedToInactiveE1,
   inactiveToConnectedE1, reestablishment, interDuHandover, conditionalHandover,
   endcMcgMobility, endcConditionalPsCellChange, interGnbHandoverCuUp, changeCuUp,
   intraDuLtm, interDuLtm, ltmCuUpChange, intraDuConditionalLtm, interDuConditionalLtm,
   topologyAdaptationSa, descendantAdaptation true, topologyAdaptationNsaQuery,
   topologyAdaptationNsaModification, redundantPathSetup, redundantPathUse,
   rlfRecoveryIntraCu, bhChannelSetup true true, orderlyRelease true,
   interCuAddressRequest, mobileIabDeauthorization, nsaDeauthorizationReport,
   saDeauthorizationReport, dcDeauthorizationReport, twoDonorDeauthorization,
   integrationBackhaul, integrationAddressAllocation, nsaIntegrationViaMenb true,
   sgnbAddition, snInitiatedRelease, mnInitiatedRelease, scgSuspendResume, scgAddition,
   scgMnModification, scgSnModification, bearerContextSetupOverF1U, bearerReleaseByCp,
   bearerReleaseByUp, conditionalPsCellAddition, traceActivation, mdtActivation ⟨true, true⟩,
   cuCpManagementMdt ⟨true, true⟩, duCellTrafficTrace, cuUpCellTrafficTrace,
   mrDcCellTrafficTrace, rlfInformation, rachInformation, dlLbtReport, broadcastSetup,
   multicastSetup, mrbReconfiguration, ptpForwardingSetup true true, interCuRedundancySetup,
   interCuRedundancySwitch, interCuRedundancyReport, interCuRedundancyChanges,
   interCuTopologyAdaptation, interCuRevoke, descendantOffloadRequest, descendantReconfiguration,
   descendantContextModification, descendantTransportModification, interCuRecovery,
   interCuRecoveryReconfiguration, interCuRecoveryAfter, mobileIabDuMigration,
   mtSdtPaging true, relayInitialAccess, multiHopLastRelaySetup, multiHopOtherRelays,
   switchToRelayInterDu, switchToRelayIntraDu, switchToRelayInterCu, addDirectPathInterDu,
   addIndirectPathInterDu .pc5, addDirectPathIntraDu, addIndirectPathIntraDu .pc5,
   tssReportingSetup 0, tssReportingSetup 1, odSib1Provisioning, odSib1AssistanceStop,
   wabDeauthorization,
   -- variants and building blocks
   configureTargetPath, switchF1, migrateTransport, topologyAdaptationSrb3,
   migrationManagement, migrationModification, interCuHandover, interCuSwitchF1, interCuOffload,
   interCuF1USwitch, relaySrb0Setup, pc5Setup true, pc5Setup false, relayMeasurement,
   intraDuLtm, endcScgMobility, interGnbHandoverForwarding, mnNotify, inactiveDecision,
   reestablishmentModification]

/-- NGAP message names: initiating messages and the outcomes used here. -/
def ngapNames : List String :=
  TS38413.EP.all.map TS38413.EP.initiatingName ++
  ["InitialContextSetupResponse", "PathSwitchRequestAcknowledge",
   "PDUSessionResourceModifyConfirm", "BroadcastSessionSetupResponse",
   "DistributionSetupResponse", "TimingSynchronisationStatusResponse",
   "TimingSynchronisationStatusFailure"]

/-- Is the message known to its protocol? Other protocols are not checked. -/
def knownMsg (m : Msg) : Bool :=
  match m.proto with
  | .f1ap => RanAp.F1.messages.any (·.name == m.name)
  | .e1ap => RanAp.E1.messages.any (·.name == m.name)
  | .xnap => RanAp.Xn.messages.any (·.name == m.name)
  | .ngap => ngapNames.contains m.name
  | _ => true

/-- Names used by a flow that the protocol does not define. -/
def unknownMessages : List (Proto × String) :=
  (allFlows.flatMap fun f => (f.map (·.msg)).filter (!knownMsg ·)
    |>.map fun m => (m.proto, m.name)).eraseDups

#guard unknownMessages = []

end FiveGLean.TS38401
