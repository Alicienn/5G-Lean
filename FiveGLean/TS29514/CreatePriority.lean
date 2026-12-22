/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514 clauses 4.2.2.12 to 4.2.2.22: priority services, signalling flows, access network
information, service information status and emergency traffic at session creation
-/

namespace FiveGLean.TS29514.Mps

open FiveGLean.Spec FiveGLean.TS29514

@[req "REQ-29514-4.2.2.12.1-001" "REQ-29514-4.2.2.12.1-002"]
def mpsId : R := permitted "mpsId" (F "mpsSession")
@[req "REQ-29514-4.2.2.12.1-003"]
def resPrio : R := shall "resPrio" (H "mpsId")
@[req "REQ-29514-4.2.2.12.1-004"]
def sbiPriority : Duty := cShall (All [H "mpsId", F "supportsSbiMessagePriority"])
  "include 3gpp-Sbi-Message-Priority header"
@[req "REQ-29514-4.2.2.12.1-005"]
def prioritize : Duty := pShall (H "mpsId") "prioritize the PDU session per TS 29.512"

/-- Values of `mpsAction` used for MPS for DTS and MPS for Messaging. -/
inductive MpsAction where
  | enableDts
  | authorizeAndEnableDts
  | authorizeAndEnableSignalling
  | enableMessagingSignalling
  | disableMessagingSignalling
  deriving DecidableEq, Repr

/-- Only the "authorize and enable" variants check the MPS subscription of the user. -/
@[req "REQ-29514-4.2.2.12.2-001"]
def checksSubscription : MpsAction → Bool
  | .authorizeAndEnableDts | .authorizeAndEnableSignalling => true
  | _ => false

/-- Whether an MPS for DTS request is accepted: local policy, then, if the action asks for it,
  the MPS subscription. -/
def accepted (a : MpsAction) (localPolicy subscribed : Bool) : Bool :=
  localPolicy && (!checksSubscription a || subscribed)

@[req "REQ-29514-4.2.2.12.2-002"]
def dtsNotAuthorized : Reject := rej 403 "REQUESTED_SERVICE_NOT_AUTHORIZED"
  (All [F "authorizeAndEnableDts", F "notAuthorized"])
@[req "REQ-29514-4.2.2.12.2-003" "REQ-29514-4.2.2.12.2-004" "REQ-29514-4.2.2.12.2-005"]
def qosUpdateEvent : R := holds "event" ["SUCCESSFUL_QOS_UPDATE", "FAILED_QOS_UPDATE"]
  (F "subscribeQosUpdateOutcome")
@[req "REQ-29514-4.2.2.12.2-006"]
def openPriorityPduSession : Duty :=
  cMay (F "MPSforDTS") "provision AF signalling flow for priority PDU session"

theorem enable_needs_no_subscription (p s : Bool) : accepted .enableDts p s = p := by
  simp [accepted, checksSubscription]

theorem unsubscribed_not_authorized (s : Bool) :
    accepted .authorizeAndEnableDts s false = false := by
  simp [accepted, checksSubscription]

/-- The shape of a media component describing an AF signalling IP flow. -/
structure SignallingComponent where
  medCompN : Nat
  flowUsage : String
  fStatus : String
  hasFNum : Bool
  hasFDesc : Bool

@[req "REQ-29514-4.2.2.12.3-001" "REQ-29514-4.2.2.12.3-002"]
def dtsUeAddress : R := shall "ueIpv4|ueIpv6" (F "mpsSignalling")
@[req "REQ-29514-4.2.2.12.3-003"]
def dtsMpsId : R := shall "mpsId" (F "mpsSignalling")
/-- The media component for MPS signalling flows: number 0, `flowUsage` AF_SIGNALLING. -/
@[req "REQ-29514-4.2.2.12.3-004" "REQ-29514-4.2.2.12.3-005"
  "REQ-29514-4.2.2.12.3-006" "REQ-29514-4.2.2.12.3-007"]
def validSignallingComponent (c : SignallingComponent) : Bool :=
  c.medCompN == 0 && c.flowUsage == "AF_SIGNALLING" && c.hasFNum && c.hasFDesc &&
    c.fStatus == "ENABLED"

/-- A minimal valid signalling component. -/
@[req "REQ-29514-4.2.2.12.3-008" "REQ-29514-4.2.2.12.3-009"]
def signallingComponent : SignallingComponent :=
  ⟨0, "AF_SIGNALLING", "ENABLED", true, true⟩

#guard validSignallingComponent signallingComponent
#guard !validSignallingComponent { signallingComponent with medCompN := 1 }

@[req "REQ-29514-4.2.2.12.3-010"]
def determineAcceptance : Duty := pShall (F "mpsSignallingRequest") "determine whether to accept"
@[req "REQ-29514-4.2.2.12.3-011"]
def checkSignallingSubscription : Duty := pShall
  (All [F "AuthorizationForMpsSignalling", F "authorizeAndEnableSignalling"])
  "check the UE MPS subscription"
@[req "REQ-29514-4.2.2.12.3-012"]
def bindAndReply : Duty :=
  pShall (F "mpsSignallingAccepted") "bind the session and reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.12.3-013"]
def signallingNotAuthorized : Reject :=
  rej 403 "REQUESTED_SERVICE_NOT_AUTHORIZED" (F "mpsSignallingRefused")
@[req "REQ-29514-4.2.2.12.3-014"]
def signallingQos : Duty :=
  pShall (F "mpsSignallingAccepted") "set QoS and install the signalling PCC rule"
@[req "REQ-29514-4.2.2.12.3-015"]
def deprovision : Duty :=
  cMay (F "signallingFlowsProvisioned") "de-provision AF signalling flow information"
@[req "REQ-29514-4.2.2.12.3-016"]
def deleteWhenOnlySignalling : Duty := cShall (All [F "deprovisioning", F "onlySignallingFlows"])
  "delete the Individual Application Session Context"
@[req "REQ-29514-4.2.2.12.3-017"]
def removeFlows : Duty := cShall (All [F "deprovisioning", N (F "onlySignallingFlows")])
  "remove the IP flows with an Update"

@[req "REQ-29514-4.2.2.12.4-001"]
def messagingCompliance : Duty :=
  pShall (F "MPSforMessaging") "follow the MPS for Messaging procedures"
@[req "REQ-29514-4.2.2.12.4-002" "REQ-29514-4.2.2.12.4-003"]
def messagingUeAddress : R := shall "ueIpv4|ueIpv6" (F "mpsMessaging")
@[req "REQ-29514-4.2.2.12.4-004"]
def messagingAction : R := holds "mpsAction"
  ["ENABLE_MPS_FOR_MESSAGING_FOR_AF_SIGNALLING", "DISABLE_MPS_FOR_MESSAGING_FOR_AF_SIGNALLING"]
  (F "mpsMessaging")
/-- The messaging signalling component has the same shape as the DTS one. -/
@[req "REQ-29514-4.2.2.12.4-005" "REQ-29514-4.2.2.12.4-006"
  "REQ-29514-4.2.2.12.4-007" "REQ-29514-4.2.2.12.4-008"]
def validMessagingComponent (c : SignallingComponent) : Bool := validSignallingComponent c
@[req "REQ-29514-4.2.2.12.4-009" "REQ-29514-4.2.2.12.4-010"]
def messagingFlow : R := shall "fDesc+fStatus" (F "mpsMessaging")
@[req "REQ-29514-4.2.2.12.4-011"]
def checkPrioritized : Duty :=
  pShall (F "mpsEnableMessaging") "check whether the flows are already prioritized"
@[req "REQ-29514-4.2.2.12.4-012"]
def upgradeQos : Duty := pMay (F "mpsEnableMessaging") "upgrade QoS of the related PCC rules"
@[req "REQ-29514-4.2.2.12.4-013"]
def checkOtherPriority : Duty := pShall (F "mpsDisableMessaging")
  "check other priority services and possibly update QoS"
@[req "REQ-29514-4.2.2.12.4-014"]
def installMessagingRule : Duty := pShall (F "mpsMessaging") "install the signalling PCC rules"
@[req "REQ-29514-4.2.2.12.4-015"]
def deprovisionMessaging : Duty :=
  cMay (F "signallingFlowsProvisioned") "de-provision signalling flows"
@[req "REQ-29514-4.2.2.12.4-016"]
def deleteMessaging : Duty := cShall (All [F "deprovisioning", F "onlySignallingFlows"])
  "delete the Individual Application Session Context"
@[req "REQ-29514-4.2.2.12.4-017"]
def removeMessagingFlows : Duty := cShall (All [F "deprovisioning", N (F "onlySignallingFlows")])
  "remove the IP flows with an Update"

/-- All duties of this block. -/
def duties : List Duty :=
  [sbiPriority, prioritize, openPriorityPduSession, determineAcceptance,
    checkSignallingSubscription, bindAndReply, signallingQos, deprovision, deleteWhenOnlySignalling,
    removeFlows, messagingCompliance, checkPrioritized, upgradeQos, checkOtherPriority,
    installMessagingRule, deprovisionMessaging, deleteMessaging, removeMessagingFlows]
/-- All rules of this block. -/
def rules : List R :=
  [mpsId, resPrio, qosUpdateEvent, dtsUeAddress, dtsMpsId, messagingUeAddress, messagingAction,
    messagingFlow]
/-- All rejects of this block. -/
def rejects : List Reject :=
  [dtsNotAuthorized, signallingNotAuthorized]
end FiveGLean.TS29514.Mps

namespace FiveGLean.TS29514.ServiceFeatures

open FiveGLean.Spec FiveGLean.TS29514

@[req "REQ-29514-4.2.2.13-001"]
def versioningCompliance : Duty :=
  pShall (F "MediaComponentVersioning") "follow the versioning procedures"
@[req "REQ-29514-4.2.2.13-002"]
def contVer : R :=
  shall "contVer" (All [F "MediaComponentVersioning", F "versioningRequiredByPolicy"])
@[req "REQ-29514-4.2.2.13-003"]
def versionHandling : Duty := pShall (H "contVer") "handle contVer per TS 29.512 4.2.6.2.14"

@[req "REQ-29514-4.2.2.14-001" "REQ-29514-4.2.2.14-002"]
def aniEvent : R := holds "event" ["ANI_REPORT"] (F "requestAccessNetworkInfo")
@[req "REQ-29514-4.2.2.14-003"]
def aniMethod : R := holds "notifMethod" ["ONE_TIME"] (F "requestAccessNetworkInfo")
@[req "REQ-29514-4.2.2.14-004"]
def reqAnis : R := shall "reqAnis" (F "requestAccessNetworkInfo")
@[req "REQ-29514-4.2.2.14-005"]
def noNetLocSupp : R :=
  shall "noNetLocSupp" (All [F "requestAccessNetworkInfo", F "smfLacksNetLoc"])
  ["ANR_NOT_SUPPORTED"]
@[req "REQ-29514-4.2.2.14-006"]
def configureSmfAni : Duty := pShall (All [F "requestAccessNetworkInfo", N (F "smfLacksNetLoc")])
  "configure the SMF to provide access information"
@[req "REQ-29514-4.2.2.14-007"]
def aniReply : Duty := pShall (F "requestAccessNetworkInfo") "reply as in 4.2.2.2"

/-- `servInfStatus`. -/
inductive ServiceInfoStatus where
  | final | preliminary
  deriving DecidableEq, Repr

/-- What the PCF does with service information of the given status. -/
inductive Authorization where
  | authorizeAndProvision
  | earlyCheck
  deriving DecidableEq, Repr

@[req "REQ-29514-4.2.2.15-001"]
def servInfStatus : R := permitted "servInfStatus" (F "IMS_SBI") ["FINAL", "PRELIMINARY"]
/-- Final information is authorized and provisioned; preliminary information is only checked. -/
@[req "REQ-29514-4.2.2.15-002" "REQ-29514-4.2.2.15-003" "REQ-29514-4.2.2.15-006"]
def authorization : ServiceInfoStatus → Authorization
  | .final => .authorizeAndProvision
  | .preliminary => .earlyCheck
@[req "REQ-29514-4.2.2.15-004" "REQ-29514-4.2.2.15-005"]
def preliminaryInfo : Duty := cMay (F "IMS_SBI") "provide preliminary service info with PRELIMINARY"
@[req "REQ-29514-4.2.2.15-007"]
def preliminaryAni : Duty := pShall (All [F "preliminaryInfo", F "requestAccessNetworkInfo"])
  "configure the SMF to provide access network information"
@[req "REQ-29514-4.2.2.15-008"]
def smfFailureProbe : Duty := pMay (All [F "SmfFailureDetection", F "smfStateUnknown"])
  "install preliminary PCC rules to probe the SMF"
@[req "REQ-29514-4.2.2.15-009"]
def smfFailedBehaviour : Duty := pMay (All [F "preliminaryInfo", F "smfFailed"])
  "behave as in 4.2.2.2, 4.2.3.2 and 4.2.5.3"

#guard authorization .preliminary == .earlyCheck

@[req "REQ-29514-4.2.2.16-001" "REQ-29514-4.2.2.16-002"]
def sigUeAddress : R := shall "ueIpv4|ueIpv6" (F "signallingFlowInfo")
/-- A media component for AF signalling flows: number 0 and `flowUsage` AF_SIGNALLING. -/
@[req "REQ-29514-4.2.2.16-003" "REQ-29514-4.2.2.16-004"
  "REQ-29514-4.2.2.16-005" "REQ-29514-4.2.2.16-006"]
def validSignalling (medCompN : Nat) (flowUsage : String) (hasFNum : Bool) : Bool :=
  medCompN == 0 && flowUsage == "AF_SIGNALLING" && hasFNum
@[req "REQ-29514-4.2.2.16-007" "REQ-29514-4.2.2.16-008" "REQ-29514-4.2.2.16-009"]
def sigFlowContent : R := shall "fDesc+fStatus+afSigProtocol" (F "signallingFlowInfo")
@[req "REQ-29514-4.2.2.16-010"]
def sigBind : Duty := pShall (F "signallingFlowInfo") "bind the session and reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.16-011"]
def sigRule : Duty := pShall (F "signallingFlowInfo") "install the signalling PCC rule"
@[req "REQ-29514-4.2.2.16-012"]
def sigDeprovision : Duty := cMay (F "signallingFlowsProvisioned") "de-provision signalling flows"
@[req "REQ-29514-4.2.2.16-013"]
def sigDelete : Duty := cShall (All [F "deprovisioning", F "onlySignallingFlows"])
  "delete the Individual Application Session Context"
@[req "REQ-29514-4.2.2.16-014"]
def sigRemove : Duty := cShall (All [F "deprovisioning", N (F "onlySignallingFlows")])
  "remove the IP flows with an Update"

#guard validSignalling 0 "AF_SIGNALLING" true

@[req "REQ-29514-4.2.2.17-001" "REQ-29514-4.2.2.17-002"]
def sharingKeys : R := permitted "sharingKeyUl|sharingKeyDl" (F "ResourceSharing")
@[req "REQ-29514-4.2.2.17-003"]
def sharingReply : Duty := pShall (H "sharingKeyUl|sharingKeyDl") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.17-004"]
def sharingMechanisms : Duty :=
  pMay (H "sharingKeyUl|sharingKeyDl") "apply resource sharing (4.2.6.2.8)"

/-- Two media components may share resources in a direction when both carry the same key. -/
def mayShare (k₁ k₂ : Option Nat) : Bool := k₁.isSome && k₁ == k₂

theorem mayShare_symm (a b : Option Nat) : mayShare a b = mayShare b a := by
  cases a <;> cases b <;> simp [mayShare, Bool.beq_comm]

@[req "REQ-29514-4.2.2.18-001"]
def servUrn : R := permitted "servUrn" (F "emergencySession")
@[req "REQ-29514-4.2.2.18-002"]
def afReqData : R := permitted "afReqData" (F "emergencySession")
@[req "REQ-29514-4.2.2.18-003"]
def emergencyPolicies : Duty := pMay (H "servUrn") "apply special emergency policies"
@[req "REQ-29514-4.2.2.18-004"]
def ueIds : R := shall "ueIds" (All [F "emergencyTraffic", H "afReqData"])
@[req "REQ-29514-4.2.2.18-005"]
def emergencyPriorityHeader : Duty := cShall (All [H "servUrn", F "supportsSbiMessagePriority"])
  "include 3gpp-Sbi-Message-Priority header"
@[req "REQ-29514-4.2.2.18-006"]
def nonEmergencyOnEmergencyDnn : Reject := rej 403 "UNAUTHORIZED_NON_EMERGENCY_SESSION"
  (All [N (F "emergencyTraffic"), F "boundToEmergencyDnn"])

@[req "REQ-29514-4.2.2.19-001"]
def mcpttId : R := permitted "mcpttId" (F "mcpttSession")
@[req "REQ-29514-4.2.2.19-002"]
def mcpttPrioritize : Duty := pShall (All [H "mcpttId", H "resPrio"]) "prioritize the MCPTT session"
@[req "REQ-29514-4.2.2.19-003"]
def mcpttSharing : Duty := pMay (F "PrioritySharing") "receive prioSharingInd in media components"
@[req "REQ-29514-4.2.2.19-004"]
def mcpttPreemption : Duty := pMay (F "MCPTT-Preemption") "receive pre-emption information"
@[req "REQ-29514-4.2.2.20-001"]
def mcVideoId : R := permitted "mcVideoId" (F "mcVideoSession")
@[req "REQ-29514-4.2.2.20-002"]
def mcVideoPrioritize : Duty :=
  pShall (All [H "mcVideoId", H "resPrio"]) "prioritize the MCVideo session"

@[req "REQ-29514-4.2.2.21-001"]
def priorityIndication : Duty := cMay (F "PrioritySharing") "indicate ARP sharing is allowed"
/-- Media flows may use the same ARP when both carry `prioSharingInd` ENABLED, have the same 5QI
  and their sessions are bound to the same PDU session. -/
@[req "REQ-29514-4.2.2.21-002" "REQ-29514-4.2.2.21-003" "REQ-29514-4.2.2.21-004"]
def mayShareArp (ind₁ ind₂ : Bool) (qi₁ qi₂ pdu₁ pdu₂ : Nat) : Bool :=
  ind₁ && ind₂ && qi₁ == qi₂ && pdu₁ == pdu₂
@[req "REQ-29514-4.2.2.21-005" "REQ-29514-4.2.2.21-006"]
def preemption : R := permitted "preemptCap+preemptVuln" (F "MCPTT-Preemption")
@[req "REQ-29514-4.2.2.21-007"]
def preemptControlInfo : R := permitted "preemptControlInfo" (F "MCPTT-Preemption")
@[req "REQ-29514-4.2.2.21-008"]
def preemptionFailureEvent : R := holds "event" ["FAILED_RESOURCES_ALLOCATION"]
  (F "subscribePreemptionFailure")
@[req "REQ-29514-4.2.2.21-009"]
def applyPreemption : Duty := pShall (H "preemptControlInfo") "behave as in 4.2.6.2.9"
@[req "REQ-29514-4.2.2.21-010"]
def sharingCreateReply : Duty := pShall (H "prioSharingInd") "reply as in 4.2.2.2"

theorem mayShareArp_symm (a b : Bool) (p q r s : Nat) :
    mayShareArp a b p q r s = mayShareArp b a q p s r := by
  have e : ∀ x y : Nat, (x == y) = (y == x) := fun x y => Bool.beq_comm
  simp [mayShareArp, e q p, e s r, Bool.and_comm a b]

@[req "REQ-29514-4.2.2.22-001"]
def outOfCreditEvent : R := holds "event" ["OUT_OF_CREDIT"] (F "subscribeOutOfCredit")
@[req "REQ-29514-4.2.2.22-002"]
def outOfCreditRule : Duty :=
  pShall (F "subscribeOutOfCredit") "set out of credit notification in PCC rules"
@[req "REQ-29514-4.2.2.22-003"]
def outOfCreditReply : Duty := pShall (F "subscribeOutOfCredit") "reply as in 4.2.2.2"

/-- All duties of this block. -/
def duties : List Duty :=
  [versioningCompliance, versionHandling, configureSmfAni, aniReply, preliminaryInfo,
    preliminaryAni, smfFailureProbe, smfFailedBehaviour, sigBind, sigRule, sigDeprovision,
    sigDelete, sigRemove, sharingReply, sharingMechanisms, emergencyPolicies,
    emergencyPriorityHeader, mcpttPrioritize, mcpttSharing, mcpttPreemption, mcVideoPrioritize,
    priorityIndication, applyPreemption, sharingCreateReply, outOfCreditRule, outOfCreditReply]
/-- All rules of this block. -/
def rules : List R :=
  [contVer, aniEvent, aniMethod, reqAnis, noNetLocSupp, servInfStatus, sigUeAddress,
    sigFlowContent, sharingKeys, servUrn, afReqData, ueIds, mcpttId, mcVideoId, preemption,
    preemptControlInfo, preemptionFailureEvent, outOfCreditEvent]
/-- All rejects of this block. -/
def rejects : List Reject :=
  [nonEmergencyOnEmergencyDnn]
end FiveGLean.TS29514.ServiceFeatures

