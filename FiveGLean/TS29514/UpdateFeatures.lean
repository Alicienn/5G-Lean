/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514 clauses 4.2.3.12 to 4.2.3.29: priority services, forking, signalling flows, resource
sharing, QoS monitoring, TSC and mission critical services at session update
-/

namespace FiveGLean.TS29514.UpdatePriority

open FiveGLean.Spec FiveGLean.TS29514

@[req "REQ-29514-4.2.3.12-001"]
def mpsIdOnUpdate : R := permitted "mpsId" (F "mpsSession")
@[req "REQ-29514-4.2.3.12-002"]
def sbiPriority : Duty := cShall (All [F "mpsSession", F "supportsSbiMessagePriority"])
  "include 3gpp-Sbi-Message-Priority header"
@[req "REQ-29514-4.2.3.12-003"]
def prioritizeMps : Duty := pShall (H "mpsId") "prioritize the MPS session"
@[req "REQ-29514-4.2.3.12-004"]
def messagingBehaviour : Duty :=
  pShall (All [F "MPSforMessaging", H "mpsAction"]) "behave as in 4.2.2.12.4"
@[req "REQ-29514-4.2.3.12-005"]
def dtsInvoke : R := holds "mpsAction" ["ENABLE_MPS_FOR_DTS", "AUTHORIZE_AND_ENABLE_MPS_FOR_DTS"]
  (F "invokeMpsForDts")

/-- Actions on MPS for DTS in an update. -/
inductive DtsAction where
  | enable
  | authorizeAndEnable
  | disable
  deriving DecidableEq, Repr

/-- Only "authorize and enable" checks the MPS subscription; the others rely on local policy. -/
@[req "REQ-29514-4.2.3.12-006"]
def dtsAccepted (a : DtsAction) (localPolicy subscribed : Bool) : Bool :=
  localPolicy && (a != .authorizeAndEnable || subscribed)
@[req "REQ-29514-4.2.3.12-007"]
def dtsNotAuthorized : Reject := rej 403 "REQUESTED_SERVICE_NOT_AUTHORIZED"
  (All [F "authorizeAndEnableDts", F "notAuthorized"])
@[req "REQ-29514-4.2.3.12-008"]
def dtsRevoke : R := holds "mpsAction" ["DISABLE_MPS_FOR_DTS"] (F "revokeMpsForDts")
@[req "REQ-29514-4.2.3.12-009" "REQ-29514-4.2.3.12-010" "REQ-29514-4.2.3.12-011"]
def qosUpdateEvent : R := holds "event" ["SUCCESSFUL_QOS_UPDATE", "FAILED_QOS_UPDATE"]
  (F "subscribeQosUpdateOutcome")

theorem disable_never_checks_subscription (p s : Bool) : dtsAccepted .disable p s = p := by
  simp [dtsAccepted]

@[req "REQ-29514-4.2.3.13-001"]
def versioningCompliance : Duty :=
  pShall (F "MediaComponentVersioning") "follow the versioning procedures"
@[req "REQ-29514-4.2.3.13-002"]
def newContVer : R := shall "contVer" (All [F "MediaComponentVersioning", F "componentModified",
  F "versionPreviouslyAssigned"])
/-- A content version is new for the lifetime of the media component. -/
@[req "REQ-29514-4.2.3.13-003"]
def freshVersion (used : List Nat) (v : Nat) : Bool := !used.contains v
@[req "REQ-29514-4.2.3.13-004"]
def versionHandling : Duty := pShall (H "contVer") "handle contVer per TS 29.512 4.2.6.2.14"

@[req "REQ-29514-4.2.3.14-001"]
def aniSubsc : R := shall "evSubsc" (F "requestAccessNetworkInfo")
@[req "REQ-29514-4.2.3.14-002" "REQ-29514-4.2.3.14-003"]
def aniEvent : R := holds "event" ["ANI_REPORT"] (F "requestAccessNetworkInfo")
@[req "REQ-29514-4.2.3.14-004"]
def aniMethod : R := holds "notifMethod" ["ONE_TIME"] (F "requestAccessNetworkInfo")
@[req "REQ-29514-4.2.3.14-005"]
def reqAnis : R := shall "reqAnis" (F "requestAccessNetworkInfo")
@[req "REQ-29514-4.2.3.14-006"]
def noNetLocSupp : R :=
  shall "noNetLocSupp" (All [F "requestAccessNetworkInfo", F "smfLacksNetLoc"])
  ["ANR_NOT_SUPPORTED"]
@[req "REQ-29514-4.2.3.14-007"]
def configureSmfAni : Duty := pShall (All [F "requestAccessNetworkInfo", N (F "smfLacksNetLoc")])
  "configure the SMF to provide access information"
@[req "REQ-29514-4.2.3.14-008"]
def aniReply : Duty := pShall (F "requestAccessNetworkInfo") "reply as in 4.2.3.2"

@[req "REQ-29514-4.2.3.15-001"]
def servInfStatus : R := permitted "servInfStatus" (F "IMS_SBI") ["FINAL", "PRELIMINARY"]
@[req "REQ-29514-4.2.3.15-002"]
def finalStatus : R := holds "servInfStatus" ["FINAL"] (F "fullyNegotiated")
@[req "REQ-29514-4.2.3.15-003"]
def authorizeFinal : Duty :=
  pShall (F "fullyNegotiated") "authorize and provision PCC rules to the SMF"
@[req "REQ-29514-4.2.3.15-004" "REQ-29514-4.2.3.15-005"]
def preliminaryStatus : R := holds "servInfStatus" ["PRELIMINARY"] (F "notFullyNegotiated")
@[req "REQ-29514-4.2.3.15-006"]
def earlyCheck : Duty := pShall (F "notFullyNegotiated") "perform an early authorization check"
@[req "REQ-29514-4.2.3.15-007"]
def preliminaryAni : Duty := pShall (All [F "notFullyNegotiated", F "requestAccessNetworkInfo"])
  "configure the SMF to provide access network information"

@[req "REQ-29514-4.2.3.16-001"]
def forkingPatch : Duty := cShall (F "sipForking") "use HTTP PATCH"
@[req "REQ-29514-4.2.3.16-002"]
def sipForkInd : R :=
  permitted "sipForkInd" (F "sipForking") ["SEVERAL_DIALOGUES", "SINGLE_DIALOGUE"]
@[req "REQ-29514-4.2.3.16-003"]
def forkingReply : Duty := pShall (H "sipForkInd") "reply as in 4.2.3.2"

/-- How PCC rules follow `sipForkInd`. -/
inductive ForkingAction where
  | addRulesOrFilters
  | updateRulesAndQos
  deriving DecidableEq, Repr

/-- Several dialogues add rules or filters (annex B.3.1), a single dialogue updates the installed
  rules (annex B.3.2). -/
@[req "REQ-29514-4.2.3.16-004" "REQ-29514-4.2.3.16-005"]
def forkingAction (severalDialogues : Bool) : ForkingAction :=
  if severalDialogues then .addRulesOrFilters else .updateRulesAndQos

@[req "REQ-29514-4.2.3.17-001"]
def signallingUpdate : R := shall "medComponents" (F "signallingFlowUpdate")
@[req "REQ-29514-4.2.3.17-002"]
def signallingReply : Duty := pShall (F "signallingFlowUpdate") "reply as in 4.2.3.2"
/-- De-provisioning sets `fStatus` of the signalling subcomponents to REMOVED. -/
def deprovisionStatus : String := "REMOVED"

@[req "REQ-29514-4.2.3.18-001"]
def sharingKeys : R := permitted "sharingKeyUl|sharingKeyDl" (F "ResourceSharing")
/-- A sharing key patch: a new value, removal ("null") or no change. -/
def patchKey (old : Option Nat) : Option (Option Nat) → Option Nat
  | none => old
  | some new => new
/-- Including a new key value changes the sharing condition. -/
@[req "REQ-29514-4.2.3.18-002"]
def changeKey (old : Option Nat) (new : Nat) : Option Nat := patchKey old (some (some new))
/-- Setting the key to null stops the sharing. -/
@[req "REQ-29514-4.2.3.18-003"]
def stopSharing (old : Option Nat) : Option Nat := patchKey old (some none)
@[req "REQ-29514-4.2.3.18-004"]
def sharingPatch : Duty := cShall (F "modifySharing") "use HTTP PATCH"
@[req "REQ-29514-4.2.3.18-005"]
def sharingMechanisms : Duty :=
  pMay (H "sharingKeyUl|sharingKeyDl") "apply resource sharing (4.2.6.2.8)"

theorem stopSharing_none (old : Option Nat) : stopSharing old = none := rfl

@[req "REQ-29514-4.2.3.19-001"]
def mcpttId : R := permitted "mcpttId" (F "mcpttAdjustment")
@[req "REQ-29514-4.2.3.19-002"]
def mcpttPrioritize : Duty := pMay (H "mcpttId") "prioritize the MCPTT session"
@[req "REQ-29514-4.2.3.19-003"]
def mcpttSharing : Duty := pMay (F "PrioritySharing") "receive prioSharingInd in media components"
@[req "REQ-29514-4.2.3.19-004"]
def mcpttPreemption : Duty := pMay (F "MCPTT-Preemption") "receive pre-emption information"
@[req "REQ-29514-4.2.3.20-001"]
def mcVideoId : R := permitted "mcVideoId" (F "mcVideoAdjustment")
@[req "REQ-29514-4.2.3.20-002"]
def mcVideoPrioritize : Duty := pMay (H "mcVideoId") "prioritize the MCVideo session"

@[req "REQ-29514-4.2.3.21-001"]
def prioSharing : R := permitted "prioSharingInd" (F "PrioritySharing") ["ENABLED", "DISABLED"]
@[req "REQ-29514-4.2.3.21-002"]
def preemptionInfo : R :=
  permitted "preemptCap+preemptVuln+preemptControlInfo" (F "MCPTT-Preemption")
/-- A modified `preemptControlInfo` applies to all candidate flows. -/
@[req "REQ-29514-4.2.3.21-003"]
def currentControlInfo (old new : Option Nat) : Option Nat := new.or old
@[req "REQ-29514-4.2.3.21-004"]
def leaveSharing : Duty := cMay (F "priorityShared") "set sharing DISABLED to leave ARP sharing"
@[req "REQ-29514-4.2.3.21-005"]
def readjustOnLeave : Duty :=
  pShould (F "sharedFlowLeaves") "readjust ARP of the remaining shared services"
@[req "REQ-29514-4.2.3.21-006"]
def readjustOnRemove : Duty :=
  pShould (F "sharedFlowRemoved") "readjust ARP of the remaining shared services"

@[req "REQ-29514-4.2.3.22-001"]
def creditPatch : Duty :=
  cShall (F "modifyOutOfCredit") "PATCH the Events Subscription sub-resource"
@[req "REQ-29514-4.2.3.22-002"]
def creditEvent : R := holds "event" ["OUT_OF_CREDIT"] (F "subscribeOutOfCredit")
@[req "REQ-29514-4.2.3.22-003"]
def creditRule : Duty :=
  pShall (F "modifyOutOfCredit") "set out of credit notification in PCC rules"
@[req "REQ-29514-4.2.3.22-004"]
def creditReply : Duty := pShall (F "modifyOutOfCredit") "reply as in 4.2.3.2"

@[req "REQ-29514-4.2.3.26-001"]
def mcsIdOnUpdate : R := permitted "mcsId" (F "mcsSession")
@[req "REQ-29514-4.2.3.26-002"]
def mcsPriorityHeader : Duty := cShall (All [F "mcsSession", F "supportsSbiMessagePriority"])
  "include 3gpp-Sbi-Message-Priority header"
@[req "REQ-29514-4.2.3.26-003"]
def mcsPrioritize : Duty := pShall (H "mcsId") "prioritise the MCS session"
@[req "REQ-29514-4.2.3.27-001"]
def maxPacketLossRate : R := permitted "maxPacketLossRateUl|maxPacketLossRateDl" (F "CHEM")
@[req "REQ-29514-4.2.3.28-001"]
def flusId : R := permitted "flusId" (F "FLUS")
@[req "REQ-29514-4.2.3.28-002"]
def flusQos : R := permitted "desMaxLatency|desMaxLoss" (H "flusId")
@[req "REQ-29514-4.2.3.29-001"]
def epsPatch : Duty :=
  cShall (F "subscribeEpsFallback") "PATCH the Events Subscription sub-resource"
@[req "REQ-29514-4.2.3.29-002"]
def epsEvent : R := holds "event" ["EPS_FALLBACK"] (F "subscribeEpsFallback")
@[req "REQ-29514-4.2.3.29-003"]
def epsVoice : Duty := cShall (All [F "subscribeEpsFallback", N (F "alreadyProvisioned")])
  "provide voice service information"
@[req "REQ-29514-4.2.3.29-004"]
def epsRule : Duty := pShall (F "subscribeEpsFallback") "set EPS Fallback subscription in PCC rules"
@[req "REQ-29514-4.2.3.29-005"]
def epsReply : Duty := pShall (F "subscribeEpsFallback") "reply as in 4.2.3.2"

/-- All duties of this block. -/
def duties : List Duty :=
  [sbiPriority, prioritizeMps, messagingBehaviour, versioningCompliance, versionHandling,
    configureSmfAni, aniReply, authorizeFinal, earlyCheck, preliminaryAni, forkingPatch,
    forkingReply, signallingReply, sharingPatch, sharingMechanisms, mcpttPrioritize, mcpttSharing,
    mcpttPreemption, mcVideoPrioritize, leaveSharing, readjustOnLeave, readjustOnRemove,
    creditPatch, creditRule, creditReply, mcsPriorityHeader, mcsPrioritize, epsPatch, epsVoice,
    epsRule, epsReply]
/-- All rules of this block. -/
def rules : List R :=
  [mpsIdOnUpdate, dtsInvoke, dtsRevoke, qosUpdateEvent, newContVer, aniSubsc, aniEvent, aniMethod,
    reqAnis, noNetLocSupp, servInfStatus, finalStatus, preliminaryStatus, sipForkInd,
    signallingUpdate, sharingKeys, mcpttId, mcVideoId, prioSharing, preemptionInfo, creditEvent,
    mcsIdOnUpdate, maxPacketLossRate, flusId, flusQos, epsEvent]
/-- All rejects of this block. -/
def rejects : List Reject :=
  [dtsNotAuthorized]
end FiveGLean.TS29514.UpdatePriority

