/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.ImsGate

/-!
# TS 29.514 clauses B.10 to B.22: priority services and other IMS features
-/

namespace FiveGLean.TS29514.Ims.Services

open FiveGLean.Spec FiveGLean.TS29514

/-- The `resPrio` value of a Resource-Priority header value 0 to 15: `PRIO_1` to `PRIO_16`. -/
def resPrioOf (value : Nat) : Option String :=
  if value < 16 then some ("PRIO_" ++ toString (value + 1)) else none

theorem resPrio_lowest : resPrioOf 0 = some "PRIO_1" := by decide
theorem resPrio_highest : resPrioOf 15 = some "PRIO_16" := by decide
theorem resPrio_out_of_range (n : Nat) (h : 16 ≤ n) : resPrioOf n = none := by
  unfold resPrioOf
  split
  · omega
  · rfl

@[req "REQ-29514-B.10.1-001"]
def mcpttPriority : Duty :=
  cShall (F "mcpttResourcePriority") "provide resPrio and mcpttId in the Create"
@[req "REQ-29514-B.10.1-002"]
def mcpttSharing : Duty := cMay (F "feature:PrioritySharing") "provide prioSharingInd"
@[req "REQ-29514-B.10.2-001"]
def mcpttInclude : Duty := cShall (F "authorisedMcpttPriority") "include mcpttId and resPrio"
@[req "REQ-29514-B.10.2-002"]
def mcpttNamespace : R := holds "mcpttId" ["mcpttNamespace"]
/-- The `resPrio` of an MCPTT session. -/
@[req "REQ-29514-B.10.2-003"]
def mcpttResPrio (value : Nat) : Option String := resPrioOf value
@[req "REQ-29514-B.10.2-004"]
def mcpttCommonPriority : Duty := cMay (All [F "simultaneousSessions", F "feature:PrioritySharing"])
  "include prioSharingInd"

@[req "REQ-29514-B.11.1-001"]
def mcVideoPriority : Duty := cShall (F "mcVideoResourcePriority")
  "provide resPrio and mcVideoId in the Create"
@[req "REQ-29514-B.11.2-001"]
def mcVideoInclude : Duty := cShall (F "authorisedMcVideoPriority") "include mcVideoId and resPrio"
@[req "REQ-29514-B.11.2-002"]
def mcVideoNamespace : R := holds "mcVideoId" ["mcVideoNamespace"]
/-- The `resPrio` of an MCVideo session. -/
@[req "REQ-29514-B.11.2-003"]
def mcVideoResPrio (value : Nat) : Option String := resPrioOf value

@[req "REQ-29514-B.12-001" "REQ-29514-B.12-002"]
def requestAccessType : Duty := cMay (F "registerOrInviteReceived")
  "request the access type and subscribe to its changes"
/-- The event that reports access type changes. -/
@[req "REQ-29514-B.12-003"]
def accessTypeEvent : String := "ACCESS_TYPE_CHANGE"
/-- The stored access and RAT type: each notification replaces the previous one. -/
@[req "REQ-29514-B.12-004" "REQ-29514-B.12-005" "REQ-29514-B.12-006"]
def storeAccess (_previous : Option (String × String)) (accessType ratType : String) :
    Option (String × String) := some (accessType, ratType)

@[req "REQ-29514-B.13-001"]
def subscribePlmn : Duty := cMay (F "initialRegisterReceived") "subscribe to PLMN changes"
@[req "REQ-29514-B.13-002"]
def storePlmn : Duty := cShall (F "plmnIdReceived") "store the PLMN identifier and NID"
@[req "REQ-29514-B.13-003"]
def cancelPlmn : Duty := cShall (F "ueDeregistered") "cancel the PLMN change subscription"

@[req "REQ-29514-B.14-001"]
def chemSupport : Duty := cMay (F "feature:CHEM") "apply the CHEM procedures"
/-- The packet loss attributes are derived only when `a=PLR_adapt` is in both offer and answer. -/
@[req "REQ-29514-B.14-002" "REQ-29514-B.14-003"]
def derivesLossRates (offerHasPlrAdapt answerHasPlrAdapt : Bool) : Bool :=
  offerHasPlrAdapt && answerHasPlrAdapt

/-- A loss rate in tenths of a percent or any other unit: the end-to-end budget minus the other
  leg when signalled, else half of the budget. -/
def lossRate (e2e : Nat) (otherLeg : Option Nat) : Nat := otherLeg.elim (e2e / 2) (e2e - ·)

/-- The attribute takes the maximum over the RTP payload types. -/
def maxOverPayloads (rates : List Nat) : Option Nat := rates.max?

/-- Originating downlink: the offered `maxe2e-PLR` minus `maxUL-PLR` of the answer. -/
@[req "REQ-29514-B.14-004"]
def originatingDl (e2eOffer : Option Nat) (default : Nat) (maxUlAnswer : Option Nat) : Nat :=
  match e2eOffer with
  | some v => lossRate v maxUlAnswer
  | none => maxUlAnswer.elim (default / 2) (default - ·)
/-- Originating uplink: from the answer. -/
@[req "REQ-29514-B.14-005"]
def originatingUl (e2eAnswer : Option Nat) (default : Nat) (maxDlAnswer : Option Nat) : Nat :=
  match e2eAnswer with
  | some v => lossRate v maxDlAnswer
  | none => default / 2
/-- Terminating downlink: `maxDL-PLR` of the answer, else half of the budget. -/
@[req "REQ-29514-B.14-006"]
def terminatingDl (e2eAnswer : Option Nat) (default : Nat) (maxDlAnswer : Option Nat) : Nat :=
  match e2eAnswer with
  | some v => maxDlAnswer.getD (v / 2)
  | none => default / 2
/-- Terminating uplink: `maxUL-PLR` of the answer, else half of the offered budget. -/
@[req "REQ-29514-B.14-007"]
def terminatingUl (e2eOffer : Option Nat) (default : Nat) (maxUlAnswer : Option Nat) : Nat :=
  match e2eOffer with
  | some v => maxUlAnswer.getD (v / 2)
  | none => default / 2

theorem lossRate_le (e : Nat) (o : Option Nat) : lossRate e o ≤ e := by
  cases o <;> simp [lossRate] <;> omega

/-- The `flusId` of an `a=label:` attribute, when it starts with "flus". -/
@[req "REQ-29514-B.15-001"]
def flusId (label : String) : Option String := if label.startsWith "flus" then some label else none
@[req "REQ-29514-B.15-002"]
def qosHintFlus : Duty := cShall (F "qosHintReceived") "provide desMaxLatency and/or desMaxLoss"
@[req "REQ-29514-B.15-003"]
def derivesFlusQos : Duty := pShall (F "feature:FLUS") "derive the QoS information"

@[req "REQ-29514-B.16-001"]
def dataChannelHint : Duty := cMay (All [F "feature:QoSHint", F "qosHintInDataChannel"])
  "provide desMaxLatency and/or desMaxLoss"
@[req "REQ-29514-B.16-002"]
def derivesHintQos : Duty := pShall (F "feature:QoSHint") "derive the QoS information"

@[req "REQ-29514-B.17-001"]
def mpsSession : Duty := cShall (All [F "priorityTreatmentNeeded", F "feature:IMS_SBI"])
  "include mpsId and resPrio"
@[req "REQ-29514-B.17-002"]
def mpsIdentifier : R := holds "mpsId" ["mpsServiceName"]
/-- `resPrio` is sent at request level and at media component level. -/
@[req "REQ-29514-B.17-003"]
def resPrioLevels : List String := ["AppSessionContextReqData", "MediaComponent"]
/-- An unknown priority is replaced by a default. -/
@[req "REQ-29514-B.17-004"]
def mpsResPrio (value : Option Nat) (default : String) : String :=
  (value.bind resPrioOf).getD default
@[req "REQ-29514-B.17-005"]
def mpsMessagePriority : Duty := cShall (All [F "messagePrioritySupported", F "mpsSession"])
  "include 3gpp-Sbi-Message-Priority based on resPrio"
@[req "REQ-29514-B.17-006"]
def deriveMpsRules : Duty :=
  pShall (F "mpsTreatmentRequested") "derive the PCC rules of the MPS session"
@[req "REQ-29514-B.17-007"]
def prioritiseMps : Duty := pShall (F "mpsSession") "prioritise the PDU session"
@[req "REQ-29514-B.17-008"]
def revokeMps : Duty :=
  pShall (F "mpsSessionEnded") "delete the rules and revoke the prioritisation"

@[req "REQ-29514-B.19-001"]
def enableMessaging : Duty := cShall (All [F "feature:MPSforMessaging", F "messagingEnabled"])
  "set mpsAction to ENABLE_MPS_FOR_MESSAGING_FOR_AF_SIGNALLING"
@[req "REQ-29514-B.19-002"]
def signallingInfo : Duty :=
  cShall (F "feature:MPSforMessaging") "provision the AF signalling flows"
@[req "REQ-29514-B.19-003"]
def signallingRules : Duty :=
  pShall (F "messagingTreatmentRequested") "derive the signalling PCC rules"
@[req "REQ-29514-B.19-004"]
def signallingPriority : Duty :=
  pShall (F "messagingTreatmentRequested") "assign 5QI and ARP values"
/-- The `mpsAction` value for MPS for Messaging. -/
@[req "REQ-29514-B.19-005"]
def messagingAction (enabled : Bool) : String :=
  (if enabled then "ENABLE" else "DISABLE") ++ "_MPS_FOR_MESSAGING_FOR_AF_SIGNALLING"
@[req "REQ-29514-B.19-006"]
def checkOtherServices : Duty := pShall (F "messagingDisabled") "keep or modify the rules as needed"

@[req "REQ-29514-B.20.2-001" "REQ-29514-B.20.2-002"]
def requestSatellite : Duty := cShall (F "originatingSatelliteAccess")
  "invoke Create with the serving satellite event"
@[req "REQ-29514-B.20.2-003"]
def satelliteContext : Duty :=
  cShall (F "initialInviteWithPreliminaryInfo") "create a session context"
@[req "REQ-29514-B.20.2-004"]
def forwardSatellite : Duty := cShould (F "satelliteIdReceived") "include the satellite identifier"
@[req "REQ-29514-B.20.2-005"]
def dropSatelliteContext : Duty := cMay (F "contextOnlyForAccessInfo") "delete the session context"

@[req "REQ-29514-B.20.3-001" "REQ-29514-B.20.3-002"]
def requestSatelliteTerminating : Duty := cShall (F "terminatingSatelliteAccess")
  "invoke Create upon the first 18X response"
@[req "REQ-29514-B.20.3-003"]
def satelliteContextTerminating : Duty := cShall (F "initialInvite18x") "create a session context"
@[req "REQ-29514-B.20.3-004"]
def dropSatelliteContextTerminating : Duty :=
  cMay (F "contextOnlyForLocation") "delete the session context"

@[req "REQ-29514-B.21-001"]
def satelliteChange : Duty := cShall (All [F "feature:UeSatUeComm", F "ueSatUeActivated"])
  "subscribe to user plane management events with Update"
/-- The `dnaiChgType` of this subscription. -/
@[req "REQ-29514-B.21-002"]
def satelliteDnaiChange : String := "EARLY_LATE"
@[req "REQ-29514-B.21-003"]
def satelliteAck : Duty := cMay (F "acknowledgementExpected") "include afAckInd"

@[req "REQ-29514-B.22-001"]
def healthRequest : Duty := cShall (F "terminatingHealthMonitoring") "request the health monitoring"
@[req "REQ-29514-B.22-002"]
def healthContext : Duty := cShall (F "sessionInfoIncluded") "create a session context"
/-- The event of the health monitoring request. -/
@[req "REQ-29514-B.22-003" "REQ-29514-B.22-004" "REQ-29514-B.22-005"]
def healthSubscription : String × String := ("CN_HEALTH_MONITOR", "ONE_TIME")

/-- What the P-CSCF sends towards the S-CSCF. -/
inductive SipReaction where
  /-- 503 Service Unavailable, which triggers P-CSCF restoration. -/
  | unavailable
  /-- 500 Internal Server Error. -/
  | serverError
  | carryOn
  deriving DecidableEq, Repr

/-- The reaction to the health information. `smfFailure` is the termination cause "SMF_FAILURE"
  with the SmfFailureDetection feature. -/
@[req "REQ-29514-B.22-006" "REQ-29514-B.22-007" "REQ-29514-B.22-008" "REQ-29514-B.22-009"]
def healthReaction (notAvailable smfFailure : Bool) (status : Option String) : SipReaction :=
  if notAvailable || smfFailure || status == some "NOT_FOUND" then .unavailable
  else if status == some "REST_TRIGGERED" then .serverError
  else .carryOn

theorem rejected_triggers_restoration (s : Option String) :
    healthReaction true false s = .unavailable := by simp [healthReaction]

/-- All duties of this block. -/
def duties : List Duty :=
  [mcpttPriority, mcpttSharing, mcpttInclude, mcpttCommonPriority, mcVideoPriority,
    mcVideoInclude, requestAccessType, subscribePlmn, storePlmn, cancelPlmn, chemSupport,
    qosHintFlus, derivesFlusQos, dataChannelHint, derivesHintQos, mpsSession, mpsMessagePriority,
    deriveMpsRules, prioritiseMps, revokeMps, enableMessaging, signallingInfo, signallingRules,
    signallingPriority, checkOtherServices, requestSatellite, satelliteContext, forwardSatellite,
    dropSatelliteContext, requestSatelliteTerminating, satelliteContextTerminating,
    dropSatelliteContextTerminating, satelliteChange, satelliteAck, healthRequest, healthContext]
/-- All rules of this block. -/
def rules : List R :=
  [mcpttNamespace, mcVideoNamespace, mpsIdentifier]
end FiveGLean.TS29514.Ims.Services

