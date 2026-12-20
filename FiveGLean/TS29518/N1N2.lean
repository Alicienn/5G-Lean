/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29500.Http
import FiveGLean.TS29500.StatusCodes

/-!
# TS 29.518: Namf_Communication UE-specific N1/N2 message operations (clause 5.2.2.3)

Computable model of the six UE-specific N1/N2 message operations of the
`Namf_Communication` service:

* `N1N2MessageTransfer` (clauses 5.2.2.3.1.1 and 5.2.2.3.1.2): request, response,
  error and paging/asynchronous transfer decisions over a small AMF state;
* `N1N2Transfer Failure Notification` (clause 5.2.2.3.2): trigger mapping, resource
  URI or dummy URI selection, optional throttling/waiting fields and 204/error handling;
* `N1N2MessageSubscribe` (clause 5.2.2.3.3.1): explicit UE subscription creation with
  `201 Created` and `Location` header;
* `N1N2MessageUnSubscribe` (clause 5.2.2.3.4.1): subscription deletion with
  `204 No Content` or `404 Not Found` (`SUBSCRIPTION_NOT_FOUND`);
* `N1MessageNotify` (clauses 5.2.2.3.5.1 to 5.2.2.3.5.7): notification payloads,
  NRF default subscription URI resolution and validation for AMF re-allocation,
  positioning, transparent UE policy delivery, LCS event reporting, UE-triggered
  policy provisioning and PRU procedures;
* `N2InfoNotify` (clauses 5.2.2.3.6.1 to 5.2.2.3.6.4): notification payloads,
  NRF default subscription URI resolution, source AMF handover completion handling
  (PDU session release, I-SMF/V-SMF release, UE context removal or timer, secondary
  RAT usage data response and DAPS `HANDOVER SUCCESS`), NRPPa and RAN forwarding.

HTTP status codes and `ProblemDetails` reuse `FiveGLean.TS29500`.
All declarations live in `FiveGLean.TS29518.N1N2` so sibling modules in
`FiveGLean/TS29518/` cannot collide.
-/

namespace FiveGLean.TS29518.N1N2

open FiveGLean.Spec
open FiveGLean.TS29500

/-! ## Common types and enumerations -/

/-- Access network type associated with a UE signalling state or PDU session. -/
inductive AccessType where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- Connection Management (CM) state of a UE on one access type. -/
inductive CmState where
  | cmIdle
  | cmConnected
  deriving DecidableEq, Repr

/-- N1 message classes carried by Namf_Communication (clauses 5.2.2.3.1, 5.2.2.3.3, 5.2.2.3.5). -/
inductive N1MessageClass where
  | fiveGmm
  | sm
  | lpp
  | sms
  | updp
  | lcs
  | pru
  | uppCm
  deriving DecidableEq, Repr

/-- N2 information classes carried by Namf_Communication (clauses 5.2.2.3.1, 5.2.2.3.3, 5.2.2.3.6). -/
inductive N2InfoClass where
  | sm
  | nrppa
  | pws
  | ran
  | v2x
  deriving DecidableEq, Repr

/-- Kind of N2 SM message relevant to CM-IDLE and Service Request conflict checks. -/
inductive N2SmMsgKind where
  | pduSessionResourceSetup
  | pduSessionResourceModify
  | pduSessionResourceRelease
  | other
  deriving DecidableEq, Repr

/-- RAT type observed for a UE (used for the NB-IoT active session cap). -/
inductive RatType where
  | nr
  | eutra
  | nbIot
  | other
  deriving DecidableEq, Repr

/-- Enumeration `N1N2MessageTransferCause` (Table 6.1.6.3.6-1). -/
inductive N1N2TransferCause where
  | attemptingToReachUe
  | n1N2TransferInitiated
  | waitingForAsynchronousTransfer
  | ueNotResponding
  | n1MsgNotTransferred
  | n2MsgNotTransferred
  | ueNotReachableForSession
  | temporaryRejectRegistrationOngoing
  | temporaryRejectHandoverOngoing
  | rejectionDueToPagingRestriction
  | anNotResponding
  | failureCauseUnspecified
  deriving DecidableEq, Repr

/-- Canonical wire token for `N1N2TransferCause`. -/
def N1N2TransferCause.toWireString : N1N2TransferCause → String
  | .attemptingToReachUe => "ATTEMPTING_TO_REACH_UE"
  | .n1N2TransferInitiated => "N1_N2_TRANSFER_INITIATED"
  | .waitingForAsynchronousTransfer => "WAITING_FOR_ASYNCHRONOUS_TRANSFER"
  | .ueNotResponding => "UE_NOT_RESPONDING"
  | .n1MsgNotTransferred => "N1_MSG_NOT_TRANSFERRED"
  | .n2MsgNotTransferred => "N2_MSG_NOT_TRANSFERRED"
  | .ueNotReachableForSession => "UE_NOT_REACHABLE_FOR_SESSION"
  | .temporaryRejectRegistrationOngoing => "TEMPORARY_REJECT_REGISTRATION_ONGOING"
  | .temporaryRejectHandoverOngoing => "TEMPORARY_REJECT_HANDOVER_ONGOING"
  | .rejectionDueToPagingRestriction => "REJECTION_DUE_TO_PAGING_RESTRICTION"
  | .anNotResponding => "AN_NOT_RESPONDING"
  | .failureCauseUnspecified => "FAILURE_CAUSE_UNSPECIFIED"

/-- All values of `N1N2TransferCause`. -/
def allTransferCauses : List N1N2TransferCause :=
  [ .attemptingToReachUe
  , .n1N2TransferInitiated
  , .waitingForAsynchronousTransfer
  , .ueNotResponding
  , .n1MsgNotTransferred
  , .n2MsgNotTransferred
  , .ueNotReachableForSession
  , .temporaryRejectRegistrationOngoing
  , .temporaryRejectHandoverOngoing
  , .rejectionDueToPagingRestriction
  , .anNotResponding
  , .failureCauseUnspecified
  ]

/-- Application error causes used by `Namf_Communication` N1/N2 operations (Table 6.1.7.3-1
and `SUBSCRIPTION_NOT_FOUND` from Table 5.2.7.2-1 of TS 29.500). -/
inductive N1N2AppError where
  | nfConsumerRedirectOneTxn
  | ueInNonAllowedArea
  | ueWithoutN1LppSupport
  | invalidSmContext
  | smContextRelocationRequired
  | invalidPru
  | unspecified
  | contextNotFound
  | subscriptionNotFound
  | mandatoryIeMissing
  | higherPriorityRequestOngoing
  | temporaryRejectRegistrationOngoing
  | temporaryRejectHandoverOngoing
  | temporaryRejectSrOngoing
  | ueInCmIdleState
  | maxActiveSessionsExceeded
  | rejectionDueToPagingRestriction
  | maxLcsUppConnReached
  | ueNotReachable
  | ueNotResponding
  deriving DecidableEq, Repr

/-- Canonical wire string for an `N1N2AppError`. -/
def N1N2AppError.toWireString : N1N2AppError → String
  | .nfConsumerRedirectOneTxn => "NF_CONSUMER_REDIRECT_ONE_TXN"
  | .ueInNonAllowedArea => "UE_IN_NON_ALLOWED_AREA"
  | .ueWithoutN1LppSupport => "UE_WITHOUT_N1_LPP_SUPPORT"
  | .invalidSmContext => "INVALID_SM_CONTEXT"
  | .smContextRelocationRequired => "SM_CONTEXT_RELOCATION_REQUIRED"
  | .invalidPru => "INVALID_PRU"
  | .unspecified => "UNSPECIFIED"
  | .contextNotFound => "CONTEXT_NOT_FOUND"
  | .subscriptionNotFound => "SUBSCRIPTION_NOT_FOUND"
  | .mandatoryIeMissing => "MANDATORY_IE_MISSING"
  | .higherPriorityRequestOngoing => "HIGHER_PRIORITY_REQUEST_ONGOING"
  | .temporaryRejectRegistrationOngoing => "TEMPORARY_REJECT_REGISTRATION_ONGOING"
  | .temporaryRejectHandoverOngoing => "TEMPORARY_REJECT_HANDOVER_ONGOING"
  | .temporaryRejectSrOngoing => "TEMPORARY_REJECT_SR_ONGOING"
  | .ueInCmIdleState => "UE_IN_CM_IDLE_STATE"
  | .maxActiveSessionsExceeded => "MAX_ACTIVE_SESSIONS_EXCEEDED"
  | .rejectionDueToPagingRestriction => "REJECTION_DUE_TO_PAGING_RESTRICTION"
  | .maxLcsUppConnReached => "MAX_LCS_UPP_CONN_REACHED"
  | .ueNotReachable => "UE_NOT_REACHABLE"
  | .ueNotResponding => "UE_NOT_RESPONDING"

/-- HTTP status code mandated for each `N1N2AppError` (Table 6.1.7.3-1 and clause 5.2.2.3). -/
def N1N2AppError.expectedStatus : N1N2AppError → Nat
  | .nfConsumerRedirectOneTxn => 307
  | .ueInNonAllowedArea => 403
  | .ueWithoutN1LppSupport => 403
  | .invalidSmContext => 403
  | .smContextRelocationRequired => 403
  | .invalidPru => 403
  | .unspecified => 403
  | .contextNotFound => 404
  | .subscriptionNotFound => 404
  | .mandatoryIeMissing => 400
  | .higherPriorityRequestOngoing => 409
  | .temporaryRejectRegistrationOngoing => 409
  | .temporaryRejectHandoverOngoing => 409
  | .temporaryRejectSrOngoing => 409
  | .ueInCmIdleState => 409
  | .maxActiveSessionsExceeded => 409
  | .rejectionDueToPagingRestriction => 409
  | .maxLcsUppConnReached => 409
  | .ueNotReachable => 504
  | .ueNotResponding => 504

/-- All values of `N1N2AppError`. -/
def allN1N2AppErrors : List N1N2AppError :=
  [ .nfConsumerRedirectOneTxn
  , .ueInNonAllowedArea
  , .ueWithoutN1LppSupport
  , .invalidSmContext
  , .smContextRelocationRequired
  , .invalidPru
  , .unspecified
  , .contextNotFound
  , .subscriptionNotFound
  , .mandatoryIeMissing
  , .higherPriorityRequestOngoing
  , .temporaryRejectRegistrationOngoing
  , .temporaryRejectHandoverOngoing
  , .temporaryRejectSrOngoing
  , .ueInCmIdleState
  , .maxActiveSessionsExceeded
  , .rejectionDueToPagingRestriction
  , .maxLcsUppConnReached
  , .ueNotReachable
  , .ueNotResponding
  ]

/-- Build a `TS29500.ProblemDetails` value whose `status` matches `err.expectedStatus`. -/
def makeProblemDetails (err : N1N2AppError) (invalidParams : List String := []) :
    ProblemDetails :=
  { status := some err.expectedStatus
  , cause := some err.toWireString
  , invalidParams := invalidParams
  }

/-- Check whether `code` is a valid HTTP code and allowed for `method` in TS 29.500 Table 5.2.7.1-1. -/
def isAllowedSbiStatus (code : Nat) (method : HttpMethod) : Bool :=
  isValidStatusCode code && isStatusAllowedForMethod code method

/-- Dummy URI used in `N1N2MsgTxfrFailureNotification.n1n2MsgDataUri` when no `Location`
header was returned by the earlier transfer response (clause 6.1.6.2.30). -/
def dummyN1N2Uri : String := "http:"

/-- Notification types registered in NRF default notification subscriptions (TS 29.510). -/
inductive DefaultNotifType where
  | n1Message
  | n2Information
  deriving DecidableEq, Repr

/-- Default notification subscription entry fetched from NRF (TS 29.510 Tables 6.2.6.2.3-1
and 6.2.6.2.4-1). -/
structure DefaultNotifUri where
  /-- NF instance identifier of the target consumer. -/
  nfInstanceId : String
  /-- Optional service instance identifier within the NF profile. -/
  serviceInstanceId : Option String := none
  /-- Notification type (`N1_MESSAGE` or `N2_INFORMATION`). -/
  notifType : DefaultNotifType
  /-- N1 message class when `notifType = n1Message`. -/
  n1Class : Option N1MessageClass := none
  /-- N2 information class when `notifType = n2Information`. -/
  n2Class : Option N2InfoClass := none
  /-- Callback URI returned by the NRF profile. -/
  callbackUri : String
  deriving DecidableEq, Repr

/-! ## Small AMF state -/

/-- Ongoing procedure that may cause temporary rejection of an N1/N2 message transfer. -/
inductive OngoingProcedure where
  | none
  | registration
  | handover
  | serviceRequest (pduSessionId : Nat)
  deriving DecidableEq, Repr

/-- Ongoing paging procedure tracked per UE. Lower numeric `arp` means higher priority. -/
structure PagingState where
  /-- Allocation and Retention Priority value of the highest-priority ongoing paging. -/
  arp : Nat
  /-- Resource identifier of the transfer that initiated paging. -/
  n1N2MessageId : Nat
  deriving DecidableEq, Repr

/-- Per-PDU-session context stored by the AMF. -/
structure PduSessionContext where
  /-- PDU Session ID (1..255). -/
  pduSessionId : Nat
  /-- Current access type associated with the PDU session. -/
  accessType : AccessType
  /-- NF instance ID of the SMF currently hosting the SM context. -/
  smfNfId : String
  /-- Optional second SMF instance ID during SM context relocation (e.g. I-SMF change). -/
  relocatingSmfNfId : Option String := none
  /-- Whether user-plane resources are currently active for this PDU session. -/
  upActive : Bool := false
  /-- Whether this is a Multi-Access (MA) PDU session. -/
  isMaPduSession : Bool := false
  /-- Whether the UE allows moving this non-3GPP session to 3GPP access. -/
  allowedIn3gpp : Bool := true
  deriving DecidableEq, Repr

/-- Stored pending N1/N2 transfer awaiting Service Request or asynchronous reachability. -/
structure PendingTransfer where
  /-- Numeric identifier of the created `n1-n2-messages` resource. -/
  resourceId : Nat
  /-- Full resource URI returned in the HTTP `Location` header. -/
  resourceUri : String
  /-- NF instance ID of the consumer that requested the transfer. -/
  consumerNfId : Option String := none
  /-- Optional callback URI for failure notification. -/
  notifUri : Option String := none
  /-- Associated PDU Session ID if applicable. -/
  pduSessionId : Option Nat := none
  /-- Access type originally associated with the transfer. -/
  origAccess : AccessType
  /-- Whether N1 information was stored. -/
  hasN1 : Bool
  /-- Whether N2 information was stored. -/
  hasN2 : Bool
  /-- Whether the consumer set `extBufSupport = true`. -/
  extBufSupport : Bool := false
  /-- Whether stored for 3GPP delivery on next Service Request. -/
  storedFor3gpp : Bool := false
  /-- Whether stored as non-3GPP N1-only pending paging. -/
  storedNon3gppN1Only : Bool := false
  /-- Whether stored for asynchronous type communication (without paging). -/
  asynchronous : Bool := false
  deriving DecidableEq, Repr

/-- UE-specific N1/N2 message notification subscription stored at the AMF. -/
structure UeSubscription where
  /-- Unique subscription identifier allocated by the AMF. -/
  subscriptionId : Nat
  /-- Target UE context identifier. -/
  ueContextId : String
  /-- Subscribed N1 message class, if any. -/
  n1MessageClass : Option N1MessageClass := none
  /-- Subscribed N2 information class, if any. -/
  n2InfoClass : Option N2InfoClass := none
  /-- Notification callback URI provided by the NF Service Consumer. -/
  callbackUri : String
  deriving DecidableEq, Repr

/-- Per-UE context maintained by the AMF for clause 5.2.2.3 decisions. -/
structure UeContext where
  /-- Individual UE context identifier (`ueContextId`). -/
  ueContextId : String
  /-- SUPI of the UE. -/
  supi : String
  /-- CM state on 3GPP access. -/
  cm3gpp : CmState := .cmIdle
  /-- CM state on non-3GPP access. -/
  cmNon3gpp : CmState := .cmIdle
  /-- Current RAT type for 3GPP access. -/
  ratType : RatType := .nr
  /-- Whether the UE is currently in a Non-Allowed Area. -/
  inNonAllowedArea : Bool := false
  /-- Whether the UE indicated support for LPP in N1 mode. -/
  supportsN1Lpp : Bool := true
  /-- Whether the UE is a valid Positioning Reference Unit (PRU). -/
  isValidPru : Bool := false
  /-- Whether the UE supports multiple simultaneous LCS-UPP connections. -/
  supportsMultiLcsUpp : Bool := false
  /-- LMF instance ID holding an existing LCS-UPP connection, if any. -/
  lcsUppLmfId : Option String := none
  /-- Target LMF instance ID during LCS-UPP connection modification, if any. -/
  lcsUppTargetLmfId : Option String := none
  /-- Currently active paging state on 3GPP access, if any. -/
  ongoingPaging : Option PagingState := none
  /-- Currently ongoing mobility or session procedure, if any. -/
  ongoingProc : OngoingProcedure := .none
  /-- Whether Paging Restrictions forbid paging this UE. -/
  pagingRestricted : Bool := false
  /-- Whether the UE is currently unreachable due to MICO mode. -/
  inMicoMode : Bool := false
  /-- Whether the UE uses extended idle mode DRX (eDRX). -/
  usesEdrx : Bool := false
  /-- Whether an eDRX UE is currently inside its Paging Time Window (PTW). -/
  inPagingTimeWindow : Bool := true
  /-- Estimated maximum waiting time in seconds until reachability. -/
  estimatedMaxWaitSec : Option Nat := none
  /-- Whether asynchronous type communication is enabled for this UE. -/
  asyncCommEnabled : Bool := false
  /-- Whether a CM-CONNECTED UE is inside the N2 SM area of validity. -/
  insideAreaOfValidity : Bool := true
  /-- Whether the UE is temporarily not responding to paging. -/
  temporarilyUnresponding : Bool := false
  /-- Active/known PDU sessions of the UE. -/
  pduSessions : List PduSessionContext := []
  /-- Pending N1/N2 message transfers stored for this UE. -/
  pendingTransfers : List PendingTransfer := []
  /-- Buffered secondary RAT usage data (PDU session IDs) at a source AMF. -/
  bufferedSecRatUsage : List Nat := []
  /-- Whether a supervision timer keeps the UE context after handover completion. -/
  ueContextReleaseTimerActive : Bool := false
  deriving DecidableEq, Repr

/-- `N1N2MsgTxfrFailureNotification` payload (clauses 5.2.2.3.2 and 6.1.6.2.30). -/
@[req "REQ-29518-5.2.2.3.2-010" "REQ-29518-5.2.2.3.2-011"]
structure N1N2TransferFailureNotif where
  /-- Transfer failure cause from Table 6.1.6.3.6-1. -/
  cause : N1N2TransferCause
  /-- Earlier `Location` URI or `dummyN1N2Uri` when none was returned. -/
  n1n2MsgDataUri : String
  /-- Optional throttling timer in seconds. -/
  retryAfter : Option Nat := none
  /-- Optional estimated maximum waiting time when `extBufSupport = true` and paging failed. -/
  maxWaitingTime : Option Nat := none
  deriving DecidableEq, Repr

/-- Small AMF state covering UE contexts, subscriptions, NRF defaults and emitted actions. -/
structure AmfState where
  /-- UE contexts currently managed by this AMF. -/
  ues : List UeContext := []
  /-- Explicit UE-specific N1/N2 notification subscriptions. -/
  subscriptions : List UeSubscription := []
  /-- Next identifier for newly created `n1-n2-messages` resources. -/
  nextResourceId : Nat := 1
  /-- Next identifier for newly created subscriptions. -/
  nextSubId : Nat := 1
  /-- Cached NRF default notification subscriptions for fallback resolution. -/
  defaultNrfUris : List DefaultNotifUri := []
  /-- Failure notifications emitted by this AMF. -/
  sentFailureNotifs : List N1N2TransferFailureNotif := []
  /-- Notices sent to SMF indicating a non-3GPP session may move to 3GPP access. -/
  sentSmfAccessChangeNotices : List (Nat × AccessType) := []
  /-- `HANDOVER SUCCESS` indications sent to source NG-RAN nodes (DAPS handover). -/
  sentHoSuccessToSourceRan : List String := []
  /-- PDU sessions released by a source AMF upon handover completion. -/
  releasedPduSessions : List Nat := []
  /-- I-SMF/V-SMF SM contexts released by a source AMF upon handover completion. -/
  releasedSmContexts : List Nat := []
  /-- UE context IDs scheduled to be paged once eDRX reachability resumes. -/
  pendingEdrxPages : List String := []
  deriving DecidableEq, Repr

/-- Look up a UE context by `ueContextId`. -/
def AmfState.findUe (st : AmfState) (ueId : String) : Option UeContext :=
  st.ues.find? (fun u => u.ueContextId == ueId)

/-- Replace a UE context with matching `ueContextId`. -/
def AmfState.updateUe (st : AmfState) (ue : UeContext) : AmfState :=
  { st with ues := st.ues.map (fun u => if u.ueContextId == ue.ueContextId then ue else u) }

/-- Remove a UE context by `ueContextId`. -/
def AmfState.removeUe (st : AmfState) (ueId : String) : AmfState :=
  { st with ues := st.ues.filter (fun u => u.ueContextId != ueId) }

/-- Find a PDU session inside a UE context. -/
def UeContext.findSession (ue : UeContext) (pduSessionId : Nat) : Option PduSessionContext :=
  ue.pduSessions.find? (fun s => s.pduSessionId == pduSessionId)

/-- Count PDU sessions with active user-plane resources on a UE. -/
def UeContext.activeUpSessionCount (ue : UeContext) : Nat :=
  (ue.pduSessions.filter (fun s => s.upActive)).length

/-- Retrieve the UE's CM state for a given access type. -/
def UeContext.cmStateFor (ue : UeContext) : AccessType → CmState
  | .threeGpp => ue.cm3gpp
  | .nonThreeGpp => ue.cmNon3gpp

/-! ## Operation 1: N1N2MessageTransfer (clauses 5.2.2.3.1.1 and 5.2.2.3.1.2) -/

/-- N2 SM information carried within an `N1N2MessageTransfer` request. -/
@[req "REQ-29518-5.2.2.3.1.1-005"]
structure N2SmInfo where
  /-- PDU Session ID referenced by the N2 SM information. -/
  pduSessionId : Nat
  /-- Opaque QoS profile identifier or summary. -/
  qosProfile : String
  /-- Core-network N3 tunnel info (opaque string abstraction). -/
  cnN3TunnelInfo : String
  /-- S-NSSAI associated with the PDU session. -/
  snssai : String
  /-- Kind of N2 SM message (setup, modify, release, or other). -/
  msgKind : N2SmMsgKind := .other
  deriving DecidableEq, Repr

/-- N1 message container carried within an `N1N2MessageTransfer` request. -/
@[req "REQ-29518-5.2.2.3.1.1-006"]
structure N1MessageContainer where
  /-- N1 message class (SM, LPP, LCS, SMS, UPDP, PRU, UPP-CM, or 5GMM). -/
  msgClass : N1MessageClass
  /-- Opaque message payload bytes/token. -/
  payload : String
  deriving DecidableEq, Repr

/-- N2 information container carried within an `N1N2MessageTransfer` request. -/
@[req "REQ-29518-5.2.2.3.1.1-007"]
structure N2InfoContainer where
  /-- N2 information class (SM, NRPPa, PWS, RAN, or V2X). -/
  infoClass : N2InfoClass
  /-- Structured N2 SM information when `infoClass = sm`. -/
  smInfo : Option N2SmInfo := none
  /-- Opaque payload for NRPPa, PWS, or RAN-related information. -/
  payload : String := ""
  deriving DecidableEq, Repr

/-- QoS and paging priority parameters of an `N1N2MessageTransfer` request. -/
@[req "REQ-29518-5.2.2.3.1.1-009" "REQ-29518-5.2.2.3.1.1-010" "REQ-29518-5.2.2.3.1.1-011"]
structure N1N2QosParams where
  /-- Allocation and Retention Priority (lower numeric value means higher priority). -/
  arp : Option Nat := none
  /-- Paging Policy Indication. -/
  ppi : Option Nat := none
  /-- 5G QoS Identifier (5QI). -/
  fiveQi : Option Nat := none
  deriving DecidableEq, Repr

/-- Delivery and consumer identification options of an `N1N2MessageTransfer` request. -/
@[req "REQ-29518-5.2.2.3.1.1-012" "REQ-29518-5.2.2.3.1.1-013"
  "REQ-29518-5.2.2.3.1.1-014" "REQ-29518-5.2.2.3.1.1-015"]
structure N1N2DeliveryOptions where
  /-- Optional notification callback URL for paging failure indications. -/
  notifUri : Option String := none
  /-- Last Message Indication. -/
  lastMsgInd : Bool := false
  /-- NF instance identifier of the calling consumer (e.g. SMF or LMF). -/
  nfId : Option String := none
  /-- Optional service instance identifier of the calling consumer. -/
  serviceInstanceId : Option String := none
  /-- N1 SM Skipping Indication (`skipInd`). -/
  skipInd : Bool := false
  deriving DecidableEq, Repr

/-- Mobility, buffering and access-selection options of an `N1N2MessageTransfer` request. -/
@[req "REQ-29518-5.2.2.3.1.1-016" "REQ-29518-5.2.2.3.1.1-017"
  "REQ-29518-5.2.2.3.1.1-018" "REQ-29518-5.2.2.3.1.1-019"]
structure N1N2MobilityOptions where
  /-- Whether an Area of Validity was provided for N2 SM Information. -/
  hasAreaOfValidity : Bool := false
  /-- MA PDU Session Accepted indication. -/
  maPduSessionAccepted : Bool := false
  /-- Extended Buffering Support Indication (`extBufSupport`). -/
  extBufSupport : Bool := false
  /-- Optional target access type for MA PDU sessions, LPP transfers, or intra-AMF HO release. -/
  targetAccess : Option AccessType := none
  deriving DecidableEq, Repr

/-- Body of an `N1N2MessageTransfer` HTTP POST request (`N1N2MessageTransferReqData`). -/
@[req "REQ-29518-5.2.2.3.1.1-002" "REQ-29518-5.2.2.3.1.1-003"
  "REQ-29518-5.2.2.3.1.1-004" "REQ-29518-5.2.2.3.1.1-008"]
structure N1N2MessageTransferReqData where
  /-- Optional SUPI of the target UE. -/
  supi : Option String := none
  /-- Optional PDU Session ID. -/
  pduSessionId : Option Nat := none
  /-- Optional LCS Correlation ID. -/
  lcsCorrelationId : Option String := none
  /-- Optional N1 message container. -/
  n1MessageContainer : Option N1MessageContainer := none
  /-- Optional N2 information container. -/
  n2InfoContainer : Option N2InfoContainer := none
  /-- Optional Mobile Terminated Data (CIoT user data container). -/
  mtData : Option String := none
  /-- QoS and paging priority parameters. -/
  qos : N1N2QosParams := {}
  /-- Consumer ID, notification URI, skipInd and last message options. -/
  delivery : N1N2DeliveryOptions := {}
  /-- Area of validity, MA PDU, extended buffering and target access options. -/
  mobility : N1N2MobilityOptions := {}
  /-- Whether this request is for a regulatory prioritized service. -/
  regulatoryPrioritized : Bool := false
  /-- Whether the consumer requests a PRU positioning procedure (`pruInd`). -/
  pruInd : Bool := false
  deriving DecidableEq, Repr

/-- Whether the request carries a consumer notification URI for failure notifications. -/
@[req "REQ-29518-5.2.2.3.1.1-022"]
def N1N2MessageTransferReqData.hasNotifUri (req : N1N2MessageTransferReqData) : Bool :=
  req.delivery.notifUri.isSome

/-- Whether an intra-AMF handover release request properly sets `targetAccess` to `oldAccess`. -/
@[req "REQ-29518-5.2.2.3.1.1-020"]
def isValidIntraAmfHoReleaseReq (oldAccess : AccessType) (req : N1N2MessageTransferReqData) :
    Bool :=
  req.mobility.targetAccess == some oldAccess

/-- HTTP request envelope for `N1N2MessageTransfer`. -/
@[req "REQ-29518-5.2.2.3.1.1-001" "REQ-29518-5.2.2.3.1.1-021"]
structure N1N2HttpRequest where
  /-- HTTP method; must be `POST`. -/
  method : HttpMethod := .post
  /-- URI of the N1 N2 Messages Collection resource. -/
  resourceUri : String
  /-- Request body. -/
  body : N1N2MessageTransferReqData
  deriving DecidableEq, Repr

/-- Check that an `N1N2MessageTransfer` request uses HTTP POST. -/
def isValidN1N2TransferHttpMethod (req : N1N2HttpRequest) : Bool :=
  req.method == .post

/-- Response body (`N1N2MessageTransferRspData`) for 200 OK and 202 Accepted responses. -/
structure N1N2MessageTransferRspData where
  /-- Transfer status cause from Table 6.1.6.3.6-1. -/
  cause : N1N2TransferCause
  /-- `Location` header URI (mandatory for 202 Accepted). -/
  location : Option String := none
  deriving DecidableEq, Repr

/-- Error response body (`N1N2MessageTransferError`) for 4xx/5xx responses. -/
@[req "REQ-29518-5.2.2.3.1.1-027" "REQ-29518-5.2.2.3.1.1-028"]
structure N1N2MessageTransferError where
  /-- Structured `ProblemDetails` carrying HTTP status and error cause. -/
  error : ProblemDetails
  /-- Optional throttling period in seconds (`retryAfter`). -/
  retryAfter : Option Nat := none
  /-- Optional ARP of the highest-priority ongoing paging procedure. -/
  highestPriorityArp : Option Nat := none
  /-- Optional estimated maximum waiting time in seconds (`maxWaitingTime`). -/
  maxWaitingTime : Option Nat := none
  deriving DecidableEq, Repr

/-- Construct an `N1N2MessageTransferError` from an `N1N2AppError`. -/
def makeTransferError (err : N1N2AppError) (retryAfter : Option Nat := none)
    (highestPriorityArp : Option Nat := none) (maxWaitingTime : Option Nat := none) :
    N1N2MessageTransferError :=
  { error := makeProblemDetails err
  , retryAfter := retryAfter
  , highestPriorityArp := highestPriorityArp
  , maxWaitingTime := maxWaitingTime
  }

/-- HTTP outcome of an `N1N2MessageTransfer` request. -/
inductive N1N2TransferOutcome where
  | success200 (rsp : N1N2MessageTransferRspData)
  | accepted202 (rsp : N1N2MessageTransferRspData)
  | redirect (status : Nat) (location : String) (cause : Option N1N2AppError := none)
  | error (status : Nat) (err : N1N2MessageTransferError)
  deriving DecidableEq, Repr

/-- Extract the numeric HTTP status code from an `N1N2TransferOutcome`. -/
def N1N2TransferOutcome.statusCode : N1N2TransferOutcome → Nat
  | .success200 _ => 200
  | .accepted202 _ => 202
  | .redirect s _ _ => s
  | .error s _ => s

/-- Extract the `N1N2TransferCause` from a 2xx response outcome. -/
def N1N2TransferOutcome.rspCause? : N1N2TransferOutcome → Option N1N2TransferCause
  | .success200 r => some r.cause
  | .accepted202 r => some r.cause
  | _ => none

/-- Whether an `N1N2TransferOutcome` represents a rejection or redirect (non-2xx). -/
def N1N2TransferOutcome.isRejected : N1N2TransferOutcome → Bool
  | .success200 _ => false
  | .accepted202 _ => false
  | .redirect _ _ _ => true
  | .error _ _ => true

/-- Concrete AMF action taken alongside the HTTP response to `N1N2MessageTransfer`. -/
inductive N1N2TransferAction where
  | initiated3gpp
  | initiatedNon3gpp
  | skippedN1
  | skippedN2OutsideValidity
  | storedForAsyncTransfer (resourceUri : String)
  | pagedUe3gpp (resourceUri : String)
  | nasNotif3gpp (resourceUri : String)
  | rejected
  | redirected
  deriving DecidableEq, Repr

/-- HTTP status codes allowed for `N1N2MessageTransfer` (Table 6.1.3.5.3.1-2, plus
mandatory POST codes from TS 29.500 Table 5.2.7.1-1). -/
@[req "REQ-29518-5.2.2.3.1.1-026"]
def n1n2TransferAllowedStatuses : List Nat :=
  [200, 202, 307, 308, 400, 401, 403, 404, 409, 429, 500, 502, 503, 504]

/-- Build the `Location` header URI for a newly stored `n1-n2-messages` resource. -/
@[req "REQ-29518-5.2.2.3.1.2-005" "REQ-29518-5.2.2.3.1.2-013"]
def makeN1N2ResourceUri (ueId : String) (resourceId : Nat) : String :=
  "/namf-comm/v1/ue-contexts/" ++ ueId ++ "/n1-n2-messages/" ++ toString resourceId

/-- Policy governing consumer use of the `Location` URI returned on 202 Accepted:
it is used solely to correlate failure notifications and never targeted by service requests. -/
@[req "REQ-29518-5.2.2.3.1.2-006" "REQ-29518-5.2.2.3.1.2-007"
  "REQ-29518-5.2.2.3.1.2-014" "REQ-29518-5.2.2.3.1.2-015"]
structure LocationUriPolicy where
  /-- URI may be stored to correlate a future failure notification. -/
  allowCorrelation : Bool := true
  /-- Consumer shall not send service requests to this URI. -/
  allowServiceRequests : Bool := false
  deriving DecidableEq, Repr

/-- Standard release policy for `Location` URIs returned on 202 Accepted. -/
def releaseLocationUriPolicy : LocationUriPolicy :=
  { allowCorrelation := true, allowServiceRequests := false }

/-- Whether the consumer is permitted to send further downlink signalling after receiving
`ATTEMPTING_TO_REACH_UE` (only if the new request carries strictly higher priority, i.e.
smaller ARP value). -/
@[req "REQ-29518-5.2.2.3.1.2-012"]
def consumerCanSendAfterAttempting (ongoingArp newArp : Nat) : Bool :=
  newArp < ongoingArp

/-- Whether the consumer may initiate new downlink signalling when a `retryAfter` timer
is running (`remainingSec = 0` means the timer has expired). -/
@[req "REQ-29518-5.2.2.3.1.2-025" "REQ-29518-5.2.2.3.1.2-028"
  "REQ-29518-5.2.2.3.1.2-055"]
def consumerCanSendAfterRetryAfter (remainingSec : Nat) : Bool :=
  remainingSec == 0

/-- Consumer action required upon receiving `403 Forbidden` with `INVALID_SM_CONTEXT`. -/
structure InvalidSmContextConsumerAction where
  /-- SMF shall remove its local SM context for the PDU session. -/
  removeSmContext : Bool
  /-- SMF shall release the PDU session resource at the (H-)SMF if present. -/
  releaseAtHsmf : Bool
  /-- SMF shall not send `SMContextStatusNotification` to the AMF. -/
  sendSmContextStatusNotif : Bool
  deriving DecidableEq, Repr

/-- Mandatory consumer reaction to `INVALID_SM_CONTEXT`. -/
@[req "REQ-29518-5.2.2.3.1.2-044" "REQ-29518-5.2.2.3.1.2-045"]
def consumerOnInvalidSmContext : InvalidSmContextConsumerAction :=
  { removeSmContext := true
  , releaseAtHsmf := true
  , sendSmContextStatusNotif := false
  }

/-- Consumer handling options upon receiving `403 Forbidden` with `UE_IN_NON_ALLOWED_AREA`. -/
structure NonAllowedAreaConsumerAction where
  /-- Consumer may suppress subsequent non-regulatory transfer requests. -/
  suppressNonRegulatory : Bool
  /-- Consumer should subscribe to Reachability-Report (`UE Reachability Status Change`). -/
  subscribeReachabilityReport : Bool
  deriving DecidableEq, Repr

/-- Recommended consumer reaction to `UE_IN_NON_ALLOWED_AREA`. -/
@[req "REQ-29518-5.2.2.3.1.2-037" "REQ-29518-5.2.2.3.1.2-038"]
def consumerOnNonAllowedArea (suppress : Bool := true) : NonAllowedAreaConsumerAction :=
  { suppressNonRegulatory := suppress
  , subscribeReachabilityReport := true
  }

/-- Determine the access type associated with an `N1N2MessageTransfer` request. -/
@[req "REQ-29518-5.2.2.3.1.2-001"]
def associatedAccessType (ue : UeContext) (req : N1N2MessageTransferReqData) : AccessType :=
  match req.mobility.targetAccess with
  | some atype => atype
  | none =>
    match req.pduSessionId.bind ue.findSession with
    | some sess => sess.accessType
    | none => .threeGpp

/-- Whether the request carries only an N1 NAS SM message with no N2 information. -/
def isN1SmOnly (req : N1N2MessageTransferReqData) : Bool :=
  match req.n1MessageContainer, req.n2InfoContainer with
  | some c, none => c.msgClass == .sm
  | _, _ => false

/-- Check whether the request asks for an N2 PDU Session Resource Modify or Release. -/
def isN2ModifyOrRelease (req : N1N2MessageTransferReqData) : Bool :=
  match req.n2InfoContainer.bind (·.smInfo) with
  | some info =>
    info.msgKind == .pduSessionResourceModify || info.msgKind == .pduSessionResourceRelease
  | none => false

/-- Check whether the request carries an N2 PDU Session Resource Setup Request Transfer IE. -/
def isN2SetupRequest (req : N1N2MessageTransferReqData) : Bool :=
  match req.n2InfoContainer.bind (·.smInfo) with
  | some info => info.msgKind == .pduSessionResourceSetup
  | none => false

/-- Check whether the request carries an N1 LPP message. -/
def isN1Lpp (req : N1N2MessageTransferReqData) : Bool :=
  match req.n1MessageContainer with
  | some c => c.msgClass == .lpp
  | none => false

/-- Check whether the request carries an N1 UPP-CM message. -/
def isN1UppCm (req : N1N2MessageTransferReqData) : Bool :=
  match req.n1MessageContainer with
  | some c => c.msgClass == .uppCm
  | none => false

/-- Check 403 `UE_IN_NON_ALLOWED_AREA`. -/
@[req "REQ-29518-5.2.2.3.1.2-035" "REQ-29518-5.2.2.3.1.2-036"]
def checkNonAllowedAreaError (ue : UeContext) (req : N1N2MessageTransferReqData) :
    Option N1N2MessageTransferError :=
  if ue.inNonAllowedArea && !req.regulatoryPrioritized then
    some (makeTransferError .ueInNonAllowedArea)
  else none

/-- Check 403 `UE_WITHOUT_N1_LPP_SUPPORT`. -/
@[req "REQ-29518-5.2.2.3.1.2-039" "REQ-29518-5.2.2.3.1.2-040"]
def checkN1LppSupportError (ue : UeContext) (req : N1N2MessageTransferReqData) :
    Option N1N2MessageTransferError :=
  if isN1Lpp req && !ue.supportsN1Lpp then
    some (makeTransferError .ueWithoutN1LppSupport)
  else none

/-- Check 403 `INVALID_SM_CONTEXT`, allowing both old and new SMF instances during relocation. -/
@[req "REQ-29518-5.2.2.3.1.2-041" "REQ-29518-5.2.2.3.1.2-042"
  "REQ-29518-5.2.2.3.1.2-043"]
def checkInvalidSmContextError (ue : UeContext) (req : N1N2MessageTransferReqData) :
    Option N1N2MessageTransferError :=
  match req.pduSessionId, req.delivery.nfId with
  | some sid, some nfId =>
    match ue.findSession sid with
    | some sess =>
      let matchesCurrent := sess.smfNfId == nfId
      let matchesReloc := sess.relocatingSmfNfId == some nfId
      if matchesCurrent || matchesReloc then none
      else some (makeTransferError .invalidSmContext)
    | none => none
  | _, _ => none

/-- Check 403 `INVALID_PRU`. -/
@[req "REQ-29518-5.2.2.3.1.2-046" "REQ-29518-5.2.2.3.1.2-047"]
def checkInvalidPruError (ue : UeContext) (req : N1N2MessageTransferReqData) :
    Option N1N2MessageTransferError :=
  if req.pruInd && !ue.isValidPru then
    some (makeTransferError .invalidPru)
  else none

/-- Check 409 `HIGHER_PRIORITY_REQUEST_ONGOING` when paging is already active on 3GPP access. -/
@[req "REQ-29518-5.2.2.3.1.2-023" "REQ-29518-5.2.2.3.1.2-024"
  "REQ-29518-5.2.2.3.1.2-026"]
def checkOngoingPagingConflict (ue : UeContext) (req : N1N2MessageTransferReqData)
    (assocAccess : AccessType) (retryAfter : Option Nat := none) :
    Option N1N2MessageTransferError :=
  match assocAccess, ue.ongoingPaging with
  | .threeGpp, some pg =>
    let reqArp := req.qos.arp.getD pg.arp
    if pg.arp ≤ reqArp then
      some (makeTransferError .higherPriorityRequestOngoing
        (retryAfter := retryAfter) (highestPriorityArp := some pg.arp))
    else none
  | _, _ => none

/-- Check 409 `TEMPORARY_REJECT_REGISTRATION_ONGOING`. -/
@[req "REQ-29518-5.2.2.3.1.2-027"]
def checkOngoingRegistrationConflict (ue : UeContext) (retryAfter : Option Nat := none) :
    Option N1N2MessageTransferError :=
  match ue.ongoingProc with
  | .registration =>
    some (makeTransferError .temporaryRejectRegistrationOngoing (retryAfter := retryAfter))
  | _ => none

/-- Check 409 `UE_IN_CM_IDLE_STATE` for N2 PDU Session Resource Modify or Release requests. -/
@[req "REQ-29518-5.2.2.3.1.2-029"]
def checkCmIdleModifyReleaseConflict (ue : UeContext) (req : N1N2MessageTransferReqData)
    (assocAccess : AccessType) : Option N1N2MessageTransferError :=
  if isN2ModifyOrRelease req && ue.cmStateFor assocAccess == .cmIdle then
    some (makeTransferError .ueInCmIdleState)
  else none

/-- Check 409 `TEMPORARY_REJECT_HANDOVER_ONGOING` when the AMF rejects due to ongoing handover. -/
@[req "REQ-29518-5.2.2.3.1.2-030"]
def checkOngoingHandoverConflict (ue : UeContext) (rejectOnHo : Bool) :
    Option N1N2MessageTransferError :=
  match ue.ongoingProc with
  | .handover =>
    if rejectOnHo then some (makeTransferError .temporaryRejectHandoverOngoing) else none
  | _ => none

/-- Check 409 `TEMPORARY_REJECT_SR_ONGOING` when the AMF optionally rejects due to an ongoing
Service Request for the same PDU session. -/
@[req "REQ-29518-5.2.2.3.1.2-031"]
def checkOngoingSrConflict (ue : UeContext) (req : N1N2MessageTransferReqData)
    (rejectOnSr : Bool) : Option N1N2MessageTransferError :=
  match ue.ongoingProc with
  | .serviceRequest srSid =>
    if rejectOnSr && isN2SetupRequest req && req.pduSessionId == some srSid then
      some (makeTransferError .temporaryRejectSrOngoing)
    else none
  | _ => none

/-- Check 409 `MAX_ACTIVE_SESSIONS_EXCEEDED` for NB-IoT with 2 active user-plane sessions. -/
@[req "REQ-29518-5.2.2.3.1.2-032"]
def checkNbIotMaxSessionsConflict (ue : UeContext) : Option N1N2MessageTransferError :=
  if ue.ratType == .nbIot && ue.activeUpSessionCount ≥ 2 then
    some (makeTransferError .maxActiveSessionsExceeded)
  else none

/-- Check 409 `REJECTION_DUE_TO_PAGING_RESTRICTION`. -/
@[req "REQ-29518-5.2.2.3.1.2-033"]
def checkPagingRestrictionConflict (ue : UeContext) (assocAccess : AccessType) :
    Option N1N2MessageTransferError :=
  if ue.pagingRestricted && ue.cmStateFor assocAccess == .cmIdle then
    some (makeTransferError .rejectionDueToPagingRestriction)
  else none

/-- Check 409 `MAX_LCS_UPP_CONN_REACHED` for `UPP-CM` N1 messages from another LMF. -/
@[req "REQ-29518-5.2.2.3.1.2-034"]
def checkMaxLcsUppConnConflict (ue : UeContext) (req : N1N2MessageTransferReqData) :
    Option N1N2MessageTransferError :=
  if isN1UppCm req && !ue.supportsMultiLcsUpp then
    match ue.lcsUppLmfId, req.delivery.nfId with
    | some existingLmf, some callerLmf =>
      if callerLmf != existingLmf && ue.lcsUppTargetLmfId != some callerLmf then
        some (makeTransferError .maxLcsUppConnReached)
      else none
    | _, _ => none
  else none

/-- Check 504 `UE_NOT_REACHABLE` (MICO mode, eDRX outside PTW, or non-3GPP-only CM-IDLE),
including `maxWaitingTime` when `extBufSupport` is set. -/
@[req "REQ-29518-5.2.2.3.1.2-048" "REQ-29518-5.2.2.3.1.2-049"
  "REQ-29518-5.2.2.3.1.2-050"]
def checkUeNotReachableError (ue : UeContext) (req : N1N2MessageTransferReqData)
    (assocAccess : AccessType) : Option N1N2MessageTransferError :=
  let edrxUnreachable := ue.usesEdrx && !ue.inPagingTimeWindow
  let non3gppOnlyIdle :=
    assocAccess == .nonThreeGpp && ue.cmNon3gpp == .cmIdle && ue.cm3gpp == .cmIdle &&
      (ue.inMicoMode || edrxUnreachable)
  if ue.cmStateFor assocAccess == .cmIdle && (ue.inMicoMode || edrxUnreachable || non3gppOnlyIdle) then
    let wait :=
      if req.mobility.extBufSupport && (ue.inMicoMode || ue.usesEdrx) then
        ue.estimatedMaxWaitSec
      else none
    some (makeTransferError .ueNotReachable (maxWaitingTime := wait))
  else none

/-- Check 504 `UE_NOT_RESPONDING` (optional `retryAfter` throttling). -/
@[req "REQ-29518-5.2.2.3.1.2-052" "REQ-29518-5.2.2.3.1.2-053"
  "REQ-29518-5.2.2.3.1.2-054"]
def checkUeNotRespondingError (ue : UeContext) (retryAfter : Option Nat := none) :
    Option N1N2MessageTransferError :=
  if ue.temporarilyUnresponding then
    some (makeTransferError .ueNotResponding (retryAfter := retryAfter))
  else none

/-- Evaluate all 4xx and 5xx rejection checks for `N1N2MessageTransfer`.
These checks apply to both CM-IDLE and CM-CONNECTED UEs where relevant. -/
@[req "REQ-29518-5.2.2.3.1.2-002" "REQ-29518-5.2.2.3.1.2-022"]
def checkTransferErrors (ue : UeContext) (req : N1N2MessageTransferReqData)
    (assocAccess : AccessType) (rejectOnHo : Bool := true) (rejectOnSr : Bool := false)
    (retryAfter : Option Nat := none) : Option N1N2MessageTransferError :=
  let checks : List (Option N1N2MessageTransferError) :=
    [ checkNonAllowedAreaError ue req
    , checkN1LppSupportError ue req
    , checkInvalidSmContextError ue req
    , checkInvalidPruError ue req
    , checkOngoingRegistrationConflict ue retryAfter
    , checkOngoingHandoverConflict ue rejectOnHo
    , checkOngoingSrConflict ue req rejectOnSr
    , checkCmIdleModifyReleaseConflict ue req assocAccess
    , checkNbIotMaxSessionsConflict ue
    , checkMaxLcsUppConnConflict ue req
    , checkOngoingPagingConflict ue req assocAccess retryAfter
    , checkPagingRestrictionConflict ue assocAccess
    , checkUeNotReachableError ue req assocAccess
    , checkUeNotRespondingError ue retryAfter
    ]
  checks.findSome? id

/-- Helper to construct a `PendingTransfer` record. -/
def mkPendingTransfer (ueId : String) (resourceId : Nat) (req : N1N2MessageTransferReqData)
    (assocAccess : AccessType) (storedFor3gpp storedNon3gppN1Only asynchronous : Bool) :
    PendingTransfer :=
  { resourceId := resourceId
  , resourceUri := makeN1N2ResourceUri ueId resourceId
  , consumerNfId := req.delivery.nfId
  , notifUri := req.delivery.notifUri
  , pduSessionId := req.pduSessionId
  , origAccess := assocAccess
  , hasN1 := req.n1MessageContainer.isSome
  , hasN2 := req.n2InfoContainer.isSome
  , extBufSupport := req.mobility.extBufSupport
  , storedFor3gpp := storedFor3gpp
  , storedNon3gppN1Only := storedNon3gppN1Only
  , asynchronous := asynchronous
  }

/-- Main AMF decision function for `Namf_Communication_N1N2MessageTransfer`
(clauses 5.2.2.3.1.1 and 5.2.2.3.1.2).
Returns the updated `AmfState`, the HTTP outcome, and the concrete AMF action. -/
@[req "REQ-29518-5.2.2.3.1.1-023" "REQ-29518-5.2.2.3.1.1-024"
  "REQ-29518-5.2.2.3.1.1-025" "REQ-29518-5.2.2.3.1.2-003"]
def decideN1N2Transfer (st : AmfState) (ueId : String) (req : N1N2MessageTransferReqData)
    (rejectOnHo : Bool := true) (rejectOnSr : Bool := false)
    (retryAfter : Option Nat := none) :
    AmfState × N1N2TransferOutcome × N1N2TransferAction :=
  match st.findUe ueId with
  | none =>
    (st, .error 404 (makeTransferError .contextNotFound), .rejected)
  | some ue =>
    let assocAccess := associatedAccessType ue req
    match checkTransferErrors ue req assocAccess rejectOnHo rejectOnSr retryAfter with
    | some err =>
      let code := err.error.status.getD 400
      (st, .error code err, .rejected)
    | none =>
      match assocAccess, ue.cm3gpp, ue.cmNon3gpp with
      -- CM-CONNECTED on associated access
      | .threeGpp, .cmConnected, _ =>
        if req.mobility.hasAreaOfValidity && req.n2InfoContainer.isSome && !ue.insideAreaOfValidity then
          (st, .success200 { cause := .n2MsgNotTransferred }, .skippedN2OutsideValidity)
        else
          (st, .success200 { cause := .n1N2TransferInitiated }, .initiated3gpp)
      | .nonThreeGpp, _, .cmConnected =>
        if req.mobility.hasAreaOfValidity && req.n2InfoContainer.isSome && !ue.insideAreaOfValidity then
          (st, .success200 { cause := .n2MsgNotTransferred }, .skippedN2OutsideValidity)
        else
          (st, .success200 { cause := .n1N2TransferInitiated }, .initiatedNon3gpp)
      -- Case B: CM-IDLE in Non-3GPP, CM-CONNECTED in 3GPP, associated = Non-3GPP
      | .nonThreeGpp, .cmConnected, .cmIdle =>
        if isN1SmOnly req then
          (st, .success200 { cause := .n1N2TransferInitiated }, .initiated3gpp)
        else
          let rid := st.nextResourceId
          let uri := makeN1N2ResourceUri ueId rid
          let pt := mkPendingTransfer ueId rid req assocAccess false false false
          let ue' := { ue with pendingTransfers := ue.pendingTransfers ++ [pt] }
          let st' := { st.updateUe ue' with nextResourceId := rid + 1 }
          (st', .accepted202 { cause := .attemptingToReachUe, location := some uri },
            .nasNotif3gpp uri)
      -- Case A (3GPP CM-IDLE) and Case C (both CM-IDLE, associated = Non-3GPP)
      | _, .cmIdle, _ =>
        if req.delivery.skipInd then
          (st, .success200 { cause := .n1MsgNotTransferred }, .skippedN1)
        else if ue.asyncCommEnabled then
          let rid := st.nextResourceId
          let uri := makeN1N2ResourceUri ueId rid
          let pt := mkPendingTransfer ueId rid req assocAccess false false true
          let ue' := { ue with pendingTransfers := ue.pendingTransfers ++ [pt] }
          let st' := { st.updateUe ue' with nextResourceId := rid + 1 }
          (st', .accepted202 { cause := .waitingForAsynchronousTransfer, location := some uri },
            .storedForAsyncTransfer uri)
        else
          let rid := st.nextResourceId
          let uri := makeN1N2ResourceUri ueId rid
          let non3gppN1Only := assocAccess == .nonThreeGpp && isN1SmOnly req
          let stored3gpp := assocAccess == .threeGpp
          let pt := mkPendingTransfer ueId rid req assocAccess stored3gpp non3gppN1Only false
          let pgArp := req.qos.arp.getD 15
          let ue' :=
            { ue with
              ongoingPaging := some { arp := pgArp, n1N2MessageId := rid }
            , pendingTransfers := ue.pendingTransfers ++ [pt]
            }
          let st' := { st.updateUe ue' with nextResourceId := rid + 1 }
          (st', .accepted202 { cause := .attemptingToReachUe, location := some uri },
            .pagedUe3gpp uri)

/-- Schedule paging for a UE using eDRX once the AMF determines that the UE has become
reachable after an earlier `504 Gateway Timeout` response. -/
@[req "REQ-29518-5.2.2.3.1.2-051"]
def handleEdrxReachable (st : AmfState) (ueId : String) : AmfState :=
  match st.findUe ueId with
  | none => st
  | some ue =>
    if ue.usesEdrx && ue.cm3gpp == .cmIdle then
      let ue' := { ue with inPagingTimeWindow := true }
      { st.updateUe ue' with pendingEdrxPages := st.pendingEdrxPages ++ [ueId] }
    else st

/-! ## Operation 2: N1N2Transfer Failure Notification (clause 5.2.2.3.2) -/

/-- Events that trigger an `N1N2Transfer Failure Notification`. -/
@[req "REQ-29518-5.2.2.3.2-003" "REQ-29518-5.2.2.3.2-004"
  "REQ-29518-5.2.2.3.2-005" "REQ-29518-5.2.2.3.2-006"]
inductive FailureTrigger where
  | pagingOrNasNotifFailed
  | non3gppSessionNotAllowedOn3gpp
  | ueRejectedPage
  | n1DeliveryFailed
  deriving DecidableEq, Repr

/-- Map a `FailureTrigger` to its `N1N2MessageTransferCause` value (Table 6.1.6.3.6-1). -/
def failureTriggerToCause : FailureTrigger → N1N2TransferCause
  | .pagingOrNasNotifFailed => .ueNotResponding
  | .non3gppSessionNotAllowedOn3gpp => .ueNotReachableForSession
  | .ueRejectedPage => .rejectionDueToPagingRestriction
  | .n1DeliveryFailed => .ueNotResponding

/-- Construct an `N1N2TransferFailureNotif` if the consumer supplied a notification URI.
Uses `dummyN1N2Uri` when no earlier `Location` header URI is available, and includes
`maxWaitingTime` only when `extBufSupport = true` and paging failed. -/
@[req "REQ-29518-5.2.2.3.2-001" "REQ-29518-5.2.2.3.2-002"
  "REQ-29518-5.2.2.3.2-007" "REQ-29518-5.2.2.3.2-008"]
def buildFailureNotif (notifUri : Option String) (earlierLocation : Option String)
    (trigger : FailureTrigger) (extBufSupport : Bool := false)
    (retryAfter : Option Nat := none) (maxWaitingTime : Option Nat := none) :
    Option (String × N1N2TransferFailureNotif) :=
  match notifUri with
  | none => none
  | some uri =>
    let corrUri :=
      match earlierLocation with
      | some loc => if loc.isEmpty then dummyN1N2Uri else loc
      | none => dummyN1N2Uri
    let mw :=
      if extBufSupport && trigger == .pagingOrNasNotifFailed then maxWaitingTime else none
    some (uri, { cause := failureTriggerToCause trigger
               , n1n2MsgDataUri := corrUri
               , retryAfter := retryAfter
               , maxWaitingTime := mw })

/-- Allowed HTTP status codes for `N1N2Transfer Failure Notification` responses
(Table 6.1.5.6.3.1-2 plus mandatory TS 29.500 POST codes). -/
@[req "REQ-29518-5.2.2.3.2-013"]
def failureNotifAllowedStatuses : List Nat :=
  [204, 307, 308, 400, 401, 403, 404, 429, 500, 502, 503, 504]

/-- Validate the HTTP response to an `N1N2Transfer Failure Notification` POST. -/
@[req "REQ-29518-5.2.2.3.2-012"]
def isValidFailureNotifResponse (status : Nat) : Bool :=
  failureNotifAllowedStatuses.contains status

/-- Consumer-side update upon receiving a failure notification: remove any stored
representation of the correlated `n1n2MsgDataUri`. -/
@[req "REQ-29518-5.2.2.3.2-009"]
def consumerOnFailureNotif (storedUris : List String) (notif : N1N2TransferFailureNotif) :
    List String :=
  storedUris.filter (fun u => u != notif.n1n2MsgDataUri)

/-- Outcome of handling a UE Service Request response for stored pending transfers
(clauses 5.2.2.3.1.2-016 to 021). -/
structure ServiceRequestHandlingResult where
  /-- Pending transfers ready to send over 3GPP access. -/
  deliveredVia3gpp : List PendingTransfer
  /-- PDU Session IDs for which the AMF informs the SMF that access can move to 3GPP. -/
  smfAccessChangeIds : List Nat
  /-- Failure notifications emitted for failed paging or disallowed non-3GPP sessions. -/
  failureNotifs : List N1N2TransferFailureNotif
  deriving DecidableEq, Repr

/-- Process pending N1/N2 transfers when a UE responds with a Service Request carrying
`listOfAllowedPduSessions` (or when `pagingFailed = true`). -/
@[req "REQ-29518-5.2.2.3.1.2-016" "REQ-29518-5.2.2.3.1.2-017"
  "REQ-29518-5.2.2.3.1.2-018" "REQ-29518-5.2.2.3.1.2-019"]
def handleServiceRequestResponse (st : AmfState) (ueId : String)
    (listOfAllowedPduSessions : List Nat) (pagingFailed : Bool := false) :
    AmfState × ServiceRequestHandlingResult :=
  match st.findUe ueId with
  | none => (st, { deliveredVia3gpp := [], smfAccessChangeIds := [], failureNotifs := [] })
  | some ue =>
    let step (acc : ServiceRequestHandlingResult) (pt : PendingTransfer) :
        ServiceRequestHandlingResult :=
      if pagingFailed then
        match buildFailureNotif pt.notifUri (some pt.resourceUri) .pagingOrNasNotifFailed
            pt.extBufSupport none ue.estimatedMaxWaitSec with
        | some (_, n) => { acc with failureNotifs := acc.failureNotifs ++ [n] }
        | none => acc
      else if pt.storedFor3gpp || pt.storedNon3gppN1Only then
        { acc with deliveredVia3gpp := acc.deliveredVia3gpp ++ [pt] }
      else if pt.origAccess == .nonThreeGpp then
        match pt.pduSessionId with
        | some sid =>
          if listOfAllowedPduSessions.contains sid then
            { acc with smfAccessChangeIds := acc.smfAccessChangeIds ++ [sid] }
          else
            match buildFailureNotif pt.notifUri (some pt.resourceUri)
                .non3gppSessionNotAllowedOn3gpp pt.extBufSupport none none with
            | some (_, n) => { acc with failureNotifs := acc.failureNotifs ++ [n] }
            | none => acc
        | none => acc
      else
        { acc with deliveredVia3gpp := acc.deliveredVia3gpp ++ [pt] }
    let res := ue.pendingTransfers.foldl step
      { deliveredVia3gpp := [], smfAccessChangeIds := [], failureNotifs := [] }
    let ue' := { ue with
      cm3gpp := if pagingFailed then ue.cm3gpp else .cmConnected
      ongoingPaging := none
      pendingTransfers := [] }
    let st' :=
      { st.updateUe ue' with
        sentFailureNotifs := st.sentFailureNotifs ++ res.failureNotifs
        sentSmfAccessChangeNotices :=
          st.sentSmfAccessChangeNotices ++ res.smfAccessChangeIds.map (fun sid => (sid, .threeGpp)) }
    (st', res)

/-- Check that SMF access-change notification and failure notification routing follow
clauses 5.2.2.3.1.2-020 and 5.2.2.3.1.2-021. -/
@[req "REQ-29518-5.2.2.3.1.2-020" "REQ-29518-5.2.2.3.1.2-021"]
def classifyNon3gppServiceRequestOutcome (pduSessionId : Nat)
    (listOfAllowedPduSessions : List Nat) (pagingFailed : Bool) (hasNotifUri : Bool) :
    String :=
  if pagingFailed then
    if hasNotifUri then "failure_notification" else "no_notification"
  else if listOfAllowedPduSessions.contains pduSessionId then
    "inform_smf_access_change"
  else if hasNotifUri then
    "failure_notification"
  else
    "no_notification"

/-! ## Operation 3: N1N2MessageSubscribe (clause 5.2.2.3.3.1) -/

/-- Whether an NF role must create an explicit N1 message notification subscription
(PCF must subscribe for `UPDP`). -/
@[req "REQ-29518-5.2.2.3.3.1-001" "REQ-29518-5.2.2.3.3.1-002"]
def requiresExplicitN1Subscription (msgClass : N1MessageClass) : Bool :=
  msgClass == .updp

/-- Request body (`UeN1N2InfoSubscriptionCreateData`) for `N1N2MessageSubscribe`. -/
@[req "REQ-29518-5.2.2.3.3.1-005" "REQ-29518-5.2.2.3.3.1-006"
  "REQ-29518-5.2.2.3.3.1-007"]
structure N1N2SubscribeReqData where
  /-- N1 message class to be notified, if subscribing to N1 messages. -/
  n1MessageClass : Option N1MessageClass := none
  /-- N2 information class to be notified, if subscribing to N2 information. -/
  n2InfoClass : Option N2InfoClass := none
  /-- Callback URI for notifications. -/
  callbackUri : String
  deriving DecidableEq, Repr

/-- HTTP request envelope for `N1N2MessageSubscribe`. -/
@[req "REQ-29518-5.2.2.3.3.1-003" "REQ-29518-5.2.2.3.3.1-004"]
structure N1N2SubscribeHttpRequest where
  /-- HTTP method; must be `POST`. -/
  method : HttpMethod := .post
  /-- Target UE context identifier. -/
  ueContextId : String
  /-- Subscription creation payload. -/
  body : N1N2SubscribeReqData
  deriving DecidableEq, Repr

/-- Validate mandatory content of `N1N2SubscribeReqData`. -/
def isValidSubscribeReq (req : N1N2SubscribeReqData) : Bool :=
  (req.n1MessageClass.isSome || req.n2InfoClass.isSome) && !req.callbackUri.isEmpty

/-- Build the `Location` URI for a newly created N1/N2 subscription (Table 6.1.3.3.3.1-4). -/
def makeSubscriptionUri (apiRoot ueId : String) (subId : Nat) : String :=
  apiRoot ++ "/namf-comm/v1/ue-contexts/" ++ ueId ++
    "/n1-n2-messages/subscriptions/" ++ toString subId

/-- HTTP outcome of `N1N2MessageSubscribe`. -/
inductive N1N2SubscribeOutcome where
  | created201 (location : String) (subscriptionId : Nat)
  | redirect (status : Nat) (location : String)
  | error (status : Nat) (problem : ProblemDetails)
  deriving DecidableEq, Repr

/-- Extract the numeric HTTP status code from an `N1N2SubscribeOutcome`. -/
def N1N2SubscribeOutcome.statusCode : N1N2SubscribeOutcome → Nat
  | .created201 _ _ => 201
  | .redirect s _ => s
  | .error s _ => s

/-- Allowed HTTP status codes for `N1N2MessageSubscribe` (Table 6.1.3.3.3.1-3 plus
mandatory TS 29.500 POST codes). -/
@[req "REQ-29518-5.2.2.3.3.1-009"]
def subscribeAllowedStatuses : List Nat :=
  [201, 307, 308, 400, 401, 403, 404, 429, 500, 502, 503, 504]

/-- AMF decision for `Namf_Communication_N1N2MessageSubscribe`. -/
@[req "REQ-29518-5.2.2.3.3.1-008"]
def decideN1N2Subscribe (st : AmfState) (ueId : String) (req : N1N2SubscribeReqData)
    (apiRoot : String := "https://amf.5gc.example") :
    AmfState × N1N2SubscribeOutcome :=
  match st.findUe ueId with
  | none =>
    (st, .error 404 (makeProblemDetails .contextNotFound))
  | some _ =>
    if !isValidSubscribeReq req then
      (st, .error 400 (makeProblemDetails .mandatoryIeMissing))
    else
      let sid := st.nextSubId
      let sub : UeSubscription :=
        { subscriptionId := sid
        , ueContextId := ueId
        , n1MessageClass := req.n1MessageClass
        , n2InfoClass := req.n2InfoClass
        , callbackUri := req.callbackUri
        }
      let loc := makeSubscriptionUri apiRoot ueId sid
      let st' := { st with subscriptions := st.subscriptions ++ [sub], nextSubId := sid + 1 }
      (st', .created201 loc sid)

/-! ## Operation 4: N1N2MessageUnSubscribe (clause 5.2.2.3.4.1) -/

/-- HTTP request envelope for `N1N2MessageUnSubscribe`. -/
@[req "REQ-29518-5.2.2.3.4.1-001" "REQ-29518-5.2.2.3.4.1-002"]
structure N1N2UnsubscribeReq where
  /-- HTTP method; must be `DELETE`. -/
  method : HttpMethod := .delete
  /-- Target UE context identifier. -/
  ueContextId : String
  /-- Subscription identifier to delete. -/
  subscriptionId : Nat
  deriving DecidableEq, Repr

/-- HTTP outcome of `N1N2MessageUnSubscribe`. -/
inductive N1N2UnsubscribeOutcome where
  | deleted204
  | redirect (status : Nat) (location : String)
  | error (status : Nat) (problem : ProblemDetails)
  deriving DecidableEq, Repr

/-- Extract the numeric HTTP status code from an `N1N2UnsubscribeOutcome`. -/
def N1N2UnsubscribeOutcome.statusCode : N1N2UnsubscribeOutcome → Nat
  | .deleted204 => 204
  | .redirect s _ => s
  | .error s _ => s

/-- Allowed HTTP status codes for `N1N2MessageUnSubscribe` (Table 6.1.3.4.3.1-3 plus
mandatory TS 29.500 DELETE codes). -/
@[req "REQ-29518-5.2.2.3.4.1-004"]
def unsubscribeAllowedStatuses : List Nat :=
  [204, 307, 308, 400, 401, 403, 404, 429, 500, 502, 503, 504]

/-- AMF decision for `Namf_Communication_N1N2MessageUnSubscribe`. -/
@[req "REQ-29518-5.2.2.3.4.1-003"]
def decideN1N2Unsubscribe (st : AmfState) (req : N1N2UnsubscribeReq) :
    AmfState × N1N2UnsubscribeOutcome :=
  let existsSub := st.subscriptions.any (fun s =>
    s.subscriptionId == req.subscriptionId && s.ueContextId == req.ueContextId)
  if !existsSub then
    (st, .error 404 (makeProblemDetails .subscriptionNotFound))
  else
    let subs' := st.subscriptions.filter (fun s =>
      !(s.subscriptionId == req.subscriptionId && s.ueContextId == req.ueContextId))
    ({ st with subscriptions := subs' }, .deleted204)

/-! ## Operation 5: N1MessageNotify (clauses 5.2.2.3.5.1 to 5.2.2.3.5.7) -/

/-- Part 1 of the Registration with AMF re-allocation `N1MessageNotify` payload:
RAN addressing and contextual information (clause 5.2.2.3.5.2). -/
@[req "REQ-29518-5.2.2.3.5.2-003" "REQ-29518-5.2.2.3.5.2-004"
  "REQ-29518-5.2.2.3.5.2-005" "REQ-29518-5.2.2.3.5.2-006"]
structure N1ReallocRanInfo where
  /-- RAN UE NGAP ID. -/
  ranNgapId : Nat
  /-- Initial AMF name. -/
  initialAmfName : String
  /-- RAN Node ID. -/
  ranNodeId : String
  /-- RAN N2 IPv4/IPv6 address. -/
  ranN2Ip : String
  /-- User location information. -/
  userLocation : String
  /-- RRC establishment cause. -/
  rrcEstCause : String
  /-- Whether a UE context was requested by RAN. -/
  ueContextRequest : Bool := false
  deriving DecidableEq, Repr

/-- Part 2 of the Registration with AMF re-allocation `N1MessageNotify` payload:
Registration Request message, SUPI/MM context and NSSAI information (clause 5.2.2.3.5.2). -/
@[req "REQ-29518-5.2.2.3.5.2-007" "REQ-29518-5.2.2.3.5.2-008"
  "REQ-29518-5.2.2.3.5.2-009"]
structure N1ReallocNasAndSlice where
  /-- Complete Registration Request (clear text or from Security Mode Complete container). -/
  registrationRequest : String
  /-- Whether carried via Security Mode Complete container due to missing NAS security context. -/
  fromSecurityModeComplete : Bool := false
  /-- UE SUPI. -/
  supi : String
  /-- Opaque MM context representation. -/
  mmContext : String
  /-- Allowed NSSAI (S-NSSAI tokens). -/
  allowedNssai : List String := []
  /-- Partially allowed NSSAI (S-NSSAI tokens), if available. -/
  partiallyAllowedNssai : List String := []
  /-- NSI IDs associated with the allowed / partially allowed NSSAI. -/
  nsiIds : List String := []
  deriving DecidableEq, Repr

/-- Payload for `N1MessageNotify` in UE-assisted/UE-based positioning (clause 5.2.2.3.5.3). -/
@[req "REQ-29518-5.2.2.3.5.3-003" "REQ-29518-5.2.2.3.5.3-004"
  "REQ-29518-5.2.2.3.5.3-005"]
structure N1PositioningPayload where
  /-- N1 uplink positioning (LPP) message. -/
  uplinkPosMsg : String
  /-- LCS correlation identifier. -/
  lcsCorrelationId : String
  deriving DecidableEq, Repr

/-- Payload for `N1MessageNotify` carrying a UPDP message (clauses 5.2.2.3.5.4 and 5.2.2.3.5.6). -/
@[req "REQ-29518-5.2.2.3.5.4-003" "REQ-29518-5.2.2.3.5.4-004"
  "REQ-29518-5.2.2.3.5.6-003" "REQ-29518-5.2.2.3.5.6-004"]
structure N1UpdpPayload where
  /-- UPDP message payload received from the UE. -/
  updpMessage : String
  deriving DecidableEq, Repr

/-- Payload for `N1MessageNotify` in LCS Event Report and related procedures (clause 5.2.2.3.5.5). -/
@[req "REQ-29518-5.2.2.3.5.5-003" "REQ-29518-5.2.2.3.5.5-004"
  "REQ-29518-5.2.2.3.5.5-005" "REQ-29518-5.2.2.3.5.5-006"]
structure N1LcsPayload where
  /-- N1 uplink LCS message. -/
  uplinkLcsMsg : String
  /-- LCS correlation identifier. -/
  lcsCorrelationId : String
  /-- Indication of Control Plane CIoT 5GS Optimisation usage. -/
  cpCiotOptimisation : Bool := false
  /-- Optional serving cell ID when available. -/
  servingCellId : Option String := none
  deriving DecidableEq, Repr

/-- Payload for `N1MessageNotify` in PRU procedures (clause 5.2.2.3.5.7). -/
@[req "REQ-29518-5.2.2.3.5.7-003" "REQ-29518-5.2.2.3.5.7-004"
  "REQ-29518-5.2.2.3.5.7-005" "REQ-29518-5.2.2.3.5.7-006"]
structure N1PruPayload where
  /-- N1 PRU messages, if available. -/
  pruMessages : List String := []
  /-- PRU subscription indication, if available. -/
  pruSubscriptionInd : Option Bool := none
  /-- TAI of the PRU, if available. -/
  tai : Option String := none
  /-- Cell ID of the PRU, if available. -/
  cellId : Option String := none
  /-- Correlation identifier, if available. -/
  correlationId : Option String := none
  /-- SUPI of the PRU, if available. -/
  supi : Option String := none
  deriving DecidableEq, Repr

/-- `N1MessageNotification` request body (clause 5.2.2.3.5.1). -/
structure N1MessageNotification where
  /-- Optional subscription ID matching an explicit subscription. -/
  n1NotifySubscriptionId : Option Nat := none
  /-- N1 message class being notified. -/
  msgClass : N1MessageClass
  /-- Opaque N1 message content. -/
  n1MessageContent : String
  /-- Present in Registration with AMF re-allocation (5.2.2.3.5.2). -/
  reallocRanInfo : Option N1ReallocRanInfo := none
  /-- Present in Registration with AMF re-allocation (5.2.2.3.5.2). -/
  reallocNasSlice : Option N1ReallocNasAndSlice := none
  /-- Present in UE-assisted / UE-based positioning (5.2.2.3.5.3). -/
  positioning : Option N1PositioningPayload := none
  /-- Present in UE policy delivery / provisioning (5.2.2.3.5.4, 5.2.2.3.5.6). -/
  updp : Option N1UpdpPayload := none
  /-- Present in LCS Event Report / Cancel / Periodic-Triggered (5.2.2.3.5.5). -/
  lcs : Option N1LcsPayload := none
  /-- Present in PRU procedures (5.2.2.3.5.7). -/
  pru : Option N1PruPayload := none
  deriving DecidableEq, Repr

/-- HTTP POST request envelope for `N1MessageNotify`. -/
@[req "REQ-29518-5.2.2.3.5.1-001" "REQ-29518-5.2.2.3.5.1-002"]
structure N1NotifyHttpRequest where
  /-- HTTP method; must be `POST`. -/
  method : HttpMethod := .post
  /-- N1 notification callback URI. -/
  callbackUri : String
  /-- `N1MessageNotification` body. -/
  body : N1MessageNotification
  deriving DecidableEq, Repr

/-- Allowed HTTP status codes for `N1MessageNotify` responses (Table 6.1.5.4.3.1-3 plus
mandatory TS 29.500 POST codes). -/
@[req "REQ-29518-5.2.2.3.5.1-004"]
def n1NotifyAllowedStatuses : List Nat :=
  [204, 307, 308, 400, 401, 403, 404, 429, 500, 502, 503, 504]

/-- Validate a successful `N1MessageNotify` response (`204 No Content`, empty body). -/
@[req "REQ-29518-5.2.2.3.5.1-003"]
def isValidN1NotifySuccessResponse (status : Nat) (bodyEmpty : Bool) : Bool :=
  status == 204 && bodyEmpty

/-- Validate an error `N1MessageNotify` response (allowed code + `ProblemDetails` with cause). -/
@[req "REQ-29518-5.2.2.3.5.1-005"]
def isValidN1NotifyErrorResponse (status : Nat) (problem : Option ProblemDetails) : Bool :=
  n1NotifyAllowedStatuses.contains status &&
    match problem with
    | some p => p.cause.isSome
    | none => false

/-- Resolve an N1 notification URI: prefer an explicit matching UE subscription, otherwise
fall back to an NRF default notification subscription with `N1_MESSAGE` and the required class. -/
def resolveN1NotifyUri (st : AmfState) (ueId : String) (msgClass : N1MessageClass)
    (targetNfId : String) (targetServiceId : Option String := none) : Option String :=
  match st.subscriptions.find? (fun s =>
      s.ueContextId == ueId && s.n1MessageClass == some msgClass) with
  | some sub => some sub.callbackUri
  | none =>
    (st.defaultNrfUris.find? (fun d =>
      d.nfInstanceId == targetNfId &&
      d.notifType == .n1Message &&
      d.n1Class == some msgClass &&
      (match targetServiceId with
       | some svc => d.serviceInstanceId == some svc
       | none => true))).map (·.callbackUri)

/-- Resolve the N1 notification URI for Registration with AMF re-allocation (`5GMM`). -/
@[req "REQ-29518-5.2.2.3.5.2-002"]
def resolveN1ReallocUri (st : AmfState) (targetAmfNfId : String) : Option String :=
  (st.defaultNrfUris.find? (fun d =>
    d.nfInstanceId == targetAmfNfId &&
    d.notifType == .n1Message &&
    d.n1Class == some .fiveGmm)).map (·.callbackUri)

/-- Resolve the N1 notification URI for UE-assisted/UE-based positioning (`LPP`). -/
@[req "REQ-29518-5.2.2.3.5.3-002"]
def resolveN1PositioningUri (st : AmfState) (ueId lmfNfId : String)
    (lmfServiceId : Option String := none) : Option String :=
  resolveN1NotifyUri st ueId .lpp lmfNfId lmfServiceId

/-- Resolve the N1 notification URI for LCS Event Report and related procedures (`LCS`). -/
@[req "REQ-29518-5.2.2.3.5.5-002"]
def resolveN1LcsUri (st : AmfState) (ueId lmfNfId : String)
    (lmfServiceId : Option String := none) : Option String :=
  resolveN1NotifyUri st ueId .lcs lmfNfId lmfServiceId

/-- Resolve the N1 notification URI for PRU procedures (`LCS`). -/
@[req "REQ-29518-5.2.2.3.5.7-002"]
def resolveN1PruUri (st : AmfState) (ueId selectedLmfNfId : String) : Option String :=
  resolveN1NotifyUri st ueId .lcs selectedLmfNfId none

/-- Validate an `N1MessageNotify` request for Registration with AMF re-allocation. -/
@[req "REQ-29518-5.2.2.3.5.2-001"]
def validateN1ReallocNotify (req : N1NotifyHttpRequest) : Bool :=
  req.method == .post &&
  req.body.msgClass == .fiveGmm &&
  match req.body.reallocRanInfo, req.body.reallocNasSlice with
  | some ran, some nas =>
    !ran.initialAmfName.isEmpty && !ran.ranNodeId.isEmpty && !ran.ranN2Ip.isEmpty &&
    !nas.registrationRequest.isEmpty && !nas.supi.isEmpty && !nas.mmContext.isEmpty
  | _, _ => false

/-- Validate an `N1MessageNotify` request for UE-assisted/UE-based positioning. -/
@[req "REQ-29518-5.2.2.3.5.3-001"]
def validateN1PositioningNotify (req : N1NotifyHttpRequest) : Bool :=
  req.method == .post &&
  req.body.msgClass == .lpp &&
  match req.body.positioning with
  | some pos => !pos.uplinkPosMsg.isEmpty && !pos.lcsCorrelationId.isEmpty
  | none => false

/-- Validate an `N1MessageNotify` request for UE Configuration Update transparent UE policy delivery. -/
@[req "REQ-29518-5.2.2.3.5.4-001" "REQ-29518-5.2.2.3.5.4-002"]
def validateN1UpdpPolicyUpdate (req : N1NotifyHttpRequest) : Bool :=
  req.method == .post &&
  req.body.msgClass == .updp &&
  match req.body.updp with
  | some u => !u.updpMessage.isEmpty
  | none => false

/-- Validate an `N1MessageNotify` request for LCS Event Report (including optional serving cell ID). -/
@[req "REQ-29518-5.2.2.3.5.5-001" "REQ-29518-5.2.2.3.5.5-007"]
def validateN1LcsNotify (req : N1NotifyHttpRequest) : Bool :=
  req.method == .post &&
  req.body.msgClass == .lcs &&
  match req.body.lcs with
  | some l =>
    !l.uplinkLcsMsg.isEmpty && !l.lcsCorrelationId.isEmpty &&
      (match l.servingCellId with | some c => !c.isEmpty | none => true)
  | none => false

/-- Validate an `N1MessageNotify` request for UE-triggered policy provisioning. -/
@[req "REQ-29518-5.2.2.3.5.6-001" "REQ-29518-5.2.2.3.5.6-002"]
def validateN1UeTriggeredPolicy (req : N1NotifyHttpRequest) : Bool :=
  req.method == .post &&
  req.body.msgClass == .updp &&
  match req.body.updp with
  | some u => !u.updpMessage.isEmpty
  | none => false

/-- Validate an `N1MessageNotify` request for PRU procedures (including correlation ID and SUPI). -/
@[req "REQ-29518-5.2.2.3.5.7-001" "REQ-29518-5.2.2.3.5.7-007"
  "REQ-29518-5.2.2.3.5.7-008"]
def validateN1PruNotify (req : N1NotifyHttpRequest) : Bool :=
  req.method == .post &&
  req.body.msgClass == .pru &&
  match req.body.pru with
  | some p =>
    (match p.correlationId with | some c => !c.isEmpty | none => true) &&
    (match p.supi with | some s => !s.isEmpty | none => true)
  | none => false

/-! ## Operation 6: N2InfoNotify (clauses 5.2.2.3.6.1 to 5.2.2.3.6.4) -/

/-- `SmfChangeIndication` values used during inter-AMF handover completion. -/
inductive SmfChangeIndication where
  | changed
  | removed
  deriving DecidableEq, Repr

/-- Entry of `smfChangeInfoList` in an inter-AMF handover `N2InfoNotify`. -/
structure SmfChangeInfo where
  /-- PDU Session ID affected by I-SMF or V-SMF change/removal. -/
  pduSessionId : Nat
  /-- Whether the I-SMF or V-SMF was changed or removed. -/
  indication : SmfChangeIndication
  deriving DecidableEq, Repr

/-- Entry of `toReleaseSessionInfo` carrying a PDU Session ID and release cause. -/
structure ToReleaseSessionInfo where
  /-- PDU Session ID whose continuity cannot be supported. -/
  pduSessionId : Nat
  /-- Release cause token. -/
  releaseCause : String
  deriving DecidableEq, Repr

/-- Notify reason for `N2InformationNotification`. -/
inductive N2NotifyReason where
  | handoverCompleted
  | other (reason : String)
  deriving DecidableEq, Repr

/-- Inter-AMF handover completion payload fields (clause 5.2.2.3.6.2). -/
@[req "REQ-29518-5.2.2.3.6.2-003" "REQ-29518-5.2.2.3.6.2-004"
  "REQ-29518-5.2.2.3.6.2-005" "REQ-29518-5.2.2.3.6.2-006"]
structure N2HandoverCoreFields where
  /-- Must be `handoverCompleted` (`HANDOVER_COMPLETED`). -/
  notifyReason : N2NotifyReason := .handoverCompleted
  /-- `n2InfoContainer` shall be omitted on handover completion notifications. -/
  hasN2InfoContainer : Bool := false
  /-- PDU sessions for which the I-SMF or V-SMF was changed or removed. -/
  smfChangeInfoList : List SmfChangeInfo := []
  deriving DecidableEq, Repr

/-- Additional inter-AMF handover completion fields (clause 5.2.2.3.6.2). -/
@[req "REQ-29518-5.2.2.3.6.2-007" "REQ-29518-5.2.2.3.6.2-008"
  "REQ-29518-5.2.2.3.6.2-009" "REQ-29518-5.2.2.3.6.2-010"]
structure N2HandoverExtraFields where
  /-- `notifySourceNgRan` flag for DAPS handover. -/
  notifySourceNgRan : Bool := false
  /-- PDU sessions whose network slice is no longer available. -/
  toReleaseSessionList : List Nat := []
  /-- PDU sessions that cannot maintain continuity between networks, with causes. -/
  toReleaseSessionInfo : List ToReleaseSessionInfo := []
  /-- Shall be set to the UE context ID (`ueContextId`). -/
  n2NotifySubscriptionId : String
  deriving DecidableEq, Repr

/-- Payload for `N2InfoNotify` during Location Services procedures (clause 5.2.2.3.6.3). -/
@[req "REQ-29518-5.2.2.3.6.3-003"]
structure N2NrppaPayload where
  /-- N2 information class; must be `nrppa`. -/
  infoClass : N2InfoClass := .nrppa
  /-- Opaque NRPPa payload. -/
  nrppaMessage : String
  /-- LCS correlation identifier. -/
  lcsCorrelationId : String
  deriving DecidableEq, Repr

/-- Payload for `N2InfoNotify` during AMF planned removal with UDSF (clause 5.2.2.3.6.4). -/
@[req "REQ-29518-5.2.2.3.6.4-003" "REQ-29518-5.2.2.3.6.4-004"
  "REQ-29518-5.2.2.3.6.4-005" "REQ-29518-5.2.2.3.6.4-006"]
structure N2RanForwardPayload where
  /-- N2 information class; must be `ran`. -/
  infoClass : N2InfoClass := .ran
  /-- Forwarded N2 message. -/
  n2Message : String
  /-- Initial AMF name. -/
  initialAmfName : String
  /-- RAN Node ID. -/
  ranNodeId : String
  /-- RAN N2 IPv4/IPv6 address. -/
  ranN2Ip : String
  deriving DecidableEq, Repr

/-- `N2InformationNotification` request body (clause 5.2.2.3.6.1). -/
structure N2InformationNotification where
  /-- Optional explicit subscription ID (or UE context ID for inter-AMF handover). -/
  n2NotifySubscriptionId : String
  /-- N2 information class. -/
  infoClass : N2InfoClass
  /-- Optional handover completion core fields (5.2.2.3.6.2). -/
  handoverCore : Option N2HandoverCoreFields := none
  /-- Optional handover completion extra fields (5.2.2.3.6.2). -/
  handoverExtra : Option N2HandoverExtraFields := none
  /-- Optional NRPPa payload (5.2.2.3.6.3). -/
  nrppa : Option N2NrppaPayload := none
  /-- Optional RAN forwarding payload (5.2.2.3.6.4). -/
  ranForward : Option N2RanForwardPayload := none
  deriving DecidableEq, Repr

/-- HTTP POST request envelope for `N2InfoNotify`. -/
@[req "REQ-29518-5.2.2.3.6.1-001" "REQ-29518-5.2.2.3.6.1-002"]
structure N2NotifyHttpRequest where
  /-- HTTP method; must be `POST`. -/
  method : HttpMethod := .post
  /-- Target `n2NotifyCallbackUri`. -/
  callbackUri : String
  /-- `N2InformationNotification` body. -/
  body : N2InformationNotification
  deriving DecidableEq, Repr

/-- `CreateUEContext` callback registration carried by the source AMF during inter-AMF
handover (clause 5.2.2.3.6.2-002). -/
@[req "REQ-29518-5.2.2.3.6.2-001" "REQ-29518-5.2.2.3.6.2-002"]
structure CreateUeContextN2Callback where
  /-- UE context identifier. -/
  ueContextId : String
  /-- Source AMF `N2Info` notification callback URI. -/
  n2NotifyCallbackUri : String
  deriving DecidableEq, Repr

/-- Allowed HTTP status codes for `N2InfoNotify` responses (Table 6.1.5.5.3.1-3 plus
mandatory TS 29.500 POST codes). -/
@[req "REQ-29518-5.2.2.3.6.1-004"]
def n2NotifyAllowedStatuses : List Nat :=
  [200, 204, 307, 308, 400, 401, 403, 404, 429, 500, 502, 503, 504]

/-- Validate a standard successful `N2InfoNotify` response (`204 No Content`, empty body). -/
@[req "REQ-29518-5.2.2.3.6.1-003"]
def isValidN2NotifySuccessResponse (status : Nat) (bodyEmpty : Bool) : Bool :=
  status == 204 && bodyEmpty

/-- Validate an error `N2InfoNotify` response (allowed code + `ProblemDetails` with cause). -/
@[req "REQ-29518-5.2.2.3.6.1-005"]
def isValidN2NotifyErrorResponse (status : Nat) (problem : Option ProblemDetails) : Bool :=
  n2NotifyAllowedStatuses.contains status &&
    match problem with
    | some p => p.cause.isSome
    | none => false

/-- Outcome returned by the source AMF upon receiving a handover completion `N2InfoNotify`. -/
inductive N2InfoNotifyOutcome where
  | ok204
  | ok200SecRat (secRatUsage : List Nat)
  | redirect (status : Nat) (location : String)
  | error (status : Nat) (problem : ProblemDetails)
  deriving DecidableEq, Repr

/-- Extract the numeric HTTP status code from an `N2InfoNotifyOutcome`. -/
def N2InfoNotifyOutcome.statusCode : N2InfoNotifyOutcome → Nat
  | .ok204 => 204
  | .ok200SecRat _ => 200
  | .redirect s _ => s
  | .error s _ => s

/-- Resolve an N2 notification URI: prefer an explicit UE subscription, else fall back to
an NRF default notification subscription with `N2_INFORMATION` and the required class. -/
def resolveN2NotifyUri (st : AmfState) (ueId : String) (infoClass : N2InfoClass)
    (targetNfId : String) (targetServiceId : Option String := none) : Option String :=
  match st.subscriptions.find? (fun s =>
      s.ueContextId == ueId && s.n2InfoClass == some infoClass) with
  | some sub => some sub.callbackUri
  | none =>
    (st.defaultNrfUris.find? (fun d =>
      d.nfInstanceId == targetNfId &&
      d.notifType == .n2Information &&
      d.n2Class == some infoClass &&
      (match targetServiceId with
       | some svc => d.serviceInstanceId == some svc
       | none => true))).map (·.callbackUri)

/-- Resolve the N2 notification URI for Location Services (`NRPPa`). -/
@[req "REQ-29518-5.2.2.3.6.3-001" "REQ-29518-5.2.2.3.6.3-002"]
def resolveN2NrppaUri (st : AmfState) (ueId lmfNfId : String)
    (lmfServiceId : Option String := none) : Option String :=
  resolveN2NotifyUri st ueId .nrppa lmfNfId lmfServiceId

/-- Resolve the N2 notification URI for AMF planned removal with UDSF (`RAN`). -/
@[req "REQ-29518-5.2.2.3.6.4-001" "REQ-29518-5.2.2.3.6.4-002"]
def resolveN2RanUri (st : AmfState) (ueId targetAmfNfId : String) : Option String :=
  resolveN2NotifyUri st ueId .ran targetAmfNfId none

/-- Validate an `N2InfoNotify` request for AMF planned removal with UDSF (including RAN identity). -/
@[req "REQ-29518-5.2.2.3.6.4-007"]
def validateN2RanForwardNotify (req : N2NotifyHttpRequest) : Bool :=
  req.method == .post &&
  req.body.infoClass == .ran &&
  match req.body.ranForward with
  | some r =>
    r.infoClass == .ran && !r.n2Message.isEmpty && !r.initialAmfName.isEmpty &&
    !r.ranNodeId.isEmpty && !r.ranN2Ip.isEmpty
  | none => false

/-- Source AMF processing of an inter-AMF handover completion `N2InfoNotify`
(clauses 5.2.2.3.6.2-011 to 016). -/
@[req "REQ-29518-5.2.2.3.6.2-011" "REQ-29518-5.2.2.3.6.2-012"
  "REQ-29518-5.2.2.3.6.2-013" "REQ-29518-5.2.2.3.6.2-014"]
def handleSourceAmfHoNotifyCore (st : AmfState) (ueId : String)
    (core : N2HandoverCoreFields) (extra : N2HandoverExtraFields)
    (startReleaseTimer : Bool := false) : AmfState × N2InfoNotifyOutcome :=
  match st.findUe ueId with
  | none =>
    (st, .error 404 (makeProblemDetails .contextNotFound))
  | some ue =>
    let toRelease :=
      extra.toReleaseSessionList ++ extra.toReleaseSessionInfo.map (·.pduSessionId)
    let smfRelease :=
      (core.smfChangeInfoList.filter (fun c =>
        c.indication == .changed || c.indication == .removed)).map (·.pduSessionId)
    let st1 :=
      if startReleaseTimer then
        st.updateUe { ue with ueContextReleaseTimerActive := true }
      else
        st.removeUe ueId
    let st2 :=
      { st1 with
        releasedPduSessions := st1.releasedPduSessions ++ toRelease
        releasedSmContexts := st1.releasedSmContexts ++ smfRelease
        sentHoSuccessToSourceRan :=
          if extra.notifySourceNgRan then
            st1.sentHoSuccessToSourceRan ++ [ueId]
          else
            st1.sentHoSuccessToSourceRan }
    let outcome :=
      if ue.bufferedSecRatUsage.isEmpty then .ok204
      else .ok200SecRat ue.bufferedSecRatUsage
    (st2, outcome)

/-- Wrapper proving the secondary RAT usage `200 OK` response and DAPS `HANDOVER SUCCESS`
behaviour of `handleSourceAmfHoNotifyCore`. -/
@[req "REQ-29518-5.2.2.3.6.2-015" "REQ-29518-5.2.2.3.6.2-016"]
def handleSourceAmfHoNotify (st : AmfState) (ueId : String)
    (core : N2HandoverCoreFields) (extra : N2HandoverExtraFields)
    (startReleaseTimer : Bool := false) : AmfState × N2InfoNotifyOutcome :=
  handleSourceAmfHoNotifyCore st ueId core extra startReleaseTimer

/-! ## Properties and proofs -/

/-- Every `N1N2AppError` maps to a valid HTTP error or redirect status code listed in
TS 29.500 Table 5.2.7.1-1. -/
theorem n1n2AppError_status_in_sbiTable :
    allN1N2AppErrors.all (fun e =>
      isValidStatusCode e.expectedStatus && (lookupStatusEntry e.expectedStatus).isSome) = true := by
  decide

/-- All `N1N2TransferCause` wire strings are distinct. -/
theorem transferCause_wire_nodup :
    (allTransferCauses.map N1N2TransferCause.toWireString).Nodup := by decide

/-- All `N1N2AppError` wire strings are distinct. -/
theorem n1n2AppError_wire_nodup :
    (allN1N2AppErrors.map N1N2AppError.toWireString).Nodup := by decide

/-- Every status code allowed for `N1N2MessageTransfer` is valid and permitted for POST. -/
theorem n1n2TransferAllowedStatuses_valid_post :
    n1n2TransferAllowedStatuses.all (fun c => isAllowedSbiStatus c .post) = true := by decide

/-- Every status code allowed for `N1N2MessageSubscribe` is valid and permitted for POST. -/
theorem subscribeAllowedStatuses_valid_post :
    subscribeAllowedStatuses.all (fun c => isAllowedSbiStatus c .post) = true := by decide

/-- Every status code allowed for `N1N2MessageUnSubscribe` is valid and permitted for DELETE. -/
theorem unsubscribeAllowedStatuses_valid_delete :
    unsubscribeAllowedStatuses.all (fun c => isAllowedSbiStatus c .delete) = true := by decide

/-- Every status code allowed for `N1MessageNotify`, `N2InfoNotify` and failure notifications
is valid and permitted for POST. -/
theorem notifyAllowedStatuses_valid_post :
    n1NotifyAllowedStatuses.all (fun c => isAllowedSbiStatus c .post) = true ∧
    n2NotifyAllowedStatuses.all (fun c => isAllowedSbiStatus c .post) = true ∧
    failureNotifAllowedStatuses.all (fun c => isAllowedSbiStatus c .post) = true := by
  decide

/-- An `N1N2MessageTransfer` to a CM-IDLE UE in 3GPP access (with no error conditions,
`skipInd = false` and async communication disabled) triggers paging, sets `ongoingPaging`,
returns `202 Accepted` with `ATTEMPTING_TO_REACH_UE`, and includes a `Location` header. -/
@[req "REQ-29518-5.2.2.3.1.2-009"]
theorem transfer_cmIdle_triggers_paging
    (st : AmfState) (ueId : String) (ue : UeContext) (req : N1N2MessageTransferReqData)
    (rejectOnHo rejectOnSr : Bool) (retryAfter : Option Nat)
    (hFind : st.findUe ueId = some ue)
    (hAssoc : associatedAccessType ue req = .threeGpp)
    (hIdle : ue.cm3gpp = .cmIdle)
    (hNoErr : checkTransferErrors ue req .threeGpp rejectOnHo rejectOnSr retryAfter = none)
    (hNoSkip : req.delivery.skipInd = false)
    (hNoAsync : ue.asyncCommEnabled = false) :
    let (st', out, act) := decideN1N2Transfer st ueId req rejectOnHo rejectOnSr retryAfter
    out.statusCode = 202 ∧
    out.rspCause? = some .attemptingToReachUe ∧
    act = .pagedUe3gpp (makeN1N2ResourceUri ueId st.nextResourceId) ∧
    st'.nextResourceId = st.nextResourceId + 1 := by
  simp [decideN1N2Transfer, hFind, hAssoc, hIdle, hNoErr, hNoSkip, hNoAsync,
    N1N2TransferOutcome.statusCode, N1N2TransferOutcome.rspCause?]

/-- Case A(a): a CM-IDLE UE with `skipInd = true` returns `200 OK` with
`N1_MSG_NOT_TRANSFERRED` and leaves the AMF state unchanged. -/
theorem transfer_skipInd_cmIdle
    (st : AmfState) (ueId : String) (ue : UeContext) (req : N1N2MessageTransferReqData)
    (rejectOnHo rejectOnSr : Bool) (retryAfter : Option Nat)
    (hFind : st.findUe ueId = some ue)
    (hAssoc : associatedAccessType ue req = .threeGpp)
    (hIdle : ue.cm3gpp = .cmIdle)
    (hNoErr : checkTransferErrors ue req .threeGpp rejectOnHo rejectOnSr retryAfter = none)
    (hSkip : req.delivery.skipInd = true) :
    decideN1N2Transfer st ueId req rejectOnHo rejectOnSr retryAfter =
      (st, .success200 { cause := .n1MsgNotTransferred }, .skippedN1) := by
  simp [decideN1N2Transfer, hFind, hAssoc, hIdle, hNoErr, hSkip]

/-- Case A(b): a CM-IDLE UE with asynchronous communication enabled returns `202 Accepted`
with `WAITING_FOR_ASYNCHRONOUS_TRANSFER`, includes a `Location` header, and does not
initiate paging. -/
@[req "REQ-29518-5.2.2.3.1.2-004" "REQ-29518-5.2.2.3.1.2-008"]
theorem transfer_async_stores_no_paging
    (st : AmfState) (ueId : String) (ue : UeContext) (req : N1N2MessageTransferReqData)
    (rejectOnHo rejectOnSr : Bool) (retryAfter : Option Nat)
    (hFind : st.findUe ueId = some ue)
    (hAssoc : associatedAccessType ue req = .threeGpp)
    (hIdle : ue.cm3gpp = .cmIdle)
    (hNoErr : checkTransferErrors ue req .threeGpp rejectOnHo rejectOnSr retryAfter = none)
    (hNoSkip : req.delivery.skipInd = false)
    (hAsync : ue.asyncCommEnabled = true) :
    let (st', out, act) := decideN1N2Transfer st ueId req rejectOnHo rejectOnSr retryAfter
    out.statusCode = 202 ∧
    out.rspCause? = some .waitingForAsynchronousTransfer ∧
    act = .storedForAsyncTransfer (makeN1N2ResourceUri ueId st.nextResourceId) ∧
    st'.nextResourceId = st.nextResourceId + 1 := by
  simp [decideN1N2Transfer, hFind, hAssoc, hIdle, hNoErr, hNoSkip, hAsync,
    N1N2TransferOutcome.statusCode, N1N2TransferOutcome.rspCause?]

/-- Case B(a): when a UE is CM-IDLE in Non-3GPP but CM-CONNECTED in 3GPP and the request
contains only an N1 NAS SM message, the AMF returns `200 OK` with
`N1_N2_TRANSFER_INITIATED` and sends it via 3GPP access. -/
@[req "REQ-29518-5.2.2.3.1.2-010"]
theorem transfer_cmIdle_non3gpp_n1Only_cmConn3gpp_ok
    (st : AmfState) (ueId : String) (ue : UeContext) (req : N1N2MessageTransferReqData)
    (rejectOnHo rejectOnSr : Bool) (retryAfter : Option Nat)
    (hFind : st.findUe ueId = some ue)
    (hAssoc : associatedAccessType ue req = .nonThreeGpp)
    (h3gpp : ue.cm3gpp = .cmConnected)
    (hNon3gpp : ue.cmNon3gpp = .cmIdle)
    (hNoErr : checkTransferErrors ue req .nonThreeGpp rejectOnHo rejectOnSr retryAfter = none)
    (hN1Only : isN1SmOnly req = true) :
    decideN1N2Transfer st ueId req rejectOnHo rejectOnSr retryAfter =
      (st, .success200 { cause := .n1N2TransferInitiated }, .initiated3gpp) := by
  simp [decideN1N2Transfer, hFind, hAssoc, h3gpp, hNon3gpp, hNoErr, hN1Only]

/-- Case B(b): when a UE is CM-IDLE in Non-3GPP but CM-CONNECTED in 3GPP and N2 info is
present (not N1-SM-only), the AMF issues a NAS Notification via 3GPP and responds with
`202 Accepted` and `ATTEMPTING_TO_REACH_UE`. -/
@[req "REQ-29518-5.2.2.3.1.2-011"]
theorem transfer_cmIdle_non3gpp_cmConn3gpp_nasNotif
    (st : AmfState) (ueId : String) (ue : UeContext) (req : N1N2MessageTransferReqData)
    (rejectOnHo rejectOnSr : Bool) (retryAfter : Option Nat)
    (hFind : st.findUe ueId = some ue)
    (hAssoc : associatedAccessType ue req = .nonThreeGpp)
    (h3gpp : ue.cm3gpp = .cmConnected)
    (hNon3gpp : ue.cmNon3gpp = .cmIdle)
    (hNoErr : checkTransferErrors ue req .nonThreeGpp rejectOnHo rejectOnSr retryAfter = none)
    (hNotN1Only : isN1SmOnly req = false) :
    let (_, out, act) := decideN1N2Transfer st ueId req rejectOnHo rejectOnSr retryAfter
    out.statusCode = 202 ∧
    out.rspCause? = some .attemptingToReachUe ∧
    act = .nasNotif3gpp (makeN1N2ResourceUri ueId st.nextResourceId) := by
  simp [decideN1N2Transfer, hFind, hAssoc, h3gpp, hNon3gpp, hNoErr, hNotN1Only,
    N1N2TransferOutcome.statusCode, N1N2TransferOutcome.rspCause?]

/-- A CM-CONNECTED UE in 3GPP access outside the area of validity of an N2 SM message
receives `200 OK` with `N2_MSG_NOT_TRANSFERRED` and leaves the AMF state unchanged. -/
theorem transfer_cmConnected_outside_validity
    (st : AmfState) (ueId : String) (ue : UeContext) (req : N1N2MessageTransferReqData)
    (rejectOnHo rejectOnSr : Bool) (retryAfter : Option Nat)
    (hFind : st.findUe ueId = some ue)
    (hAssoc : associatedAccessType ue req = .threeGpp)
    (hConn : ue.cm3gpp = .cmConnected)
    (hNoErr : checkTransferErrors ue req .threeGpp rejectOnHo rejectOnSr retryAfter = none)
    (hArea : req.mobility.hasAreaOfValidity = true)
    (hN2 : req.n2InfoContainer.isSome = true)
    (hOut : ue.insideAreaOfValidity = false) :
    decideN1N2Transfer st ueId req rejectOnHo rejectOnSr retryAfter =
      (st, .success200 { cause := .n2MsgNotTransferred }, .skippedN2OutsideValidity) := by
  simp [decideN1N2Transfer, hFind, hAssoc, hConn, hNoErr, hArea, hN2, hOut]

/-- Any rejected `N1N2MessageTransfer` request leaves the AMF state completely unchanged. -/
theorem transfer_rejected_leaves_state_unchanged
    (st st' : AmfState) (ueId : String) (req : N1N2MessageTransferReqData)
    (rejectOnHo rejectOnSr : Bool) (retryAfter : Option Nat)
    (out : N1N2TransferOutcome) (act : N1N2TransferAction)
    (hDec : decideN1N2Transfer st ueId req rejectOnHo rejectOnSr retryAfter = (st', out, act))
    (hRej : out.isRejected = true) :
    st' = st := by
  unfold decideN1N2Transfer at hDec
  cases hFind : st.findUe ueId with
  | none =>
    simp [hFind] at hDec
    exact hDec.1.symm
  | some ue =>
    simp only [hFind] at hDec
    cases hCheck : checkTransferErrors ue req (associatedAccessType ue req)
        rejectOnHo rejectOnSr retryAfter with
    | some err =>
      simp [hCheck] at hDec
      exact hDec.1.symm
    | none =>
      simp only [hCheck] at hDec
      cases hA : associatedAccessType ue req <;>
      cases h3 : ue.cm3gpp <;>
      cases hN : ue.cmNon3gpp <;>
      simp only [hA, h3, hN] at hDec <;>
      repeat (first
        | (split at hDec)
        | (cases hDec; simp [N1N2TransferOutcome.isRejected] at hRej))

/-- Every error returned by `checkTransferErrors` carries a `ProblemDetails` whose `status`
matches the returned error's `expectedStatus` and whose `cause` is present. -/
theorem checkTransferErrors_status_matches_cause
    (ue : UeContext) (req : N1N2MessageTransferReqData)
    (assocAccess : AccessType) (rejectOnHo rejectOnSr : Bool) (retryAfter : Option Nat)
    (err : N1N2MessageTransferError)
    (hErr : checkTransferErrors ue req assocAccess rejectOnHo rejectOnSr retryAfter = some err) :
    ∃ appErr : N1N2AppError,
      err.error.status = some appErr.expectedStatus ∧
      err.error.cause = some appErr.toWireString := by
  have h1 : ∀ e, checkNonAllowedAreaError ue req = some e →
      ∃ a : N1N2AppError, e.error.status = some a.expectedStatus ∧ e.error.cause = some a.toWireString := by
    intro e h; unfold checkNonAllowedAreaError at h; split at h <;> cases h; exact ⟨.ueInNonAllowedArea, rfl, rfl⟩
  have h2 : ∀ e, checkN1LppSupportError ue req = some e →
      ∃ a : N1N2AppError, e.error.status = some a.expectedStatus ∧ e.error.cause = some a.toWireString := by
    intro e h; unfold checkN1LppSupportError at h; split at h <;> cases h; exact ⟨.ueWithoutN1LppSupport, rfl, rfl⟩
  have h3 : ∀ e, checkInvalidSmContextError ue req = some e →
      ∃ a : N1N2AppError, e.error.status = some a.expectedStatus ∧ e.error.cause = some a.toWireString := by
    intro e h; unfold checkInvalidSmContextError at h
    split at h
    · split at h
      · dsimp only at h; split at h <;> cases h; exact ⟨.invalidSmContext, rfl, rfl⟩
      · cases h
    · cases h
  have h4 : ∀ e, checkInvalidPruError ue req = some e →
      ∃ a : N1N2AppError, e.error.status = some a.expectedStatus ∧ e.error.cause = some a.toWireString := by
    intro e h; unfold checkInvalidPruError at h; split at h <;> cases h; exact ⟨.invalidPru, rfl, rfl⟩
  have h5 : ∀ e, checkOngoingRegistrationConflict ue retryAfter = some e →
      ∃ a : N1N2AppError, e.error.status = some a.expectedStatus ∧ e.error.cause = some a.toWireString := by
    intro e h; unfold checkOngoingRegistrationConflict at h; split at h <;> cases h; exact ⟨.temporaryRejectRegistrationOngoing, rfl, rfl⟩
  have h6 : ∀ e, checkOngoingHandoverConflict ue rejectOnHo = some e →
      ∃ a : N1N2AppError, e.error.status = some a.expectedStatus ∧ e.error.cause = some a.toWireString := by
    intro e h; unfold checkOngoingHandoverConflict at h
    split at h
    · split at h <;> cases h; exact ⟨.temporaryRejectHandoverOngoing, rfl, rfl⟩
    · cases h
  have h7 : ∀ e, checkOngoingSrConflict ue req rejectOnSr = some e →
      ∃ a : N1N2AppError, e.error.status = some a.expectedStatus ∧ e.error.cause = some a.toWireString := by
    intro e h; unfold checkOngoingSrConflict at h
    split at h
    · split at h <;> cases h; exact ⟨.temporaryRejectSrOngoing, rfl, rfl⟩
    · cases h
  have h8 : ∀ e, checkCmIdleModifyReleaseConflict ue req assocAccess = some e →
      ∃ a : N1N2AppError, e.error.status = some a.expectedStatus ∧ e.error.cause = some a.toWireString := by
    intro e h; unfold checkCmIdleModifyReleaseConflict at h; split at h <;> cases h; exact ⟨.ueInCmIdleState, rfl, rfl⟩
  have h9 : ∀ e, checkNbIotMaxSessionsConflict ue = some e →
      ∃ a : N1N2AppError, e.error.status = some a.expectedStatus ∧ e.error.cause = some a.toWireString := by
    intro e h; unfold checkNbIotMaxSessionsConflict at h; split at h <;> cases h; exact ⟨.maxActiveSessionsExceeded, rfl, rfl⟩
  have h10 : ∀ e, checkMaxLcsUppConnConflict ue req = some e →
      ∃ a : N1N2AppError, e.error.status = some a.expectedStatus ∧ e.error.cause = some a.toWireString := by
    intro e h; unfold checkMaxLcsUppConnConflict at h
    split at h
    · split at h
      · split at h <;> cases h; exact ⟨.maxLcsUppConnReached, rfl, rfl⟩
      · cases h
    · cases h
  have h11 : ∀ e, checkOngoingPagingConflict ue req assocAccess retryAfter = some e →
      ∃ a : N1N2AppError, e.error.status = some a.expectedStatus ∧ e.error.cause = some a.toWireString := by
    intro e h; unfold checkOngoingPagingConflict at h
    split at h
    · dsimp only at h; split at h <;> cases h; exact ⟨.higherPriorityRequestOngoing, rfl, rfl⟩
    · cases h
  have h12 : ∀ e, checkPagingRestrictionConflict ue assocAccess = some e →
      ∃ a : N1N2AppError, e.error.status = some a.expectedStatus ∧ e.error.cause = some a.toWireString := by
    intro e h; unfold checkPagingRestrictionConflict at h; split at h <;> cases h; exact ⟨.rejectionDueToPagingRestriction, rfl, rfl⟩
  have h13 : ∀ e, checkUeNotReachableError ue req assocAccess = some e →
      ∃ a : N1N2AppError, e.error.status = some a.expectedStatus ∧ e.error.cause = some a.toWireString := by
    intro e h; unfold checkUeNotReachableError at h
    split at h
    · dsimp only at h; split at h <;> cases h <;> exact ⟨.ueNotReachable, rfl, rfl⟩
    · dsimp only at h; split at h <;> cases h <;> exact ⟨.ueNotReachable, rfl, rfl⟩
  have h14 : ∀ e, checkUeNotRespondingError ue retryAfter = some e →
      ∃ a : N1N2AppError, e.error.status = some a.expectedStatus ∧ e.error.cause = some a.toWireString := by
    intro e h; unfold checkUeNotRespondingError at h; split at h <;> cases h; exact ⟨.ueNotResponding, rfl, rfl⟩
  unfold checkTransferErrors at hErr
  have hMem : ∃ x ∈ ([ checkNonAllowedAreaError ue req
                      , checkN1LppSupportError ue req
                      , checkInvalidSmContextError ue req
                      , checkInvalidPruError ue req
                      , checkOngoingRegistrationConflict ue retryAfter
                      , checkOngoingHandoverConflict ue rejectOnHo
                      , checkOngoingSrConflict ue req rejectOnSr
                      , checkCmIdleModifyReleaseConflict ue req assocAccess
                      , checkNbIotMaxSessionsConflict ue
                      , checkMaxLcsUppConnConflict ue req
                      , checkOngoingPagingConflict ue req assocAccess retryAfter
                      , checkPagingRestrictionConflict ue assocAccess
                      , checkUeNotReachableError ue req assocAccess
                      , checkUeNotRespondingError ue retryAfter
                      ] : List (Option N1N2MessageTransferError)), x = some err := by
    have := List.exists_of_findSome?_eq_some hErr
    obtain ⟨x, hx, hid⟩ := this
    exact ⟨x, hx, hid⟩
  obtain ⟨x, hx, hEq⟩ := hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 err hEq
  · exact h2 err hEq
  · exact h3 err hEq
  · exact h4 err hEq
  · exact h5 err hEq
  · exact h6 err hEq
  · exact h7 err hEq
  · exact h8 err hEq
  · exact h9 err hEq
  · exact h10 err hEq
  · exact h11 err hEq
  · exact h12 err hEq
  · exact h13 err hEq
  · exact h14 err hEq

/-- Every HTTP error outcome produced by `decideN1N2Transfer` has HTTP status matching the
`ProblemDetails.status` and the corresponding `N1N2AppError.expectedStatus`. -/
theorem transfer_error_status_matches_cause
    (st st' : AmfState) (ueId : String) (req : N1N2MessageTransferReqData)
    (rejectOnHo rejectOnSr : Bool) (retryAfter : Option Nat)
    (code : Nat) (err : N1N2MessageTransferError) (act : N1N2TransferAction)
    (hDec : decideN1N2Transfer st ueId req rejectOnHo rejectOnSr retryAfter =
      (st', .error code err, act)) :
    ∃ appErr : N1N2AppError,
      code = appErr.expectedStatus ∧
      err.error.status = some appErr.expectedStatus ∧
      err.error.cause = some appErr.toWireString := by
  unfold decideN1N2Transfer at hDec
  cases hFind : st.findUe ueId with
  | none =>
    simp [hFind] at hDec
    obtain ⟨_, ⟨hCode, hErr⟩, _⟩ := hDec
    subst hCode; subst hErr
    exact ⟨.contextNotFound, rfl, rfl, rfl⟩
  | some ue =>
    simp only [hFind] at hDec
    cases hCheck : checkTransferErrors ue req (associatedAccessType ue req)
        rejectOnHo rejectOnSr retryAfter with
    | some e =>
      simp [hCheck] at hDec
      obtain ⟨_, ⟨hCode, hErr⟩, _⟩ := hDec
      subst hCode; subst hErr
      obtain ⟨appErr, hSt, hCause⟩ :=
        checkTransferErrors_status_matches_cause _ _ _ _ _ _ e hCheck
      refine ⟨appErr, ?_, hSt, hCause⟩
      rw [hSt]; rfl
    | none =>
      simp only [hCheck] at hDec
      cases hA : associatedAccessType ue req <;>
      cases h3 : ue.cm3gpp <;>
      cases hN : ue.cmNon3gpp <;>
      simp only [hA, h3, hN] at hDec <;>
      repeat (first | split at hDec | cases hDec)

/-- Every `N1N2MessageTransfer` response status code is listed in `n1n2TransferAllowedStatuses`. -/
theorem transfer_status_allowed
    (st st' : AmfState) (ueId : String) (req : N1N2MessageTransferReqData)
    (rejectOnHo rejectOnSr : Bool) (retryAfter : Option Nat)
    (out : N1N2TransferOutcome) (act : N1N2TransferAction)
    (hDec : decideN1N2Transfer st ueId req rejectOnHo rejectOnSr retryAfter = (st', out, act)) :
    n1n2TransferAllowedStatuses.contains out.statusCode = true := by
  cases out with
  | success200 _ => rfl
  | accepted202 _ => rfl
  | redirect _ _ _ =>
    unfold decideN1N2Transfer at hDec
    cases hFind : st.findUe ueId with
    | none => simp [hFind] at hDec
    | some ue =>
      simp only [hFind] at hDec
      cases hCheck : checkTransferErrors ue req (associatedAccessType ue req)
          rejectOnHo rejectOnSr retryAfter with
      | some e => simp [hCheck] at hDec
      | none =>
        simp only [hCheck] at hDec
        cases hA : associatedAccessType ue req <;>
        cases h3 : ue.cm3gpp <;>
        cases hN : ue.cmNon3gpp <;>
        simp only [hA, h3, hN] at hDec <;>
        repeat (first | split at hDec | cases hDec)
  | error code err =>
    obtain ⟨appErr, hCode, _, _⟩ :=
      transfer_error_status_matches_cause st st' ueId req rejectOnHo rejectOnSr retryAfter code err act hDec
    simp only [N1N2TransferOutcome.statusCode, hCode]
    cases appErr <;> decide

/-- A rejected `N1N2MessageSubscribe` request leaves the AMF state unchanged and returns
matching HTTP status and `ProblemDetails.status`. -/
theorem subscribe_rejected_leaves_state_unchanged
    (st st' : AmfState) (ueId : String) (req : N1N2SubscribeReqData) (apiRoot : String)
    (code : Nat) (p : ProblemDetails)
    (hDec : decideN1N2Subscribe st ueId req apiRoot = (st', .error code p)) :
    st' = st ∧ p.status = some code := by
  unfold decideN1N2Subscribe at hDec
  split at hDec
  · cases hDec; exact ⟨rfl, rfl⟩
  · split at hDec
    · cases hDec; exact ⟨rfl, rfl⟩
    · cases hDec

/-- An accepted `N1N2MessageSubscribe` request returns `201 Created`, appends the new
subscription to `st'.subscriptions`, increments `nextSubId`, and provides a `Location` URI. -/
theorem subscribe_creates_subscription
    (st : AmfState) (ueId : String) (ue : UeContext) (req : N1N2SubscribeReqData) (apiRoot : String)
    (hFind : st.findUe ueId = some ue)
    (hValid : isValidSubscribeReq req = true) :
    let (st', out) := decideN1N2Subscribe st ueId req apiRoot
    out = .created201 (makeSubscriptionUri apiRoot ueId st.nextSubId) st.nextSubId ∧
    st'.nextSubId = st.nextSubId + 1 ∧
    st'.subscriptions.any (fun s =>
      s.subscriptionId == st.nextSubId && s.ueContextId == ueId) = true := by
  simp [decideN1N2Subscribe, hFind, hValid]

/-- A successful `N1N2MessageUnSubscribe` removes the targeted subscription from `st'.subscriptions`
and returns `204 No Content`. -/
theorem unsubscribe_removes_subscription
    (st st' : AmfState) (req : N1N2UnsubscribeReq)
    (hDec : decideN1N2Unsubscribe st req = (st', .deleted204)) :
    st'.subscriptions.any (fun s =>
      s.subscriptionId == req.subscriptionId && s.ueContextId == req.ueContextId) = false := by
  unfold decideN1N2Unsubscribe at hDec
  dsimp only at hDec
  split at hDec
  · cases hDec
  · cases hDec
    simp only [List.any_filter, List.any_eq_false]
    intro x _ hne
    simp at hne
    rcases hne with ⟨h1 | h1, h2, h3⟩ <;> contradiction

/-- Unsubscribing a missing subscription returns `404 Not Found` with
`SUBSCRIPTION_NOT_FOUND` and leaves the AMF state unchanged. -/
theorem unsubscribe_missing_returns_404_unchanged
    (st : AmfState) (req : N1N2UnsubscribeReq)
    (hMissing : st.subscriptions.any (fun s =>
      s.subscriptionId == req.subscriptionId && s.ueContextId == req.ueContextId) = false) :
    decideN1N2Unsubscribe st req =
      (st, .error 404 (makeProblemDetails .subscriptionNotFound)) := by
  simp [decideN1N2Unsubscribe, hMissing]

/-- Whenever `buildFailureNotif` emits a notification, its `n1n2MsgDataUri` is non-empty
(falling back to `dummyN1N2Uri` when no earlier `Location` URI exists). -/
theorem failureNotif_always_has_uri
    (notifUri earlierLocation : Option String) (trigger : FailureTrigger)
    (extBufSupport : Bool) (retryAfter maxWaitingTime : Option Nat)
    (uri : String) (notif : N1N2TransferFailureNotif)
    (h : buildFailureNotif notifUri earlierLocation trigger extBufSupport retryAfter maxWaitingTime =
      some (uri, notif)) :
    notif.n1n2MsgDataUri.isEmpty = false := by
  unfold buildFailureNotif at h
  cases notifUri with
  | none => contradiction
  | some u =>
    cases earlierLocation with
    | none =>
      cases h
      simp [dummyN1N2Uri]
    | some loc =>
      dsimp only at h
      split at h
      · cases h; simp [dummyN1N2Uri]
      · rename_i hne
        cases h
        exact Bool.eq_false_iff.mpr hne

/-- Without a consumer notification URI, `buildFailureNotif` emits no notification. -/
theorem failureNotif_no_uri_returns_none
    (earlierLocation : Option String) (trigger : FailureTrigger)
    (extBufSupport : Bool) (retryAfter maxWaitingTime : Option Nat) :
    buildFailureNotif none earlierLocation trigger extBufSupport retryAfter maxWaitingTime = none := rfl

/-- On handover completion for an existing UE, `handleSourceAmfHoNotify` returns `200 OK` with
buffered secondary RAT usage data if non-empty, otherwise `204 No Content`. -/
theorem sourceAmfHoNotify_status_matches_secRat
    (st : AmfState) (ueId : String) (ue : UeContext)
    (core : N2HandoverCoreFields) (extra : N2HandoverExtraFields) (startTimer : Bool)
    (hFind : st.findUe ueId = some ue) :
    (handleSourceAmfHoNotify st ueId core extra startTimer).2.statusCode =
      if ue.bufferedSecRatUsage.isEmpty then 204 else 200 := by
  unfold handleSourceAmfHoNotify handleSourceAmfHoNotifyCore
  simp only [hFind]
  split <;> simp [N2InfoNotifyOutcome.statusCode, *]

end FiveGLean.TS29518.N1N2
