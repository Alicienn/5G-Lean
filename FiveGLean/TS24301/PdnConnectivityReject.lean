/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.PdnConnectivity

/-!
# TS 24.301 clauses 6.5.1.4.1 to 6.5.1.4.3: UE requested PDN connectivity not accepted

Computable model of the PDN CONNECTIVITY REJECT: the network content (6.5.1.4.1), the handling of
ESM cause #26 with timer T3396 (6.5.1.4.2) and of the other ESM causes with the back-off timer and
the Re-attempt indicator (6.5.1.4.3). The effect of a reject on the UE is stated by the timers that
it stops and starts, and by the messages that it forbids or allows, with their APN, their PLMNs
and the events that lift a prohibition. Every `@[req]` declaration cites at most four
requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Pdn

open FiveGLean.Spec

/-- Presence and value class of the Back-off timer value IE. -/
inductive BackoffIe where
  | absent | zero | deactivated | value
  deriving DecidableEq, Repr

/-- Until when new requests are blocked. -/
inductive BlockEnd where
  | none
  | timerExpiryOrSwitchOffOrUsim
  | switchOffOrUsim
  deriving DecidableEq, Repr

/-- Effect of a reject on the UE (bearer resource procedures of clause 6.5.4). -/
structure Decision where
  startsTimer : Bool := false
  randomValue : Bool := false
  blockEnd : BlockEnd := .none
  mayResend : Bool := false
  proceedsAsAttachAbnormalD : Bool := false
  deriving DecidableEq, Repr

/-- ESM causes that have their own rules besides the general back-off handling. -/
def specialCauses : List Nat := [26, 28, 50, 51, 54, 57, 58, 61, 65, 66]

/-- ESM causes for which the network sends a Re-attempt indicator without a timer. -/
def ipTypeCauses : List Nat := [50, 51, 57, 58, 61]

/-- Re-attempt indicator IE content. -/
structure ReattemptIndicator where
  equivalentPlmnAllowed : Bool
  otherRatAllowed : Bool
  deriving DecidableEq, Repr

/-- The PDN CONNECTIVITY REQUEST that was rejected. -/
structure Sent where
  requestType : RequestType
  pdnType : PdnType
  apn : Option String
  withAttach : Bool
  lowPriority : LowPriority := .notConfiguredForNasLowPriority
  deriving DecidableEq, Repr

/-- The PDN CONNECTIVITY REJECT, with the protection of the ATTACH REJECT that carries it. -/
structure Received where
  cause : Nat
  backoff : BackoffIe
  /-- The value of the Back-off timer value IE, when it is neither zero nor deactivated. -/
  timerValue : Nat := 0
  reattempt : Option ReattemptIndicator := none
  integrityProtected : Bool := false
  deriving DecidableEq, Repr

/-- The APN that a timer or a prohibition is about. -/
inductive ApnScope where
  | apn (name : String)
  | noApn
  deriving DecidableEq, Repr

/-- The corresponding APN, or "no APN" for a request without APN whose request type is not an
emergency one. -/
def apnScope (q : Sent) : Option ApnScope :=
  match q.apn with
  | some a => some (.apn a)
  | none => if forEmergency q.requestType then none else some .noApn

/-- Messages that a prohibition or a permission is about. -/
inductive RejectedMessage where
  | pdnConnectivityRequest
  /-- BEARER RESOURCE MODIFICATION REQUEST, except those of clause 6.5.4.1. -/
  | bearerResourceModificationRequest
  | bearerResourceAllocationRequest
  /-- An attach procedure together with a PDN CONNECTIVITY REQUEST. -/
  | attachProcedure
  deriving DecidableEq, Repr

/-- Events that lift a prohibition. -/
inductive Lift where
  | timerExpires | timerStopped | allTimersExpire | switchOff | usimRemoved
  /-- ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST for the APN. -/
  | activateDefaultBearer
  | activateDedicatedBearer
  | modifyBearer
  /-- DEACTIVATE EPS BEARER CONTEXT REQUEST with #39 for a default bearer of the APN. -/
  | reactivationRequested
  deriving DecidableEq, Repr

/-- What the UE does not send. -/
structure Prohibition where
  messages : List RejectedMessage
  scope : ApnScope
  lifts : List Lift
  /-- The PLMNs in which the messages are not sent; empty when the text names none. -/
  plmns : List Nat := []
  deriving DecidableEq, Repr

/-- The value with which a timer is started. -/
inductive StartValue where
  | fromIe (value : Nat)
  /-- Random value from the default range of TS 24.008 table 11.2.3. -/
  | randomDefault
  | minutes (value : Nat)
  deriving DecidableEq, Repr

/-- A started T3396 or back-off timer. -/
structure StartedTimer where
  scope : ApnScope
  value : StartValue
  plmns : List Nat := []
  deriving DecidableEq, Repr

/-! ## 6.5.1.4.1 Content and handling of the PDN CONNECTIVITY REJECT -/

/-- The PDN CONNECTIVITY REJECT message of the MME. -/
structure PdnReject where
  pti : Nat
  esmCause : Nat
  backoffTimerValue : Option BackoffIe
  deriving DecidableEq, Repr

/-- Connectivity that cannot be accepted is rejected with the PTI of the request and the cause;
the message may carry a Back-off timer value IE. -/
@[req "REQ-24301-6.5.1.4.1-001" "REQ-24301-6.5.1.4.1-002" "REQ-24301-6.5.1.4.1-003"]
def mmeAnswersUnacceptable (canAccept : Bool) (ptiOfRequest cause : Nat)
    (chosenBackoff : Option BackoffIe) : Option PdnReject :=
  if canAccept then none
  else some { pti := ptiOfRequest, esmCause := cause, backoffTimerValue := chosenBackoff }

/-- No back-off timer for cause #26 on a high priority access (AC11 to 15) connection or for an
emergency request. -/
@[req "REQ-24301-6.5.1.4.1-004"]
def mayIncludeBackoffFor26 (cause : Nat) (highPriorityAccess emergencyRequest : Bool) : Bool :=
  !(cause == 26 && (highPriorityAccess || emergencyRequest))

/-- The same rule for the other causes (no back-off timer on a high priority access connection). -/
@[req "REQ-24301-6.5.1.4.1-005"]
def mayIncludeBackoffOther (cause : Nat) (highPriorityAccess : Bool) : Bool :=
  !(!specialCauses.contains cause && highPriorityAccess)

/-- The Re-attempt indicator may accompany a back-off timer for causes other than those listed. -/
@[req "REQ-24301-6.5.1.4.1-006"]
def mayIncludeReattempt (cause : Nat) (backoffIncluded : Bool) : Bool :=
  backoffIncluded && ![26, 50, 51, 57, 58, 61, 65].contains cause

/-- What the Re-attempt indicator states. -/
inductive ReattemptTopic where
  /-- Attempts for the same APN in this PLMN in A/Gb, Iu or N1 mode. -/
  | otherSystemsSameApnThisPlmn
  /-- Another attempt in A/Gb, Iu, S1 or N1 mode in an equivalent PLMN. -/
  | equivalentPlmnAnyMode
  /-- A PDN connectivity procedure in an equivalent PLMN in S1 mode, same APN and PDN type. -/
  | equivalentPlmnS1SamePdnType
  /-- A PDN connectivity procedure in an equivalent PLMN in S1 mode for the same APN. -/
  | equivalentPlmnS1
  deriving DecidableEq, Repr

/-- With a Back-off timer value IE, the two things that the Re-attempt indicator may state. -/
@[req "REQ-24301-6.5.1.4.1-007" "REQ-24301-6.5.1.4.1-008"]
def reattemptTopicsWithBackoff (cause : Nat) (backoffIncluded : Bool) : List ReattemptTopic :=
  if backoffIncluded && ![26, 50, 51, 57, 58, 61, 65].contains cause then
    [.otherSystemsSameApnThisPlmn, .equivalentPlmnAnyMode]
  else []

/-- Without a Back-off timer value IE, for the IP type causes and for #66. -/
@[req "REQ-24301-6.5.1.4.1-009" "REQ-24301-6.5.1.4.1-010"]
def reattemptTopicsWithoutBackoff (cause : Nat) (backoffIncluded : Bool) : List ReattemptTopic :=
  if backoffIncluded then []
  else if [50, 51, 57, 58, 61].contains cause then [.equivalentPlmnS1SamePdnType]
  else if cause == 66 then [.equivalentPlmnS1]
  else []

/-- On receipt of the reject for its PTI the UE stops T3482 and enters PROCEDURE TRANSACTION
INACTIVE. -/
@[req "REQ-24301-6.5.1.4.1-011"]
def onRejectReceived (receivedPti : Nat) (t : Transaction) : Transaction :=
  if t.ptiAssigned && receivedPti == t.pti then
    { t with t3482Running := false, state := .inactive }
  else t

/-- A reject caused by "ESM failure" (EMM cause #19) lets the UE try another APN. -/
@[req "REQ-24301-6.5.1.4.1-012"]
def mayChangeApn (emmCause : Option Nat) : Bool := emmCause == some 19

/-- A rejected stand-alone emergency request: the UE may inform the upper layers, or detach
locally and attempt an emergency attach. -/
@[req "REQ-24301-6.5.1.4.1-013" "REQ-24301-6.5.1.4.1-014"]
def optionsAfterEmergencyReject (q : Sent) (rejectReceived : Bool) : List EmergencyFallback :=
  if rejectReceived && !q.withAttach && forEmergency q.requestType then
    [.informUpperLayers, .detachLocallyAndAttachForEmergency]
  else []

/-- An Ethernet request rejected with #58 may be attempted again with the non-IP PDN type. -/
@[req "REQ-24301-6.5.1.4.1-015"]
def retryPdnTypeAfterReject (q : Sent) (cause : Nat) : Option PdnType :=
  if q.pdnType == .ethernet && cause == 58 then some .nonIp else none

/-- After the UAS services not allowed indication without a CAA-level UAV ID having been given, a
new request for UAS services needs the ID. -/
@[req "REQ-24301-6.5.1.4.1-016"]
def maySendUasRequest (notAllowedIndication uavIdProvided newRequestForUas
    newRequestCarriesUavId : Bool) : Bool :=
  !(notAllowedIndication && !uavIdProvided && newRequestForUas && !newRequestCarriesUavId)

/-! ## 6.5.1.4.2 ESM cause #26 and timer T3396 -/

/-- With cause #26 and a back-off timer the Re-attempt indicator is ignored. -/
@[req "REQ-24301-6.5.1.4.2-001"]
def ignoresReattemptFor26 (cause : Nat) (backoffIncluded : Bool) : Bool := cause == 26 && backoffIncluded

/-- Cause #26 with a Back-off timer value IE, stand-alone request: the action depends on the
timer value. -/
@[req "REQ-24301-6.5.1.4.2-002"]
def standaloneT3396Branch (q : Sent) (r : Received) : Option BackoffIe :=
  if !q.withAttach && r.cause == 26 && r.backoff != .absent then some r.backoff else none

/-- A nonzero value stops the running T3396 of the APN, or of "no APN". -/
@[req "REQ-24301-6.5.1.4.2-003" "REQ-24301-6.5.1.4.2-004"]
def standaloneT3396ToStop (q : Sent) (r : Received) : Option ApnScope :=
  if !q.withAttach && r.cause == 26 && r.backoff == .value then
    match q.apn with
    | some a => some (.apn a)
    | none => if forEmergency q.requestType then none else some .noApn
  else none

/-- T3396 is then started with the value of the IE. -/
@[req "REQ-24301-6.5.1.4.2-005"]
def standaloneT3396Start (q : Sent) (r : Received) : Option StartedTimer :=
  if !q.withAttach && r.cause == 26 && r.backoff == .value then
    (apnScope q).map fun sc => { scope := sc, value := .fromIe r.timerValue }
  else none

/-- While T3396 runs, no request for the same APN, or without APN. -/
@[req "REQ-24301-6.5.1.4.2-006" "REQ-24301-6.5.1.4.2-007"]
def standaloneT3396Prohibition (q : Sent) (r : Received) : Option Prohibition :=
  if !q.withAttach && r.cause == 26 && r.backoff == .value then
    (apnScope q).map fun sc =>
      { messages := [.pdnConnectivityRequest, .bearerResourceModificationRequest,
          .bearerResourceAllocationRequest], scope := sc
        lifts := [.timerExpires, .timerStopped] }
  else none

/-- A deactivated timer: no such request until switch off, USIM removal or a network initiated
activation, modification or reactivation request for the APN. -/
@[req "REQ-24301-6.5.1.4.2-009" "REQ-24301-6.5.1.4.2-010"]
def standaloneT3396Deactivated (q : Sent) (r : Received) : Option Prohibition :=
  if !q.withAttach && r.cause == 26 && r.backoff == .deactivated then
    (apnScope q).map fun sc =>
      { messages := [.pdnConnectivityRequest, .bearerResourceModificationRequest,
          .bearerResourceAllocationRequest], scope := sc
        lifts := [.switchOff, .usimRemoved, .activateDefaultBearer, .activateDedicatedBearer,
          .modifyBearer, .reactivationRequested] }
  else none

/-- The effect of a zero value on a stand-alone request. -/
structure ZeroValueEffect where
  stopsT3396Of : ApnScope
  maySend : List RejectedMessage
  deriving DecidableEq, Repr

/-- A zero value stops T3396 of the APN, or of "no APN", and the UE may send again. -/
@[req "REQ-24301-6.5.1.4.2-011" "REQ-24301-6.5.1.4.2-012"]
def standaloneT3396Zero (q : Sent) (r : Received) : Option ZeroValueEffect :=
  if !q.withAttach && r.cause == 26 && r.backoff == .zero then
    (apnScope q).map fun sc =>
      { stopsT3396Of := sc
        maySend := [.pdnConnectivityRequest, .bearerResourceModificationRequest,
          .bearerResourceAllocationRequest] }
  else none

/-- Request with the ATTACH REQUEST, unprotected ATTACH REJECT: the T3396 to stop. -/
@[req "REQ-24301-6.5.1.4.2-014" "REQ-24301-6.5.1.4.2-015"]
def unprotectedAttachT3396ToStop (q : Sent) (r : Received) : Option ApnScope :=
  if q.withAttach && r.cause == 26 && r.backoff != .absent && !r.integrityProtected then
    match q.apn with
    | some a => some (.apn a)
    | none => if forEmergency q.requestType then none else some .noApn
  else none

/-- Unprotected ATTACH REJECT: T3396 starts with a random value from the default range. -/
@[req "REQ-24301-6.5.1.4.2-016"]
def unprotectedAttachT3396Start (q : Sent) (r : Received) : Option StartedTimer :=
  if q.withAttach && r.cause == 26 && r.backoff != .absent && !r.integrityProtected then
    (apnScope q).map fun sc => { scope := sc, value := .randomDefault }
  else none

/-- Unprotected ATTACH REJECT: no attach and no request for the same APN, or without APN. -/
@[req "REQ-24301-6.5.1.4.2-017" "REQ-24301-6.5.1.4.2-018"]
def unprotectedAttachT3396Prohibition (q : Sent) (r : Received) : Option Prohibition :=
  if q.withAttach && r.cause == 26 && r.backoff != .absent && !r.integrityProtected then
    (apnScope q).map fun sc =>
      { messages := [.attachProcedure, .pdnConnectivityRequest], scope := sc
        lifts := if sc == .noApn then [.timerExpires] else [.timerExpires, .timerStopped] }
  else none

/-- Protected ATTACH REJECT with a nonzero value: the T3396 to stop. -/
@[req "REQ-24301-6.5.1.4.2-021" "REQ-24301-6.5.1.4.2-022"]
def protectedAttachT3396ToStop (q : Sent) (r : Received) : Option ApnScope :=
  if q.withAttach && r.cause == 26 && r.backoff == .value && r.integrityProtected then
    match q.apn with
    | some a => some (.apn a)
    | none => if forEmergency q.requestType then none else some .noApn
  else none

/-- Protected ATTACH REJECT with a nonzero value: T3396 starts with the value of the IE. -/
@[req "REQ-24301-6.5.1.4.2-023"]
def protectedAttachT3396Start (q : Sent) (r : Received) : Option StartedTimer :=
  if q.withAttach && r.cause == 26 && r.backoff == .value && r.integrityProtected then
    (apnScope q).map fun sc => { scope := sc, value := .fromIe r.timerValue }
  else none

/-- Protected ATTACH REJECT with a nonzero value: no attach and no request while T3396 runs. -/
@[req "REQ-24301-6.5.1.4.2-024" "REQ-24301-6.5.1.4.2-025"]
def protectedAttachT3396Prohibition (q : Sent) (r : Received) : Option Prohibition :=
  if q.withAttach && r.cause == 26 && r.backoff == .value && r.integrityProtected then
    (apnScope q).map fun sc =>
      { messages := [.attachProcedure, .pdnConnectivityRequest], scope := sc
        lifts := if sc == .noApn then [.timerExpires] else [.timerExpires, .timerStopped] }
  else none

/-- Protected ATTACH REJECT with a deactivated timer. -/
@[req "REQ-24301-6.5.1.4.2-027" "REQ-24301-6.5.1.4.2-028"]
def protectedAttachT3396Deactivated (q : Sent) (r : Received) : Option Prohibition :=
  if q.withAttach && r.cause == 26 && r.backoff == .deactivated && r.integrityProtected then
    (apnScope q).map fun sc =>
      { messages := [.attachProcedure, .pdnConnectivityRequest], scope := sc
        lifts := [.switchOff, .usimRemoved, .activateDefaultBearer] }
  else none

/-- Protected ATTACH REJECT with a zero value: clause 5.5.1.2.6 item d. -/
@[req "REQ-24301-6.5.1.4.2-029"]
def protectedAttachT3396Zero (q : Sent) (r : Received) : Bool :=
  q.withAttach && r.cause == 26 && r.backoff == .zero && r.integrityProtected

/-- Changes on which a running or deactivated timer may or may not be stopped. -/
inductive TimerEvent where
  | plmnChange | interSystemChange | switchOff | usimRemoval
  deriving DecidableEq, Repr

/-- Neither T3396 nor any other back-off timer is stopped on a PLMN or inter-system change. -/
@[req "REQ-24301-6.5.1.4.2-008" "REQ-24301-6.5.1.4.2-019" "REQ-24301-6.5.1.4.2-026"
  "REQ-24301-6.5.1.4.3-025"]
def mayStopBackoffTimerOn (e : TimerEvent) : Bool :=
  e != .plmnChange && e != .interSystemChange

/-- Cause #26 without Back-off timer value IE, stand-alone request: the UE may send again for the
same APN, as in clause 6.3.5. -/
@[req "REQ-24301-6.5.1.4.2-030"]
def maySendAfter26WithoutTimer (q : Sent) (r : Received) : List RejectedMessage :=
  if r.cause == 26 && r.backoff == .absent && !q.withAttach then
    [.pdnConnectivityRequest, .bearerResourceModificationRequest,
      .bearerResourceAllocationRequest]
  else []

/-- Remaining time of T3396 after switch off: t1 - t when t1 > t, t1 when t is unknown. -/
@[req "REQ-24301-6.5.1.4.2-031" "REQ-24301-6.5.1.4.2-033" "REQ-24301-6.5.1.4.2-034"]
def t3396AfterSwitchOn (t1 : Nat) (elapsed : Option Nat) (sameUsim : Bool) : Option Nat :=
  if !sameUsim then none
  else match elapsed with
    | none => some t1
    | some t => if t1 > t then some (t1 - t) else none

/-- After a restart at switch on, a UE configured for dual priority handles the requests as in
clause 6.5.5 when the timer came from a rejected low priority request: for an APN, or without APN
with the ATTACH REQUEST. -/
@[req "REQ-24301-6.5.1.4.2-035" "REQ-24301-6.5.1.4.2-036"]
def dualPriorityAfterRestart (dualPriority restarted : Bool) (q : Sent) (r : Received) : Bool :=
  dualPriority && restarted && q.lowPriority == .configuredForNasLowPriority &&
    r.backoff == .value && (q.apn.isSome || q.withAttach)

/-! ## 6.5.1.4.3 Other ESM causes -/

/-- General causes: applies when the cause has no rule of its own and a back-off timer is present. -/
@[req "REQ-24301-6.5.1.4.3-001"]
def generalBackoffApplies (cause : Nat) (ie : BackoffIe) : Bool :=
  !specialCauses.contains cause && ie != .absent

/-- Another cause with a Back-off timer value IE, stand-alone request: the action depends on the
timer value. -/
@[req "REQ-24301-6.5.1.4.3-002"]
def standaloneBackoffBranch (q : Sent) (r : Received) : Option BackoffIe :=
  if !q.withAttach && generalBackoffApplies r.cause r.backoff then some r.backoff else none

/-- A nonzero value starts the back-off timer for the PLMN and APN combination. -/
@[req "REQ-24301-6.5.1.4.3-003"]
def standaloneBackoffStart (plmn : Nat) (q : Sent) (r : Received) : Option StartedTimer :=
  if !q.withAttach && generalBackoffApplies r.cause r.backoff && r.backoff == .value then
    (apnScope q).map fun sc => { scope := sc, value := .fromIe r.timerValue, plmns := [plmn] }
  else none

/-- A nonzero value: no request in the PLMN for the same APN, or without APN. -/
@[req "REQ-24301-6.5.1.4.3-004" "REQ-24301-6.5.1.4.3-005"]
def standaloneBackoffProhibition (plmn : Nat) (q : Sent) (r : Received) : Option Prohibition :=
  if !q.withAttach && generalBackoffApplies r.cause r.backoff && r.backoff == .value then
    (apnScope q).map fun sc =>
      { messages := [.pdnConnectivityRequest], scope := sc
        lifts := [.timerExpires, .switchOff, .usimRemoved], plmns := [plmn] }
  else none

/-- A deactivated timer: no such request until switch off or USIM removal. -/
@[req "REQ-24301-6.5.1.4.3-006" "REQ-24301-6.5.1.4.3-007"]
def standaloneBackoffDeactivated (plmn : Nat) (q : Sent) (r : Received) : Option Prohibition :=
  if !q.withAttach && generalBackoffApplies r.cause r.backoff && r.backoff == .deactivated then
    (apnScope q).map fun sc =>
      { messages := [.pdnConnectivityRequest], scope := sc
        lifts := [.switchOff, .usimRemoved], plmns := [plmn] }
  else none

/-- A zero value: the UE may send a request in the PLMN for the same APN, or without APN. -/
@[req "REQ-24301-6.5.1.4.3-008" "REQ-24301-6.5.1.4.3-009"]
def standaloneBackoffZero (q : Sent) (r : Received) : List ApnScope :=
  if !q.withAttach && generalBackoffApplies r.cause r.backoff && r.backoff == .zero then
    (q.apn.map fun a => ApnScope.apn a).toList ++ [.noApn]
  else []

/-- Unprotected ATTACH REJECT: the back-off timer starts with a random value. -/
@[req "REQ-24301-6.5.1.4.3-011"]
def unprotectedAttachBackoffStart (plmn : Nat) (q : Sent) (r : Received) : Option StartedTimer :=
  if q.withAttach && generalBackoffApplies r.cause r.backoff && !r.integrityProtected then
    (apnScope q).map fun sc => { scope := sc, value := .randomDefault, plmns := [plmn] }
  else none

/-- Unprotected ATTACH REJECT: no attach and no request in the PLMN with the same APN, or without
APN. -/
@[req "REQ-24301-6.5.1.4.3-012" "REQ-24301-6.5.1.4.3-013"]
def unprotectedAttachBackoffProhibition (plmn : Nat) (q : Sent) (r : Received) :
    Option Prohibition :=
  if q.withAttach && generalBackoffApplies r.cause r.backoff && !r.integrityProtected then
    (apnScope q).map fun sc =>
      { messages := [.attachProcedure, .pdnConnectivityRequest], scope := sc
        lifts := [.timerExpires, .switchOff, .usimRemoved], plmns := [plmn] }
  else none

/-- Protected ATTACH REJECT with a nonzero value: the back-off timer starts with it. -/
@[req "REQ-24301-6.5.1.4.3-015"]
def protectedAttachBackoffStart (plmn : Nat) (q : Sent) (r : Received) : Option StartedTimer :=
  if q.withAttach && generalBackoffApplies r.cause r.backoff && r.integrityProtected &&
      r.backoff == .value then
    (apnScope q).map fun sc => { scope := sc, value := .fromIe r.timerValue, plmns := [plmn] }
  else none

/-- Protected ATTACH REJECT with a nonzero value: no attach and no request with the same APN. -/
@[req "REQ-24301-6.5.1.4.3-016"]
def protectedAttachBackoffProhibition (plmn : Nat) (q : Sent) (r : Received) :
    Option Prohibition :=
  if q.withAttach && generalBackoffApplies r.cause r.backoff && r.integrityProtected &&
      r.backoff == .value then
    (apnScope q).map fun sc =>
      { messages := [.attachProcedure, .pdnConnectivityRequest], scope := sc
        lifts := [.timerExpires, .switchOff, .usimRemoved], plmns := [plmn] }
  else none

/-- Protected ATTACH REJECT with a deactivated timer. -/
@[req "REQ-24301-6.5.1.4.3-018"]
def protectedAttachBackoffDeactivated (plmn : Nat) (q : Sent) (r : Received) :
    Option Prohibition :=
  if q.withAttach && generalBackoffApplies r.cause r.backoff && r.integrityProtected &&
      r.backoff == .deactivated then
    (apnScope q).map fun sc =>
      { messages := [.attachProcedure, .pdnConnectivityRequest], scope := sc
        lifts := [.switchOff, .usimRemoved], plmns := [plmn] }
  else none

/-- Protected ATTACH REJECT with a zero value: clause 5.5.1.2.6 item d. -/
@[req "REQ-24301-6.5.1.4.3-020"]
def protectedAttachBackoffZero (q : Sent) (r : Received) : Bool :=
  q.withAttach && generalBackoffApplies r.cause r.backoff && r.integrityProtected &&
    r.backoff == .zero

/-- Another cause without Back-off timer value IE, stand-alone request: the Re-attempt indicator
is ignored. -/
@[req "REQ-24301-6.5.1.4.3-021"]
def ignoresReattemptStandalone (q : Sent) (r : Received) : Bool :=
  r.cause != 26 && r.backoff == .absent && !q.withAttach

/-- For #8, #27, #32 and #33 the back-off timer then runs with SM_RetryWaitTime in the HPLMN or an
EHPLMN, and with 12 minutes otherwise. -/
@[req "REQ-24301-6.5.1.4.3-022" "REQ-24301-6.5.1.4.3-023" "REQ-24301-6.5.1.4.3-024"]
def subscriptionCauseBackoff (plmn : Nat) (inHomeOrEhplmn : Bool) (retryWaitMinutes : Option Nat)
    (q : Sent) (r : Received) : Option StartedTimer :=
  if !q.withAttach && r.backoff == .absent && [8, 27, 32, 33].contains r.cause then
    let minutes := if inHomeOrEhplmn then retryWaitMinutes.getD 12 else 12
    (apnScope q).map fun sc => { scope := sc, value := .minutes minutes, plmns := [plmn] }
  else none

/-- Without Back-off timer value IE and with the ATTACH REQUEST: the Re-attempt indicator is
ignored and the UE proceeds as in clause 5.5.1.2.6 item d. -/
structure AttachWithoutBackoff where
  ignoresReattemptIndicator : Bool
  proceedsAsAttachAbnormalD : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-6.5.1.4.3-026"]
def attachWithoutBackoffIe (q : Sent) (r : Received) : Option AttachWithoutBackoff :=
  if q.withAttach && r.backoff == .absent && r.cause != 26 then
    some { ignoresReattemptIndicator := true, proceedsAsAttachAbnormalD := true }
  else none

/-- Implementation option for #8, #27, #32 and #33 without Re-attempt indicator: refrain from an
automatic request for the same APN and PDN type, or without APN with the ATTACH REQUEST, in an
equivalent PLMN. -/
@[req "REQ-24301-6.5.1.4.3-028"]
def mayRefrainAfterSubscriptionCause (timerStartedOrDeactivated newPlmnEquivalent : Bool)
    (q : Sent) (r : Received) (next : Sent) : Bool :=
  timerStartedOrDeactivated && [8, 27, 32, 33].contains r.cause && r.reattempt == none &&
    newPlmnEquivalent && next.apn == q.apn && next.pdnType == q.pdnType &&
    (q.apn.isSome || next.withAttach)

/-- Without a Re-attempt indicator, or ignoring it: in the HPLMN or an EHPLMN the configured
SM_RetryAtRATChange value decides about the other systems. -/
@[req "REQ-24301-6.5.1.4.3-029"]
def retryAtRatChange (timerStartedOrDeactivated indicatorIgnored inHomeOrEhplmn : Bool)
    (configured : Option Bool) (r : Received) : Option Bool :=
  if timerStartedOrDeactivated && (r.reattempt == none || indicatorIgnored) && inHomeOrEhplmn then
    configured
  else none

/-- A back-off timer of an equivalent PLMN. -/
structure EquivalentPlmnTimer where
  plmn : Nat
  scope : ApnScope
  /-- The value with which it is started; `none` when it is deactivated. -/
  started : Option Nat
  /-- Only for S1 mode; otherwise for A/Gb, Iu, S1 and N1 mode. -/
  s1ModeOnly : Bool
  deriving DecidableEq, Repr

/-- The indicator forbids equivalent PLMNs: each combination of an equivalent PLMN and the APN
gets a started or deactivated timer, for S1 mode only when the other systems are allowed. -/
@[req "REQ-24301-6.5.1.4.3-030" "REQ-24301-6.5.1.4.3-031" "REQ-24301-6.5.1.4.3-032"]
def equivalentPlmnBackoff (equivalents : List Nat) (q : Sent) (r : Received) :
    List EquivalentPlmnTimer :=
  match r.reattempt, apnScope q with
  | some ri, some sc =>
    if !ri.equivalentPlmnAllowed && (r.backoff == .value || r.backoff == .deactivated) then
      equivalents.map fun p =>
        { plmn := p, scope := sc
          started := if r.backoff == .value then some r.timerValue else none
          s1ModeOnly := ri.otherRatAllowed }
    else []
  | _, _ => []

/-- The system in which a timer was started before the change to S1 mode. -/
inductive OtherSystem where
  | aGbOrIuMode | n1Mode
  deriving DecidableEq, Repr

/-- After the change to S1 mode, with a re-attempt in S1 mode not allowed by the network. -/
@[req "REQ-24301-6.5.1.4.3-033" "REQ-24301-6.5.1.4.3-034"]
def prohibitionAfterChangeToS1 (_startedIn : OtherSystem) (s1Allowed : Bool) (plmn : Nat)
    (apn : ApnScope) : Option Prohibition :=
  if s1Allowed then none
  else some { messages := [.pdnConnectivityRequest], scope := apn
              lifts := [.timerExpires, .switchOff, .usimRemoved], plmns := [plmn] }

/-- Several timers started in N1 mode with S1 not allowed: until all expire; with a deactivated
one: until switch off or USIM removal. -/
@[req "REQ-24301-6.5.1.4.3-035" "REQ-24301-6.5.1.4.3-036"]
def prohibitionFromN1Timers (startedWithS1NotAllowed : Nat) (anyDeactivated : Bool) (plmn : Nat)
    (apn : ApnScope) : Option Prohibition :=
  if anyDeactivated then
    some { messages := [.pdnConnectivityRequest], scope := apn
           lifts := [.switchOff, .usimRemoved], plmns := [plmn] }
  else if startedWithS1NotAllowed > 1 then
    some { messages := [.pdnConnectivityRequest], scope := apn
           lifts := [.allTimersExpire], plmns := [plmn] }
  else none

/-- Until when new requests are blocked (bearer resource procedures of clause 6.5.4). -/
def blockedWithMultipleTimers (timersStarted : Nat) (anyDeactivated : Bool) : BlockEnd :=
  if anyDeactivated then .switchOffOrUsim
  else if timersStarted > 1 then .timerExpiryOrSwitchOffOrUsim else .none

/-- An information element of the reject that the UE ignores. -/
inductive IgnoredIe where
  | backoffTimerValue | reattemptIndicator
  deriving DecidableEq, Repr

/-- What the UE ignores and may do after #28. -/
structure UnknownPdnTypeEffect where
  ignored : List IgnoredIe
  mayResendWithPdnType : List PdnType
  deriving DecidableEq, Repr

/-- Cause #28 for a request with a PDN type IE: both IEs are ignored and another PDN type may be
requested. -/
@[req "REQ-24301-6.5.1.4.3-037" "REQ-24301-6.5.1.4.3-038"]
def unknownPdnType (q : Sent) (r : Received) : Option UnknownPdnTypeEffect :=
  if r.cause == 28 then
    some { ignored := [.backoffTimerValue, .reattemptIndicator]
           mayResendWithPdnType :=
             [PdnType.ipv4, .ipv6, .ipv4v6, .nonIp, .ethernet].filter (· != q.pdnType) }
  else none

/-- IP type causes: the back-off timer is ignored. -/
@[req "REQ-24301-6.5.1.4.3-039"]
def ignoresBackoffForIpTypeCauses (cause : Nat) : Bool := ipTypeCauses.contains cause

/-- Events after which a PDN type restriction may end. -/
inductive RestrictionEvent where
  | newPlmn (wasInEquivalentList : Bool)
  | switchedOff
  | usimRemoved
  deriving DecidableEq, Repr

/-- Stand-alone request rejected with an IP type cause: no automatic request for the same APN with
a PDN type that the network does not allow, until one of the listed events. -/
@[req "REQ-24301-6.5.1.4.3-040" "REQ-24301-6.5.1.4.3-041" "REQ-24301-6.5.1.4.3-042"
  "REQ-24301-6.5.1.4.3-043"]
def mayAutoRequestAfterTypeCause (q : Sent) (r : Received) (allowed : List PdnType)
    (next : Sent) (events : List RestrictionEvent) : Bool :=
  !(!q.withAttach && ipTypeCauses.contains r.cause && q.apn.isSome && next.apn == q.apn &&
    !allowed.contains next.pdnType && !events.any fun
      | .newPlmn wasListed =>
        (r.reattempt.all fun ri => ri.equivalentPlmnAllowed) || !wasListed
      | .switchedOff => true
      | .usimRemoved => true)

/-- The same for a request with the ATTACH REQUEST: no new attach with such a request. -/
@[req "REQ-24301-6.5.1.4.3-045" "REQ-24301-6.5.1.4.3-046" "REQ-24301-6.5.1.4.3-047"
  "REQ-24301-6.5.1.4.3-048"]
def mayAutoAttachAfterTypeCause (q : Sent) (r : Received) (allowed : List PdnType)
    (next : Sent) (events : List RestrictionEvent) : Bool :=
  !(q.withAttach && next.withAttach && ipTypeCauses.contains r.cause && q.apn.isSome &&
    next.apn == q.apn && !allowed.contains next.pdnType && !events.any fun
      | .newPlmn wasListed =>
        (r.reattempt.all fun ri => ri.equivalentPlmnAllowed) || !wasListed
      | .switchedOff => true
      | .usimRemoved => true)

/-- The RATC bit of the Re-attempt indicator is ignored for the IP type causes and for #66. -/
@[req "REQ-24301-6.5.1.4.3-050" "REQ-24301-6.5.1.4.3-073"]
def ignoresRatcBit (cause : Nat) : Bool := ipTypeCauses.contains cause || cause == 66

/-- Implementation option for the IP type causes without Re-attempt indicator. -/
@[req "REQ-24301-6.5.1.4.3-051"]
def mayRefrainAfterTypeCause (newPlmnEquivalent : Bool) (q : Sent) (r : Received)
    (next : Sent) : Bool :=
  ipTypeCauses.contains r.cause && r.reattempt == none && newPlmnEquivalent &&
    next.apn == q.apn && next.pdnType == q.pdnType

/-- Cause #65: the maximum number of EPS bearer contexts is the number of active contexts. -/
@[req "REQ-24301-6.5.1.4.3-052"]
def maxBearersDetermined (cause activeContexts : Nat) : Option Nat := if cause == 65 then some activeContexts else none

/-- With #65 the Back-off timer value IE and the Re-attempt indicator are ignored. -/
@[req "REQ-24301-6.5.1.4.3-053"]
def ignoredAfter65 (r : Received) : List IgnoredIe :=
  if r.cause == 65 then [.backoffTimerValue, .reattemptIndicator] else []

/-- Events that bear on the determined maximum numbers of bearer contexts. -/
inductive MaxBearerEvent where
  | switchedOff | usimRemoved | fifteenBearersBitChanged | registeredWithNewPlmn
  deriving DecidableEq, Repr

/-- The determinations (PLMN, maximum) after an event; on a new PLMN the UE may clear them. -/
@[req "REQ-24301-6.5.1.4.3-054" "REQ-24301-6.5.1.4.3-055"]
def determinationsAfter (ueClears : Bool) (e : MaxBearerEvent) (d : List (Nat × Nat)) :
    List (Nat × Nat) :=
  match e with
  | .switchedOff | .usimRemoved | .fifteenBearersBitChanged => []
  | .registeredWithNewPlmn => if ueClears then [] else d

/-! ## 6.5.1.4.3 ESM cause #66 -/

/-- Cause #66, stand-alone request without Back-off timer value IE: no request for the same APN in
S1 mode, in the current PLMN, or in the equivalent PLMNs too when the indicator forbids them. -/
@[req "REQ-24301-6.5.1.4.3-056" "REQ-24301-6.5.1.4.3-057" "REQ-24301-6.5.1.4.3-058"]
def cause66Standalone (current : Nat) (equivalents : List Nat) (q : Sent) (r : Received) :
    Option Prohibition :=
  if !q.withAttach && r.cause == 66 && r.backoff == .absent then
    (apnScope q).map fun sc =>
      { messages := [.pdnConnectivityRequest], scope := sc, lifts := [.switchOff, .usimRemoved]
        plmns := if r.reattempt.all (fun ri => ri.equivalentPlmnAllowed) then [current]
          else equivalents }
  else none

/-- Cause #66, stand-alone request with a Back-off timer value IE: the timer value decides. -/
@[req "REQ-24301-6.5.1.4.3-059"]
def cause66TimerBranch (q : Sent) (r : Received) : Option BackoffIe :=
  if !q.withAttach && r.cause == 66 && r.backoff != .absent then some r.backoff else none

/-- The effect of a #66 reject with a Back-off timer value IE. -/
structure Cause66Effect where
  starts : Option StartedTimer := none
  forbids : Option Prohibition := none
  maySendFor : Option ApnScope := none
  deriving DecidableEq, Repr

/-- The effect of each timer value: nonzero, deactivated and zero. -/
@[req "REQ-24301-6.5.1.4.3-060" "REQ-24301-6.5.1.4.3-061" "REQ-24301-6.5.1.4.3-062"]
def cause66StandaloneTimer (current : Nat) (q : Sent) (r : Received) : Option Cause66Effect :=
  if !q.withAttach && r.cause == 66 && r.backoff != .absent then
    (apnScope q).map fun sc =>
      match r.backoff with
      | .value =>
        { starts := some { scope := sc, value := .fromIe r.timerValue, plmns := [current] }
          forbids := some { messages := [.pdnConnectivityRequest], scope := sc
                            lifts := [.timerExpires, .switchOff, .usimRemoved]
                            plmns := [current] } }
      | .deactivated =>
        { forbids := some { messages := [.pdnConnectivityRequest], scope := sc
                            lifts := [.switchOff, .usimRemoved], plmns := [current] } }
      | _ => { maySendFor := some sc }
  else none

/-- Cause #66 with the ATTACH REQUEST, unprotected ATTACH REJECT: whether or not the IE is there,
a random timer, and no attach or request in the current PLMN with the same APN. -/
@[req "REQ-24301-6.5.1.4.3-063" "REQ-24301-6.5.1.4.3-064"]
def cause66Unprotected (current : Nat) (q : Sent) (r : Received) : Option Cause66Effect :=
  if q.withAttach && r.cause == 66 && !r.integrityProtected then
    (apnScope q).map fun sc =>
      { starts := some { scope := sc, value := .randomDefault, plmns := [current] }
        forbids := some { messages := [.attachProcedure, .pdnConnectivityRequest], scope := sc
                          lifts := [.timerExpires, .switchOff, .usimRemoved]
                          plmns := [current] } }
  else none

/-- Cause #66, protected ATTACH REJECT with a Back-off timer value IE. -/
@[req "REQ-24301-6.5.1.4.3-065" "REQ-24301-6.5.1.4.3-066" "REQ-24301-6.5.1.4.3-067"]
def cause66Protected (current : Nat) (q : Sent) (r : Received) : Option Cause66Effect :=
  if q.withAttach && r.cause == 66 && r.integrityProtected then
    (apnScope q).bind fun sc =>
      match r.backoff with
      | .value => some
        { starts := some { scope := sc, value := .fromIe r.timerValue, plmns := [current] }
          forbids := some { messages := [.attachProcedure, .pdnConnectivityRequest], scope := sc
                            lifts := [.timerExpires, .switchOff, .usimRemoved]
                            plmns := [current] } }
      | .deactivated => some
        { forbids := some { messages := [.attachProcedure, .pdnConnectivityRequest], scope := sc
                            lifts := [.switchOff, .usimRemoved], plmns := [current] } }
      | _ => none
  else none

/-- Protected ATTACH REJECT for #66 with a zero value: clause 5.5.1.2.6 item d. -/
@[req "REQ-24301-6.5.1.4.3-068"]
def cause66ProtectedZero (q : Sent) (r : Received) : Bool :=
  q.withAttach && r.cause == 66 && r.integrityProtected && r.backoff == .zero

/-- Protected ATTACH REJECT for #66 without Back-off timer value IE: the current PLMN, or the
equivalent PLMNs too when the indicator forbids them. -/
@[req "REQ-24301-6.5.1.4.3-069" "REQ-24301-6.5.1.4.3-070"]
def cause66ProtectedNoBackoff (current : Nat) (equivalents : List Nat) (q : Sent)
    (r : Received) : Option Prohibition :=
  if q.withAttach && r.cause == 66 && r.integrityProtected && r.backoff == .absent then
    (apnScope q).map fun sc =>
      { messages := [.attachProcedure, .pdnConnectivityRequest], scope := sc
        lifts := [.switchOff, .usimRemoved]
        plmns := if r.reattempt.all (fun ri => ri.equivalentPlmnAllowed) then [current]
          else equivalents }
  else none

/-- Cause #66 with an indicator forbidding equivalent PLMNs: a nonzero value also starts timers
there, a deactivated one also deactivates them (cases 3.i, 4.i, 4.ii.a and 3.ii, 4.ii.b). -/
@[req "REQ-24301-6.5.1.4.3-071" "REQ-24301-6.5.1.4.3-072"]
def cause66EquivalentTimers (equivalents : List Nat) (q : Sent) (r : Received) :
    List EquivalentPlmnTimer :=
  match r.reattempt, apnScope q with
  | some ri, some sc =>
    if r.cause != 66 || ri.equivalentPlmnAllowed then []
    else if r.backoff == .value then
      equivalents.map fun p =>
        { plmn := p, scope := sc, started := some r.timerValue, s1ModeOnly := false }
    else if r.backoff == .deactivated && (!q.withAttach || r.integrityProtected) then
      equivalents.map fun p => { plmn := p, scope := sc, started := none, s1ModeOnly := false }
    else []
  | _, _ => []

/-- Implementation option for #66 without Re-attempt indicator: refrain from an automatic request
for the same APN in an equivalent PLMN (the cases of AMB-2430101). -/
@[req "REQ-24301-6.5.1.4.3-074"]
def mayRefrainAfter66 (newPlmnEquivalent : Bool) (q : Sent) (r : Received) (next : Sent) : Bool :=
  r.cause == 66 && r.reattempt == none && newPlmnEquivalent && next.apn == q.apn &&
    (if q.withAttach then r.integrityProtected else r.backoff != .zero)

/-- The next request after #54. -/
structure NextRequest where
  ignored : List IgnoredIe
  requestType : RequestType
  apn : Option String
  withAttach : Bool
  deriving DecidableEq, Repr

/-- Cause #54: both IEs are ignored; the next request for the same APN, stand-alone or with the
ATTACH REQUEST as before, has the request type "initial request". -/
@[req "REQ-24301-6.5.1.4.3-075" "REQ-24301-6.5.1.4.3-076" "REQ-24301-6.5.1.4.3-077"]
def nextRequestAfter54 (q : Sent) (r : Received) : Option NextRequest :=
  if r.cause == 54 then
    some { ignored := [.backoffTimerValue, .reattemptIndicator], requestType := .initialRequest
           apn := q.apn, withAttach := q.withAttach }
  else none

/-- What a failed service level authentication does for UAS services. -/
structure UuaaOutcome where
  uuaaFailed : Bool
  mayAttemptUasPdnConnection : Bool
  deriving DecidableEq, Repr

/-- The reject of a PDN connection for UAS services carries a service-level-AA response whose SLAR
says "not successful or revoked": the UUAA procedure failed and no UAS connection is attempted. -/
@[req "REQ-24301-6.5.1.4.3-078"]
def onUasReject (supportsUas forUas slarNotSuccessfulOrRevoked : Bool) : Option UuaaOutcome :=
  if supportsUas && forUas && slarNotSuccessfulOrRevoked then
    some { uuaaFailed := true, mayAttemptUasPdnConnection := false }
  else none

end FiveGLean.TS24301.Pdn
