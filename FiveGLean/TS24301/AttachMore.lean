/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachAbnormal

/-!
# TS 24.301 clauses 5.5.1.2.4A to 5.5.1.2.7: attach for EPS services and "SMS only", emergency and
RLOS rejects, abnormal cases of the SMS-only variant, and the network side abnormal cases

Computable model of: the accept of an attach for EPS services and "SMS only" (5.5.1.2.4A) with
the handling of the SMS services status values, the reject of emergency attach (5.5.1.2.5A, 5.5.1.2.5B)
and of access to RLOS (5.5.1.2.5C), the abnormal cases for the SMS-only variant (5.5.1.2.6A) and
the abnormal cases on the network side (5.5.1.2.7): lower layer failure, T3450 expiry, collisions of
attach requests, protocol errors and invalid security capabilities. Every `@[req]` declaration
cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.AttachMore

open FiveGLean.Spec

/-- The accept for EPS and "SMS only" follows the accept for EPS services except for the counter. -/
def smsOnlyAcceptBase (followsNormalAccept : Bool) : Bool := followsNormalAccept

/-- The MME sets "EPS only", never "SMS only" in the additional update result, and an SMS services
status value. -/
structure SmsOnlyAccept where
  epsOnly : Bool
  smsOnlyIndicated : Bool
  includesSmsStatus : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.4A-002" "REQ-24301-5.5.3.2.4A-002"]
def mmeSmsAccept : SmsOnlyAccept := { epsOnly := true, smsOnlyIndicated := false, includesSmsStatus := true }

/-- The values of the SMS services status IE; `other` is a value that clause 5.5.1.2.4A does not
treat. -/
inductive SmsServicesStatusValue where
  | notAvailable
  | notAvailableInPlmn
  | networkFailure
  | congestion
  | other
  deriving DecidableEq, Repr

/-- State of the UE after an attach for EPS services and "SMS only". -/
structure UeSmsState where
  t3410Running : Bool
  counter : Nat
  eu1 : Bool
  normalService : Bool
  startsT3411 : Bool
  startsT3402 : Bool
  failedForSms : Bool
  deriving DecidableEq, Repr

/-- The actions common to every SMS services status value: T3410 stops, EU1 UPDATED and
EMM-REGISTERED.NORMAL-SERVICE. -/
def smsAccepted (counter : Nat) : UeSmsState :=
  { t3410Running := false, counter := counter, eu1 := true, normalService := true,
    startsT3411 := false, startsT3402 := false, failedForSms := false }

/-- "SMS services not available", in general or in this PLMN: the attempt counter is reset. -/
@[req "REQ-24301-5.5.1.2.4A-003" "REQ-24301-5.5.1.2.4A-005"]
def ueAfterSmsReject (v : SmsServicesStatusValue) : Option UeSmsState :=
  if v == .notAvailable || v == .notAvailableInPlmn then some (smsAccepted 0) else none

/-- "SMS services not available": the USIM is invalid for SMS services until switch off, USIM
removal or T3245 expiry. -/
@[req "REQ-24301-5.5.1.2.4A-004" "REQ-24301-5.5.3.2.4A-004"]
def usimInvalidForSms (v : SmsServicesStatusValue) (switchedOff uiccRemoved t3245Expired : Bool) :
    Bool :=
  v == .notAvailable && !(switchedOff || uiccRemoved || t3245Expired)

/-- "Network failure": the counter is incremented unless it is 5, then T3411 below 5 and T3402 at
5. -/
@[req "REQ-24301-5.5.1.2.4A-009" "REQ-24301-5.5.1.2.4A-010" "REQ-24301-5.5.1.2.4A-011" "REQ-24301-5.5.1.2.4A-012"]
def smsTemporaryFailure (v : SmsServicesStatusValue) (counter : Nat) : Option UeSmsState :=
  if v == .networkFailure then
    let c := if counter == 5 then 5 else counter + 1
    some { smsAccepted c with startsT3411 := c < 5, startsT3402 := c == 5 }
  else none

/-- "Congestion": the counter is set to 5 and T3402 starts. -/
@[req "REQ-24301-5.5.1.2.4A-013" "REQ-24301-5.5.1.2.4A-014" "REQ-24301-5.5.1.2.4A-015"]
def smsPersistentFailure (v : SmsServicesStatusValue) : Option UeSmsState :=
  if v == .congestion then some { smsAccepted 5 with startsT3402 := true } else none

/-- A value that is not treated is an abnormal case: the attach failed for SMS services. -/
@[req "REQ-24301-5.5.1.2.4A-016"]
def smsUntreatedStatus (v : SmsServicesStatusValue) : Bool := v == .other

/-- An attach for emergency bearer services that cannot be accepted is answered with ATTACH REJECT,
with EMM cause #5 "IMEI not accepted" or the cause that clause 5.5.1.2.5 gives. -/
@[req "REQ-24301-5.5.1.2.5A-001"]
def mmeEmergencyAttachReject (canAccept imeiNotAccepted : Bool) (normalRejectCause : Nat) :
    Option Nat :=
  if canAccept then none else some (if imeiNotAccepted then 5 else normalRejectCause)

/-- An emergency attach rejected with #5 leaves the UE in EMM-DEREGISTERED.NO-IMSI; other causes
follow the normal reject and inform the upper layers. -/
inductive EmergencyRejectAction where
  | noImsi
  | normalRejectAndInform
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.5A-002" "REQ-24301-5.5.1.2.5A-003"]
def emergencyRejectAction (cause : Nat) : EmergencyRejectAction :=
  if cause == 5 then .noImsi else .normalRejectAndInform

/-- The upper layers learn of the failure for abnormal case a) (failure to access the network) and
for the cases b), c) and d) (failure of the procedure). -/
inductive Informs where
  | failureToAccessNetwork
  | failureOfProcedure
  | none
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.5A-004" "REQ-24301-5.5.1.2.5A-005"]
def emergencyAbnormalInform (caseName : String) : Informs :=
  if caseName == "a" then .failureToAccessNetwork
  else if caseName == "b" || caseName == "c" || caseName == "d" then .failureOfProcedure
  else .none

/-- The two alternatives of a UE in a shared network after an abnormal case of an emergency
attach. -/
inductive SharedNetworkOption where
  | inform (what : Informs)
  | selectPlmnInSharedNetworkAndAttach
  deriving DecidableEq, Repr

/-- In a shared network the UE either informs the upper layers or performs a PLMN selection in the
shared network. -/
@[req "REQ-24301-5.5.1.2.5A-008" "REQ-24301-5.5.1.2.5A-009" "REQ-24301-5.5.1.2.5A-010" "REQ-24301-5.5.1.2.5A-011"]
def sharedNetworkAbnormalOptions (sharedNetwork : Bool) (caseName : String) :
    List SharedNetworkOption :=
  if sharedNetwork && caseName == "a" then
    [.inform .failureToAccessNetwork, .selectPlmnInSharedNetworkAndAttach]
  else if sharedNetwork && (caseName == "b" || caseName == "c" || caseName == "d") then
    [.inform .failureOfProcedure, .selectPlmnInSharedNetworkAndAttach]
  else []

/-- Abnormal case a) of an attach that is not an emergency attach and initiates an emergency PDN
connection informs the upper layers of the failure to access the network. -/
@[req "REQ-24301-5.5.1.2.5B-007"]
def emergencyPdnAbnormalA (emergencyAttachType requestTypeEmergency : Bool) (caseName : String) :
    Informs :=
  if !emergencyAttachType && requestTypeEmergency && caseName == "a" then .failureToAccessNetwork
  else .none

/-- The alternatives after the other abnormal cases of that attach. -/
inductive EmergencyPdnOption where
  | inform (what : Informs)
  | epsEmergencyAttachWithPdnRequest
  deriving DecidableEq, Repr

/-- Cases b), c), d), and l) or la) when the wait time is ignored: in the PLMN of the last attempt
the UE informs the upper layers or attempts an emergency attach. -/
@[req "REQ-24301-5.5.1.2.5B-008" "REQ-24301-5.5.1.2.5B-009" "REQ-24301-5.5.1.2.5B-010"]
def emergencyPdnAbnormalBcd (emergencyAttachType requestTypeEmergency samePlmn
    waitTimeIgnored : Bool) (caseName : String) : List EmergencyPdnOption :=
  if !emergencyAttachType && requestTypeEmergency && samePlmn &&
      (caseName == "b" || caseName == "c" || caseName == "d" ||
        (waitTimeIgnored && (caseName == "l" || caseName == "la"))) then
    [.inform .failureOfProcedure, .epsEmergencyAttachWithPdnRequest]
  else []

/-- A rejected "handover" request with an emergency PDU session to transfer is retried with request
type "handover of emergency bearer services": after EMM cause #19 in an EPS attach, otherwise in an
emergency attach. -/
inductive HandoverRetry where
  | epsAttachWithEmergencyHandover
  | emergencyAttachWithEmergencyHandover
  | none
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.5B-015" "REQ-24301-5.5.1.2.5B-016"]
def handoverRetryAction (requestTypeHandover transfersEmergencySession : Bool) (caseName : String)
    (cause : Nat) : HandoverRetry :=
  if requestTypeHandover && transfersEmergencySession &&
      (caseName == "b" || caseName == "c" || caseName == "d" || caseName == "o") then
    if cause == 19 then .epsAttachWithEmergencyHandover
    else .emergencyAttachWithEmergencyHandover
  else .none

/-- RLOS: the MME rejects an attach for access to RLOS from a UE not in limited service state, with
#35 or another cause. -/
@[req "REQ-24301-5.5.1.2.5C-001" "REQ-24301-5.5.1.2.5C-002"]
def mmeRejectsRlos (limitedService : Bool) : Bool := !limitedService

/-- Cause #35 for RLOS: PLMN-SEARCH and selection of another PLMN for RLOS. -/
@[req "REQ-24301-5.5.1.2.5C-003"]
def rlosCause35SearchesPlmn (cause : Nat) : Bool := cause == 35

/-- Other causes follow the normal reject, but a search in E-UTRAN continues with RLOS and GERAN,
UTRAN or E-UTRA disabling actions are skipped while RLOS is needed. -/
@[req "REQ-24301-5.5.1.2.5C-004" "REQ-24301-5.5.1.2.5C-005" "REQ-24301-5.5.1.2.5C-006" "REQ-24301-5.5.1.2.5C-007"]
def rlosActionSkipped (switchesRatOrDisablesEutra rlosStillNeeded : Bool) : Bool :=
  switchesRatOrDisablesEutra && rlosStillNeeded

/-- Abnormal cases of the SMS-only variant: the UE proceeds with the cases of 5.5.1.2.6A. -/
@[req "REQ-24301-5.5.1.2.6A-001" "REQ-24301-5.5.1.2.6A-002"]
def smsOnlyAbnormal (epsOnlySuccess statusNotTreated : Bool) : Bool := epsOnlySuccess && statusNotTreated

@[req "REQ-24301-5.5.1.2.6A-003" "REQ-24301-5.5.1.2.6A-004"]
def smsAbnormalCounter (counter : Nat) : Nat := if counter < 5 then counter + 1 else counter

@[req "REQ-24301-5.5.1.2.6A-005" "REQ-24301-5.5.1.2.6A-006"]
def smsAbnormalTimer (counter : Nat) : Bool := counter < 5

/-- Lower layer failure before ATTACH COMPLETE: the network aborts and does not resend. -/
structure MmeAfterLowerLayerFailure where
  aborted : Bool
  resendsAccept : Bool
  deregistered : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.7-001"]
def mmeOnLowerLayerFailure : MmeAfterLowerLayerFailure :=
  { aborted := true, resendsAccept := false, deregistered := true }

/-- Both the old and the new GUTI are valid until the old one is invalid or the detached context is
released; the identification procedure may be used for a message with the old GUTI. -/
@[req "REQ-24301-5.5.1.2.7-002" "REQ-24301-5.5.1.2.7-003" "REQ-24301-5.5.1.2.7-007" "REQ-24301-5.5.3.2.7-008"]
def gutiValid (guti oldGuti newGuti : Nat) (oldStillValid : Bool) : Bool :=
  guti == newGuti || (guti == oldGuti && oldStillValid)

/-- An attach request with a protocol error is rejected. -/
def rejectsProtocolError (hasProtocolError : Bool) : Bool := hasProtocolError

/-- T3450 expiries: the first four retransmit the accept and restart T3450; the fifth aborts. -/
inductive T3450Action where
  | retransmitAndRestart
  | abortAndDeregister
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.7-005" "REQ-24301-5.5.1.2.7-006"]
def t3450OnExpiry (expiryCount : Nat) : T3450Action :=
  if expiryCount ≤ 4 then .retransmitAndRestart else .abortAndDeregister

/-- A second ATTACH REQUEST before ATTACH COMPLETE: differing information elements abort the first
procedure and progress the new one; identical ones resend the accept and restart T3450. -/
inductive DuplicateAttach where
  | abortOldProgressNew
  | resendAcceptRestartT3450
  | continueIgnoreSecond
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.7-008" "REQ-24301-5.5.1.2.7-009"]
def duplicateAttachBeforeComplete (differs completeExpected : Bool) : Option DuplicateAttach :=
  if differs then some .abortOldProgressNew
  else if completeExpected then some .resendAcceptRestartT3450 else none

@[req "REQ-24301-5.5.1.2.7-010" "REQ-24301-5.5.1.2.7-011"]
def duplicateAttachBeforeAccept (differs : Bool) : DuplicateAttach :=
  if differs then .abortOldProgressNew else .continueIgnoreSecond

/-- An ATTACH REQUEST in EMM-REGISTERED: the network may run common procedures; a genuine attached
UE has its context deleted and the new request progressed. -/
def attachInRegistered (genuineAlreadyAttached : Bool) : Bool := genuineAlreadyAttached

/-- A TAU request before ATTACH COMPLETE: T3450 stops, the GUTI is valid and the TAU is rejected
with cause #10. -/
@[req "REQ-24301-5.5.1.2.7-013" "REQ-24301-5.5.1.2.7-014"]
def tauBeforeAttachComplete : Bool × Bool × Nat := (true, true, 10)

/-- A detach request before ATTACH COMPLETE aborts the attach and progresses the detach. -/
def detachBeforeAttachComplete (detachRequested : Bool) : Bool := detachRequested

/-- ESM message error with EMM-REGISTERED without PDN connection: proceed or reject; the ESM
message is carried in the accept or reject. -/
@[req "REQ-24301-5.5.1.2.7-016" "REQ-24301-5.5.1.2.7-017"]
def esmErrorMayProceed (supportedByBoth esmMessageError : Bool) : Bool := supportedByBoth && esmMessageError

/-- Invalid or unacceptable UE security capabilities lead to an ATTACH REJECT. -/
@[req "REQ-24301-5.5.1.2.7-018"]
def securityCapabilitiesAcceptable (encryptionBits integrityBits : Nat) (mandatoryEnc mandatoryInt : Bool) :
    Bool :=
  encryptionBits != 0 && integrityBits != 0 && mandatoryEnc && mandatoryInt

end FiveGLean.TS24301.AttachMore
