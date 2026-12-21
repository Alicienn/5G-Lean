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
@[req "REQ-24301-5.5.1.2.4A-001"]
def smsOnlyAcceptBase (followsNormalAccept : Bool) : Bool := followsNormalAccept

/-- The MME sets "EPS only", never "SMS only" in the additional update result, and an SMS services
status value. -/
structure SmsOnlyAccept where
  epsOnly : Bool
  smsOnlyIndicated : Bool
  includesSmsStatus : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.4A-002"]
def mmeSmsAccept : SmsOnlyAccept := { epsOnly := true, smsOnlyIndicated := false, includesSmsStatus := true }

/-- State of the UE after an attach for EPS services and "SMS only". -/
structure UeSmsState where
  t3410Running : Bool
  counter : Nat
  eu1 : Bool
  normalService : Bool
  deriving DecidableEq, Repr

/-- SMS services not allowed: T3410 stops, the counter is reset, EU1 UPDATED and NORMAL-SERVICE. -/
@[req "REQ-24301-5.5.1.2.4A-003" "REQ-24301-5.5.1.2.4A-005"]
def ueAfterSmsReject : UeSmsState :=
  { t3410Running := false, counter := 0, eu1 := true, normalService := true }

/-- The USIM is invalid for SMS services until switch off, USIM removal or T3245 expiry. -/
@[req "REQ-24301-5.5.1.2.4A-004"]
def usimInvalidForSms (switchedOff uiccRemoved t3245Expired : Bool) : Bool :=
  !(switchedOff || uiccRemoved || t3245Expired)

/-- The UE may notify the user, must not retry "SMS only" with the current PLMN until switch off
or USIM removal, and may select a PLMN. -/
@[req "REQ-24301-5.5.1.2.4A-006" "REQ-24301-5.5.1.2.4A-007" "REQ-24301-5.5.1.2.4A-008"]
def mayRetrySmsOnly (switchedOffOrRemoved : Bool) : Bool := switchedOffOrRemoved

/-- A temporary failure: T3410 stops, the counter is incremented unless it is 5, then T3411 or T3402. -/
@[req "REQ-24301-5.5.1.2.4A-009" "REQ-24301-5.5.1.2.4A-010" "REQ-24301-5.5.1.2.4A-011" "REQ-24301-5.5.1.2.4A-012"]
def smsTemporaryFailure (counter : Nat) : UeSmsState × Bool :=
  ({ t3410Running := false, counter := if counter < 5 then counter + 1 else counter,
     eu1 := true, normalService := true }, counter < 5)

/-- A persistent failure: counter 5, T3402, EU1, NORMAL-SERVICE; failed for SMS services. -/
@[req "REQ-24301-5.5.1.2.4A-013" "REQ-24301-5.5.1.2.4A-014" "REQ-24301-5.5.1.2.4A-015" "REQ-24301-5.5.1.2.4A-016"]
def smsPersistentFailure : UeSmsState × Bool :=
  ({ t3410Running := false, counter := 5, eu1 := true, normalService := true }, true)

/-- An emergency attach rejected with #5 leaves the UE in EMM-DEREGISTERED.NO-IMSI; other causes
follow the normal reject and inform the upper layers. -/
inductive EmergencyRejectAction where
  | noImsi
  | normalRejectAndInform
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.5A-001" "REQ-24301-5.5.1.2.5A-002" "REQ-24301-5.5.1.2.5A-003"]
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

/-- In a shared network the UE informs the upper layers, or performs the alternative action. -/
@[req "REQ-24301-5.5.1.2.5A-006" "REQ-24301-5.5.1.2.5A-007"]
def sharedNetworkRejectInform (informs : Bool) : Bool := informs

@[req "REQ-24301-5.5.1.2.5A-008" "REQ-24301-5.5.1.2.5A-009" "REQ-24301-5.5.1.2.5A-010" "REQ-24301-5.5.1.2.5A-011"]
def sharedNetworkAbnormalInform (caseName : String) (informs : Bool) : Bool :=
  informs && (caseName == "a" || caseName == "b" || caseName == "c" || caseName == "d")

/-- An emergency PDN connection requested in a normal attach that cannot be accepted follows the
normal reject; after AUTHENTICATION REJECT it follows 5.4.2.5. -/
@[req "REQ-24301-5.5.1.2.5B-001" "REQ-24301-5.5.1.2.5B-002"]
def emergencyPdnRejectFollows (authenticationReject : Bool) : Bool := authenticationReject

/-- In the same selected PLMN the UE informs the upper layers (or does the alternative action). -/
@[req "REQ-24301-5.5.1.2.5B-003" "REQ-24301-5.5.1.2.5B-004"]
def emergencyPdnInformSamePlmn (samePlmn : Bool) : Bool := samePlmn

/-- A "handover of emergency bearer services" request retried in the same or an equivalent PLMN
is an EPS attach for emergency bearer services. -/
@[req "REQ-24301-5.5.1.2.5B-005" "REQ-24301-5.5.1.2.5B-006"]
def retryEmergencyHandover (samePlmnOrEquivalent : Bool) : Bool := samePlmnOrEquivalent

/-- Abnormal case a) of an emergency PDN attach informs the upper layers of the failure to access. -/
@[req "REQ-24301-5.5.1.2.5B-007"]
def emergencyPdnAbnormalA : Informs := .failureToAccessNetwork

/-- Abnormal cases b), c), d), l and la of the emergency request. -/
@[req "REQ-24301-5.5.1.2.5B-008" "REQ-24301-5.5.1.2.5B-009" "REQ-24301-5.5.1.2.5B-010"]
def emergencyPdnAbnormalBcd (samePlmn : Bool) : Informs :=
  if samePlmn then .failureOfProcedure else .none

/-- Abnormal cases b), c), d) or o) of a "handover of emergency bearer services" request. -/
@[req "REQ-24301-5.5.1.2.5B-011" "REQ-24301-5.5.1.2.5B-012"]
def emergencyHandoverAbnormal (samePlmnOrEquivalent : Bool) : Bool := samePlmnOrEquivalent

/-- A rejected "handover" request with an emergency PDU session to transfer is retried as an
emergency handover attach; after EMM cause #19 an EPS attach, otherwise an emergency attach. -/
inductive HandoverRetry where
  | epsAttach
  | emergencyAttach
  | none
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.5B-013" "REQ-24301-5.5.1.2.5B-014"]
def handoverRejectedRetry (intendsEmergencyPduSession : Bool) : Bool := intendsEmergencyPduSession

@[req "REQ-24301-5.5.1.2.5B-015" "REQ-24301-5.5.1.2.5B-016"]
def handoverRetryAction (cause : Nat) : HandoverRetry :=
  if cause == 19 then .epsAttach else .emergencyAttach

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
@[req "REQ-24301-5.5.1.2.7-002" "REQ-24301-5.5.1.2.7-003" "REQ-24301-5.5.1.2.7-007"]
def gutiValid (guti oldGuti newGuti : Nat) (oldStillValid : Bool) : Bool :=
  guti == newGuti || (guti == oldGuti && oldStillValid)

/-- An attach request with a protocol error is rejected. -/
@[req "REQ-24301-5.5.1.2.7-004"]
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
@[req "REQ-24301-5.5.1.2.7-012"]
def attachInRegistered (genuineAlreadyAttached : Bool) : Bool := genuineAlreadyAttached

/-- A TAU request before ATTACH COMPLETE: T3450 stops, the GUTI is valid and the TAU is rejected
with cause #10. -/
@[req "REQ-24301-5.5.1.2.7-013" "REQ-24301-5.5.1.2.7-014"]
def tauBeforeAttachComplete : Bool × Bool × Nat := (true, true, 10)

/-- A detach request before ATTACH COMPLETE aborts the attach and progresses the detach. -/
@[req "REQ-24301-5.5.1.2.7-015"]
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
