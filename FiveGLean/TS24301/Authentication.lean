/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.PdnConnectivityReject

/-!
# TS 24.301 clause 5.4.2: authentication procedure

Computable model of the EPS authentication procedure: the UE response to an AUTHENTICATION REQUEST
(5.4.2.3), the storage of RAND and RES and timer T3416, the network side (5.4.2.4), the
AUTHENTICATION REJECT (5.4.2.5), the checks of the challenge (5.4.2.6) and the abnormal cases
(5.4.2.7) with the timers T3418, T3420 and T3460, the three consecutive failures rule and the
emergency and RLOS exceptions. Every `@[req]` declaration cites at most four requirements, all of
which it encodes.
-/

namespace FiveGLean.TS24301.Auth

open FiveGLean.Spec

/-! ## 5.4.2.1 and 5.4.2.2 General -/

/-- The cases where the EPS AKA procedure should be used are defined in TS 33.401. -/
def epsAkaShouldBeUsed (definedByTs33401 : Bool) : Bool := definedByTs33401

/-- The UE proceeds with an EPS authentication challenge only if a USIM is present. -/
def mayProceedWithChallenge (usimPresent : Bool) : Bool := usimPresent

/-- The eKSI in the AUTHENTICATION REQUEST differs from the eKSI of the initial NAS message. -/
@[req "REQ-24301-5.4.2.2-001"]
def eksiDiffersFromInitial (initialEksi : Option Nat) (chosen : Nat) : Bool := initialEksi != some chosen

@[req "REQ-24301-5.4.2.4-001"]
def eksiDiffersFromStored (storedEksi : Option Nat) (completedSuccessfully : Bool) (chosen : Nat) : Bool :=
  !completedSuccessfully || storedEksi != some chosen

/-- The core network may renegotiate with the HSS or AuC after a "synch failure". -/
@[req "REQ-24301-5.4.2.4-002"]
def mayRenegotiateWithHss (emmCause : Nat) : Bool := emmCause == 21

/-! ## 5.4.2.3 Authentication response by the UE -/

/-- PLMN identity used for the new KASME. -/
inductive PlmnSource where
  | selectedPlmn
  | broadcast
  | gutiPlmn
  | raiPlmn
  | fiveGGutiPlmn
  | unknown
  deriving DecidableEq, Repr

/-- From EMM-IDLE to EMM-CONNECTED, until the first handover: the selected PLMN. -/
@[req "REQ-24301-5.4.2.3-004"]
def plmnBeforeHandover (idleToConnectedUntilFirstHandover : Bool) : PlmnSource :=
  if idleToConnectedUntilFirstHandover then .selectedPlmn else .unknown

/-- After a handover or inter-system handover to S1 mode: the broadcast PLMN identity; in a shared
network cell that of the GUTI, and without a valid GUTI that of the RAI (from A/Gb or Iu mode with
a valid P-TMSI and RAI) or of the 5G-GUTI (from N1 mode). -/
@[req "REQ-24301-5.4.2.3-006" "REQ-24301-5.4.2.3-007" "REQ-24301-5.4.2.3-008" "REQ-24301-5.4.2.3-009"]
def plmnAfterHandover (sharedCell validGuti fromAGbOrIuWithPtmsiRai fromN1With5gGuti : Bool) :
    PlmnSource :=
  if !sharedCell then .broadcast
  else if validGuti then .gutiPlmn
  else if fromAGbOrIuWithPtmsiRai then .raiPlmn
  else if fromN1With5gGuti then .fiveGGutiPlmn
  else .unknown

/-- A successful challenge stores the new KASME in a new EPS security context in volatile memory. -/
def storesNewContext (challengeSuccessful : Bool) : Bool := challengeSuccessful

/-- RAND and RES stored in the ME, with the running state of T3416. -/
structure RandStore where
  rand : Option Nat := none
  res : Option Nat := none
  t3416Running : Bool := false
  deriving DecidableEq, Repr

/-- What the ME does with a received AUTHENTICATION REQUEST. -/
inductive RandAction where
  | answerWithStoredRes (res : Nat)
  | passToUsim
  deriving DecidableEq, Repr

/-- A RAND equal to the stored one is not passed to the USIM; the stored RES is returned. -/
@[req "REQ-24301-5.4.2.3-012"]
def onAuthenticationRequest (st : RandStore) (rand : Nat) : RandAction :=
  match st.rand, st.res with
  | some r, some s => if r == rand then .answerWithStoredRes s else .passToUsim
  | _, _ => .passToUsim

/-- When RAND is passed to the USIM, the returned RES is stored with it, overriding the previous
pair, and T3416 is started or reset and restarted. -/
@[req "REQ-24301-5.4.2.3-011" "REQ-24301-5.4.2.3-013"]
def storeAfterUsim (st : RandStore) (rand res : Nat) : Option RandStore :=
  if onAuthenticationRequest st rand == .passToUsim then
    some { rand := some rand, res := some res, t3416Running := true }
  else none

/-- Messages that delete the stored RAND and RES and stop T3416. -/
inductive DeletingMessage where
  | securityModeCommand | serviceReject | serviceAccept | tauReject | tauAccept | authenticationReject
  | other
  deriving DecidableEq, Repr

@[req "REQ-24301-5.4.2.3-015" "REQ-24301-5.4.2.3-016" "REQ-24301-5.4.2.3-017"]
def deletesStoredRandA : DeletingMessage → Bool
  | .securityModeCommand => true
  | .serviceReject => true
  | .serviceAccept => true
  | _ => false

@[req "REQ-24301-5.4.2.3-018" "REQ-24301-5.4.2.3-019" "REQ-24301-5.4.2.3-020"]
def deletesStoredRandB : DeletingMessage → Bool
  | .tauReject => true
  | .tauAccept => true
  | .authenticationReject => true
  | _ => false

/-- The store after receiving a message: RAND and RES deleted and T3416 stopped for the listed
messages. -/
@[req "REQ-24301-5.4.2.3-014"]
def afterMessage (st : RandStore) (m : DeletingMessage) : RandStore :=
  if deletesStoredRandA m || deletesStoredRandB m then
    { rand := none, res := none, t3416Running := false }
  else st

/-! ## 5.4.2.5 Authentication not accepted by the network -/

/-- Network reaction after an unsuccessful authentication. -/
inductive NetworkReaction where
  | identificationProcedure
  | restartAuthentication
  | authenticationReject
  deriving DecidableEq, Repr

/-- If the GUTI was used the network should run the identification procedure; a different IMSI
restarts the authentication, the same IMSI leads to the AUTHENTICATION REJECT. -/
@[req "REQ-24301-5.4.2.5-001" "REQ-24301-5.4.2.5-002" "REQ-24301-5.4.2.5-003"]
def reactionToFailure (gutiUsed identificationDone : Bool) (imsiDiffers : Bool) : NetworkReaction :=
  if gutiUsed && !identificationDone then .identificationProcedure
  else if gutiUsed && imsiDiffers then .restartAuthentication
  else .authenticationReject

/-- With the IMSI used, or without an identification, the network should send the reject. -/
@[req "REQ-24301-5.4.2.5-004"]
def rejectWithoutIdentification (imsiUsed decidesNoIdentification : Bool) : Bool :=
  imsiUsed || decidesNoIdentification

/-- The network keeps the EMM context and EPS security context unchanged. -/
def networkKeepsContexts (ctx : Option Nat) : Option Nat := ctx

/-- Effect of the AUTHENTICATION REJECT on the identities of the UE. -/
structure RejectEffect where
  eu3 : Bool := false
  deletesIdentity : Bool := false
  deletesKsi : Bool := false
  deriving DecidableEq, Repr

/-- With integrity check passed, or with T3245 configured: EU3, deletion of GUTI, TAI list, last
visited TAI, equivalent PLMNs and KSIASME. -/
@[req "REQ-24301-5.4.2.5-006"]
def rejectIdentity (integrity t3245Configured : Bool) : RejectEffect :=
  if integrity || t3245Configured then { eu3 := true, deletesIdentity := true, deletesKsi := true }
  else {}

/-- The procedure the authentication was part of. -/
inductive TriggeringProcedure where
  | attach | trackingAreaUpdating | serviceRequest
  deriving DecidableEq, Repr

/-- The attempt counter of a procedure. -/
inductive AttemptCounter where
  | attachAttempts | trackingAreaUpdatingAttempts | serviceRequestAttempts
  deriving DecidableEq, Repr

/-- The counter the UE resets on a reject that passes the integrity check, or with T3245. -/
@[req "REQ-24301-5.4.2.5-007"]
def rejectResetsCounter (integrity t3245Configured : Bool) (p : Option TriggeringProcedure) :
    Option AttemptCounter :=
  if integrity || t3245Configured then
    p.map fun
      | .attach => .attachAttempts
      | .trackingAreaUpdating => .trackingAreaUpdatingAttempts
      | .serviceRequest => .serviceRequestAttempts
  else none

/-- The USIM is invalid until switch off, USIM removal or T3245 expiry. -/
@[req "REQ-24301-5.4.2.5-008"]
def rejectUsimInvalid (integrity t3245Configured switchedOff uiccRemoved t3245Expired : Bool) :
    Bool :=
  (integrity || t3245Configured) && !(switchedOff || uiccRemoved || t3245Expired)

/-- The "SIM/USIM considered invalid" counters a UE may maintain; `none` when it does not. -/
structure InvalidCounters where
  gprs : Option Nat
  nonGprs : Option Nat
  deriving DecidableEq, Repr

/-- Each maintained counter is set to its implementation-specific maximum. -/
@[req "REQ-24301-5.4.2.5-009" "REQ-24301-5.4.2.5-010"]
def rejectCounters (integrity t3245Configured : Bool) (c : InvalidCounters)
    (maxGprs maxNonGprs : Nat) : InvalidCounters :=
  if integrity || t3245Configured then
    { gprs := c.gprs.map fun _ => maxGprs, nonGprs := c.nonGprs.map fun _ => maxNonGprs }
  else c

/-- Parameters of other systems that the UE also handles: the GMM and MM ones as in TS 24.008, the
5GMM ones as in TS 24.501. -/
inductive OtherSystemParameter where
  | gmmState | gprsUpdateStatus | pTmsi | pTmsiSignature | rai | gprsCksn
  | mmUpdateStatus | tmsi | lai | cksn
  | fiveGmmState | fiveGsUpdateStatus | fiveGGuti | lastVisitedRegisteredTai | taiList | ngKsi
  deriving DecidableEq, Repr

/-- On a reject that passes the integrity check, or with T3245 configured: GMM and MM parameters
when A/Gb or Iu mode is supported; 5GMM parameters in single-registration mode. -/
@[req "REQ-24301-5.4.2.5-011" "REQ-24301-5.4.2.5-012"]
def rejectDelegation (integrity t3245Configured aGbOrIu singleRegistration : Bool) :
    List OtherSystemParameter :=
  if !(integrity || t3245Configured) then []
  else (if aGbOrIu then
    [.gmmState, .gprsUpdateStatus, .pTmsi, .pTmsiSignature, .rai, .gprsCksn,
     .mmUpdateStatus, .tmsi, .lai, .cksn]
  else []) ++
  (if singleRegistration then
    [.fiveGmmState, .fiveGsUpdateStatus, .fiveGGuti, .lastVisitedRegisteredTai, .taiList, .ngKsi]
  else [])

/-- Without integrity protection, with T3416, T3418 or T3420 running and no T3245 configured, T3247
starts if not running, with a random value between 30 and 60 minutes. -/
@[req "REQ-24301-5.4.2.5-013"]
def startsT3247 (integrity t3416 t3418 t3420 t3245Configured t3247Running : Bool)
    (random : Nat) : Option Nat :=
  if !integrity && (t3416 || t3418 || t3420) && !t3245Configured && !t3247Running then
    some (30 + random % 31)
  else none

/-- What the UE does at once on an AUTHENTICATION REJECT. -/
structure RejectActions where
  abortsEmmProcedures : Bool
  stoppedTimers : List Nat
  entersDeregistered : Bool
  deriving DecidableEq, Repr

/-- On receipt the UE aborts EMM signalling, stops the listed timers that run and enters
EMM-DEREGISTERED. -/
@[req "REQ-24301-5.4.2.5-015"]
def rejectActions (rejectReceived : Bool) (running : List Nat) : Option RejectActions :=
  if rejectReceived then
    some { abortsEmmProcedures := true,
           stoppedTimers := running.filter
             (fun t => [3410, 3416, 3417, 3430, 3421, 3418, 3420].contains t),
           entersDeregistered := true }
  else none

/-- When the MME deactivates the non-emergency EPS bearers. -/
inductive DeactivationPoint where
  | authenticationCompletion | procedureCompletion
  deriving DecidableEq, Repr

/-- The exemption of a UE with an emergency PDN connection from the authentication failure
handling. -/
structure EmergencyExemption where
  mayContinueProcedure : Bool
  deactivatesNonEmergencyAt : DeactivationPoint
  attachedForEmergencyOnly : Bool
  deriving DecidableEq, Repr

/-- With local requirements or operator preference, the MME may continue the ongoing procedure,
deactivates the non-emergency bearers on completion and considers the UE attached for emergency
bearer services only. -/
@[req "REQ-24301-5.4.2.5-016" "REQ-24301-5.4.2.5-017" "REQ-24301-5.4.2.5-018"]
def mmeAfterReject (emergencyPdn localPreference partOfAnotherProcedure : Bool) :
    Option EmergencyExemption :=
  if emergencyPdn && localPreference then
    some { mayContinueProcedure := partOfAnotherProcedure,
           deactivatesNonEmergencyAt :=
             if partOfAnotherProcedure then .procedureCompletion else .authenticationCompletion,
           attachedForEmergencyOnly := true }
  else none

def mmeMayContinueProcedure (emergencyOnly : Bool) : Bool := emergencyOnly

/-! ## 5.4.2.6 Authentication not accepted by the UE -/

/-- Result of the checks of the AUTN parameter. -/
inductive AutnCheck where
  | ok | macInvalid | separationBitZero | sqnOutOfRange
  deriving DecidableEq, Repr

/-- Failure cause and branch of clause 5.4.2.7 (items c, d, e). -/
@[req "REQ-24301-5.4.2.6-003" "REQ-24301-5.4.2.6-004" "REQ-24301-5.4.2.6-005" "REQ-24301-5.4.2.6-006"]
def failureForMacOrSeparation : AutnCheck → Option (Nat × Char)
  | .macInvalid => some (20, 'c')
  | .separationBitZero => some (26, 'd')
  | _ => none

/-- The AUTHENTICATION FAILURE for an SQN out of range: cause, re-synchronization token and the
item of clause 5.4.2.7 that the UE then follows. -/
structure SynchFailure where
  emmCause : Nat
  auts : Nat
  followsItem : Char
  deriving DecidableEq, Repr

/-- SQN out of range: cause #21 with the AUTS provided by the USIM, then item e. -/
@[req "REQ-24301-5.4.2.6-007" "REQ-24301-5.4.2.6-008"]
def failureForSqn (usimAuts : Nat) : AutnCheck → Option SynchFailure
  | .sqnOutOfRange => some { emmCause := 21, auts := usimAuts, followsItem := 'e' }
  | _ => none

/-- Returning an AUTHENTICATION FAILURE deletes the stored RAND and RES and stops T3416. -/
@[req "REQ-24301-5.4.2.6-009"]
def afterAuthenticationFailure (_st : RandStore) : RandStore := {}

/-! ## 5.4.2.7 Abnormal cases -/

/-- An EMM specific procedure that can be ongoing around an authentication. -/
inductive SpecificProcedure where
  | attach | detach | trackingAreaUpdating
  deriving DecidableEq, Repr

/-- On an expiry of T3460: retransmission, or the abort of the authentication procedure and of the
ongoing EMM specific procedure with the release of the NAS signalling connection. -/
inductive T3460Action where
  | retransmitAndRestartT3460
  | abortAndRelease (abortedSpecificProcedure : Option SpecificProcedure)
  deriving DecidableEq, Repr

@[req "REQ-24301-5.4.2.7-002" "REQ-24301-5.4.2.7-003"]
def onT3460Expiry (expiryCount : Nat) (ongoing : Option SpecificProcedure) : T3460Action :=
  if expiryCount ≥ 5 then .abortAndRelease ongoing else .retransmitAndRestartT3460

/-- The failure item: cause, timer started and whether retransmission timers are stopped. -/
structure FailureResponse where
  cause : Nat
  startsTimer : Nat
  stopsRetransmissionTimers : Bool
  deriving DecidableEq, Repr

/-- Item c: MAC failure, timer T3418. -/
@[req "REQ-24301-5.4.2.7-004" "REQ-24301-5.4.2.7-005"]
def macFailureResponse (check : AutnCheck) : Option FailureResponse :=
  if check == .macInvalid then
    some { cause := 20, startsTimer := 3418, stopsRetransmissionTimers := true }
  else none

/-- Item d: non-EPS authentication unacceptable, timer T3418. -/
@[req "REQ-24301-5.4.2.7-015" "REQ-24301-5.4.2.7-016"]
def nonEpsFailureResponse (check : AutnCheck) : Option FailureResponse :=
  if check == .separationBitZero then
    some { cause := 26, startsTimer := 3418, stopsRetransmissionTimers := true }
  else none

/-- Item e: synch failure, timer T3420. -/
@[req "REQ-24301-5.4.2.7-023" "REQ-24301-5.4.2.7-024"]
def synchFailureResponse (check : AutnCheck) : Option FailureResponse :=
  if check == .sqnOutOfRange then
    some { cause := 21, startsTimer := 3420, stopsRetransmissionTimers := true }
  else none

/-- Incorrect mapping: a new AUTHENTICATION REQUEST; correct mapping: the network ends with an
AUTHENTICATION REJECT. -/
@[req "REQ-24301-5.4.2.7-009" "REQ-24301-5.4.2.7-011"]
def mappingOutcome (mappingCorrect : Bool) : NetworkReaction :=
  if mappingCorrect then .authenticationReject else .restartAuthentication

@[req "REQ-24301-5.4.2.7-020" "REQ-24301-5.4.2.7-022"]
def mappingOutcomeNonEps (mappingCorrect : Bool) : NetworkReaction := mappingOutcome mappingCorrect

/-- What the UE does with a new AUTHENTICATION REQUEST after a failure. -/
structure NewRequestHandling where
  stopsTimer : Option Nat
  processesChallenge : Bool
  deriving DecidableEq, Repr

/-- T3418 or T3420 stops, if running, and the challenge is processed. -/
@[req "REQ-24301-5.4.2.7-010" "REQ-24301-5.4.2.7-021" "REQ-24301-5.4.2.7-027"]
def onNewRequestAfterFailure (runningTimer : Option Nat) : NewRequestHandling :=
  { stopsTimer := runningTimer.filter (fun t => t == 3418 || t == 3420),
    processesChallenge := true }

/-- What the UE does once the network is validated. -/
structure ValidatedResult where
  sendsResponse : Bool
  startedTimers : List Nat
  deriving DecidableEq, Repr

/-- A valid SQN and MAC: the response is sent and the stopped retransmission timers restart. -/
@[req "REQ-24301-5.4.2.7-012"]
def onValidatedRequest (validSqnAndMac : Bool) (stoppedTimers : List Nat) :
    Option ValidatedResult :=
  if validSqnAndMac then some { sendsResponse := true, startedTimers := stoppedTimers } else none

/-- The same while T3420 runs. -/
@[req "REQ-24301-5.4.2.7-028"]
def onValidatedDuringT3420 (t3420Running validSqnAndMac : Bool) (stoppedTimers : List Nat) :
    Option ValidatedResult :=
  if t3420Running then onValidatedRequest validSqnAndMac stoppedTimers else none

/-- A second request with an unresolved MAC during T3418 restarts item c, or item d for a UMTS
challenge; an invalid SQN leads to item e. -/
@[req "REQ-24301-5.4.2.7-013" "REQ-24301-5.4.2.7-014"]
def secondRequestDuringT3418 (macUnresolved umts sqnInvalid : Bool) : Option Char :=
  if macUnresolved then some (if umts then 'd' else 'c') else if sqnInvalid then some 'e' else none

/-- The network's handling of the first "synch failure". -/
structure Resynchronisation where
  usesReturnedAuts : Bool
  deletesUnusedVectors : Bool
  obtainsNewVectors : Bool
  initiatesAuthenticationWhenDone : Bool
  deriving DecidableEq, Repr

/-- On the first failure the network resynchronises with the returned AUTS and then initiates the
authentication procedure. -/
@[req "REQ-24301-5.4.2.7-025" "REQ-24301-5.4.2.7-026"]
def resynchronisation (firstSynchFailure : Bool) : Option Resynchronisation :=
  if firstSynchFailure then
    some { usesReturnedAuts := true, deletesUnusedVectors := true, obtainsNewVectors := true,
           initiatesAuthenticationWhenDone := true }
  else none

/-- A second request while T3420 runs: items c or d for an unresolved MAC, item e for an invalid
SQN. -/
@[req "REQ-24301-5.4.2.7-029"]
def requestDuringT3420 (validSqnAndMac macUnresolved umts sqnInvalid : Bool) : Option Char :=
  if validSqnAndMac then none
  else secondRequestDuringT3418 macUnresolved umts sqnInvalid

/-- An AUTHENTICATION REJECT triggers the actions of clause 5.4.2.5. -/
def rejectTriggersClause5425 (rejectReceived : Bool) : Bool := rejectReceived

/-- The procedure re-initiated after a transmission failure. -/
inductive Reinitiation where
  | tau | attach | none
  deriving DecidableEq, Repr

/-- The handling of a transmission failure for TAU and attach. -/
structure TransmissionFailureActions where
  stoppedTimers : List Nat
  reinitiates : Reinitiation
  deriving DecidableEq, Repr

/-- On a transmission failure of the AUTHENTICATION RESPONSE or FAILURE, T3418 and T3420 stop, if
running, and the triggering TAU or attach is re-initiated. -/
@[req "REQ-24301-5.4.2.7-033" "REQ-24301-5.4.2.7-034"]
def onTransmissionFailure (running : List Nat) (triggeredByTau triggeredByAttach : Bool) :
    TransmissionFailureActions :=
  { stoppedTimers := running.filter (fun t => t == 3418 || t == 3420),
    reinitiates := if triggeredByTau then .tau else if triggeredByAttach then .attach else .none }

/-- The handling of a transmission failure for a service request. -/
structure ServiceRequestFailureActions where
  stoppedTimers : List Nat
  abortsAuthentication : Bool
  initiatesTau : Bool
  deriving DecidableEq, Repr

/-- T3418 and T3420 stop, if running; with a TAI change out of the TAI list the authentication is
aborted and a tracking area update initiated. -/
@[req "REQ-24301-5.4.2.7-035" "REQ-24301-5.4.2.7-036" "REQ-24301-5.4.2.7-037"]
def serviceRequestTransmissionFailure (running : List Nat) (taiChanged taiInList : Bool) :
    ServiceRequestFailureActions :=
  { stoppedTimers := running.filter (fun t => t == 3418 || t == 3420),
    abortsAuthentication := taiChanged && !taiInList,
    initiatesTau := taiChanged && !taiInList }

/-- What the UE may do when it leaves the TAI list before sending the response. -/
structure CellChangeOption where
  mayDiscardResponse : Bool
  continuesWithTau : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.4.2.7-040"]
def taiNotInList (taiInList responseSent : Bool) : Option CellChangeOption :=
  if !taiInList && !responseSent then
    some { mayDiscardResponse := true, continuesWithTau := true }
  else none

/-- An AUTHENTICATION REQUEST not delivered due to handover is retransmitted after a successful intra
MME handover into a TA of the list, or after a handover failure while the S1 connection exists. -/
@[req "REQ-24301-5.4.2.7-038" "REQ-24301-5.4.2.7-039"]
def mmeRetransmitsAfterHandover
    (notDelivered intraMmeHandoverCompleted taiInList handoverFailed s1Exists : Bool) : Bool :=
  notDelivered && ((intraMmeHandoverCompleted && taiInList) || (handoverFailed && s1Exists))

/-- What the UE does with an AUTHENTICATION REJECT it does not accept. -/
structure IgnoredReject where
  discards : Bool
  mayReleaseRrcAndBarCell : Bool
  deriving DecidableEq, Repr

/-- A reject without integrity protection while none of T3416, T3418 and T3420 runs is discarded,
and the UE may release the RRC connection locally and treat the cell as barred. -/
@[req "REQ-24301-5.4.2.7-041" "REQ-24301-5.4.2.7-042"]
def discardsRejectWithoutTimers (integrity t3416 t3418 t3420 : Bool) : Option IgnoredReject :=
  if !integrity && !(t3416 || t3418 || t3420) then
    some { discards := true, mayReleaseRrcAndBarCell := true }
  else none

/-- The number of consecutive authentication failures, the latest first; each entry is the failure
cause and whether the challenge arrived while the timer of the previous failure was running. -/
def consecutiveFailures : List (Nat × Bool) → Nat
  | [] => 0
  | (cause, whileTimerRunning) :: rest =>
    if cause == 20 || cause == 21 || cause == 26 then
      if whileTimerRunning then 1 + consecutiveFailures rest else 1
    else 0

/-- The network failed the check on expiry of T3418 or T3420, or on three consecutive failures
(causes #20, #21, #26). -/
@[req "REQ-24301-5.4.2.7-045" "REQ-24301-5.4.2.7-046"]
def networkFailsCheck (t3418Expired t3420Expired : Bool) (history : List (Nat × Bool)) : Bool :=
  t3418Expired || t3420Expired || consecutiveFailures history ≥ 3

/-- The MME may respond with the security mode control procedure selecting EIA0 and EEA0, or abort
the authentication and continue with the current security context. -/
inductive MmeFailureResponse where
  | nullAlgorithms | abortKeepContext
  deriving DecidableEq, Repr

/-- Either response is open to the MME for an emergency PDN connection under its local preference, or
for an RLOS PDN connection under its local policy; it need not choose one. -/
@[req "REQ-24301-5.4.2.7-049" "REQ-24301-5.4.2.7-061"]
def mmeMayRespond (emergencyPdn localPreference rlosPdn localPolicy : Bool)
    (chosen : Option MmeFailureResponse) : Option MmeFailureResponse :=
  if (emergencyPdn && localPreference) || (rlosPdn && localPolicy) then chosen else none

/-- What the MME does with the bearers of a UE with an emergency PDN connection. -/
structure MmeEmergencyFailure where
  deactivatesNow : Bool
  deactivatesOnCompletion : Bool
  attachedForEmergencyOnly : Bool
  deriving DecidableEq, Repr

/-- The non-emergency EPS bearers are deactivated, after an ongoing PDN connectivity procedure
completes, and the UE is considered attached for emergency bearer services only. -/
@[req "REQ-24301-5.4.2.7-050" "REQ-24301-5.4.2.7-051" "REQ-24301-5.4.2.7-052"]
def mmeDeactivatesNonEmergency (emergencyPdn localPreference pdnProcedureOngoing : Bool) :
    Option MmeEmergencyFailure :=
  if emergencyPdn && localPreference then
    some { deactivatesNow := !pdnProcedureOngoing, deactivatesOnCompletion := pdnProcedureOngoing,
           attachedForEmergencyOnly := true }
  else none

/-- The effect of a SECURITY MODE COMMAND that arrives before T3418 or T3420 expires. -/
structure SmcBeforeExpiry where
  deemsNetworkPassed : Bool
  stopsTimer : Nat
  executesSecurityModeControl : Bool
  deriving DecidableEq, Repr

/-- A UE with an emergency or RLOS PDN connection that sent an AUTHENTICATION FAILURE takes the
command as proof that the network passed the check. -/
@[req "REQ-24301-5.4.2.7-053" "REQ-24301-5.4.2.7-063"]
def smcDuringFailureTimer (emergencyPdn rlosPdn sentFailure : Bool) (runningTimer : Option Nat) :
    Option SmcBeforeExpiry :=
  if (emergencyPdn || rlosPdn) && sentFailure then
    (runningTimer.filter (fun t => t == 3418 || t == 3420)).map fun t =>
      { deemsNetworkPassed := true, stopsTimer := t, executesSecurityModeControl := true }
  else none

/-- What a UE with an emergency or RLOS PDN connection does when T3418 or T3420 expires. -/
structure ExpiryExemption where
  deemsNetworkFailed : Bool
  keepsSecurityContext : Bool
  disconnectsNow : Bool
  disconnectsOnCompletion : Bool
  deriving DecidableEq, Repr

/-- With an emergency PDN connection the UE does not follow item f; it keeps the security context
and deactivates the non-emergency bearers by the UE requested PDN disconnect procedure. -/
@[req "REQ-24301-5.4.2.7-054" "REQ-24301-5.4.2.7-055" "REQ-24301-5.4.2.7-056"]
def emergencyOnExpiry (emergencyPdn pdnProcedureOngoing : Bool) : Option ExpiryExemption :=
  if emergencyPdn then
    some { deemsNetworkFailed := false, keepsSecurityContext := true,
           disconnectsNow := !pdnProcedureOngoing, disconnectsOnCompletion := pdnProcedureOngoing }
  else none

/-- With an emergency PDN connection the retransmission timers are restarted if they were stopped
and their procedures are not completed. -/
@[req "REQ-24301-5.4.2.7-057" "REQ-24301-5.4.2.7-058" "REQ-24301-5.4.2.7-059"]
def restartsRetransmissionTimers
    (emergencyPdn wasRunningAndStopped procedureCompleted : Bool) : Bool :=
  emergencyPdn && wasRunningAndStopped && !procedureCompleted

/-- The UE considers itself attached for emergency bearer services only. -/
def attachedForEmergencyOnly (emergencyPdn : Bool) : Bool := emergencyPdn

/-- RLOS: the network considers the UE attached for access to RLOS. -/
def networkConsidersRlos (rlosAttached : Bool) : Bool := rlosAttached

/-- On timer expiry the UE with an RLOS PDN connection does not follow item f and keeps the
security context. -/
@[req "REQ-24301-5.4.2.7-064" "REQ-24301-5.4.2.7-065"]
def rlosOnExpiry (rlosPdn : Bool) : Option ExpiryExemption :=
  if rlosPdn then
    some { deemsNetworkFailed := false, keepsSecurityContext := true,
           disconnectsNow := false, disconnectsOnCompletion := false }
  else none

/-- The same with an RLOS PDN connection. -/
@[req "REQ-24301-5.4.2.7-066" "REQ-24301-5.4.2.7-067" "REQ-24301-5.4.2.7-068"]
def rlosRestartsTimers (rlosPdn wasRunningAndStopped procedureCompleted : Bool) : Bool :=
  rlosPdn && wasRunningAndStopped && !procedureCompleted

def attachedForRlosOnly (rlosPdn : Bool) : Bool := rlosPdn

end FiveGLean.TS24301.Auth
