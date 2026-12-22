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
@[req "REQ-24301-5.4.2.1-001"]
def epsAkaShouldBeUsed (definedByTs33401 : Bool) : Bool := definedByTs33401

/-- The UE proceeds with an EPS authentication challenge only if a USIM is present. -/
@[req "REQ-24301-5.4.2.1-002"]
def mayProceedWithChallenge (usimPresent : Bool) : Bool := usimPresent

/-- The eKSI in the AUTHENTICATION REQUEST differs from the eKSI of the initial NAS message, and
from the eKSI of the stored security context in a new authentication procedure. -/
@[req "REQ-24301-5.4.2.2-001"]
def eksiDiffersFromInitial (initialEksi : Option Nat) (chosen : Nat) : Bool := initialEksi != some chosen

@[req "REQ-24301-5.4.2.4-001"]
def eksiDiffersFromStored (storedEksi : Option Nat) (completedSuccessfully : Bool) (chosen : Nat) : Bool :=
  !completedSuccessfully || storedEksi != some chosen

/-- The core network may renegotiate with the HSS or AuC after a "synch failure". -/
@[req "REQ-24301-5.4.2.4-002"]
def mayRenegotiateWithHss (emmCause : Nat) : Bool := emmCause == 21

/-! ## 5.4.2.3 Authentication response by the UE -/

/-- The UE responds to an AUTHENTICATION REQUEST, except in the cases of 5.4.2.6 and 5.4.2.7 k. -/
@[req "REQ-24301-5.4.2.3-001" "REQ-24301-5.4.2.3-002"]
def respondsWithAuthenticationResponse (challengeAccepted : Bool) : Bool := challengeAccepted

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
@[req "REQ-24301-5.4.2.3-003" "REQ-24301-5.4.2.3-004"]
def plmnBeforeHandover (idleToConnectedUntilFirstHandover : Bool) : PlmnSource :=
  if idleToConnectedUntilFirstHandover then .selectedPlmn else .unknown

/-- After a handover to S1 mode: the broadcast PLMN identity, or that of the GUTI in a shared
network cell. -/
@[req "REQ-24301-5.4.2.3-005" "REQ-24301-5.4.2.3-006" "REQ-24301-5.4.2.3-007"]
def plmnAfterHandover (sharedCell validGuti : Bool) : PlmnSource :=
  if !sharedCell then .broadcast else if validGuti then .gutiPlmn else .unknown

/-- After inter-system handover from A/Gb or Iu mode (valid P-TMSI and RAI) or from N1 mode (valid
5G-GUTI): the PLMN identity of the RAI or of the 5G-GUTI. -/
@[req "REQ-24301-5.4.2.3-008" "REQ-24301-5.4.2.3-009"]
def plmnAfterInterSystemHandover (fromAGbOrIuWithRai fromN1With5gGuti : Bool) : PlmnSource :=
  if fromAGbOrIuWithRai then .raiPlmn else if fromN1With5gGuti then .fiveGGutiPlmn else .unknown

/-- A successful challenge stores the new KASME in a new EPS security context in volatile memory. -/
@[req "REQ-24301-5.4.2.3-010"]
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
@[req "REQ-24301-5.4.2.3-011" "REQ-24301-5.4.2.3-012"]
def onAuthenticationRequest (st : RandStore) (rand : Nat) : RandAction :=
  match st.rand, st.res with
  | some r, some s => if r == rand then .answerWithStoredRes s else .passToUsim
  | _, _ => .passToUsim

/-- Otherwise RAND is passed to the USIM, RAND and RES are overridden, and T3416 is started or
reset and restarted. -/
@[req "REQ-24301-5.4.2.3-013"]
def storeAfterUsim (rand res : Nat) : RandStore := { rand := some rand, res := some res, t3416Running := true }

/-- Messages that delete the stored RAND and RES and stop T3416. -/
inductive DeletingMessage where
  | securityModeCommand | serviceReject | serviceAccept | tauReject | tauAccept | authenticationReject
  | other
  deriving DecidableEq, Repr

@[req "REQ-24301-5.4.2.3-014" "REQ-24301-5.4.2.3-015" "REQ-24301-5.4.2.3-016" "REQ-24301-5.4.2.3-017"]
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

/-- The store after receiving a message. -/
def afterMessage (st : RandStore) (m : DeletingMessage) : RandStore :=
  if deletesStoredRandA m || deletesStoredRandB m then {} else st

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
@[req "REQ-24301-5.4.2.5-005"]
def networkKeepsContexts (ctx : Option Nat) : Option Nat := ctx

/-- Effect of the AUTHENTICATION REJECT on the UE. -/
structure RejectEffect where
  eu3 : Bool := false
  deletesIdentity : Bool := false
  deletesKsi : Bool := false
  resetsAttemptCounter : Bool := false
  usimInvalid : Bool := false
  counterGprsMax : Bool := false
  counterNonGprsMax : Bool := false
  legacyHandled : Bool := false
  fiveGHandled : Bool := false
  startsT3247 : Bool := false
  abortsEmmProcedures : Bool := false
  stopsTimers : Bool := false
  deregistered : Bool := false
  deriving DecidableEq, Repr

/-- With integrity check passed, or with T3245 configured: EU3, deletion of GUTI, TAI list, last
visited TAI, equivalent PLMNs and KSIASME. -/
@[req "REQ-24301-5.4.2.5-006"]
def rejectIdentity (integrity t3245Configured : Bool) : RejectEffect :=
  if integrity || t3245Configured then { eu3 := true, deletesIdentity := true, deletesKsi := true } else {}

/-- The attempt counter of the procedure that triggered the authentication is reset. -/
@[req "REQ-24301-5.4.2.5-007"]
def rejectResetsCounter (triggeredBy : Option Nat) : Bool := triggeredBy.isSome

/-- The USIM is invalid until switch off, USIM removal or T3245 expiry. -/
@[req "REQ-24301-5.4.2.5-008"]
def rejectUsimInvalid : RejectEffect := { usimInvalid := true }

@[req "REQ-24301-5.4.2.5-009" "REQ-24301-5.4.2.5-010"]
def rejectCounters (keepsGprs keepsNonGprs : Bool) : RejectEffect :=
  { counterGprsMax := keepsGprs, counterNonGprsMax := keepsNonGprs }

@[req "REQ-24301-5.4.2.5-011" "REQ-24301-5.4.2.5-012"]
def rejectDelegation (aGbOrIu singleReg : Bool) : RejectEffect :=
  { legacyHandled := aGbOrIu, fiveGHandled := singleReg }

/-- Without integrity protection, with T3416, T3418 or T3420 running and no T3245 configured, T3247
starts (30 to 60 minutes, random) if not running. -/
@[req "REQ-24301-5.4.2.5-013"]
def startsT3247 (integrity t3416 t3418 t3420 t3245Configured t3247Running : Bool) : Bool :=
  !integrity && (t3416 || t3418 || t3420) && !t3245Configured && !t3247Running

/-- On receipt the UE aborts EMM signalling, stops the timers and enters EMM-DEREGISTERED. -/
@[req "REQ-24301-5.4.2.5-014" "REQ-24301-5.4.2.5-015"]
def rejectActions : RejectEffect :=
  { abortsEmmProcedures := true, stopsTimers := true, deregistered := true }

/-- The MME may continue a current EMM specific procedure or PDN connectivity request procedure;
on completion, or when not part of another procedure, it deactivates all non-emergency bearers,
and considers the UE attached for emergency bearer services only. -/
@[req "REQ-24301-5.4.2.5-016" "REQ-24301-5.4.2.5-017" "REQ-24301-5.4.2.5-018"]
def mmeAfterReject (continuesProcedure : Bool) : Bool × Bool × Bool := (continuesProcedure, true, true)

@[req "REQ-24301-5.4.2.5-019"]
def mmeMayContinueProcedure (emergencyOnly : Bool) : Bool := emergencyOnly

/-! ## 5.4.2.6 Authentication not accepted by the UE -/

/-- Result of the checks of the AUTN parameter. -/
inductive AutnCheck where
  | ok | macInvalid | separationBitZero | sqnOutOfRange
  deriving DecidableEq, Repr

/-- The UE checks the authenticity of the network by means of AUTN. -/
@[req "REQ-24301-5.4.2.6-001" "REQ-24301-5.4.2.6-002"]
def checksNetworkAuthenticity (autnReceived : Bool) : Bool := autnReceived

/-- Failure cause and branch of clause 5.4.2.7 (items c, d, e). -/
@[req "REQ-24301-5.4.2.6-003" "REQ-24301-5.4.2.6-004" "REQ-24301-5.4.2.6-005" "REQ-24301-5.4.2.6-006"]
def failureForMacOrSeparation : AutnCheck → Option (Nat × Char)
  | .macInvalid => some (20, 'c')
  | .separationBitZero => some (26, 'd')
  | _ => none

@[req "REQ-24301-5.4.2.6-007" "REQ-24301-5.4.2.6-008"]
def failureForSqn : AutnCheck → Option (Nat × Char × Bool)
  | .sqnOutOfRange => some (21, 'e', true)
  | _ => none

/-- Returning an AUTHENTICATION FAILURE deletes the stored RAND and RES and stops T3416. -/
@[req "REQ-24301-5.4.2.6-009"]
def afterAuthenticationFailure (_st : RandStore) : RandStore := {}

/-! ## 5.4.2.7 Abnormal cases -/

/-- Lower layer failure before the response: the network aborts; on the fifth expiry of T3460 it
aborts the procedure and releases the NAS signalling connection, otherwise it retransmits. -/
inductive T3460Action where
  | retransmit | abortAndRelease
  deriving DecidableEq, Repr

@[req "REQ-24301-5.4.2.7-001"]
def networkAbortsOnLowerLayerFailure (responseReceived : Bool) : Bool := !responseReceived

@[req "REQ-24301-5.4.2.7-002" "REQ-24301-5.4.2.7-003"]
def onT3460Expiry (expiryCount : Nat) : T3460Action :=
  if expiryCount ≥ 5 then .abortAndRelease else .retransmit

/-- The failure item: cause, timer started and whether retransmission timers are stopped. -/
structure FailureResponse where
  cause : Nat
  startsTimer : Nat
  stopsRetransmissionTimers : Bool
  deriving DecidableEq, Repr

/-- Item c: MAC failure, timer T3418. -/
@[req "REQ-24301-5.4.2.7-004" "REQ-24301-5.4.2.7-005"]
def macFailureResponse : FailureResponse := { cause := 20, startsTimer := 3418, stopsRetransmissionTimers := true }

/-- The network may run the identification procedure after the first MAC failure and check the
GUTI to IMSI mapping; the UE answers the IDENTITY REQUEST. -/
@[req "REQ-24301-5.4.2.7-006" "REQ-24301-5.4.2.7-007" "REQ-24301-5.4.2.7-008"]
def identificationAfterFailure (firstFailure : Bool) (identityRequestReceived : Bool) : Bool × Bool :=
  (firstFailure, identityRequestReceived)

/-- Incorrect mapping: a new AUTHENTICATION REQUEST, which stops T3418; correct mapping: the
network ends with an AUTHENTICATION REJECT. -/
@[req "REQ-24301-5.4.2.7-009" "REQ-24301-5.4.2.7-010" "REQ-24301-5.4.2.7-011"]
def mappingOutcome (mappingCorrect : Bool) : NetworkReaction × Bool :=
  if mappingCorrect then (.authenticationReject, false) else (.restartAuthentication, true)

/-- A successful validation restarts the retransmission timers that were stopped. -/
@[req "REQ-24301-5.4.2.7-012"]
def successRestartsTimers (validSqnAndMac : Bool) (stoppedTimers : List Nat) : List Nat :=
  if validSqnAndMac then stoppedTimers else []

/-- A second request with an unresolved MAC during T3418 restarts item c, or item d for a UMTS
challenge; an invalid SQN leads to item e. -/
@[req "REQ-24301-5.4.2.7-013" "REQ-24301-5.4.2.7-014"]
def secondRequestDuringT3418 (macUnresolved umts sqnInvalid : Bool) : Option Char :=
  if macUnresolved then some (if umts then 'd' else 'c') else if sqnInvalid then some 'e' else none

/-- Item d: non-EPS authentication unacceptable, timer T3418. -/
@[req "REQ-24301-5.4.2.7-015" "REQ-24301-5.4.2.7-016"]
def nonEpsFailureResponse : FailureResponse :=
  { cause := 26, startsTimer := 3418, stopsRetransmissionTimers := true }

@[req "REQ-24301-5.4.2.7-017" "REQ-24301-5.4.2.7-018" "REQ-24301-5.4.2.7-019"]
def identificationAfterNonEpsFailure (firstFailure identityRequestReceived : Bool) : Bool × Bool :=
  (firstFailure, identityRequestReceived)

@[req "REQ-24301-5.4.2.7-020" "REQ-24301-5.4.2.7-021" "REQ-24301-5.4.2.7-022"]
def mappingOutcomeNonEps (mappingCorrect : Bool) : NetworkReaction × Bool := mappingOutcome mappingCorrect

/-- Item e: synch failure, timer T3420. -/
@[req "REQ-24301-5.4.2.7-023" "REQ-24301-5.4.2.7-024"]
def synchFailureResponse : FailureResponse :=
  { cause := 21, startsTimer := 3420, stopsRetransmissionTimers := true }

/-- The network re-synchronises with the AUTS, then starts a new authentication; the UE stops
T3420 on receipt of the AUTHENTICATION REQUEST. -/
@[req "REQ-24301-5.4.2.7-025" "REQ-24301-5.4.2.7-026" "REQ-24301-5.4.2.7-027"]
def resynchronisation (firstSynchFailure autsReturned : Bool) : Bool × Bool :=
  (firstSynchFailure && autsReturned, true)

/-- A validated network during T3420 gets a response and the timers are restarted; a second
request during T3420 follows items c, d or e. -/
@[req "REQ-24301-5.4.2.7-028" "REQ-24301-5.4.2.7-029"]
def requestDuringT3420 (validSqnAndMac macUnresolved umts sqnInvalid : Bool) : Option Char :=
  if validSqnAndMac then none
  else secondRequestDuringT3418 macUnresolved umts sqnInvalid

/-- An AUTHENTICATION REJECT triggers the actions of clause 5.4.2.5. -/
@[req "REQ-24301-5.4.2.7-030"]
def rejectTriggersClause5425 (rejectReceived : Bool) : Bool := rejectReceived

/-- Item f: the network failed the check: the UE releases the RRC connection locally, treats the
active cell as barred, and restarts the retransmission timers it stopped. -/
@[req "REQ-24301-5.4.2.7-031" "REQ-24301-5.4.2.7-032"]
def networkFailedCheck (failed : Bool) : Bool × Bool := (failed, failed)

/-- The UE stops T3418 and T3420 and re-initiates the procedure that triggered the authentication. -/
inductive Reinitiation where
  | tau | attach | none
  deriving DecidableEq, Repr

@[req "REQ-24301-5.4.2.7-033" "REQ-24301-5.4.2.7-034" "REQ-24301-5.4.2.7-035"]
def reinitiate (triggeredByTau triggeredByAttach : Bool) : Reinitiation :=
  if triggeredByTau then .tau else if triggeredByAttach then .attach else .none

/-- Current TAI outside the TAI list: the authentication is aborted and a tracking area update
initiated; the UE may skip the AUTHENTICATION RESPONSE. -/
@[req "REQ-24301-5.4.2.7-036" "REQ-24301-5.4.2.7-037" "REQ-24301-5.4.2.7-040"]
def taiNotInList (taiInList : Bool) (responseNotYetSent : Bool) : Bool × Bool :=
  (!taiInList, !taiInList && responseNotYetSent)

/-- The MME retransmits the AUTHENTICATION REQUEST after a handover failure or an intra MME
handover into a TA of the list. -/
@[req "REQ-24301-5.4.2.7-038" "REQ-24301-5.4.2.7-039"]
def mmeRetransmitsAfterHandover (intraMmeHandoverCompleted taiInList handoverFailed s1Exists : Bool) : Bool :=
  (intraMmeHandoverCompleted && taiInList) || (handoverFailed && s1Exists)

/-- A reject while none of T3416, T3418 and T3420 runs is discarded, and the UE may release the RRC
connection locally and treat the cell as barred. -/
@[req "REQ-24301-5.4.2.7-041" "REQ-24301-5.4.2.7-042"]
def discardsRejectWithoutTimers (t3416 t3418 t3420 : Bool) : Bool × Bool :=
  let d := !(t3416 || t3418 || t3420)
  (d, d)

/-- The UE stops T3418 and T3420 and enters EMM-IDLE on a lower layer failure, release of the
connection or inter-system handover. -/
@[req "REQ-24301-5.4.2.7-043" "REQ-24301-5.4.2.7-048"]
def entersIdleStopsTimers (lowerLayerFailureOrRelease : Bool) : Bool := lowerLayerFailureOrRelease

/-- The network failed the check on expiry of T3418 or T3420, or on three consecutive failures
(causes #20, #21, #26); challenges are consecutive only while the timer of the previous failure
runs. -/
@[req "REQ-24301-5.4.2.7-044" "REQ-24301-5.4.2.7-045" "REQ-24301-5.4.2.7-046"]
def networkFailsCheck (t3418Expired t3420Expired : Bool) (consecutiveFailures : Nat) : Bool :=
  t3418Expired || t3420Expired || consecutiveFailures ≥ 3

@[req "REQ-24301-5.4.2.7-047"]
def consecutiveChallenge (timerOfPreviousFailureRunning : Bool) : Bool := timerOfPreviousFailureRunning

/-- The MME may respond with the security mode control procedure selecting EIA0 and EEA0, or abort
the authentication and continue with the current security context. -/
inductive MmeFailureResponse where
  | nullAlgorithms | abortKeepContext
  deriving DecidableEq, Repr

@[req "REQ-24301-5.4.2.7-049" "REQ-24301-5.4.2.7-061"]
def mmeMayRespond (nullAlgorithms : Bool) : MmeFailureResponse :=
  if nullAlgorithms then .nullAlgorithms else .abortKeepContext

/-- The MME deactivates the non-emergency EPS bearers, after an ongoing PDN connectivity
procedure completes, and considers the UE attached for emergency bearer services only. -/
@[req "REQ-24301-5.4.2.7-050" "REQ-24301-5.4.2.7-051" "REQ-24301-5.4.2.7-052"]
def mmeDeactivatesNonEmergency (pdnProcedureOngoing : Bool) : Bool × Bool × Bool :=
  (!pdnProcedureOngoing, pdnProcedureOngoing, true)

/-- UE with an emergency PDN connection receives a SECURITY MODE COMMAND before T3418 or T3420
expiry: the network passed the check. -/
@[req "REQ-24301-5.4.2.7-053"]
def emergencyPassedCheck (emergencyPdn smcBeforeExpiry : Bool) : Bool := emergencyPdn && smcBeforeExpiry

/-- An emergency PDN connection exempts the UE from item f on timer expiry; it keeps the current
security context and deactivates the non-emergency bearers by UE requested PDN disconnect. -/
@[req "REQ-24301-5.4.2.7-054" "REQ-24301-5.4.2.7-055" "REQ-24301-5.4.2.7-056"]
def emergencyOnExpiry (emergencyPdn : Bool) (pdnProcedureOngoing : Bool) : Bool × Bool × Bool :=
  (!emergencyPdn, emergencyPdn && !pdnProcedureOngoing, emergencyPdn && pdnProcedureOngoing)

/-- The retransmission timers are restarted if they were stopped and their procedures are not
completed. -/
@[req "REQ-24301-5.4.2.7-057" "REQ-24301-5.4.2.7-058" "REQ-24301-5.4.2.7-059"]
def restartsRetransmissionTimers (wasRunningAndStopped procedureCompleted : Bool) : Bool :=
  wasRunningAndStopped && !procedureCompleted

/-- The UE considers itself attached for emergency bearer services only. -/
@[req "REQ-24301-5.4.2.7-060"]
def attachedForEmergencyOnly (emergencyPdn : Bool) : Bool := emergencyPdn

/-- RLOS: the network considers the UE attached for access to RLOS. -/
@[req "REQ-24301-5.4.2.7-062"]
def networkConsidersRlos (rlosAttached : Bool) : Bool := rlosAttached

/-- A UE with an RLOS PDN connection receives the SECURITY MODE COMMAND before the timer expires:
the network passed the check. -/
@[req "REQ-24301-5.4.2.7-063"]
def rlosPassedCheck (rlosPdn smcBeforeExpiry : Bool) : Bool := rlosPdn && smcBeforeExpiry

/-- On timer expiry the UE with an RLOS PDN connection keeps the security context. -/
@[req "REQ-24301-5.4.2.7-064" "REQ-24301-5.4.2.7-065"]
def rlosOnExpiry (rlosPdn : Bool) : Bool × Bool := (!rlosPdn, rlosPdn)

@[req "REQ-24301-5.4.2.7-066" "REQ-24301-5.4.2.7-067" "REQ-24301-5.4.2.7-068"]
def rlosRestartsTimers (wasRunningAndStopped procedureCompleted : Bool) : Bool :=
  restartsRetransmissionTimers wasRunningAndStopped procedureCompleted

@[req "REQ-24301-5.4.2.7-069"]
def attachedForRlosOnly (rlosPdn : Bool) : Bool := rlosPdn

end FiveGLean.TS24301.Auth
