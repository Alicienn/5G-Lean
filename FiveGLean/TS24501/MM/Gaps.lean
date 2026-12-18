/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Aka
import FiveGLean.TS24501.MM.Timers
import FiveGLean.TS24501.Security.Gaps

/-!
# TS 24.501 clauses 5.4.1, 5.5.1.1, 5.5.2, 5.5.3, 5.5.4: remaining 5GMM behaviour

* Clause 5.4.1.3: choices of the network after an authentication failure or
  reject, and the emergency cases (`onFailureCause`, `afterFailedAuth`,
  `emergencyAuthFailure`).
* Clause 5.5.1.1: the registration attempt counter and the other counters, and
  when each is reset (`CounterEvent`, `RegCounters.apply`).
* Clause 5.5.3: eCall inactivity procedure (`ecallStart`, `ecallInactivity`,
  `ecallOnlyMove`).
* Clause 5.5.4: authentication and key agreement procedure for 5G ProSe
  UE-to-network relay and UE-to-UE relay: the UE (`ProseUe`) and the AMF
  (`ProseAmf`) with timer T3527.
-/

namespace FiveGLean.TS24501.MM.Gaps

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

/-! ## Authentication (clause 5.4.1.3) -/

/-- The network may start a 5G AKA procedure for a UE in 5GMM-CONNECTED mode at
any time. -/
@[req "REQ-24501-5.4.1.3.2-001"]
def mayStartAka (connected : Bool) : Bool := connected

/-- What the network does on an AUTHENTICATION FAILURE. -/
inductive FailureAction where
  /-- Re-synchronise with the returned AUTS, then start the procedure again. -/
  | resynchroniseThenAka
  /-- Start the identification procedure (first receipt of #20 or #26). -/
  | identification
  | proceed
  deriving DecidableEq, Repr

/-- First receipt of cause #20 or #26: the network may start the identification
procedure (`mayIdentify`, an option); first receipt of #21: re-synchronisation
is mandatory; the core network may also renegotiate with the UDM and the AUSF
and give the UE new parameters (the same action). -/
@[req "REQ-24501-5.4.1.3.4-002" "REQ-24501-5.4.1.3.7-006" "REQ-24501-5.4.1.3.7-017"
  "REQ-24501-5.4.1.3.7-030" "REQ-24501-5.4.1.3.7-031"]
def onFailureCause (mayIdentify first : Bool) : Nat → FailureAction
  | 21 => if first then .resynchroniseThenAka else .proceed
  | 20 => if first && mayIdentify then .identification else .proceed
  | 26 => if first && mayIdentify then .identification else .proceed
  | _ => .proceed

/-- The network's answer after the identification in the cases of #20 and #26:
it checks the 5G-GUTI to SUPI mapping; if it was wrong a new AUTHENTICATION
REQUEST follows, if it was correct the AUTHENTICATION REJECT terminates the
procedure. -/
inductive AfterIdentity where
  | newAuthenticationRequest
  | authenticationReject
  deriving DecidableEq, Repr

@[req "REQ-24501-5.4.1.3.7-007" "REQ-24501-5.4.1.3.7-009" "REQ-24501-5.4.1.3.7-011"
  "REQ-24501-5.4.1.3.7-018" "REQ-24501-5.4.1.3.7-020" "REQ-24501-5.4.1.3.7-022"]
def afterIdentity (mappingCorrect : Bool) : AfterIdentity :=
  if mappingCorrect then .authenticationReject else .newAuthenticationRequest

/-- The UE answers the IDENTITY REQUEST as in clause 5.4.3.3: with the identity
asked for (the SUCI is the case of an unsuccessful authentication). -/
@[req "REQ-24501-5.4.1.3.7-008" "REQ-24501-5.4.1.3.7-019"]
def ueAnswersIdentity (requested : Nat → Option Bytes) (kind : Nat) : Option Bytes := requested kind

/-- After an unsuccessful authentication: if the 5G-GUTI was used, the network
should start the identification procedure to get the SUCI and restart; if the
SUCI was used, or the network decides not to identify, it sends an
AUTHENTICATION REJECT (and keeps the contexts unchanged). -/
inductive AfterAuthFailure where
  | identifyThenRestart
  | authenticationReject
  deriving DecidableEq, Repr

@[req "REQ-24501-5.4.1.3.5-001" "REQ-24501-5.4.1.3.5-002"]
def afterFailedAuth (gutiUsed decideIdentify : Bool) : AfterAuthFailure :=
  if gutiUsed && decideIdentify then .identifyThenRestart else .authenticationReject

/-- For a registration with 5GS registration type "emergency registration" at an
AMF configured to allow emergency registration without user identity, the AMF
need not follow the authentication failure procedures and may continue the
current 5GMM specific procedure. -/
@[req "REQ-24501-5.4.1.3.5-039"]
def amfMayContinue (emergencyRegistration allowedWithoutIdentity : Bool) : Bool :=
  emergencyRegistration && allowedWithoutIdentity

/-- The UE may reject the core network because of an incorrect AUTN or ngKSI. -/
@[req "REQ-24501-5.4.1.3.6-004"]
def ueMayReject (autnOk ksiOk : Bool) : Bool := !(autnOk && ksiOk)

/-- The UE may discard sending the AUTHENTICATION RESPONSE if the current TAI
is not in the TAI list and continue with a registration procedure for mobility
and periodic registration update (`taken`: the UE's choice). -/
@[req "REQ-24501-5.4.1.3.7-043"]
def discardAuthResponse (taiInList taken : Bool) : Bool := !taiInList && taken

/-- An AUTHENTICATION REJECT received without integrity protection while neither
T3516 nor T3520 runs is discarded; additionally the UE may request RRC to
release the connection and treat the active cell as barred (choice `taken` of
the UE). -/
@[req "REQ-24501-5.4.1.3.7-045"]
def barCell (integrityProtected t3516Running t3520Running taken : Bool) : Bool :=
  !integrityProtected && !t3516Running && !t3520Running && taken

/-- Timer T3520 expiry at a UE with an emergency PDU session, or the AMF's
choice for the authentication failure of such a UE. -/
inductive EmergencyAuth where
  | nullSmc
  | abortKeepContext
  deriving DecidableEq, Repr

/-- The network need not follow the authentication failure procedure for a UE
with an emergency PDU session; it selects the null algorithms in a security mode
control procedure, or aborts and keeps the current context (`nullSmc`: the AMF's
choice). -/
@[req "REQ-24501-5.4.1.3.7-056"]
def emergencyAuthFailure (nullSmc : Bool) : EmergencyAuth :=
  if nullSmc then .nullSmc else .abortKeepContext

/-- A PDU session with an emergency flag. -/
structure Pdu where
  id : Nat
  emergency : Bool
  deriving DecidableEq, Repr

/-- All non-emergency PDU sessions are released (the AMF indicates it to the SMF;
the UE initiates the UE-requested release). With an ongoing PDU session
establishment the release is done on its completion. Returns the sessions kept
now (all of them while the release is deferred) and whether the release is
deferred. -/
@[req "REQ-24501-5.4.1.3.7-057" "REQ-24501-5.4.1.3.7-058" "REQ-24501-5.4.1.3.7-063"]
def releaseNonEmergency (ongoingEstablishment : Bool) (l : List Pdu) : List Pdu × Bool :=
  (if ongoingEstablishment then l else l.filter (·.emergency), ongoingEstablishment)

/-- The network and the UE behave as if the UE is registered for emergency
services: the UE has an emergency PDU session or is establishing one
(`establishing`). -/
@[req "REQ-24501-5.4.1.3.7-059" "REQ-24501-5.4.1.3.7-067"]
def asRegisteredForEmergency (establishing : Bool) (l : List Pdu) : Bool :=
  establishing || l.any (·.emergency)

/-- Emergency services fallback during authentication failure (items g and h of
clause 5.4.1.3.7): abort the procedure, stop T3517 (service request) or T3510
(registration for mobility and periodic registration update), release the
resources locally and enter 5GMM-REGISTERED, without releasing the N1 NAS
signalling connection (unlike clause 5.4.2.6), then select an E-UTRA cell and,
in single-registration mode after a change to S1 mode, disable N1 mode for
3GPP access. -/
@[req "REQ-24501-5.4.1.3.7-052" "REQ-24501-5.4.1.3.7-053" "REQ-24501-5.4.1.3.7-054"
  "REQ-24501-5.4.1.3.7-055"]
def authFallback (serviceRequest changedToS1 singleReg : Bool) : Security.Gaps.FallbackOutcome :=
  ⟨if serviceRequest then 3517 else 3510, false, true, true, changedToS1 && singleReg⟩

/-! ## Registration attempt counter and related counters (clause 5.5.1.1) -/

/-- A UE in 5GMM-REGISTERED-INITIATED over one access does not initiate a
registration over the other access when both registrations are in the same PLMN
(`samePlmn`). -/
@[req "REQ-24501-5.5.1.1-001" "REQ-24501-5.5.1.1-002"]
def mayInitiateRegistration (samePlmn : Bool) (u : UeMm) (a : Access) : Bool :=
  !samePlmn ||
  match a with
  | .threeGpp => u.ntg.state != .registeredInitiated
  | .nonThreeGpp => u.tg.state != .registeredInitiated

/-- The counters of clause 5.5.1.1. -/
structure RegCounters where
  regAttempts : Nat
  /-- Implementation specific counter for lower layer failure (case d1). -/
  lowerLayer : Nat
  /-- Counter of attempts to stop T3511. -/
  t3511Stops : Nat
  /-- Counter of attempts to register while T3502 is running. -/
  whileT3502 : Nat
  t3519Running : Bool
  suci : Option Bytes
  deriving DecidableEq, Repr

/-- The events of clause 5.5.1.1. -/
inductive CounterEvent where
  | powerOn
  | usimInserted
  | registrationCompleted
  | epsProcedureCompletedSingleReg
  | taiChanged
  | t3502Expired
  | t3346Started
  | t3502Started
  | enteredConnected
  | newSuitableCellOrNetwork
  deriving DecidableEq, Repr

/-- The registration attempt counter is incremented by the failure cases of
clauses 5.5.1.2.7 and 5.5.1.3.7; depending on its value specific actions
follow (retry with T3511 below five, T3502 at five). -/
@[req "REQ-24501-5.5.1.1-003" "REQ-24501-5.5.1.1-004"]
def RegCounters.bump (c : RegCounters) : RegCounters := { c with regAttempts := c.regAttempts + 1 }

/-- Does the event reset the registration attempt counter, for the access? The
last three need the substate ATTEMPTING-REGISTRATION or
ATTEMPTING-REGISTRATION-UPDATE (`attempting`). -/
@[req "REQ-24501-5.5.1.1-005" "REQ-24501-5.5.1.1-006" "REQ-24501-5.5.1.1-007"
  "REQ-24501-5.5.1.1-008" "REQ-24501-5.5.1.1-009" "REQ-24501-5.5.1.1-010"
  "REQ-24501-5.5.1.1-011" "REQ-24501-5.5.1.1-012" "REQ-24501-5.5.1.1-013"
  "REQ-24501-5.5.1.1-014"]
def resetsRegAttempts (attempting : Bool) (a : Access) : CounterEvent → Bool
  | .powerOn => true
  | .usimInserted => true
  | .registrationCompleted => true
  | .epsProcedureCompletedSingleReg => a == .threeGpp
  | .taiChanged => attempting
  | .t3502Expired => attempting
  | .t3346Started => attempting
  | _ => false

/-- Does the event reset the lower layer failure counter? -/
@[req "REQ-24501-5.5.1.1-016" "REQ-24501-5.5.1.1-017" "REQ-24501-5.5.1.1-018"
  "REQ-24501-5.5.1.1-019" "REQ-24501-5.5.1.1-020" "REQ-24501-5.5.1.1-021"
  "REQ-24501-5.5.1.1-022" "REQ-24501-5.5.1.1-023" "REQ-24501-5.5.1.1-024"]
def resetsLowerLayer (a : Access) : CounterEvent → Bool
  | .powerOn => true
  | .usimInserted => true
  | .enteredConnected => true
  | .registrationCompleted => true
  | .t3502Expired => true
  | .epsProcedureCompletedSingleReg => a == .threeGpp
  | .newSuitableCellOrNetwork => true
  | _ => false

/-- Apply an event: the registration attempt counter reset also stops T3519 and
deletes the stored SUCI; the counter of attempts to stop T3511 and the counter
of attempts to register while T3502 is running are reset when T3502 is started
or the registration attempt counter is reset. -/
@[req "REQ-24501-5.5.1.1-015" "REQ-24501-5.5.1.1-025"]
def RegCounters.apply (attempting : Bool) (a : Access) (e : CounterEvent) (c : RegCounters) :
    RegCounters :=
  let c1 := if resetsLowerLayer a e then { c with lowerLayer := 0 } else c
  if resetsRegAttempts attempting a e then
    { c1 with regAttempts := 0, t3519Running := false, suci := none, t3511Stops := 0, whileT3502 := 0 }
  else if e == .t3502Started then { c1 with t3511Stops := 0, whileT3502 := 0 }
  else c1

/-- The clause 5.5.2.1 item 11 is void. -/
@[req "REQ-24501-5.5.2.1-011"]
def voidItem : Unit := ()

/-! ## eCall inactivity procedure (clause 5.5.3) -/

/-- The procedure starts in any 5GMM-REGISTERED substate except PLMN-SEARCH and
NO-CELL-AVAILABLE, in 5GMM-IDLE mode or 5GMM-CONNECTED mode with RRC inactive
indication (`idleLike`), when T3444 expires (T3445 not running), T3445 expires
(T3444 not running) or both expired. -/
@[req "REQ-24501-5.5.3-001" "REQ-24501-5.5.3-002" "REQ-24501-5.5.3-003"
  "REQ-24501-5.5.3-004" "REQ-24501-5.5.3-005" "REQ-24501-5.5.3-006"]
def ecallStart (s : UeState) (idleLike : Bool) (t3444Done t3445Done t3444Running t3445Running : Bool) :
    Bool :=
  (match s with
   | .registered .plmnSearch => false
   | .registered .noCellAvailable => false
   | .registered _ => true
   | _ => false) && idleLike &&
  ((t3444Done && !t3445Running) || (t3445Done && !t3444Running) || (t3444Done && t3445Done))

/-- Result of the eCall inactivity procedure. -/
structure EcallResult where
  ue : UeMm
  /-- The NAS timers stopped (all but the exempt ones, which are not 5GMM
  timers of this model). -/
  stopped : List UeTimer
  /-- A de-registration procedure is performed first if the UE is registered
  for 5GS services. -/
  deregister : Bool
  /-- Handle the EPS parameters as in TS 24.301 (single-registration mode). -/
  handleEps : Bool

/-- The actions a to d: stop the NAS timers and reset the registration attempt
counter and the service request attempt counter; de-register; delete the
5G-GUTI, the TAI list, the last visited registered TAI, the equivalent PLMNs
and the ngKSI; handle the EPS parameters in single-registration mode; enter
5GMM-DEREGISTERED.eCALL-INACTIVE. -/
@[req "REQ-24501-5.5.3-007" "REQ-24501-5.5.3-008" "REQ-24501-5.5.3-009"
  "REQ-24501-5.5.3-010"]
def ecallInactivity (u : UeMm) (a : Access) (singleReg : Bool) : EcallResult :=
  let d := u.acc a
  let registered := match d.state with
    | .registered _ => true
    | _ => false
  let d' : AccessData := { d with state := .deregistered .eCallInactive, guti := none, taiList := [], lastVisitedTai := none, store := d.store.deleteKsi }
  let u1 := { u with registrationAttempts := 0, serviceRequestAttempts := 0, ePlmns := [] }
  ⟨u1.setAcc a d', Enum.all, registered, singleReg⟩

/-- Result of the move of a UE in eCall only mode from GERAN or UTRAN to
NG-RAN. -/
structure EcallMove where
  t3444 : Option Nat
  t3445 : Option Nat
  stopT3242 : Bool
  stopT3243 : Bool
  initialRegistration : Bool
  deriving DecidableEq, Repr

/-- T3444 takes the time left on T3242 and T3445 that left on T3243; if either
was running, an initial registration is performed. -/
@[req "REQ-24501-5.5.3-011"]
def ecallOnlyMove (t3242 t3243 : Option Nat) : EcallMove :=
  ⟨t3242, t3243, t3242.isSome, t3243.isSome, t3242.isSome || t3243.isSome⟩

/-! ## Authentication for 5G ProSe relays (clause 5.5.4) -/

/-- Messages of the procedure (clause 8.2.7x to 8.2.8x). The PRTI is the
procedure transaction identity. -/
inductive Msg where
  | keyRequest (prti : Nat) (id : Bytes) (relayServiceCode : Bytes) (nonce1 : Bytes)
  | authRequest (prti : Nat) (eap : Bytes)
  | authResponse (prti : Nat) (eap : Bytes)
  | keyAccept (prti : Nat) (eap : Option Bytes) (knrProse nonce2 cpPrukId : Bytes)
  | keyReject (prti : Nat) (eap : Option Bytes)
  deriving DecidableEq, Repr

/-- The UE side: allocated PRTI values with the remote UE they belong to,
the number of retransmissions of the pending message under T3527 (none: T3527
stopped), the last message sent, and the stored CP-PRUK ID. -/
structure ProseUe where
  prtis : List (Nat × Bytes)
  t3527 : Option Nat
  last : Option Msg
  cpPrukId : Option Bytes
  deriving DecidableEq, Repr

/-- Outputs of the UE. -/
inductive UeOut where
  | send (m : Msg)
  /-- Forward the EAP message and the nonce to the remote UE. -/
  | forward (eap : Option Bytes) (nonce2 : Option Bytes)
  /-- Perform the PC5 signalling procedure of TS 24.554 clause 7.2.2.5. -/
  | pc5Failure
  /-- The procedure is aborted (no further action). -/
  | aborted
  /-- Proceed with the network initiated de-registration procedure. -/
  | proceedDeregistration
  | authenticationCompleted
  deriving DecidableEq, Repr

/-- The smallest PRTI value from 1 not allocated (values 1 to 254). -/
def freePrti (used : List Nat) : Option Nat :=
  (List.range 254).map (· + 1) |>.find? (fun n => !used.contains n)

/-- Allocate a PRTI for a remote UE and associate it with it. -/
@[req "REQ-24501-5.5.4.2-001" "REQ-24501-5.5.4.3-002"]
def ProseUe.allocate (u : ProseUe) (remote : Bytes) : Option (ProseUe × Nat) :=
  match freePrti (u.prtis.map (·.1)) with
  | some n => some ({ u with prtis := (n, remote) :: u.prtis }, n)
  | none => none

/-- Release a PRTI when the procedure completes or is aborted. -/
@[req "REQ-24501-5.5.4.2-002"]
def ProseUe.release (u : ProseUe) (n : Nat) : ProseUe :=
  { u with prtis := u.prtis.filter (·.1 != n) }

/-- Direct link establishment request with a SUCI or a CP-PRUK ID: allocate the
PRTI, create the RELAY KEY REQUEST with the PRTI and the relay key request
parameters (identity, relay service code, nonce_1), send it, and start T3527. -/
@[req "REQ-24501-5.5.4.3-001" "REQ-24501-5.5.4.3-003" "REQ-24501-5.5.4.3-004"
  "REQ-24501-5.5.4.3-005" "REQ-24501-5.5.4.3-006" "REQ-24501-5.5.4.3-007"]
def ProseUe.onLinkRequest (u : ProseUe) (remote id rsc nonce1 : Bytes) :
    Option (ProseUe × UeOut) :=
  match u.allocate remote with
  | some (u', n) =>
    let m := Msg.keyRequest n id rsc nonce1
    some ({ u' with t3527 := some 0, last := some m }, .send m)
  | none => none

/-- The EAP response of the remote UE: RELAY AUTHENTICATION RESPONSE with the
PRTI of the received request and the EAP message, then T3527. -/
@[req "REQ-24501-5.5.4.4-006" "REQ-24501-5.5.4.4-007" "REQ-24501-5.5.4.4-008"
  "REQ-24501-5.5.4.4-009" "REQ-24501-5.5.4.4-010"]
def ProseUe.onEapResponse (u : ProseUe) (prti : Nat) (eap : Bytes) : ProseUe × UeOut :=
  let m := Msg.authResponse prti eap
  ({ u with t3527 := some 0, last := some m }, .send m)

/-- RELAY KEY ACCEPT: forward the EAP-success and nonce_2 to the remote UE, the
authentication is completed, store the CP-PRUK ID, stop T3527, release the PRTI.
-/
@[req "REQ-24501-5.5.4.4-018" "REQ-24501-5.5.4.4-019"]
def ProseUe.onKeyAccept (u : ProseUe) (prti : Nat) (eap : Option Bytes) (nonce2 cp : Bytes) :
    ProseUe × List UeOut :=
  ({ (u.release prti) with t3527 := none, last := none, cpPrukId := some cp },
    [.forward eap (some nonce2), .authenticationCompleted])

/-- RELAY KEY REJECT: the authentication has failed; the PC5 signalling
procedure follows. -/
@[req "REQ-24501-5.5.4.5-004"]
def ProseUe.onKeyReject (u : ProseUe) (prti : Nat) : ProseUe × UeOut :=
  ({ (u.release prti) with t3527 := none, last := none }, .pc5Failure)

/-- Expiry of T3527: retransmit the message and restart the timer on the first
four expiries; on the fifth expiry the procedure is aborted (the PC5 signalling
procedure is stated for lower layer failure and collision only). -/
@[req "REQ-24501-5.5.4.6-002" "REQ-24501-5.5.4.6-003"]
def ProseUe.onT3527 (u : ProseUe) (prti : Nat) : ProseUe × List UeOut :=
  match u.t3527, u.last with
  | some n, some m =>
    if n + 1 < 5 then ({ u with t3527 := some (n + 1) }, [.send m])
    else ({ (u.release prti) with t3527 := none, last := none }, [.aborted])
  | _, _ => (u, [])

/-- Transmission failure indication from the lower layers: abort and perform the
PC5 signalling procedure. -/
@[req "REQ-24501-5.5.4.6-001"]
def ProseUe.onLowerFailure (u : ProseUe) (prti : Nat) : ProseUe × UeOut :=
  ({ (u.release prti) with t3527 := none, last := none }, .pc5Failure)

/-- Collision with a network initiated de-registration: abort the procedure,
proceed with the de-registration and perform the PC5 signalling procedure. -/
@[req "REQ-24501-5.5.4.6-004"]
def ProseUe.onDeregCollision (u : ProseUe) (prti : Nat) : ProseUe × List UeOut :=
  ({ (u.release prti) with t3527 := none, last := none }, [.proceedDeregistration, .pc5Failure])

/-- The AMF side: the PRTI of the request being processed. -/
structure ProseAmf where
  prti : Option Nat
  active : Bool
  deriving DecidableEq, Repr

/-- EAP-AKA' initiated by the network: RELAY AUTHENTICATION REQUEST with the PRTI
of the RELAY KEY REQUEST and the EAP request of the AUSF; also a further request
after a RELAY AUTHENTICATION RESPONSE. -/
@[req "REQ-24501-5.5.4.4-001" "REQ-24501-5.5.4.4-002" "REQ-24501-5.5.4.4-003"
  "REQ-24501-5.5.4.4-004" "REQ-24501-5.5.4.4-005" "REQ-24501-5.5.4.4-011"]
def ProseAmf.eapRequest (a : ProseAmf) (eapFromAusf : Bytes) : Option Msg :=
  a.prti.map fun p => Msg.authRequest p eapFromAusf

/-- Authentication successful at the AUSF: RELAY KEY ACCEPT with the PRTI of the
RELAY KEY REQUEST, the EAP-success message if any, K_NR_ProSe, nonce_2 and the
CP-PRUK ID. -/
@[req "REQ-24501-5.5.4.4-012" "REQ-24501-5.5.4.4-013" "REQ-24501-5.5.4.4-014"
  "REQ-24501-5.5.4.4-015" "REQ-24501-5.5.4.4-016" "REQ-24501-5.5.4.4-017"]
def ProseAmf.keyAccept (a : ProseAmf) (eapSuccess : Option Bytes) (knr nonce2 cp : Bytes) :
    Option Msg :=
  a.prti.map fun p => Msg.keyAccept p eapSuccess knr nonce2 cp

/-- The request is not accepted: RELAY KEY REJECT with the PRTI of the RELAY
KEY REQUEST (network decision), or with the PRTI of the RELAY AUTHENTICATION
RESPONSE and an EAP-failure if the AUSF returned one. -/
@[req "REQ-24501-5.5.4.5-001" "REQ-24501-5.5.4.5-002" "REQ-24501-5.5.4.5-003"]
def ProseAmf.keyReject (a : ProseAmf) (eapFailure : Option Bytes) : Option Msg :=
  a.prti.map fun p => Msg.keyReject p eapFailure

/-- Abnormal cases on the network side. -/
inductive NetAbnormal where
  | lowerLayerFailure
  | deregistrationCollision
  | otherProcedureCollision
  deriving DecidableEq, Repr

/-- The network aborts the procedure on a lower layer failure and on a collision
with de-registration (then it proceeds with the UE-initiated de-registration);
for other procedures it progresses both. Returns (procedure continues,
proceed with de-registration). -/
@[req "REQ-24501-5.5.4.7-001" "REQ-24501-5.5.4.7-002" "REQ-24501-5.5.4.7-003"]
def ProseAmf.abnormal : NetAbnormal → Bool × Bool
  | .lowerLayerFailure => (false, false)
  | .deregistrationCollision => (false, true)
  | .otherProcedureCollision => (true, false)

end FiveGLean.TS24501.MM.Gaps
