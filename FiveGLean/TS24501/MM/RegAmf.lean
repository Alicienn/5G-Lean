/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegCore

/-!
# TS 24.501 clauses 5.5.1.2.3 and 5.5.1.2.8: registration for initial registration, AMF side

The AMF receives the REGISTRATION REQUEST, may initiate 5GMM common procedures
(clause 5.5.1.2.3), and ends the procedure with a REGISTRATION ACCEPT or a
REGISTRATION REJECT (clauses 5.5.1.2.4 and 5.5.1.2.5, whose content is given by
the AMF's policy). The accept is retransmitted on T3550 expiry (clause
5.5.1.2.8 c), and the abnormal cases a) to j) of clause 5.5.1.2.8 are handled
here: lower layer failure, protocol errors, T3550 time-out, REGISTRATION REQUEST
messages received before the REGISTRATION COMPLETE or before the ACCEPT or REJECT,
a REGISTRATION REQUEST received in 5GMM-REGISTERED, mobility and periodic
registration updates and DEREGISTRATION REQUESTs received before the
REGISTRATION COMPLETE, invalid UE security capabilities and CAG restrictions.

The decisions that the specification leaves to the operator (accept or reject,
the 5GMM cause, which common procedure, whether the UE is genuine) are inputs.
The procedures of other clauses (5.4.x common procedures, 5.5.1.3, 5.5.2.2) are
outputs that other modules perform.

Theorems (`MM/RegRequestProofs.lean`): the REGISTRATION ACCEPT is retransmitted
at most four times, the procedure is aborted on the fifth T3550 expiry, and a
UE that does not support CAG never gets cause #76.
-/

namespace FiveGLean.TS24501.MM.Reg.Amf

open FiveGLean.Core

/-- The 5GS registration type of a received REGISTRATION REQUEST: an initial
registration (with its kind), or a mobility or periodic registration update. -/
inductive RegType where
  | initial (k : Kind)
  | mobility
  | periodic
  deriving DecidableEq, Repr

/-- The 5GMM causes that the AMF can use for a protocol error (clause
5.5.1.2.8 b). -/
inductive ProtocolCause where
  | invalidMandatoryInformation
  | ieNonExistentOrNotImplemented
  | conditionalIeError
  | protocolErrorUnspecified
  deriving DecidableEq, Repr

/-- The 5GMM cause value of a protocol error: #96, #99, #100, #111. -/
def ProtocolCause.code : ProtocolCause → Nat
  | .invalidMandatoryInformation => 96
  | .ieNonExistentOrNotImplemented => 99
  | .conditionalIeError => 100
  | .protocolErrorUnspecified => 111

/-- The outcome of the checks of the AMF on the received message. -/
inductive Verdict where
  /-- Acceptable; the UE supports the CAG feature or not. -/
  | ok (ueSupportsCag : Bool)
  /-- The message has a protocol error. -/
  | protocolError (c : ProtocolCause)
  /-- Invalid or unacceptable UE security capabilities; the cause is up to the
  network implementation (NOTE 2 of clause 5.5.1.2.8). -/
  | invalidSecurityCapabilities (cause : Nat)
  deriving DecidableEq, Repr

/-- The 5GMM common procedures of clause 5.4 that the AMF initiates. -/
inductive Common where
  | identification
  | authentication
  | securityModeControl
  deriving DecidableEq, Repr

/-- Messages from the UE. For a REGISTRATION REQUEST: the registration type, the
IEs as received, the REGISTRATION REQUEST obtained from the NAS message container
IE if there is one (clause 4.4.6), and the checks of the AMF. -/
inductive UlMsg where
  | request (t : RegType) (ies : Bytes) (container : Option Bytes) (v : Verdict)
  | complete
  | deregistrationRequest
  deriving DecidableEq, Repr

/-- Inputs of the AMF. -/
inductive In where
  | ul (m : UlMsg)
  /-- The AMF initiates a common procedure during the registration procedure. -/
  | startCommon (p : Common)
  /-- The common procedure ended. -/
  | commonDone
  /-- Policy: accept; whether a new 5G-GUTI was allocated and whether the old
  5G-GUTI was allocated by another AMF. -/
  | decideAccept (v : AcceptView) (ies : Bytes) (newGuti : Bool) (oldFromOtherAmf : Bool)
  /-- Policy: reject with a 5GMM cause (`dueToCag` is informative only: the
  substitution of #76 for a UE without CAG support does not depend on it). -/
  | decideReject (cause : Nat) (dueToCag : Bool)
  /-- The result of the check whether the UE is genuine (case f). -/
  | genuineResult (genuine : Bool)
  /-- A lower layer failure. -/
  | lowerLayerFailure
  /-- The UE uses the old 5G-GUTI in a later message. -/
  | oldGutiUsed
  /-- The old 5G-GUTI can be considered invalid, or the 5GMM context is
  released. -/
  | oldGutiInvalid
  deriving DecidableEq, Repr

/-- Outputs of the AMF. -/
inductive Out where
  /-- A message to the UE (REGISTRATION ACCEPT or REGISTRATION REJECT). -/
  | dl (m : Dl)
  /-- Initiate a 5GMM common procedure. -/
  | common (p : Common)
  /-- The previously initiated registration procedure for initial registration
  is aborted. -/
  | abortRegistration
  /-- Progress the registration procedure for initial registration of this
  request. -/
  | progressInitial (k : Kind) (ies : Bytes)
  /-- Progress the registration procedure for mobility and periodic registration
  update (clause 5.5.1.3). -/
  | progressUpdate (ies : Bytes)
  /-- Progress the de-registration procedure (clause 5.5.2.2). -/
  | progressDeregistration
  /-- The second REGISTRATION REQUEST is ignored. -/
  | ignoredRequest
  /-- Both the old and the new 5G-GUTI are valid. -/
  | bothGutisValid
  /-- The allocated 5G-GUTI is considered valid. -/
  | allocatedGutiValid
  | deleteMmContext
  | keepMmContext
  /-- The identification procedure followed by a generic UE configuration update
  procedure. -/
  | identificationThenConfigUpdate
  deriving DecidableEq, Repr

/-- Where the registration procedure is. -/
inductive Phase where
  | idle
  /-- A REGISTRATION REQUEST was received in 5GMM-REGISTERED; the AMF checks
  whether the UE is genuine (case f). -/
  | checkingGenuine (k : Kind) (ies : Bytes) (cag : Bool)
  /-- A request was received and no ACCEPT or REJECT was sent. -/
  | processing (k : Kind) (ies : Bytes) (cag : Bool)
  /-- The ACCEPT was sent and the COMPLETE is expected; T3550 runs; `retx` is the
  number of retransmissions of the ACCEPT; `retain` says that the old and the new
  5G-GUTI stay valid if the procedure is aborted. -/
  | awaitingComplete (reqIes : Bytes) (acc : AcceptView) (accIes : Bytes) (retx : Nat) (retain : Bool)
  deriving DecidableEq, Repr

/-- The AMF's state for the procedure. -/
structure AmfReg where
  st : AmfState
  phase : Phase
  /-- The old and the new 5G-GUTI are both considered valid. -/
  bothGutis : Bool
  deriving DecidableEq, Repr

/-- Model parameters. -/
structure Config where
  timers : TimerConfig AmfTimer
  /-- The 5GMM cause used instead of #76 when the UE does not support CAG. -/
  nonCagCause : Nat
  nonCagCause_ne : nonCagCause ≠ 76 := by decide
  /-- The AMF keeps the old 5G-GUTI allocated by another AMF (the specification
  says it does not need to). -/
  retainOtherAmfGuti : Bool
  /-- The network uses the identification procedure followed by a generic UE
  configuration update procedure when the old 5G-GUTI is used (it may). -/
  identifyOnOldGuti : Bool
  /-- The AMF is configured to support emergency registration for unauthenticated
  SUCIs. -/
  emergencyWithoutAuth : Bool

/-- The number of retransmissions of the REGISTRATION ACCEPT: the procedure is
aborted on the fifth expiry of T3550. -/
def maxRetx : Nat := 4

/-- The initial state. -/
def init : AmfReg := ⟨.deregistered, .idle, false⟩

/-- The AMF may skip the authentication procedure and go to the security mode
control procedure: registration for emergency services, configured for
unauthenticated SUCIs, no 5G NAS security context. -/
@[req "REQ-24501-5.5.1.2.3-003"]
def maySkipAuthentication (cfg : Config) (k : Kind) (securityContextAvailable : Bool) : Bool :=
  cfg.emergencyWithoutAuth && k == .emergency && !securityContextAvailable

/-- The state after a rejection: 5GMM-REGISTERED stays (the 5GMM context is not
changed), otherwise 5GMM-DEREGISTERED. -/
def afterReject (s : AmfReg) : AmfState := match s.st with | .registered => .registered | _ => .deregistered

/-- Send a REGISTRATION REJECT: the procedure ends. -/
def reject (s : AmfReg) (cause : Nat) : AmfReg × List (TimerCmd AmfTimer) × List Out :=
  ({ s with st := afterReject s, phase := .idle }, [.stop .t3550], [.dl (.reject cause [])])

/-- Progress a new REGISTRATION REQUEST for initial registration: the AMF is in
5GMM-DEREGISTERED and the request is being processed. -/
def startProcessing (s : AmfReg) (k : Kind) (ies : Bytes) (cag : Bool) : AmfReg :=
  { s with st := .deregistered, phase := .processing k ies cag }

/-- A REGISTRATION REQUEST received (clause 5.5.1.2.8 b, d, e, f, g, i; the
message obtained from the NAS message container is processed, clause 5.5.1.2.2). -/
@[req "REQ-24501-5.5.1.2.2-103" "REQ-24501-5.5.1.2.8-004" "REQ-24501-5.5.1.2.8-008"
  "REQ-24501-5.5.1.2.8-009" "REQ-24501-5.5.1.2.8-010" "REQ-24501-5.5.1.2.8-011"
  "REQ-24501-5.5.1.2.8-012" "REQ-24501-5.5.1.2.8-013" "REQ-24501-5.5.1.2.8-014"
  "REQ-24501-5.5.1.2.8-016"]
def onRequest (cfg : Config) (s : AmfReg) (t : RegType) (ies : Bytes) (container : Option Bytes) (v : Verdict) :
    AmfReg × List (TimerCmd AmfTimer) × List Out :=
  let eff := container.getD ies
  match v with
  | .protocolError c => reject s c.code
  | .invalidSecurityCapabilities cause => reject s cause
  | .ok cag =>
    match s.phase, t with
    | .idle, .initial k =>
      match s.st with
      | .registered => ({ s with phase := .checkingGenuine k eff cag }, [], [])
      | _ => (startProcessing s k eff cag, [], [])
    | .idle, _ => (s, [], [.progressUpdate eff])
    | .checkingGenuine _ ies0 _, .initial k =>
      if eff = ies0 then (s, [], [.ignoredRequest])
      else ({ s with phase := .checkingGenuine k eff cag }, [], [.abortRegistration])
    | .checkingGenuine _ _ _, _ => (s, [], [.progressUpdate eff])
    | .processing _ ies0 _, .initial k =>
      if eff = ies0 then (s, [], [.ignoredRequest])
      else (startProcessing s k eff cag, [], [.abortRegistration, .progressInitial k eff])
    | .processing _ _ _, _ => (s, [], [.progressUpdate eff])
    | .awaitingComplete reqIes acc accIes _ _, .initial k =>
      if eff = reqIes then
        (s, [.start .t3550 (cfg.timers .t3550)], [.dl (.accept acc accIes)])
      else
        (startProcessing s k eff cag, [.stop .t3550], [.abortRegistration, .progressInitial k eff])
    | .awaitingComplete _ _ _ _ retain, _ =>
      ({ s with st := .registered, phase := .idle, bothGutis := retain }, [.stop .t3550], [.allocatedGutiValid, .progressUpdate eff])

/-- A lower layer failure before the REGISTRATION COMPLETE was received while T3550
runs: the procedure is locally aborted, the AMF enters 5GMM-REGISTERED and does
not resend the ACCEPT; the old and the new 5G-GUTI stay valid. -/
@[req "REQ-24501-5.5.1.2.8-001" "REQ-24501-5.5.1.2.8-002"]
def onLowerLayerFailure (s : AmfReg) : AmfReg × List (TimerCmd AmfTimer) × List Out :=
  match s.phase with
  | .awaitingComplete _ _ _ _ retain =>
    ({ s with st := .registered, phase := .idle, bothGutis := retain }, [.stop .t3550],
      .abortRegistration :: (if retain then [.bothGutisValid] else []))
  | .processing _ _ _ => ({ s with st := .deregistered, phase := .idle }, [], [.abortRegistration])
  | .checkingGenuine _ _ _ => ({ s with phase := .idle }, [], [.abortRegistration])
  | .idle => (s, [], [])

/-- The T3550 time-out (case c): the ACCEPT is retransmitted and T3550 restarted;
on the fifth expiry the procedure is aborted and the AMF enters 5GMM-REGISTERED,
with the old and the new 5G-GUTI valid. -/
@[req "REQ-24501-5.5.1.2.8-005" "REQ-24501-5.5.1.2.8-006" "REQ-24501-5.5.1.2.8-007"]
def onT3550 (cfg : Config) (s : AmfReg) : AmfReg × List (TimerCmd AmfTimer) × List Out :=
  match s.phase with
  | .awaitingComplete reqIes acc accIes retx retain =>
    if retx < maxRetx then
      ({ s with phase := .awaitingComplete reqIes acc accIes (retx + 1) retain },
        [.start .t3550 (cfg.timers .t3550)], [.dl (.accept acc accIes)])
    else
      ({ s with st := .registered, phase := .idle, bothGutis := retain }, [],
        .abortRegistration :: (if retain then [.bothGutisValid] else []))
  | _ => (s, [], [])

/-- The decision to accept: the ACCEPT is sent; with a REGISTRATION COMPLETE
expected, T3550 starts and the AMF enters 5GMM-COMMON-PROCEDURE-INITIATED. The old
5G-GUTI allocated by another AMF is not retained unless configured. -/
def onAccept (cfg : Config) (s : AmfReg) (v : AcceptView) (ies : Bytes) (newGuti oldOther : Bool) :
    AmfReg × List (TimerCmd AmfTimer) × List Out :=
  match s.phase with
  | .processing _ reqIes _ =>
    if v.needsComplete then
      let retain := newGuti && (!oldOther || cfg.retainOtherAmfGuti)
      ({ s with st := .commonProcedureInitiated, phase := .awaitingComplete reqIes v ies 0 retain },
        [.start .t3550 (cfg.timers .t3550)], [.dl (.accept v ies)])
    else ({ s with st := .registered, phase := .idle, bothGutis := false }, [], [.dl (.accept v ies)])
  | _ => (s, [], [])

/-- The decision to reject. A UE that does not support CAG is never rejected with
cause #76 (case j): cause #76 means a CAG restriction, so the substitution does not
depend on a flag of the caller. -/
@[req "REQ-24501-5.5.1.2.8-017"]
def onDecideReject (cfg : Config) (s : AmfReg) (cause : Nat) :
    AmfReg × List (TimerCmd AmfTimer) × List Out :=
  match s.phase with
  | .processing _ _ cag =>
    reject s (if !cag && cause == 76 then cfg.nonCagCause else cause)
  | _ => (s, [], [])

/-- A DEREGISTRATION REQUEST before the REGISTRATION COMPLETE (case h): the
procedure is aborted and the de-registration procedure progressed. -/
@[req "REQ-24501-5.5.1.2.8-015"]
def onDeregistration (s : AmfReg) : AmfReg × List (TimerCmd AmfTimer) × List Out :=
  match s.phase with
  | .awaitingComplete _ _ _ _ _ =>
    ({ s with st := .deregistered, phase := .idle }, [.stop .t3550], [.abortRegistration, .progressDeregistration])
  | _ => (s, [], [])

/-- Initiate a common procedure during the registration procedure. Two security
mode control procedures (an unciphered REGISTRATION REQUEST followed by the
selected EPS NAS security algorithms) are both initiated as part of the common
procedures of the ongoing procedure. -/
@[req "REQ-24501-5.5.1.2.3-001" "REQ-24501-5.5.1.2.3-002"]
def onStartCommon (s : AmfReg) (p : Common) : AmfReg × List (TimerCmd AmfTimer) × List Out :=
  match s.phase with
  | .processing _ _ _ => ({ s with st := .commonProcedureInitiated }, [], [.common p])
  | .checkingGenuine _ _ _ => (s, [], [.common p])
  | _ => (s, [], [])

/-- The old 5G-GUTI is used by the UE in a subsequent message while both 5G-GUTIs
are valid (cases a and c): the network may use the identification procedure
followed by a generic UE configuration update procedure. -/
@[req "REQ-24501-5.5.1.2.8-003"]
def onOldGutiUsed (cfg : Config) (s : AmfReg) : AmfReg × List (TimerCmd AmfTimer) × List Out :=
  if s.bothGutis && cfg.identifyOnOldGuti then (s, [], [.identificationThenConfigUpdate]) else (s, [], [])

/-- The AMF's handler. -/
def handle (cfg : Config) (_ : TCtx AmfTimer) (s : AmfReg) :
    TEvent In AmfTimer → AmfReg × List (TimerCmd AmfTimer) × List Out
  | .input (.ul (.request t ies c v)) => onRequest cfg s t ies c v
  | .input (.ul .complete) =>
    match s.phase with
    | .awaitingComplete _ _ _ _ _ => ({ s with st := .registered, phase := .idle, bothGutis := false }, [.stop .t3550], [])
    | _ => (s, [], [])
  | .input (.ul .deregistrationRequest) => onDeregistration s
  | .input (.startCommon p) => onStartCommon s p
  | .input .commonDone =>
    match s.phase, s.st with
    | .processing _ _ _, .commonProcedureInitiated => ({ s with st := .deregistered }, [], [])
    | _, _ => (s, [], [])
  | .input (.decideAccept v ies n o) => onAccept cfg s v ies n o
  | .input (.decideReject cause _) => onDecideReject cfg s cause
  | .input (.genuineResult g) =>
    match s.phase with
    | .checkingGenuine k ies cag =>
      if g then ({ s with st := .deregistered, phase := .processing k ies cag }, [], [.deleteMmContext, .progressInitial k ies])
      else ({ s with phase := .idle }, [], [.keepMmContext])
    | _ => (s, [], [])
  | .input .lowerLayerFailure => onLowerLayerFailure s
  | .input .oldGutiUsed => onOldGutiUsed cfg s
  | .input .oldGutiInvalid => ({ s with bothGutis := false }, [], [])
  | .expiry .t3550 => onT3550 cfg s
  | .expiry _ => (s, [], [])

/-- The AMF. -/
def amf (cfg : Config) : TimedMachine AmfReg In Out AmfTimer :=
  { init := init, handle := handle cfg }

end FiveGLean.TS24501.MM.Reg.Amf
