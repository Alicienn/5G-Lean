/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.ModRelBackoff
import FiveGLean.TS24501.SM.ModRelCore
import FiveGLean.TS24501.SM.GenPti

/-!
# TS 24.501 clauses 6.3.1, 6.3.1A, 6.5 and 6.6: shared vocabulary

The network-initiated authentication procedures (PDU session authentication and authorization,
clause 6.3.1, service-level authentication and authorization, clause 6.3.1A), the 5GSM status
procedure (clause 6.5) and the exchange of protocol configuration options and the 5G ProSe
remote UE report procedure (clause 6.6) share the state of one PDU session in the UE (`UeSt`)
and in the SMF (`SmfSt`), the outputs of the two sides (`Out`, `SmfOut`) and some small
vocabulary:

* `AaKind`: the EAP based procedure (T3590) or the service-level one (T3594);
* `Phase`, `Result`, `Delivery`: when the authentication runs and how its result reaches the UE;
* `Target`: what a 5GSM STATUS asks to abort (a procedure transaction or a PDU session);
* the contents of a REMOTE UE REPORT message.

Module map: `NetAuthAa` (clauses 6.3.1 and 6.3.1A), `NetAuthStatus` (6.5), `NetAuthRemote`
(6.6), `NetAuthMachine` (the `TimedMachine`s), `NetAuthProofs`, `NetAuthTests`.
-/

namespace FiveGLean.TS24501.SM.NetAuth

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-- An EAP message or a service-level-AA payload: opaque octets. -/
abbrev Payload := List UInt8

-- The 5GSM causes of clause 6.5 that `ModRel.Cause` does not define.
namespace Cause
def ptiMismatch : Nat := 47
def invalidPtiValue : Nat := 81
def msgTypeNonExistent : Nat := 97
end Cause

/-- "No procedure transaction identity assigned". -/
def noPti : Nat := 0

/-- The two network-initiated authentication procedures: PDU session authentication and
authorization with EAP (clause 6.3.1, timer T3590) and service-level authentication and
authorization (clause 6.3.1A, timer T3594). -/
inductive AaKind where
  | eap
  | serviceLevel
  deriving DecidableEq, Repr

/-- The retransmission timer of the SMF for each procedure. -/
def AaKind.timer : AaKind → SmfTimer
  | .eap => .t3590
  | .serviceLevel => .t3594

/-- When the authentication runs relative to the UE-requested PDU session establishment. -/
inductive Phase where
  | during
  | after
  deriving DecidableEq, Repr

/-- The outcome of the DN authentication. -/
inductive Result where
  | success
  | failure
  deriving DecidableEq, Repr

/-- The message that carries the outcome to the UE (clauses 6.3.1.1 and 6.3.1A.1). -/
inductive Delivery where
  /-- PDU SESSION ESTABLISHMENT ACCEPT (during the establishment, success). -/
  | estAccept
  /-- PDU SESSION ESTABLISHMENT REJECT (during the establishment, failure). -/
  | estReject
  /-- PDU SESSION AUTHENTICATION RESULT (EAP, after the establishment, success). -/
  | authResult
  /-- PDU SESSION MODIFICATION COMMAND (service-level, re-authentication, success). -/
  | modCommand
  /-- PDU SESSION RELEASE COMMAND (after the establishment, failure). -/
  | relCommand
  deriving DecidableEq, Repr

/-- The network-initiated messages the UE receives in these procedures. -/
inductive NetCmd where
  | authCommand
  | authResult
  | slaCommand
  deriving DecidableEq, Repr

def NetCmd.kind : NetCmd → AaKind
  | .authCommand | .authResult => .eap
  | .slaCommand => .serviceLevel

/-- What a 5GSM STATUS asks to abort: the procedure of a PTI, or those of a PDU session. -/
inductive Target where
  | byPti (p : Nat)
  | byPsi (psi : Nat)
  deriving DecidableEq, Repr

/-- Does the target concern the transaction `pti` of the PDU session `psi`? -/
def Target.matches (t : Target) (pti psi : Nat) : Bool :=
  match t with
  | .byPti p => p == pti
  | .byPsi s => s == psi

/-! ## The REMOTE UE REPORT message (clause 6.6.2.2) -/

/-- The identity the Remote UE ID is set to. -/
inductive RemoteIdKind where
  | upPruk
  | cpPruk
  | pei
  deriving DecidableEq, Repr

/-- The contents of one Remote UE context IE. -/
structure RemoteUeCtx where
  kind : RemoteIdKind
  id : Payload
  /-- The HPLMN ID of the remote UE (UP-PRUK ID in 64-bit string format). -/
  hplmn : Option Nat := none
  udpRange : Option (Nat × Nat) := none
  tcpRange : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- The REMOTE UE REPORT message. -/
structure Report where
  psi : Nat
  connected : List RemoteUeCtx := []
  disconnected : List RemoteUeCtx := []
  deriving DecidableEq, Repr

/-- A REMOTE UE REPORT in progress at the UE. -/
structure RepCtx where
  pti : Nat
  report : Report
  /-- The number of T3586 expiries so far (retransmissions made). -/
  retx : Nat := 0
  /-- Initiated over an existing N1 NAS signalling connection. -/
  overN1 : Bool := false
  /-- The last transmission was a retransmission due to T3586 expiry. -/
  lastByExpiry : Bool := false
  deriving DecidableEq, Repr

/-! ## UE side -/

/-- The UE side state of one PDU session for these clauses. -/
structure UeSt where
  psi : Nat
  /-- The identification for the back-off timers (the DNN and S-NSSAI the UE provided at
  the establishment). -/
  ctx : Ctx
  sess : UeState := .pduSessionActive
  table : Table := []
  /-- The PTI values in use. -/
  used : List Nat := []
  /-- An authentication command was passed to the upper layers and the response is awaited:
  the procedure and the payload type of the command. -/
  awaiting : Option (AaKind × Option Nat) := none
  rep : Option RepCtx := none

/-- The outputs of the UE side. -/
inductive Out where
  /-- The EAP message or service-level-AA payload is passed to the upper layers (and the
  payload type of a service-level command). -/
  | passToUpper (k : AaKind) (payload : Payload) (payloadType : Option Nat)
  /-- A PDU SESSION AUTHENTICATION COMPLETE or SERVICE-LEVEL AUTHENTICATION COMPLETE message,
  handed to the NAS transport procedure with the PDU session ID. -/
  | sendComplete (k : AaKind) (psi pti : Nat) (payload : Payload) (payloadType : Option Nat)
  | sendStatus (psi pti cause : Nat)
  | ignoreMsg
  /-- Proceed with the UE-requested PDU session release procedure. -/
  | proceedRelease
  /-- Proceed with the network-requested PDU session release procedure. -/
  | proceedNetRelease
  | abortProcedures (t : Target)
  | localRelease
  /-- No state transition and no specific action as seen from the radio interface. -/
  | noAction (cause : Nat)
  | sendReport (r : Report) (pti : Nat) (retransmission : Bool)
  /-- The REMOTE UE REPORT RESPONSE was received: the procedure ends. -/
  | reportDone (eap : Option Payload)
  | reportAborted
  | refused
  deriving DecidableEq, Repr

/-! ## SMF side -/

/-- An authentication procedure in progress at the SMF. -/
structure Proc where
  kind : AaKind
  phase : Phase
  payload : Payload
  payloadType : Option Nat := none
  /-- The number of expiries so far (retransmissions made). -/
  retx : Nat := 0
  deriving DecidableEq, Repr

/-- The SMF side state of one PDU session for these clauses. -/
structure SmfSt where
  psi : Nat
  sess : NetState := .pduSessionActive
  emergency : Bool := false
  proc : Option Proc := none
  /-- The PDU SESSION ESTABLISHMENT ACCEPT messages sent: the PTI and the PDU session. -/
  estAccepts : List (Nat × Nat) := []

/-- The outputs of the SMF side. -/
inductive SmfOut where
  | sendCommand (k : AaKind) (psi pti : Nat) (payload : Payload) (payloadType : Option Nat)
      (retransmission : Bool)
  | toDn (k : AaKind) (payload : Payload)
  | sendAuthResult (psi pti : Nat) (eap : Payload)
  /-- The outcome travels in another message (see `Delivery`). -/
  | deliver (d : Delivery) (payload : Payload)
  | abortAa (k : AaKind)
  | sendEstReject (cause : Nat)
  | proceedRelease
  | sendStatus (psi pti cause : Nat)
  | abortProcedures (t : Target)
  | localRelease (psi : Nat)
  /-- The action is implementation dependent (clause 6.5.3, other causes). -/
  | implementationDependent (cause : Nat)
  | reportResponse (psi pti : Nat) (eap : Option Payload)
  | abortReport
  | ignoreMsg
  | refused
  deriving DecidableEq, Repr

/-! ## Configuration and step results -/

/-- The choices of the SMF: the timer values in ticks. -/
structure SmfConfig where
  timers : TimerConfig SmfTimer

/-- The choices of the UE that the specification leaves open. -/
structure UeConfig where
  /-- The timer values in ticks (T3586 is used here). -/
  timers : TimerConfig UeTimer
  /-- Clause 6.6.2.4 c): the UE "may immediately retransmit" after an N1 NAS signalling
  connection release. -/
  retxOnN1Release : Bool := true
  /-- A SERVICE-LEVEL AUTHENTICATION COMMAND for an inactive PDU session: clause 6.3.1A has no
  such abnormal case, `true` applies the one of clause 6.3.1.2.4 a) (see AMB 24501-SM-NetAuth-2). -/
  statusForSlaInactive : Bool := true

abbrev UeStep := UeSt × List (TimerCmd UeTimer) × List Out
abbrev SmfStep := SmfSt × List (TimerCmd SmfTimer) × List SmfOut

end FiveGLean.TS24501.SM.NetAuth
