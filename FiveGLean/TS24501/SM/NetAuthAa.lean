/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetAuthCore
import FiveGLean.TS24501.MM.TransportUe

/-!
# TS 24.501 clauses 6.3.1 and 6.3.1A: PDU session authentication and authorization, and
# service-level authentication and authorization

The two procedures have the same mechanics: the SMF sends a command (PTI "no procedure
transaction identity assigned"), starts T3590 (EAP) or T3594 (service-level) and retransmits it
four times; the UE stops the congestion back-off timers T3396, T3584 and T3585 of the PDU
session, passes the payload to the upper layers and answers with a COMPLETE message when they
provide the response. `AaKind` selects the procedure.

* SMF: `smfStart`, `smfRxComplete`, `smfExpiry`, `smfRelRequest`, `smfResult`;
* UE: `ueRx` (the three network messages with their abnormal cases), `ueComplete`.
-/

namespace FiveGLean.TS24501.SM.NetAuth

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-- The authentication procedures are not performed during or after the establishment of an
emergency PDU session. -/
def aaAllowed (emergency : Bool) : Bool := !emergency

/-- The credentials the UE uses: those stored per DNN, or the default UE credentials for
secondary authentication when it is registered for onboarding services in an SNPN and the
network initiated the procedure. -/
inductive CredSource where
  | perDnn
  | defaultUe
  deriving DecidableEq, Repr

@[req "REQ-24501-6.3.1.1-003"]
def credSource (onboardingSnpn networkInitiated : Bool) : CredSource :=
  if onboardingSnpn && networkInitiated then .defaultUe else .perDnn

/-- The SMF may initiate the procedure for a UE registered for onboarding services in an SNPN,
based on local policy (with a DCS or a DN-AAA server). -/
def smfMayInitiateOnboarding (registeredForOnboarding localPolicy : Bool) : Bool :=
  registeredForOnboarding && localPolicy

/-- The authenticator retransmission timer of RFC 3748 clause 4.3 is set to an infinite value
(`none`): no EAP-layer retransmission of the SMF occurs. -/
def eapRetransmissionTimer : Option Nat := none

/-- The phase from the state of the PDU session in the SMF: during the establishment
(5GSM PDU SESSION ACTIVE PENDING) or after it (PDU SESSION ACTIVE). -/
def phaseOf : NetState → Option Phase
  | .pduSessionActivePending => some .during
  | .pduSessionActive => some .after
  | _ => none

/-- The message that carries the outcome of the authentication to the UE
(clauses 6.3.1.1 and 6.3.1A.1). -/
def delivery (k : AaKind) : Phase → Result → Delivery
  | .during, .success => .estAccept
  | .during, .failure => .estReject
  | .after, .success => match k with
    | .eap => .authResult
    | .serviceLevel => .modCommand
  | .after, .failure => .relCommand

/-- The PTI of the commands: "No procedure transaction identity assigned". -/
def commandPti : Nat := Gen.ptiToSend .command 0 .none

/-- The PTI of the COMPLETE messages: the one of the command. -/
def completePti : Nat := Gen.ptiToSend .response 0 (.receivedCommand commandPti)

/-! ## SMF side -/

/-- The SMF creates the command (EAP message or service-level-AA payload, with the payload
type if the DN provided one), sends it and starts T3590 or T3594. The PDU session must be
being established or established, not an emergency one, and no procedure may be in progress. -/
@[req "REQ-24501-6.3.1.2.1-001" "REQ-24501-6.3.1.2.1-002" "REQ-24501-6.3.1.2.1-003"
  "REQ-24501-6.3.1.2.1-004" "REQ-24501-6.3.1A.2-001" "REQ-24501-6.3.1A.2-002"
  "REQ-24501-6.3.1A.2-003" "REQ-24501-6.3.1A.2-004" "REQ-24501-6.3.1A.2-005"
  "REQ-24501-6.3.1.1-001" "REQ-24501-6.3.1A.1-001"]
def smfStart (cfg : SmfConfig) (st : SmfSt) (k : AaKind) (payload : Payload)
    (ty : Option Nat) : SmfStep :=
  match phaseOf st.sess with
  | none => (st, [], [.refused])
  | some ph =>
    if !aaAllowed st.emergency || st.proc.isSome then (st, [], [.refused])
    else
      let ty' := match k with
        | .eap => none
        | .serviceLevel => ty
      ({ st with proc := some { kind := k, phase := ph, payload := payload, payloadType := ty' } },
       [.start k.timer (cfg.timers k.timer)],
       [.sendCommand k st.psi commandPti payload ty' false])

/-- Receipt of the COMPLETE message: the SMF stops the timer and provides the payload to the
DN (or handles it locally). -/
@[req "REQ-24501-6.3.1.2.2-004" "REQ-24501-6.3.1A.3-003"]
def smfRxComplete (st : SmfSt) (k : AaKind) (payload : Payload) : SmfStep :=
  match st.proc with
  | some p =>
    if p.kind == k then ({ st with proc := none }, [.stop k.timer], [.toDn k payload])
    else (st, [], [.ignoreMsg])
  | none => (st, [], [.ignoreMsg])

/-- Expiry of T3590 or T3594: the first four expiries retransmit the command and restart the
timer; the fifth aborts the procedure. For the service-level procedure during the
establishment the SMF also rejects the establishment with cause #29 (AMB 24501-SM-NetAuth-1). -/
@[req "REQ-24501-6.3.1.2.3-001" "REQ-24501-6.3.1.2.3-002" "REQ-24501-6.3.1A.4-001"
  "REQ-24501-6.3.1A.4-002"]
def smfExpiry (cfg : SmfConfig) (st : SmfSt) (t : SmfTimer) : SmfStep :=
  match st.proc with
  | none => (st, [], [])
  | some p =>
    if p.kind.timer != t then (st, [], [])
    else if p.retx < maxRetransmissions then
      ({ st with proc := some { p with retx := p.retx + 1 } },
       [.start t (cfg.timers t)],
       [.sendCommand p.kind st.psi commandPti p.payload p.payloadType true])
    else
      ({ st with proc := none }, [],
       .abortAa p.kind ::
         (if p.kind == .serviceLevel && p.phase == .during
          then [.sendEstReject Cause.authFailed] else []))

/-- Collision with the UE-requested PDU session release: a PDU SESSION RELEASE REQUEST for
the PDU session being authenticated aborts the procedure, and the release proceeds. -/
@[req "REQ-24501-6.3.1.2.3-003"]
def smfRelRequest (st : SmfSt) (psi : Nat) : SmfStep :=
  match st.proc with
  | some p =>
    if psi == st.psi then
      ({ st with proc := none }, [.stop p.kind.timer], [.abortAa p.kind, .proceedRelease])
    else (st, [], [])
  | none => (st, [], [])

/-- The DN completes the authentication. During the establishment the outcome goes in the
ESTABLISHMENT ACCEPT or REJECT; after it, in the PDU SESSION AUTHENTICATION RESULT message
(EAP, success: PTI "no procedure transaction identity assigned", EAP message IE set to the
EAP-success message), the PDU SESSION MODIFICATION COMMAND (service-level, success) or the PDU
SESSION RELEASE COMMAND (failure). -/
@[req "REQ-24501-6.3.1.3.1-001" "REQ-24501-6.3.1.3.1-002" "REQ-24501-6.3.1.3.1-003"
  "REQ-24501-6.3.1.3.1-004"]
def smfResult (st : SmfSt) (k : AaKind) (res : Result) (payload : Payload) : SmfStep :=
  match phaseOf st.sess with
  | none => (st, [], [.refused])
  | some ph =>
    let tc : List (TimerCmd SmfTimer) :=
      match st.proc with
      | some p => [.stop p.kind.timer]
      | none => []
    let d := delivery k ph res
    ({ st with proc := none }, tc,
     if d == .authResult then [.sendAuthResult st.psi commandPti payload]
     else [.deliver d payload])

/-! ## UE side -/

/-- Stop the back-off timers T3396, T3584 and T3585 associated with the session (DNN and
S-NSSAI provided at the establishment, or none), for all PLMNs or the registered one and, for
T3585, for the access of the message or both accesses. -/
def stopBackoff (c : Ctx) (t : Table) : Table :=
  stopFor c .t3585 (stopFor c .t3584 (stopFor c .t3396 t))

/-- Stop only the running ones among the timers of `stopBackoff`. A SERVICE-LEVEL AUTHENTICATION
COMMAND stops a timer "if it is running" (clause 6.3.1A.2) and does not end a deactivated one. -/
def stopRunningBackoff (c : Ctx) (t : Table) : Table :=
  t.filter fun e =>
    !(e.status == .running && (e.hits c .t3396 || e.hits c .t3584 || e.hits c .t3585))

/-- Receipt of a PDU SESSION AUTHENTICATION COMMAND, PDU SESSION AUTHENTICATION RESULT or
SERVICE-LEVEL AUTHENTICATION COMMAND. A PDU session in state INACTIVE: 5GSM STATUS #43 (for
the service-level command only if `statusForSlaInactive`, otherwise the message is ignored).
A PDU session being released by the UE: ignore the message and proceed with the release. Otherwise
the payload goes to the upper layers; a command also stops the back-off timers (the
service-level command only the running ones) and the UE awaits the response. -/
@[req "REQ-24501-6.3.1.2.4-001" "REQ-24501-6.3.1.2.4-002" "REQ-24501-6.3.1.3.2-001"
  "REQ-24501-6.3.1.3.2-002" "REQ-24501-6.3.1A.5-001" "REQ-24501-6.3.1.2.1-005"
  "REQ-24501-6.3.1.2.1-006" "REQ-24501-6.3.1.2.1-007" "REQ-24501-6.3.1.2.1-008"
  "REQ-24501-6.3.1.2.1-009" "REQ-24501-6.3.1.2.1-010" "REQ-24501-6.3.1.2.1-011"
  "REQ-24501-6.3.1.2.1-012" "REQ-24501-6.3.1A.2-006" "REQ-24501-6.3.1A.2-007"
  "REQ-24501-6.3.1A.2-008" "REQ-24501-6.3.1A.2-009" "REQ-24501-6.3.1A.2-010"
  "REQ-24501-6.3.1A.2-011" "REQ-24501-6.3.1A.2-012" "REQ-24501-6.3.1A.2-013"]
def ueRx (cfg : UeConfig) (st : UeSt) (cmd : NetCmd) (payload : Payload) (ty : Option Nat) :
    UeStep :=
  if st.sess == .pduSessionInactive then
    if cmd == .slaCommand && !cfg.statusForSlaInactive then (st, [], [.ignoreMsg])
    else (st, [], [.sendStatus st.psi noPti ModRel.Cause.invalidPsi])
  else if st.sess == .pduSessionInactivePending then (st, [], [.ignoreMsg, .proceedRelease])
  else
    match cmd with
    | .authResult => (st, [], [.passToUpper .eap payload none])
    | .authCommand =>
      ({ st with table := stopBackoff st.ctx st.table, awaiting := some (.eap, none) }, [],
       [.passToUpper .eap payload none])
    | .slaCommand =>
      ({ st with table := stopRunningBackoff st.ctx st.table
                 awaiting := some (.serviceLevel, ty) }, [],
       [.passToUpper .serviceLevel payload ty])

/-- The upper layers provide the response: the UE creates the COMPLETE message with the EAP
response or the service-level-AA payload (and the payload type received in the command) and
transports it with the PDU session ID. -/
@[req "REQ-24501-6.3.1.2.2-001" "REQ-24501-6.3.1.2.2-002" "REQ-24501-6.3.1A.3-001"]
def ueComplete (st : UeSt) (k : AaKind) (payload : Payload) : UeStep :=
  match st.awaiting with
  | some (k', ty) =>
    if k' == k then
      ({ st with awaiting := none }, [], [.sendComplete k st.psi completePti payload ty])
    else (st, [], [.refused])
  | none => (st, [], [.refused])

/-- The NAS transport of a COMPLETE message `msg` (clause 5.4.5): the UL NAS TRANSPORT carries it
as N1 SM information together with the PDU session ID of the session. -/
@[req "REQ-24501-6.3.1.2.2-003" "REQ-24501-6.3.1A.3-002"]
def transportComplete (e : FiveGLean.TS24501.MM.Transport.UeBuildEnv) (st : UeSt)
    (msg : FiveGLean.Core.Bytes) : Option FiveGLean.TS24501.MM.Transport.UlNasTransport :=
  e.buildN1 msg { psi := some ⟨UInt8.ofNat st.psi⟩ }

end FiveGLean.TS24501.SM.NetAuth
