/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EstAbnNet

/-!
# TS 24.501 clauses 6.4.1.4.1 (UE side), 6.4.1.4.3 (cause handling) and 6.4.1.6: UE side of a
PDU session establishment that is not accepted, and its abnormal cases

The UE has sent a PDU SESSION ESTABLISHMENT REQUEST and runs T3580 (PROCEDURE TRANSACTION
PENDING). The machine `ue` is a `TimedMachine` over `UeTimer`:

* a PDU SESSION ESTABLISHMENT REJECT stops T3580, releases the PTI and yields a `Directive`
  that says what the UE must ignore (Back-off timer value IE, Re-attempt indicator IE) and do
  for the 5GSM cause (`directive`); the back-off timers themselves are in `EstAbnBackoff.lean`;
* T3580 expiries: retransmissions up to four times, abort on the fifth expiry;
* indications from the 5GMM sublayer that the request was not forwarded;
* collisions with a network-requested release or modification, with an accept received on the
  other access of an MA PDU session, with a notification for a handover and with the release of
  the N1 NAS signalling connection.

Choices left to the UE ("may") are fields of `Cfg`.
-/

namespace FiveGLean.TS24501.SM.EstAbn

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS24501.IE.Sm

/-- The UE's cause handling: what it ignores and what it does, for a 5GSM cause. -/
structure Directive where
  /-- Ignore the Back-off timer value IE. -/
  ignoreBackoff : Bool := false
  /-- Ignore the Re-attempt indicator IE. -/
  ignoreReattempt : Bool := false
  /-- Ignore the RATC bit of the Re-attempt indicator IE. -/
  ignoreRatc : Bool := false
  /-- Re-evaluate the URSP rules (#50, #51, #57, #58, #61, #68, #33 for an MA PDU session). -/
  evaluateUrsp : Bool := false
  /-- May request another PDU session with another PDU session type (#28). -/
  mayTryOtherType : Bool := false
  /-- Do not send another establishment or modification request until the LADN information is
  updated (#46, UE outside the LADN service area). -/
  ladnBlock : Bool := false
  deriving DecidableEq, Repr

/-- Facts about the request that the handling of a cause depends on. -/
structure CauseCtx where
  /-- The request contained a PDU session type IE. -/
  hadType : Bool := true
  /-- The request was to establish an MA PDU session. -/
  isMa : Bool := false
  /-- The reject message contains a Back-off timer value IE. -/
  hasBackoffIe : Bool := false
  deriving Repr

/-- The handling of the 5GSM cause of a reject, for the causes the clause names. -/
@[req "REQ-24501-6.4.1.4.3-039" "REQ-24501-6.4.1.4.3-072" "REQ-24501-6.4.1.4.3-074"
  "REQ-24501-6.4.1.4.3-075" "REQ-24501-6.4.1.4.3-078" "REQ-24501-6.4.1.4.3-079"
  "REQ-24501-6.4.1.4.3-090" "REQ-24501-6.4.1.4.3-091" "REQ-24501-6.4.1.4.3-096"
  "REQ-24501-6.4.1.4.3-097" "REQ-24501-6.4.1.4.3-108" "REQ-24501-6.4.1.4.3-109"
  "REQ-24501-6.4.1.4.3-110" "REQ-24501-6.4.1.4.3-073" "REQ-24501-6.4.1.4.3-076"]
def directive (cs : Cause5GSM) (x : CauseCtx) : Directive :=
  let base : Directive := { ignoreReattempt := !x.hasBackoffIe }
  let ign : Directive := { ignoreBackoff := true, ignoreReattempt := true }
  match cs.num with
  | 28 => if x.hadType then { ign with mayTryOtherType := true } else base
  | 39 | 54 | 86 => ign
  | 46 => { ign with ladnBlock := true }
  | 50 | 51 | 57 | 58 | 61 =>
    { ignoreBackoff := true, ignoreReattempt := false, ignoreRatc := true,
      evaluateUrsp := true }
  | 68 => { ign with evaluateUrsp := true }
  | 33 => if x.isMa then { ign with evaluateUrsp := true } else base
  | _ => base

/-- Reasons why the 5GMM sublayer did not forward the request (clause 6.4.1.6 b to b5, and the
DNN not supported or not subscribed in a slice of clause 6.4.1.4.3). -/
inductive NotFwd where
  | routingFailure | serviceArea | satellite | uasNotAllowed | plmnMaxSessions | unexpected
  | dnnNotInSlice
  deriving DecidableEq, Repr

/-- A pending PDU session establishment procedure of the UE. -/
structure Pending where
  pti : Nat
  psi : Nat
  reqType : ReqType := .initialRequest
  /-- The request establishes user-plane resources on the second access of an MA PDU session. -/
  maSecondAccess : Bool := false
  /-- The request performs a handover between 3GPP and non-3GPP access. -/
  handover : Bool := false
  /-- The handover is from non-3GPP access to 3GPP access. -/
  handoverToNon3gpp3gpp : Bool := false
  /-- The PDU session is being transferred from EPS to 5GS (request type "existing PDU session"). -/
  fromEps : Bool := false
  /-- The request was sent over an existing N1 NAS signalling connection. -/
  overExistingN1 : Bool := true
  /-- The latest transmission was a retransmission after a T3580 expiry. -/
  lastDueToExpiry : Bool := false
  /-- A 5GSM message related to the PDU session was received after the request. -/
  relatedMsgSeen : Bool := false
  /-- The request carried the CAA-level UAV ID. -/
  hadCaaId : Bool := false
  /-- Number of T3580 expiries so far. -/
  expiries : Nat := 0
  deriving Repr

/-- The UE state of the machine: the procedure transaction. -/
structure St where
  pending : Option Pending := none
  /-- After #86 without the CAA-level UAV ID: another request for UAS services must include it. -/
  needCaaId : Bool := false
  /-- After "not forwarded, UAS not allowed": no establishment until deregistered. -/
  uasBarred : Bool := false
  deriving Repr

/-- The procedure transaction state (clause 6.1.3.2.8). -/
def St.pt (s : St) : PtState :=
  if s.pending.isSome then .procedureTransactionPending else .procedureTransactionInactive

/-- Inputs. -/
inductive In where
  /-- The upper layers or the UE start the procedure with this request. -/
  | start (p : Pending)
  /-- A PDU SESSION ESTABLISHMENT REJECT for a PDU session ID. -/
  | reject (psi : Nat) (cs : Cause5GSM) (x : CauseCtx)
  /-- The 5GMM sublayer reports the request as not forwarded (`sameId`: along with a request
  carrying the PDU session ID the UE sent). -/
  | notForwarded (r : NotFwd) (sameId : Bool)
  /-- A PDU SESSION RELEASE COMMAND; `accessFirstOrAbsent`: the Access type IE is absent or
  indicates the first access. -/
  | releaseCommand (psi : Nat) (accessFirstOrAbsent : Bool)
  | modificationCommand (psi : Nat)
  /-- A PDU SESSION ESTABLISHMENT ACCEPT over the other access of an MA PDU session;
  `differs`: one of the compared IEs differs from the stored value; `withPdn`: the MA PDU session
  has a PDN connection as user-plane resource. -/
  | acceptOtherAccess (differs : Bool) (withPdn : Bool)
  /-- A notification from the network with access type non-3GPP. -/
  | notificationNon3gpp
  /-- Another 5GSM message for the PDU session (for example PDU SESSION AUTHENTICATION COMMAND). -/
  | relatedMessage
  /-- The N1 NAS signalling connection was released. -/
  | n1Released
  deriving Repr

/-- Outputs. -/
inductive Out where
  | sendRequest (pti : Nat) (retransmission : Bool)
  | releasePti (pti : Nat)
  | notEstablished
  | directive (d : Directive)
  | informUpperLayers
  | deregisterAndRegisterEmergency
  | abortProcedure
  | associateSourceAccess
  | proceedNetworkRelease
  | ignoreNetworkRelease
  | proceedNetworkModification
  | abortNetworkModification
  | reinitiate
  | releaseLocallyExisting (psi : Nat)
  | localReleaseMa (withPdn : Bool)
  | registrationUpdate (withPdn : Bool)
  | serviceRequestHandover
  | requireCaaId
  | barUntilDeregistered
  deriving DecidableEq, Repr

/-- The UE's reaction to a failure of an emergency PDU session establishment. -/
inductive EmergencyReaction where
  | inform | deregister
  deriving DecidableEq, Repr

/-- The choices and parameters of the UE. -/
structure Cfg where
  /-- T3580 in ticks. -/
  t3580 : Nat
  emergency : EmergencyReaction := .inform
  /-- Retransmit at once on a release of the N1 NAS signalling connection when allowed. -/
  retransmitOnN1Release : Bool := true

/-- The maximum number of retransmissions: the procedure is aborted on the fifth expiry. -/
def maxExpiries : Nat := 5

/-- The reaction to the failure of an emergency PDU session establishment. -/
def emergencyOut (c : Cfg) : List Out :=
  match c.emergency with
  | .inform => [.informUpperLayers]
  | .deregister => [.deregisterAndRegisterEmergency]

/-- End the procedure: stop T3580, clear the pending state. -/
def finish (s : St) : St := { s with pending := none }

/-- The handler of the UE machine. -/
@[req "REQ-24501-6.4.1.4.1-028" "REQ-24501-6.4.1.4.1-029" "REQ-24501-6.4.1.4.1-030" "REQ-24501-6.4.1.4.1-031" "REQ-24501-6.4.1.4.1-032"
  "REQ-24501-6.4.1.4.1-033" "REQ-24501-6.4.1.4.1-034" "REQ-24501-6.4.1.4.1-035" "REQ-24501-6.4.1.4.1-036" "REQ-24501-6.4.1.4.1-037" "REQ-24501-6.4.1.6-001" "REQ-24501-6.4.1.6-002"
  "REQ-24501-6.4.1.6-003" "REQ-24501-6.4.1.6-004" "REQ-24501-6.4.1.6-005" "REQ-24501-6.4.1.6-006" "REQ-24501-6.4.1.6-007" "REQ-24501-6.4.1.6-008" "REQ-24501-6.4.1.6-009" "REQ-24501-6.4.1.6-010"
  "REQ-24501-6.4.1.6-011" "REQ-24501-6.4.1.6-012" "REQ-24501-6.4.1.6-013" "REQ-24501-6.4.1.6-014" "REQ-24501-6.4.1.6-015" "REQ-24501-6.4.1.6-016" "REQ-24501-6.4.1.6-017" "REQ-24501-6.4.1.6-018"
  "REQ-24501-6.4.1.6-019" "REQ-24501-6.4.1.6-020" "REQ-24501-6.4.1.6-021" "REQ-24501-6.4.1.6-022" "REQ-24501-6.4.1.6-023" "REQ-24501-6.4.1.6-024" "REQ-24501-6.4.1.6-025" "REQ-24501-6.4.1.6-026" "REQ-24501-6.4.1.6-027" "REQ-24501-6.4.1.6-028" "REQ-24501-6.4.1.6-029"]
def handle (c : Cfg) (_ctx : TCtx UeTimer) (s : St) : TEvent In UeTimer →
    St × List (TimerCmd UeTimer) × List Out
  | .input (.start p) =>
    match s.pending with
    | some _ => (s, [], [])
    | none =>
      if s.uasBarred then (s, [], [])
      else ({ s with pending := some { p with expiries := 0 } }, [.start .t3580 c.t3580], [.sendRequest p.pti false])
  | .input (.reject psi cs x) =>
    match s.pending with
    | some p =>
      if p.psi != psi then (s, [], [])
      else
        let emerg := if p.reqType.isEmergency then emergencyOut c else []
        let reinit := if cs.num == 39 && p.fromEps && p.reqType == .existingPduSession
          then [Out.reinitiate] else []
        let ho := if p.handover then [Out.releaseLocallyExisting psi] else []
        let uas := if cs.num == 86 && !p.hadCaaId then [Out.requireCaaId] else []
        ({ s with pending := none, needCaaId := s.needCaaId || (cs.num == 86 && !p.hadCaaId) },
         [.stop .t3580],
         [.releasePti p.pti, .notEstablished, .directive (directive cs x)] ++ emerg ++ reinit
           ++ ho ++ uas)
    | none => (s, [], [])
  | .input (.notForwarded r sameId) =>
    match s.pending with
    | some p =>
      if !sameId then (s, [], [])
      else
        let src := match r with
          | .routingFailure | .serviceArea => if p.handover then [Out.associateSourceAccess] else []
          | _ => []
        let bar := if r == .uasNotAllowed then [Out.barUntilDeregistered] else []
        ({ s with pending := none, uasBarred := s.uasBarred || r == .uasNotAllowed },
         [.stop .t3580], [.abortProcedure] ++ src ++ bar)
    | none => (s, [], [])
  | .input (.releaseCommand psi first) =>
    match s.pending with
    | some p =>
      if p.psi != psi then (s, [], [])
      else if p.maSecondAccess && first then
        (finish s, [.stop .t3580], [.proceedNetworkRelease, .abortProcedure, .releasePti p.pti])
      else if p.reqType == .existingPduSession || p.reqType == .existingEmergency then
        (finish s, [.stop .t3580], [.abortProcedure, .proceedNetworkRelease])
      else (s, [], [.ignoreNetworkRelease])
    | none => (s, [], [])
  | .input (.modificationCommand psi) =>
    match s.pending with
    | some p =>
      if p.psi != psi then (s, [], [])
      else if p.maSecondAccess then (s, [], [.proceedNetworkModification])
      else if p.reqType == .existingPduSession || p.reqType == .existingEmergency then
        (s, [], [.abortNetworkModification])
      else (s, [], [])
    | none => (s, [], [])
  | .input (.acceptOtherAccess differs withPdn) =>
    if differs then (s, [], [.localReleaseMa withPdn, .registrationUpdate withPdn]) else (s, [], [])
  | .input .notificationNon3gpp =>
    match s.pending with
    | some p =>
      if p.handover && p.handoverToNon3gpp3gpp then
        (finish s, [.stop .t3580], [.abortProcedure, .serviceRequestHandover])
      else (s, [], [])
    | none => (s, [], [])
  | .input .relatedMessage =>
    (match s.pending with
     | some p => ({ s with pending := some { p with relatedMsgSeen := true } }, [], [])
     | none => (s, [], []))
  | .input .n1Released =>
    match s.pending with
    | some p =>
      if c.retransmitOnN1Release && p.overExistingN1 && !p.lastDueToExpiry && !p.relatedMsgSeen
      then ({ s with pending := some p }, [.stop .t3580, .start .t3580 c.t3580],
            [.sendRequest p.pti true])
      else (s, [], [])
    | none => (s, [], [])
  | .expiry .t3580 =>
    match s.pending with
    | some p =>
      let n := p.expiries + 1
      if p.reqType.isEmergency then
        (finish s, [], emergencyOut c ++ (if p.handover then [Out.associateSourceAccess] else []))
      else if n ≥ maxExpiries then
        (finish s, [], [.abortProcedure, .releasePti p.pti] ++
          (if p.handover then [Out.associateSourceAccess] else []))
      else
        ({ s with pending := some { p with expiries := n, lastDueToExpiry := true } },
         [.start .t3580 c.t3580], [.sendRequest p.pti true])
    | none => (s, [], [])
  | .expiry _ => (s, [], [])

/-- The timed machine of the UE side. -/
def ue (c : Cfg) : TimedMachine St In Out UeTimer where
  init := {}
  handle := handle c

end FiveGLean.TS24501.SM.EstAbn
