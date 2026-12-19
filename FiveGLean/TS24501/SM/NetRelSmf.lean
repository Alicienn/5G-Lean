/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetRelRequest

/-!
# TS 24.501 clause 6.3.3: the SMF machine of the network-requested PDU session release

A `TimedMachine` over `SmfTimer` for one PDU session in the SMF:

* clause 6.3.3.2: the SMF sends the PDU SESSION RELEASE COMMAND (with the N1 SM delivery skip
  allowed indication when applicable), considers the UE removed from the multicast MBS
  sessions, starts T3592; the PDU session is in PDU SESSION INACTIVE PENDING;
* clause 6.3.3.3: the PDU SESSION RELEASE COMPLETE stops T3592 and the PDU session is released
  (for a release of one access of an MA PDU session that has resources on the other access, the
  user-plane resources of that access are released, see AMB 24501-SM-NetRel-1);
* clause 6.3.3.4: the indication that the N1 SM delivery was skipped does the same when the
  command was sent along the skip indication;
* clause 6.3.3.5: expiry of T3592 (four retransmissions, abort and local release on the fifth
  expiry), collisions with a PDU SESSION MODIFICATION REQUEST, a PDU SESSION RELEASE REQUEST,
  and the indication to re-establish the user-plane resources.
-/

namespace FiveGLean.TS24501.SM.NetRel.Smf

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.TS24501.SM.NetRel FiveGLean.Spec

/-- Static facts about the PDU session in the SMF. -/
structure SmfInfo where
  psi : Nat
  /-- The PDU session is an MA PDU session. -/
  ma : Bool := false
  /-- The accesses over which user-plane resources are established. -/
  up : List Access := [.threeGpp]
  deriving Repr

/-- A network-requested release in progress. -/
structure Pending where
  cmd : Cmd
  /-- The number of retransmissions made so far. -/
  retx : Nat := 0
  /-- The command was sent along the N1 SM delivery skip allowed indication. -/
  skip : Bool := false
  deriving Repr

/-- The state of the SMF for one PDU session. -/
structure SmfSt where
  info : SmfInfo
  state : NetState := .pduSessionActive
  pend : Option Pending := none
  deriving Repr

/-- The choices of the SMF: the cause policy and the default timer values. -/
structure SmfConfig where
  pol : Policy
  timers : TimerConfig SmfTimer

inductive Input where
  | start (f : RelFacts)
  | rxComplete (psi : Nat)
  /-- The AMF indicates that the N1 SM delivery was skipped. -/
  | n1Skipped (psi : Nat)
  | rxModReq (psi : Nat)
  | rxRelReq (psi : Nat)
  /-- The AMF indicates that the user-plane resources are to be re-established. -/
  | reestablishUp (psi : Nat)
  deriving Repr

inductive Out where
  | sendCmd (c : Cmd) (skip retransmission : Bool)
  | removeFromMbs
  /-- The PDU session is released. -/
  | released
  /-- The user-plane resources of one access of an MA PDU session are released. -/
  | accessReleased (a : Access)
  | localRelease
  | aborted
  | ignoreModReq
  | ignoreRelReq
  /-- Both the UE-requested and the network-requested release proceed. -/
  | proceedBoth
  /-- A release request with an assigned PTI: handled by clause 6.4.3.3. -/
  | uePtiRelReq
  | noReestablish
  /-- The user-plane resources may be re-established (no release in progress). -/
  | reestablishAllowed
  | refused
  /-- The message does not concern the procedure in progress. -/
  | ignored
  deriving DecidableEq, Repr

abbrev Step := SmfSt × List (TimerCmd SmfTimer) × List Out

/-- The end of the procedure: the PDU session, or the user-plane resources of the access of the
Access type IE when the MA PDU session also has resources on another access, are released. -/
def finish (st : SmfSt) (c : Cmd) (local_ : Bool) : SmfSt × Out :=
  match c.accessType with
  | some a =>
    if otherAccessUp st.info.ma st.info.up c.accessType then
      ({ st with state := .pduSessionActive, pend := none
                 info := { st.info with up := st.info.up.filter (· != a) } },
       if local_ then .localRelease else .accessReleased a)
    else ({ st with state := .pduSessionInactive, pend := none, info := { st.info with up := [] } },
          if local_ then .localRelease else .released)
  | none =>
    ({ st with state := .pduSessionInactive, pend := none, info := { st.info with up := [] } },
     if local_ then .localRelease else .released)

/-- Initiation (clause 6.3.3.2): only for an active PDU session without a release in progress.
The command is sent, the MBS removal and the N1 SM delivery skip indication follow from it,
T3592 starts, the state is PDU SESSION INACTIVE PENDING. -/
@[req "REQ-24501-6.3.3.2-001" "REQ-24501-6.3.3.2-027" "REQ-24501-6.3.3.2-028"
  "REQ-24501-6.3.3.2-029"]
def startRel (cfg : SmfConfig) (st : SmfSt) (f : RelFacts) : Step :=
  if st.pend.isSome || st.state != .pduSessionActive || f.psi != st.info.psi then
    (st, [], [.refused])
  else
    let c := buildCmd cfg.pol f
    let skip := skipIndication f.skipAllowed c
    ({ st with state := .pduSessionInactivePending, pend := some { cmd := c, skip := skip } },
     [.start .t3592 (cfg.timers .t3592)],
     .sendCmd c skip false :: (if mbsRemoved f.hasMbs c then [.removeFromMbs] else []))

/-- PDU SESSION RELEASE COMPLETE (clause 6.3.3.3): the SMF stops T3592 and considers the PDU
session as released. -/
@[req "REQ-24501-6.3.3.3-157"]
def rxComplete (st : SmfSt) (psi : Nat) : Step :=
  match st.pend with
  | some p =>
    if psi == st.info.psi then
      let r := finish st p.cmd false
      (r.1, [.stop .t3592], [r.2])
    else (st, [], [.ignored])
  | none => (st, [], [.ignored])

/-- Indication that the N1 SM delivery was skipped (clause 6.3.3.4): only if the command was sent
along the skip indication, T3592 is stopped and the PDU session is considered released. -/
@[req "REQ-24501-6.3.3.4-001"]
def n1Skipped (st : SmfSt) (psi : Nat) : Step :=
  match st.pend with
  | some p =>
    if psi == st.info.psi && p.skip then
      let r := finish st p.cmd false
      (r.1, [.stop .t3592], [r.2])
    else (st, [], [.ignored])
  | none => (st, [], [.ignored])

/-- Expiry of T3592 (clause 6.3.3.5, item a)): retransmit and restart on the first four
expiries; on the fifth abort the procedure and release the PDU session locally. -/
@[req "REQ-24501-6.3.3.5-001" "REQ-24501-6.3.3.5-002"]
def expiry (cfg : SmfConfig) (st : SmfSt) : Step :=
  match st.pend with
  | none => (st, [], [])
  | some p =>
    if p.retx < maxRetransmissions then
      ({ st with pend := some { p with retx := p.retx + 1 } },
       [.start .t3592 (cfg.timers .t3592)], [.sendCmd p.cmd p.skip true])
    else
      let r := finish st p.cmd true
      (r.1, [.stop .t3592], [.aborted, r.2])

/-- A PDU SESSION MODIFICATION REQUEST for the PDU session being released is ignored and the
release goes on (clause 6.3.3.5, item b)). -/
@[req "REQ-24501-6.3.3.5-003"]
def rxModReq (st : SmfSt) (psi : Nat) : Step :=
  if st.pend.isSome && psi == st.info.psi then (st, [], [.ignoreModReq]) else (st, [], [.ignored])

/-- A PDU SESSION RELEASE REQUEST for the same PDU session after a command with "No procedure
transaction identity assigned" (clause 6.3.3.5, item c)): both procedures proceed if the command
has an Access type IE and the MA PDU session has user-plane resources on another access; the
request is ignored otherwise. A command with an assigned PTI answers a UE request and is outside
this clause. -/
@[req "REQ-24501-6.3.3.5-004" "REQ-24501-6.3.3.5-005"]
def rxRelReq (st : SmfSt) (psi : Nat) : Step :=
  match st.pend with
  | some p =>
    if psi != st.info.psi then (st, [], [.ignored])
    else if p.cmd.pti != noPti then (st, [], [.uePtiRelReq])
    else if otherAccessUp st.info.ma st.info.up p.cmd.accessType then (st, [], [.proceedBoth])
    else (st, [], [.ignoreRelReq])
  | none => (st, [], [.ignored])

/-- The AMF indicates to re-establish the user-plane resources during the release of the same PDU
session: the SMF does not re-establish them (clause 6.3.3.5, item d)). -/
@[req "REQ-24501-6.3.3.5-006"]
def reestablishUp (st : SmfSt) (psi : Nat) : Step :=
  if st.pend.isSome && psi == st.info.psi then (st, [], [.noReestablish])
  else (st, [], [.reestablishAllowed])

def handle (cfg : SmfConfig) (_ctx : TCtx SmfTimer) (st : SmfSt) :
    TEvent Input SmfTimer → Step
  | .expiry .t3592 => expiry cfg st
  | .expiry _ => (st, [], [])
  | .input (.start f) => startRel cfg st f
  | .input (.rxComplete p) => rxComplete st p
  | .input (.n1Skipped p) => n1Skipped st p
  | .input (.rxModReq p) => rxModReq st p
  | .input (.rxRelReq p) => rxRelReq st p
  | .input (.reestablishUp p) => reestablishUp st p

/-- The SMF machine of the network-requested PDU session release procedure. -/
def machine (cfg : SmfConfig) (info : SmfInfo) : TimedMachine SmfSt Input Out SmfTimer where
  init := { info := info }
  handle := handle cfg

end FiveGLean.TS24501.SM.NetRel.Smf
