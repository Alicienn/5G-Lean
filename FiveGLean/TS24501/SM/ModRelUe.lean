/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.ModRelRequest
import FiveGLean.TS24501.SM.ModRelBackoff

/-!
# TS 24.501 clause 6.4.2: UE side of the UE-requested PDU session modification procedure

The state of the UE for one PDU session (`UeSt`), the inputs (`Input`), the outputs (`Out`),
the choices that clause 6.4.2 leaves to the implementation (`Config`), and the handlers of the
modification procedure:

* `startMod`: the UE initiates the procedure (clauses 6.4.2.1 and 6.4.2.2): decision,
  PTI allocation, request, transport, T3581, state 5GSM PDU SESSION MODIFICATION PENDING;
* `modExpiry`: expiry of T3581: four retransmissions, abort on the fifth expiry (clause 6.4.2.5,
  item a);
* `rxModReject`: PDU SESSION MODIFICATION REJECT (clauses 6.4.2.4.1, 6.4.2.4.2, 6.4.2.4.3 and
  6.4.2.5, items b) and i));
* `modNotFwd`, `modN1Release`, `modRelCommand`, `rqiAction`: items c), d), f), g), g1), g2) and h)
  of clause 6.4.2.5.

The release procedure and the dispatcher are in `ModRelRelUe.lean`.
-/

namespace FiveGLean.TS24501.SM.ModRel

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.Spec

/-- Static facts about the PDU session the machine is for. -/
structure SessInfo where
  psi : Nat
  pduType : PduType := .ipv4
  access : Access := .threeGpp
  /-- The PDU session is a multi-access PDU session. -/
  ma : Bool := false
  /-- For an MA PDU session: the accesses over which user-plane resources are established. -/
  upAccesses : List Access := []
  /-- There are multicast MBS sessions associated with the PDU session. -/
  hasMbs : Bool := false
  /-- The identification for the back-off timers. -/
  bo : Ctx
  deriving Repr

/-- The accesses over which the REGISTRATION REQUEST with the PDU session status IE is sent
after a local release: each access with user-plane resources for an MA PDU session, the access
of the PDU session otherwise. -/
def regAccesses (i : SessInfo) : List Access := if i.ma then i.upAccesses else [i.access]

/-- A UE-requested PDU session modification in progress. -/
structure ModCtx where
  pti : Pti
  facts : ModFacts
  tx : Transport
  /-- The number of T3581 expiries so far (retransmissions made). -/
  retx : Nat := 0
  /-- Initiated over an existing N1 NAS signalling connection. -/
  overN1 : Bool := false
  /-- The last transmission was a retransmission due to T3581 expiry. -/
  lastByExpiry : Bool := false
  deriving Repr

/-- A UE-requested PDU session release in progress. -/
structure RelCtx where
  pti : Pti
  cause : Option Nat
  retx : Nat := 0
  overN1 : Bool := false
  lastByExpiry : Bool := false
  deriving DecidableEq, Repr

/-- The UE side state of one PDU session for clauses 6.4.2 and 6.4.3. -/
structure UeSt where
  info : SessInfo
  sess : UeState := .pduSessionActive
  mod : Option ModCtx := none
  rel : Option RelCtx := none
  /-- The PTI values in use. -/
  used : List Pti := []
  table : Table := []
  /-- The UE revoked the usage of reflective QoS for this PDU session. -/
  rqosRevoked : Bool := false
  /-- After #46: waiting for new LADN information. -/
  ladnWait : Bool := false
  /-- A modification of a PDN connection established in S1 mode to repeat after the expiry of a
  back-off timer. -/
  reinit : Option (ModFacts × Bool) := none
  /-- A modification waiting for the expiry of a timer or for 5GMM-REGISTERED.NORMAL-SERVICE. -/
  deferred : Option (ModFacts × Bool) := none
  /-- A release delayed because of service area restrictions, with its 5GSM cause. -/
  delayedRel : Option (Option Nat) := none

/-- The choices of the UE that the specification leaves open. -/
structure Config where
  /-- The default values of the timers in ticks (T3581 and T3582 are used here). -/
  timers : TimerConfig UeTimer
  /-- The implementation option of clause 6.4.2.4.3 for the causes #32 and #33. -/
  stickyOn : Bool := false
  /-- The equivalent PLMN (or SNPN) relation. -/
  eqNet : Nat → Nat → Bool := fun a b => a == b
  /-- Clause 6.4.2.5 h) and 6.4.3.5 f): the UE "may immediately retransmit". -/
  retxOnN1Release : Bool := true
  /-- Clause 6.4.2.5 i): after #31 for the deletion of non-default QoS rules, the UE either
  performs a local release and registers or initiates the release procedure. -/
  releaseOnUnspecified : Bool := true
  /-- Whether the PTI is released when the procedure is aborted for a reason for which the
  specification does not say (clause 6.4.2.5 c), f), g); see AMB 24501-SM-ModRel-1). -/
  releasePtiOnAbort : Bool := true
  /-- Clause 6.4.3.5 e): delay the release (`true`) or perform a local release (`false`). -/
  delayReleaseOnServiceArea : Bool := true

/-- The outputs of the UE side machine. -/
inductive Out where
  /-- The request is handed to the NAS transport procedure; `true` for a retransmission. -/
  | sendMod (t : Transport) (retransmission : Bool)
  | sendRel (psi : Nat) (pti : Pti) (cause : Option Nat) (retransmission : Bool)
  | releasePti (p : Pti)
  | localRelease
  | leaveMbs
  /-- REGISTRATION REQUEST including the PDU session status IE over these accesses. -/
  | register (accs : List Access)
  /-- The PDU session status IE is included in the next registration procedure. -/
  | registerNext (accs : List Access)
  | initiateRelease
  | proceedNetRelease
  | ignoreMsg
  | passCause (c : Nat)
  | mbsJoinRejected
  | ladnWait
  | reinitMod
  | rqiIgnored
  | modAborted
  | relAborted
  | delayRelease
  | refused
  | deferred
  | collisionNetMod
  deriving DecidableEq, Repr

/-- The notifications of a 5GSM message that was not forwarded. -/
inductive NotFwd where
  | serviceArea
  | routing
  | plmnNotAllowed
  | unexpected
  deriving DecidableEq, Repr

/-- Result of a handler. -/
abbrev Step := UeSt × List (TimerCmd UeTimer) × List Out

def freePti (st : UeSt) (p : Pti) : UeSt := { st with used := st.used.erase p }

/-- The sending attempt that a modification request is for. -/
def modAttempt (st : UeSt) (exempt : Bool) : Attempt :=
  { key := st.info.bo.key, msg := .modReq exempt, net := st.info.bo.net, access := st.info.access }

/-- Initiation of the UE-requested PDU session modification procedure (clauses 6.4.2.1 and
6.4.2.2): the decision (taking the back-off timers of the table into account), the allocation of
a PTI value currently not used, the request message, its transport by the NAS transport
procedure and the start of T3581; the PDU session enters PDU SESSION MODIFICATION PENDING.
Reflective QoS support is never indicated again once revoked. -/
def modInitFacts (cfg : Config) (st : UeSt) (f : ModFacts) : ModFacts :=
  { f with init := { f.init with
      blocked := f.init.blocked ||
        blocks cfg.stickyOn cfg.eqNet st.table (modAttempt st f.init.purpose.exemptFromBackoff) } }

@[req "REQ-24501-6.4.2.2-001" "REQ-24501-6.4.2.2-002" "REQ-24501-6.4.2.2-021"
  "REQ-24501-6.4.2.2-051"]
def startMod (cfg : Config) (st : UeSt) (f : ModFacts) (overN1 : Bool) : Step :=
  if st.mod.isSome || st.sess != .pduSessionActive then (st, [], [.refused])
  else
    match initDecision (modInitFacts cfg st f).init with
    | .refused => (st, [], [.refused])
    | .initiateRelease => (st, [], [.initiateRelease])
    | .deferUntilTimersExpire | .deferUntilNormalService =>
      ({ st with deferred := some (f, overN1) }, [], [.deferred])
    | .start =>
      match allocPti st.used with
      | none => (st, [], [.refused])
      | some pti =>
        let f' := modInitFacts cfg st f
        let c0 := buildContent f' pti
        let c := { c0 with cap := { c0.cap with rqos := rqosAllowed st.rqosRevoked c0.cap.rqos } }
        let tx := transportOf f' c
        ({ st with sess := .pduSessionModificationPending, used := pti :: st.used
                   mod := some { pti := pti, facts := f', tx := tx, overN1 := overN1 }
                   rqosRevoked := st.rqosRevoked || f.init.purpose == .revokeRqos },
         [.start .t3581 (cfg.timers .t3581)], [.sendMod tx false])

/-- A deferred modification starts when the timers expired or 5GMM-REGISTERED.NORMAL-SERVICE is
entered. -/
def startDeferred (cfg : Config) (st : UeSt) : Step :=
  match st.deferred with
  | none => (st, [], [])
  | some (f, o) =>
    startMod cfg { st with deferred := none }
      { f with init := { f.init with blocked := false, nonAllowedService := false } } o

/-- Abort the modification: the procedure ends, the PDU session returns to PDU SESSION ACTIVE,
the PTI is released when `rel`. -/
def abortMod (st : UeSt) (m : ModCtx) (rel : Bool) : UeSt × List Out :=
  ({ st with mod := none
             sess := if st.sess == .pduSessionModificationPending then .pduSessionActive else st.sess
             used := if rel then st.used.erase m.pti else st.used },
   (if rel then [Out.releasePti m.pti] else []) ++ [Out.modAborted])

/-- Expiry of T3581 (clause 6.4.2.5, item a): the first four expiries retransmit the request
and the PDU session information of the initial transmission and restart T3581; on the fifth
expiry the UE aborts the procedure and releases the allocated PTI. -/
@[req "REQ-24501-6.4.2.5-001" "REQ-24501-6.4.2.5-002"]
def modExpiry (cfg : Config) (st : UeSt) : Step :=
  match st.mod with
  | none => (st, [], [])
  | some m =>
    if m.retx < maxRetransmissions then
      ({ st with mod := some { m with retx := m.retx + 1, lastByExpiry := true } },
       [.start .t3581 (cfg.timers .t3581)], [.sendMod m.tx true])
    else
      let r := abortMod st m true
      (r.1, [.stop .t3581], r.2)

/-- The congestion timer a reject started, for the re-initiation after its expiry. -/
def startedTimer (r : Reject) : Option BoKind :=
  match classify r.cause, r.value with
  | .congestion k, some (.secs _) => some k
  | _, _ => none

/-- Receipt of a PDU SESSION MODIFICATION REJECT for the PTI `pti`. The UE stops T3581,
releases the PTI and leaves the state PROCEDURE TRANSACTION PENDING (clause 6.4.2.4.1). A
rejected join is considered rejected and for a leave the UE locally leaves the multicast MBS
sessions. #43: local release (clause 6.4.2.5 b)). #31 after the deletion of non-default QoS
rules: local release and registration or the release procedure (clause 6.4.2.5 i)). The back-off
timers follow clauses 6.4.2.4.2 and 6.4.2.4.3. -/
@[req "REQ-24501-6.4.2.4.1-011" "REQ-24501-6.4.2.4.1-012" "REQ-24501-6.4.2.5-003"
  "REQ-24501-6.4.2.5-013" "REQ-24501-6.4.2.5-014" "REQ-24501-6.4.2.5-015"]
def rxModReject (cfg : Config) (st : UeSt) (pti : Pti) (r : Reject) : Step :=
  match st.mod with
  | none => (st, [], [.ignoreMsg])
  | some m =>
    if m.pti != pti then (st, [], [.ignoreMsg])
    else
      let res := onReject st.info.bo r st.table
      let base := { st with mod := none, used := st.used.erase pti, table := res.table
                            ladnWait := res.ladnWait || st.ladnWait, sess := .pduSessionActive
                            reinit :=
                              if m.facts.s1Ctx && (startedTimer r).isSome then some (m.facts, true)
                              else st.reinit }
      let mbsOuts : List Out :=
        match m.tx.msg.mbs with
        | some c => match c.op with
          | .join => [.mbsJoinRejected]
          | .leave => [.leaveMbs]
        | none => []
      let deletedNonDefault := m.tx.msg.qosRules.any fun q => q.op == .delete
      let unspec := r.cause == Cause.requestRejectedUnspecified && deletedNonDefault
      let localRel := r.cause == Cause.invalidPsi || (unspec && cfg.releaseOnUnspecified)
      let special : List Out :=
        if r.cause == Cause.invalidPsi then [.localRelease]
        else if unspec then
          (if cfg.releaseOnUnspecified then [.localRelease, .register (regAccesses st.info)]
           else [.initiateRelease])
        else []
      ({ base with sess := if localRel then .pduSessionInactive else .pduSessionActive },
       [.stop .t3581],
       [.releasePti pti] ++ (if res.passCauseUp then [.passCause r.cause] else []) ++
         (if res.ladnWait then [.ladnWait] else []) ++ mbsOuts ++ special)

/-- A 5GSM message that was not forwarded (clause 6.4.2.5, items f), g), g1) and g2)): the UE
stops T3581 and aborts the procedure (it releases the PTI as `Config.releasePtiOnAbort`
says). -/
@[req "REQ-24501-6.4.2.5-006" "REQ-24501-6.4.2.5-007" "REQ-24501-6.4.2.5-008"
  "REQ-24501-6.4.2.5-009"]
def modNotFwd (cfg : Config) (st : UeSt) (_why : NotFwd) : Step :=
  match st.mod with
  | none => (st, [], [])
  | some m =>
    let r := abortMod st m cfg.releasePtiOnAbort
    (r.1, [.stop .t3581], r.2)

/-- Collision with the N1 NAS signalling connection release (clause 6.4.2.5, item h)): the UE
may immediately retransmit the request and stop, reset and restart T3581 if the procedure was
initiated over an existing N1 NAS signalling connection and the previous transmission was not
due to T3581 expiry. -/
@[req "REQ-24501-6.4.2.5-010" "REQ-24501-6.4.2.5-011" "REQ-24501-6.4.2.5-012"]
def modN1Release (cfg : Config) (st : UeSt) : Step :=
  match st.mod with
  | some m =>
    if cfg.retxOnN1Release && m.overN1 && !m.lastByExpiry then
      ({ st with mod := some { m with lastByExpiry := false } },
       [.stop .t3581, .start .t3581 (cfg.timers .t3581)], [.sendMod m.tx true])
    else (st, [], [])
  | none => (st, [], [])

/-- A PDU SESSION RELEASE COMMAND for the PDU session during the modification (clause 6.4.2.5,
item c)): the UE aborts the modification and proceeds with the network-requested release. -/
@[req "REQ-24501-6.4.2.5-004"]
def modRelCommand (cfg : Config) (st : UeSt) (psi : Nat) : Step :=
  match st.mod with
  | some m =>
    if psi == st.info.psi then
      let r := abortMod st m cfg.releasePtiOnAbort
      (r.1, [.stop .t3581], r.2 ++ [.proceedNetRelease])
    else (st, [], [])
  | none => (st, [], [])

/-- What the UE does with a downlink packet marked with the RQI: for a PDU session of an
IPv4, IPv6, IPv4v6 or Ethernet type for which it revoked reflective QoS, it ignores the RQI
(and handles the packet); otherwise the RQI is honoured. -/
@[req "REQ-24501-6.4.2.5-005"]
def rqiAction (st : UeSt) : Option Out :=
  if st.rqosRevoked && st.info.pduType.rqosCapable then some .rqiIgnored else none

end FiveGLean.TS24501.SM.ModRel
