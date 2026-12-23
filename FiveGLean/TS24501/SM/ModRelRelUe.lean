/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.ModRelUe

/-!
# TS 24.501 clause 6.4.3: UE side of the UE-requested PDU session release procedure, and the
# UE machine of clauses 6.4.2 and 6.4.3

* `startRel`: the UE creates the PDU SESSION RELEASE REQUEST (clause 6.4.3.2): optional 5GSM
  cause (mandatory for the errors of clauses 6.3.2.4 and 6.4.1.3), PTI allocation, transport,
  T3582, state PDU SESSION INACTIVE PENDING; allowed even when T3396, T3584 or T3585 is running
  or the UE is outside the LADN service area (clause 6.4.3.1: no check of the back-off table);
* `rxRelReject` (clause 6.4.3.4), `relExpiry` and the abnormal cases of clause 6.4.3.5
  (`relCommand`, `modCommandDuringRel`, `relNotFwd`, `relN1Release`);
* `handle` and `machine`: the dispatcher of the events of both procedures and the
  `TimedMachine`.
-/

namespace FiveGLean.TS24501.SM.ModRel

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.Spec

/-- Initiation of the UE-requested PDU session release procedure (clauses 6.4.3.1 and 6.4.3.2).
The UE may set the 5GSM cause; when releasing due to errors in the QoS operations or the packet
filters, or because a maximum number was reached, the cause is `mandatory`. No back-off timer
and no LADN service area condition applies. -/
@[req "REQ-24501-6.4.3.2-001" "REQ-24501-6.4.3.2-002" "REQ-24501-6.4.3.2-003"
  "REQ-24501-6.4.3.2-004"]
def startRel (cfg : Config) (st : UeSt) (cause : Option Nat) (mandatory overN1 : Bool) : Step :=
  if st.rel.isSome || st.sess == .pduSessionInactive || st.sess == .pduSessionInactivePending
      || (mandatory && cause.isNone) then (st, [], [.refused])
  else
    match allocPti st.used with
    | none => (st, [], [.refused])
    | some pti =>
      ({ st with sess := .pduSessionInactivePending, used := pti :: st.used
                 rel := some { pti := pti, cause := cause, overN1 := overN1 } },
       [.start .t3582 (cfg.timers .t3582)], [.sendRel st.info.psi pti cause false])

/-- The local release of the PDU session after the abort of the release procedure. -/
def abortRel (st : UeSt) (r : RelCtx) (rel : Bool) : UeSt :=
  { st with rel := none, used := if rel then st.used.erase r.pti else st.used }

/-- The outputs of a local release: local release and, when there are associated multicast MBS
sessions, local leave of them. -/
@[req "REQ-24501-6.4.3.4-005" "REQ-24501-6.4.3.5-003" "REQ-24501-6.4.3.5-008"
  "REQ-24501-6.4.3.5-010"]
def localReleaseOuts (st : UeSt) : List Out :=
  Out.localRelease :: (if st.info.hasMbs then [Out.leaveMbs] else [])

/-- Receipt of a PDU SESSION RELEASE REJECT for the PTI `pti` (clause 6.4.3.4): the UE stops
T3582, releases the PTI, locally releases the PDU session, and leaves the associated multicast
MBS sessions locally. -/
@[req "REQ-24501-6.4.3.4-004"]
def rxRelReject (_cfg : Config) (st : UeSt) (pti : Pti) : Step :=
  match st.rel with
  | none => (st, [], [.ignoreMsg])
  | some r =>
    if r.pti != pti then (st, [], [.ignoreMsg])
    else
      ({ abortRel st r true with sess := .pduSessionInactive }, [.stop .t3582],
       .releasePti pti :: localReleaseOuts st)

/-- Expiry of T3582 (clause 6.4.3.5, item a): four retransmissions, and on the fifth expiry the
UE aborts the procedure, releases the PTI, locally releases the PDU session, performs the
registration procedure with the PDU session status IE over the accesses of the PDU session and
locally leaves the multicast MBS sessions. -/
@[req "REQ-24501-6.4.3.5-001" "REQ-24501-6.4.3.5-002"]
def relExpiry (cfg : Config) (st : UeSt) : Step :=
  match st.rel with
  | none => (st, [], [])
  | some r =>
    if r.retx < maxRetransmissions then
      ({ st with rel := some { r with retx := r.retx + 1, lastByExpiry := true } },
       [.start .t3582 (cfg.timers .t3582)], [.sendRel st.info.psi r.pti r.cause true])
    else
      ({ abortRel st r true with sess := .pduSessionInactive }, [.stop .t3582],
       [.releasePti r.pti, .relAborted] ++ localReleaseOuts st ++ [.register (regAccesses st.info)])

/-- A PDU SESSION MODIFICATION COMMAND for the PDU session that the UE requested to release is
ignored and the release procedure goes on (clause 6.4.3.5, item b)). -/
@[req "REQ-24501-6.4.3.5-004"]
def modCommandDuringRel (st : UeSt) (psi : Nat) : Step :=
  if st.rel.isSome && psi == st.info.psi then (st, [], [.ignoreMsg])
  else (st, [], [.collisionNetMod])

/-- The PDU session is an MA PDU session with user-plane resources on an access different from
the one of the Access type IE. -/
def bothProcedures (st : UeSt) (acc : Option Access) : Bool :=
  st.info.ma && (match acc with
    | some a => st.info.upAccesses.any fun a' => a' != a
    | none => false)

/-- A PDU SESSION RELEASE COMMAND for the PDU session during the UE-requested release
(clause 6.4.3.5, item c)). With "No procedure transaction identity assigned" (`pti = 0`): for an
MA PDU session with an Access type IE and user-plane resources on another access the UE proceeds
with both procedures; otherwise it aborts the UE-requested release, stops T3582 and proceeds with
the network-requested release. A command with the PTI of the request answers it (clause 6.3.3,
not specified here beyond ending the procedure). -/
@[req "REQ-24501-6.4.3.5-005" "REQ-24501-6.4.3.5-006"]
def relCommand (cfg : Config) (st : UeSt) (psi : Nat) (pti : Pti) (acc : Option Access) : Step :=
  match st.rel with
  | some r =>
    if psi != st.info.psi then (st, [], [])
    else if pti == 0 then
      if bothProcedures st acc then (st, [], [.proceedNetRelease])
      else (abortRel st r cfg.releasePtiOnAbort, [.stop .t3582],
            (if cfg.releasePtiOnAbort then [.releasePti r.pti] else []) ++
              [.relAborted, .proceedNetRelease])
    else if pti == r.pti then
      (abortRel st r true, [.stop .t3582], [.releasePti r.pti, .proceedNetRelease])
    else (st, [], [])
  | none => modRelCommand cfg st psi

/-- A 5GSM message that was not forwarded (clause 6.4.3.5, items d), e), g) and h)).
Routing failure: stop T3582, abort, release the PTI, local release, registration with the PDU
session status IE, leave the MBS sessions. PLMN not allowed or unexpected cause: stop T3582,
abort, local release. Service area restrictions: delay the release, or release the PTI, locally
release the PDU session, leave the MBS sessions and indicate the PDU session status in the next
registration (`Config.delayReleaseOnServiceArea`). -/
@[req "REQ-24501-6.4.3.5-007" "REQ-24501-6.4.3.5-015" "REQ-24501-6.4.3.5-016"]
def relNotFwd (cfg : Config) (st : UeSt) (why : NotFwd) : Step :=
  match st.rel with
  | none => (st, [], [])
  | some r =>
    match why with
    | .routing =>
      ({ abortRel st r true with sess := .pduSessionInactive }, [.stop .t3582],
       [.releasePti r.pti, .relAborted] ++ localReleaseOuts st ++ [.register (regAccesses st.info)])
    | .plmnNotAllowed | .unexpected =>
      ({ abortRel st r cfg.releasePtiOnAbort with sess := .pduSessionInactive }, [.stop .t3582],
       (if cfg.releasePtiOnAbort then [.releasePti r.pti] else []) ++ [.relAborted, .localRelease])
    | .serviceArea =>
      if cfg.delayReleaseOnServiceArea then
        ({ abortRel st r cfg.releasePtiOnAbort with
             sess := .pduSessionActive, delayedRel := some r.cause }, [.stop .t3582],
         (if cfg.releasePtiOnAbort then [.releasePti r.pti] else []) ++ [.relAborted, .delayRelease])
      else
        ({ abortRel st r true with sess := .pduSessionInactive }, [.stop .t3582],
         [.releasePti r.pti, .relAborted] ++ localReleaseOuts st ++
           [.registerNext (regAccesses st.info)])

/-- The UE is no longer restricted by service area restrictions: a release delayed for that
reason (clause 6.4.3.5, item e)) is started. -/
@[req "REQ-24501-6.4.3.5-009"]
def resumeDelayedRel (cfg : Config) (st : UeSt) : Step :=
  match st.delayedRel with
  | some cause => startRel cfg { st with delayedRel := none } cause false false
  | none => (st, [], [])

/-- After an inter-system change from S1 mode to N1 mode, the UE initiates the modification
procedure to negotiate the header compression configuration when it has to (IP header
compression for an IP PDU session type, Ethernet header compression for "Ethernet"). -/
@[req "REQ-24501-6.4.2.2-033" "REQ-24501-6.4.2.2-038"]
def afterS1ToN1 (cfg : Config) (st : UeSt) (f : ModFacts) : Step :=
  if headerCompressionMustStart f then
    let ipType := f.pduType == .ipv4 || f.pduType == .ipv6 || f.pduType == .ipv4v6
    startMod cfg st
      { f with ipHcRequested := f.ipHcRequested || (f.ipHcNegotiable && ipType)
               ethHcRequested := f.ethHcRequested || (f.ethHcNegotiable && f.pduType == .ethernet) }
      false
  else (st, [], [])

/-- Collision of the release procedure with the N1 NAS signalling connection release (clause
6.4.3.5, item f)): as for the modification procedure. -/
@[req "REQ-24501-6.4.3.5-011" "REQ-24501-6.4.3.5-012" "REQ-24501-6.4.3.5-013"]
def relN1Release (cfg : Config) (st : UeSt) : Step :=
  match st.rel with
  | some r =>
    if cfg.retxOnN1Release && r.overN1 && !r.lastByExpiry then
      ({ st with rel := some { r with lastByExpiry := false } },
       [.stop .t3582, .start .t3582 (cfg.timers .t3582)], [.sendRel st.info.psi r.pti r.cause true])
    else (st, [], [])
  | none => (st, [], [])

/-! ## The machine -/

/-- The inputs of the UE side machine. -/
inductive Input where
  | startMod (f : ModFacts) (overN1 : Bool)
  | startDeferred
  | startRel (cause : Option Nat) (mandatory overN1 : Bool)
  | rxModReject (pti : Pti) (r : Reject)
  | rxRelReject (pti : Pti)
  /-- `pti = 0`: "No procedure transaction identity assigned". -/
  | rxRelCommand (psi : Nat) (pti : Pti) (acc : Option Access)
  | rxModCommand (psi : Nat)
  | notFwdMod (psi : Nat) (why : NotFwd)
  | notFwdRel (psi : Nat) (why : NotFwd)
  /-- The message was not forwarded due to (S-NSSAI and) DNN based congestion control, with the
  back-off value (clauses 6.4.2.4.2, items b) and c)). -/
  | notFwdCongestion (psi : Nat) (r : Reject)
  | n1Release
  /-- The inter-system change from S1 mode to N1 mode, with the facts of the PDN connection. -/
  | interSystemChangeToN1 (f : ModFacts)
  /-- The UE is no longer restricted by service area restrictions. -/
  | serviceAreaAllowed
  | boEvent (e : BoEvent)
  | dlRqi

/-- Events on the table of back-off timers; the expiry of a timer that blocked a modification of
a PDN connection established in S1 mode re-initiates the modification. -/
def boEvent (cfg : Config) (st : UeSt) (e : BoEvent) : Step :=
  let st1 := { st with table := applyEvent st.table e }
  match e, st1.reinit with
  | .expired en, some (f, o) =>
    if reinitAfterExpiry true en.kind && en.key == en.kind.proj st.info.bo.key then
      let r := startMod cfg { st1 with reinit := none }
        { f with init := { f.init with blocked := false } } o
      (r.1, r.2.1, .reinitMod :: r.2.2)
    else (st1, [], [])
  | _, _ => (st1, [], [])

/-- The release procedure that another procedure asks for (`Out.initiateRelease`) is started
right away. -/
def chain (cfg : Config) (r : Step) : Step :=
  if r.2.2.contains .initiateRelease then
    let s := startRel cfg r.1 none false false
    (s.1, r.2.1 ++ s.2.1, r.2.2.filter (· != .initiateRelease) ++ s.2.2)
  else r

/-- The handler of the machine. -/
def handle (cfg : Config) (_ctx : TCtx UeTimer) (st : UeSt) : TEvent Input UeTimer → Step
  | .expiry .t3581 => modExpiry cfg st
  | .expiry .t3582 => relExpiry cfg st
  | .expiry _ => (st, [], [])
  | .input i =>
    match i with
    | .startMod f o => chain cfg (startMod cfg st f o)
    | .startDeferred => chain cfg (startDeferred cfg st)
    | .startRel c m o => startRel cfg st c m o
    | .rxModReject p r => chain cfg (rxModReject cfg st p r)
    | .rxRelReject p => rxRelReject cfg st p
    | .rxRelCommand psi p a => relCommand cfg st psi p a
    | .rxModCommand psi => modCommandDuringRel st psi
    | .notFwdMod psi w => if psi == st.info.psi then modNotFwd cfg st w else (st, [], [])
    | .notFwdRel psi w => if psi == st.info.psi then relNotFwd cfg st w else (st, [], [])
    | .notFwdCongestion psi r =>
      if psi == st.info.psi then
        modNotFwd cfg { st with table := (onReject st.info.bo r st.table).table } .unexpected
      else (st, [], [])
    | .n1Release =>
      let a := modN1Release cfg st
      let b := relN1Release cfg a.1
      (b.1, a.2.1 ++ b.2.1, a.2.2 ++ b.2.2)
    | .boEvent e => chain cfg (boEvent cfg st e)
    | .dlRqi => (st, [], (rqiAction st).toList)
    | .serviceAreaAllowed => resumeDelayedRel cfg st
    | .interSystemChangeToN1 f => chain cfg (afterS1ToN1 cfg st f)

/-- The UE machine of the UE-requested PDU session modification and release procedures. -/
def machine (cfg : Config) (info : SessInfo) : TimedMachine UeSt Input Out UeTimer where
  init := { info := info }
  handle := handle cfg

end FiveGLean.TS24501.SM.ModRel
