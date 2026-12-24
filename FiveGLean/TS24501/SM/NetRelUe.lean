/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetRelBackoff
import FiveGLean.TS24501.MM.TransportUe
import FiveGLean.TS24501.IE.SmE

/-!
# TS 24.501 clauses 6.3.3.3 and 6.3.3.6: the UE side of the network-requested release

`rxCmd` is the handler of a PDU SESSION RELEASE COMMAND for one PDU session of the UE:

* clause 6.3.3.6: a command for a PDU session in state PDU SESSION INACTIVE is answered by a 5GSM
  STATUS with #43; a command for the release of an access on which an MA PDU session has no
  user-plane resources is processed without error;
* clause 6.3.3.3: the PDU session (single access PDU session, MA PDU session without Access type
  IE, or MA PDU session with resources on only the indicated access) or the user-plane resources
  of one access are released; the PDU SESSION RELEASE COMPLETE is created and transported with the
  PTI of the command; the multicast MBS sessions are left locally; the slice deregistration
  inactivity timer of on-demand S-NSSAIs is started; the T3582 of a UE-requested release is
  stopped and the PTI is retained, so that a retransmitted command is recognised; #39 triggers
  the re-establishment; the back-off timers follow `NetRelBackoff`; the service-level-AA response
  of #29 is forwarded to the upper layers.
-/

namespace FiveGLean.TS24501.SM.NetRel.Ue

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.TS24501.SM.NetRel FiveGLean.Spec
open FiveGLean.TS24501.IE.Sm (SscMode)

/-- Static facts about the PDU session in the UE. -/
structure UeInfo where
  psi : Nat
  ma : Bool := false
  /-- The access of a single access PDU session. -/
  access : Access := .threeGpp
  /-- The accesses with established user-plane resources (an MA PDU session). -/
  up : List Access := []
  hasMbs : Bool := false
  pduType : PduType := .ipv4
  ssc : SscMode := .mode1
  /-- The DNN and S-NSSAI provided at establishment, the mapped S-NSSAI, and the emergency
  flag are in `bo.key`; `mapped` is the mapped S-NSSAI provided at establishment. -/
  mapped : Option Nat := none
  /-- The DNN associated with the PDU session (that of the ESTABLISHMENT ACCEPT); `bo.key.dnn`
  is only the one the UE provided. -/
  dnn : Option Nat := none
  /-- The identification for the back-off timers. -/
  bo : Ctx
  /-- The PDU session is associated with an on-demand S-NSSAI and the UE is configured with a
  slice deregistration inactivity timer for it: the other PDU sessions associated with this
  S-NSSAI (MA flag, accesses with user-plane resources). -/
  onDemandOthers : Option (List (Bool × List Access)) := none
  /-- The accesses over which the UE is registered. -/
  registered : List Access := [.threeGpp]
  deriving Repr

/-- The state of the UE for one PDU session. -/
structure UeSt where
  info : UeInfo
  sess : UeState := .pduSessionActive
  table : Table := []
  auth : List AuthEntry := []
  /-- The PTI of a UE-requested release in progress (T3582 running). -/
  uePti : Option Pti := none
  /-- The PTI values of accepted commands that the UE keeps, to recognise retransmissions. -/
  retained : List Pti := []
  deriving Repr

/-- The choices of the UE that the clause leaves open. -/
structure Config where
  /-- "should re-initiate" after #39 (NOTE 2: user interaction is needed in some cases). -/
  reactivate : Bool := true
  /-- "should ensure that the PTI value is not released immediately". -/
  retainPti : Bool := true
  deriving Repr

/-- The request of the UE-requested PDU session establishment after #39: the PDU session type, the
SSC mode, the DNN of the released session, its S-NSSAI (and the mapped S-NSSAI), and, if the
command has the Alternative S-NSSAI IE, the alternative S-NSSAI with the S-NSSAI to replace. -/
structure ReestReq where
  pduType : PduType
  ssc : SscMode
  dnn : Option Nat
  snssai : Option Nat
  mapped : Option Nat
  alt : Option AltSnssai
  deriving DecidableEq, Repr

inductive Out where
  | sendStatus (psi : Nat) (cause : Nat)
  | sendComplete (psi : Nat) (pti : Pti)
  | releaseSession
  | releaseAccess (a : Access)
  | leaveMbs
  | retainPti (p : Pti)
  /-- Forward the service-level-AA response to the upper layers. -/
  | forwardSlaa (response : Slaa)
  | startSliceTimer (a : Access)
  | reestablish (r : ReestReq)
  deriving DecidableEq, Repr

abbrev Step := UeSt × List (TimerCmd UeTimer) × List Out

/-- What the command releases. -/
inductive Effect where
  | whole
  /-- User-plane resources of one access, the MA PDU session stays on the other access. -/
  | oneAccess (a : Access)
  /-- The access of the Access type IE had no user-plane resources: nothing to release, no error. -/
  | alreadyReleased (a : Access)
  deriving DecidableEq, Repr

/-- The effect of a command on a PDU session. A single access PDU session, an MA PDU session
without Access type IE, or one with user-plane resources on only the indicated access is
released as a whole; with resources on both accesses only the indicated access is released; with
resources on a single other access nothing is released and no error is diagnosed. Cause #46
releases the PDU session. -/
def effectOf (i : UeInfo) (c : Cmd) : Effect :=
  if c.cause == ModRel.Cause.outOfLadnArea || !i.ma then .whole
  else
    match c.accessType with
    | none => .whole
    | some a =>
      if i.up.contains a then
        (if i.up.any (· != a) then .oneAccess a else .whole)
      else if i.up.isEmpty then .whole else .alreadyReleased a

/-- The multicast MBS sessions are left locally when the PDU session is released, or when the
user-plane resources over 3GPP access of an MA PDU session are released, or are considered
released because only the other access had user-plane resources (clause 6.3.3.6). -/
def mbsLeft (i : UeInfo) : Effect → Bool
  | .whole => i.hasMbs
  | .oneAccess a | .alreadyReleased a => i.hasMbs && a == .threeGpp

/-- The accesses for which the slice deregistration inactivity timer of an on-demand S-NSSAI is
started: a single access PDU session released with no other PDU session associated and no
user-plane resources of an MA PDU session (over its access); an MA PDU session released, for each
registered access; the user-plane resources of an MA PDU session released over an access: that
access. "No PDU session associated" concerns the other PDU sessions (see
AMB 24501-SM-NetRel-3). -/
def sliceTimers (i : UeInfo) (e : Effect) : List Access :=
  match i.onDemandOthers with
  | none => []
  | some others =>
    let noSession := others.isEmpty
    let noMaUp (a : Access) := !others.any fun o => o.1 && o.2.contains a
    match e with
    | .whole =>
      if i.ma then i.registered.filter fun a => noSession && noMaUp a
      else if noSession && others.all (fun o => !(o.1 && o.2.contains i.access)) then [i.access]
      else []
    | .oneAccess a | .alreadyReleased a => if noSession && noMaUp a then [a] else []

/-- The request of the UE-requested PDU session establishment after the release (clause
6.3.3.3, #39). -/
@[req "REQ-24501-6.3.3.3-014" "REQ-24501-6.3.3.3-015" "REQ-24501-6.3.3.3-016"
  "REQ-24501-6.3.3.3-017" "REQ-24501-6.3.3.3-018"]
def reestReq (i : UeInfo) (c : Cmd) : ReestReq :=
  { pduType := i.pduType, ssc := i.ssc, dnn := i.dnn, snssai := i.bo.key.snssai
    mapped := i.mapped, alt := c.altSnssai }

/-- The UE handler of a PDU SESSION RELEASE COMMAND (clauses 6.3.3.3 and 6.3.3.6). -/
@[req "REQ-24501-6.3.3.3-011" "REQ-24501-6.3.3.3-012" "REQ-24501-6.3.3.3-001"
  "REQ-24501-6.3.3.3-003"
  "REQ-24501-6.3.3.3-005" "REQ-24501-6.3.3.3-006" "REQ-24501-6.3.3.3-013"]
def rxCmd (cfg : Config) (st : UeSt) (c : Cmd) : Step :=
  if c.psi != st.info.psi then (st, [], [])
  else if st.sess == .pduSessionInactive then
    (st, [], [.sendStatus c.psi ModRel.Cause.invalidPsi])
  else if c.pti != noPti && st.retained.contains c.pti then
    -- a network retransmission of an accepted command (clause 7.3.1)
    (st, [], [.sendComplete c.psi c.pti])
  else
    let e := effectOf st.info c
    let table := onCommand st.info.bo c st.table
    let auth := onAuth st.info.bo c st.auth
    let stopT3582 := (c.pti != noPti && st.uePti == some c.pti) || (e == .whole && st.uePti.isSome)
    let retain := cfg.retainPti && c.pti != noPti
    let st' : UeSt :=
      { st with
        sess := if e == .whole then .pduSessionInactive else .pduSessionActive
        table := table, auth := auth
        uePti := if stopT3582 then none else st.uePti
        retained := if retain then c.pti :: st.retained else st.retained
        info := match e with
          | .oneAccess a => { st.info with up := st.info.up.filter (· != a) }
          | .whole => { st.info with up := [] }
          | .alreadyReleased _ => st.info }
    (st', if stopT3582 then [.stop .t3582] else [],
      (match e with
       | .whole => [.releaseSession]
       | .oneAccess a | .alreadyReleased a => [.releaseAccess a]) ++
      (if mbsLeft st.info e then [.leaveMbs] else []) ++
      (if retain then [.retainPti c.pti] else []) ++
      (if c.cause == ModRel.Cause.authFailed
       then (c.slaa.filter (·.slarFailed)).toList.map .forwardSlaa else []) ++
      (sliceTimers st.info e).map .startSliceTimer ++
      [.sendComplete c.psi c.pti] ++
      (if cfg.reactivate && c.cause == ModRel.Cause.reactivationRequested
       then [.reestablish (reestReq st.info c)] else []))

/-- The NAS transport of the PDU SESSION RELEASE COMPLETE `msg` (clause 5.4.5): the UL NAS
TRANSPORT carries it as N1 SM information together with the PDU session ID of the session. -/
@[req "REQ-24501-6.3.3.3-156"]
def transportRelComplete (e : FiveGLean.TS24501.MM.Transport.UeBuildEnv) (st : UeSt)
    (msg : FiveGLean.Core.Bytes) : Option FiveGLean.TS24501.MM.Transport.UlNasTransport :=
  e.buildN1 msg { psi := some ⟨UInt8.ofNat st.info.psi⟩ }

/-- A command whose PDU session ID is the one of a PDU session in state PDU SESSION INACTIVE:
the 5GSM STATUS, encoded by `status` for the cause #43, is transported in a UL NAS TRANSPORT
with the received PDU session ID. -/
@[req "REQ-24501-6.3.3.6-001"]
def inactiveStatus (e : FiveGLean.TS24501.MM.Transport.UeBuildEnv) (st : UeSt) (c : Cmd)
    (status : Nat → FiveGLean.Core.Bytes) :
    Option FiveGLean.TS24501.MM.Transport.UlNasTransport :=
  if c.psi == st.info.psi && st.sess == .pduSessionInactive then
    e.buildN1 (status ModRel.Cause.invalidPsi) { psi := some ⟨UInt8.ofNat c.psi⟩ }
  else none

/-- The inputs of the UE machine. -/
inductive Input where
  | rxCmd (c : Cmd)
  | boEvent (e : BoEvent)
  deriving Repr

def handle (cfg : Config) (_ctx : TCtx UeTimer) (st : UeSt) : TEvent Input UeTimer → Step
  | .input (.rxCmd c) => rxCmd cfg st c
  | .input (.boEvent e) =>
    let r := event st.table st.auth e
    ({ st with table := r.1, auth := r.2 }, [], [])
  | .expiry _ => (st, [], [])

/-- The UE machine of the network-requested release (the timers are those of the UE-requested
procedures of clause 6.4.3; only T3582 is stopped here). -/
def machine (cfg : Config) (info : UeInfo) : TimedMachine UeSt Input Out UeTimer where
  init := { info := info }
  handle := handle cfg

end FiveGLean.TS24501.SM.NetRel.Ue
