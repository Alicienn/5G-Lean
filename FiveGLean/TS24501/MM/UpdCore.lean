/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegCore

/-!
# TS 24.501 clause 5.5.1.3: registration procedure for mobility and periodic registration update (UE core)

A registered UE sends a REGISTRATION REQUEST of type "mobility registration
updating" or "periodic registration updating", starts T3510 and enters
5GMM-REGISTERED-INITIATED. The procedure ends with a REGISTRATION ACCEPT, a
REGISTRATION REJECT or one of the abnormal cases of clause 5.5.1.3.7. On
failure the registration attempt counter is incremented; below 5 the UE starts
T3511 (and, depending on its TAI and update status, keeps 5U1 or enters
5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE); at 5 it starts T3502.

As for the initial registration (`RegCore`), the content of the REGISTRATION
REQUEST (clause 5.5.1.3.2), the handling of the REGISTRATION ACCEPT (clause
5.5.1.3.4) and the per-cause handling of the REGISTRATION REJECT (clause
5.5.1.3.5) are hooks.

Theorems (`MM/UpdProofs.lean`): the counter never exceeds 5; every request is
sent with T3510 started; T3511 is started only below 5.
-/

namespace FiveGLean.TS24501.MM.Upd

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg (AcceptView RejectOutcome Barring BarringReaction barringReaction)

/-- A registration update request, with the facts of its triggering that the
abnormal cases depend on (clause 5.5.1.3.7). -/
structure Req where
  /-- "periodic registration updating" (otherwise "mobility registration
  updating"). -/
  periodic : Bool := false
  /-- For initiating an emergency PDU session. -/
  emergencyPdu : Bool := false
  /-- To enable the service request procedure for emergency services
  fallback. -/
  esFallback : Bool := false
  /-- Triggered by the cases c, g, n or v of clause 5.5.1.3.2. -/
  forcesAttempting : Bool := false
  /-- After an inter-system change from S1 mode to N1 mode. -/
  afterS1ToN1 : Bool := false
  /-- With the Uplink data status IE or "Follow-on request pending" (case
  m). -/
  followOn : Bool := false
  /-- With "Follow-on request pending" (case n; implies `followOn`). -/
  followOnPending : Bool := false
  /-- The TAI of the current cell is not in the TAI list (trigger a of
  clause 5.5.1.3.2). -/
  taiNotInList : Bool := false
  /-- The access category of the access attempt. -/
  accessCategory : Nat := 0
  /-- The conditions under which T3511 may be stopped on entering
  5GMM-CONNECTED mode or on an inter-system change to S1 mode: no MICO
  indication and no Extended DRX IE, a periodic update or one of the listed
  recoveries, and no other reason of clause 5.5.1.3.2. Computed by the 5GMM
  layer. -/
  t3511Stoppable : Bool := false
  deriving DecidableEq, Repr

/-- Neither for initiating an emergency PDU session nor for an emergency
services fallback. -/
def Req.counted (r : Req) : Bool := !r.emergencyPdu && !r.esFallback

/-! ## Cases a, m and n: T3346, T3447 and T3448 -/

/-- The conditions under which an update may start (cases a, m, n). The
timers are run by the 5GMM layer. -/
structure StartCtx where
  t3346Running : Bool := false
  t3447Running : Bool := false
  t3448Running : Bool := false
  connected : Bool := false
  /-- The UE received a paging. -/
  paged : Bool := false
  /-- A NOTIFICATION over non-3GPP access, connected over non-3GPP access and
  idle over 3GPP access. -/
  notificationNon3gpp : Bool := false
  highPriority : Bool := false
  /-- An emergency PDU session is established or being established. -/
  emergencyPduSession : Bool := false
  /-- The upper layers request an emergency services fallback. -/
  esFallbackRequested : Bool := false
  /-- A CONFIGURATION UPDATE COMMAND as specified in clause 5.4.4.3. -/
  configurationUpdateCommand : Bool := false
  /-- NB-N1 mode, the upper layer requests data of an exceptional event. -/
  exceptionDataRequested : Bool := false
  exceptionDataAllowed : Bool := false
  t3346StartedForExceptionData : Bool := false
  /-- The MUSIM UE needs a new 5G-GUTI (clause 5.5.1.3.2). -/
  musimNewGuti : Bool := false
  /-- Unavailability information due to discontinuous coverage. -/
  unavailabilityReport : Bool := false
  /-- The UE only uses control plane CIoT 5GS optimization and received a
  paging request. -/
  cpCiotOnlyPaged : Bool := false
  deriving DecidableEq, Repr

/-- Case a: while T3346 runs, the update starts only in one of the ten
situations. -/
@[req "REQ-24501-5.5.1.3.7-001" "REQ-24501-5.5.1.3.7-002" "REQ-24501-5.5.1.3.7-003"
  "REQ-24501-5.5.1.3.7-004" "REQ-24501-5.5.1.3.7-005" "REQ-24501-5.5.1.3.7-006"
  "REQ-24501-5.5.1.3.7-007" "REQ-24501-5.5.1.3.7-008" "REQ-24501-5.5.1.3.7-009"
  "REQ-24501-5.5.1.3.7-010" "REQ-24501-5.5.1.3.7-011" "REQ-24501-5.5.1.3.7-012"]
def mayStartWhileT3346 (c : StartCtx) : Bool :=
  c.connected || c.paged || c.notificationNon3gpp || c.highPriority || c.emergencyPduSession
    || c.esFallbackRequested || c.configurationUpdateCommand
    || (c.exceptionDataRequested && c.exceptionDataAllowed && !c.t3346StartedForExceptionData)
    || c.musimNewGuti || c.unavailabilityReport

/-- Case m: while T3447 runs, no update with the Uplink data status IE or
"Follow-on request pending" unless one of the six situations holds. -/
@[req "REQ-24501-5.5.1.3.7-041" "REQ-24501-5.5.1.3.7-042" "REQ-24501-5.5.1.3.7-043"
  "REQ-24501-5.5.1.3.7-044" "REQ-24501-5.5.1.3.7-045" "REQ-24501-5.5.1.3.7-046"
  "REQ-24501-5.5.1.3.7-047"]
def mayStartWhileT3447 (c : StartCtx) : Bool :=
  c.paged || c.highPriority || c.emergencyPduSession || c.esFallbackRequested || c.musimNewGuti
    || (c.exceptionDataRequested && c.exceptionDataAllowed)

/-- Case n: while T3448 runs, the UE in 5GMM-IDLE mode starts no update with
"Follow-on request pending" unless one of the five situations holds. -/
@[req "REQ-24501-5.5.1.3.7-048" "REQ-24501-5.5.1.3.7-049" "REQ-24501-5.5.1.3.7-050"
  "REQ-24501-5.5.1.3.7-051" "REQ-24501-5.5.1.3.7-052" "REQ-24501-5.5.1.3.7-053"]
def mayStartWhileT3448 (c : StartCtx) : Bool :=
  c.highPriority || c.cpCiotOnlyPaged || (c.exceptionDataRequested && c.exceptionDataAllowed)
    || c.emergencyPduSession || c.esFallbackRequested

/-- The timer conditions of cases a, m and n. -/
def mayStart (c : StartCtx) (r : Req) : Bool :=
  (!c.t3346Running || mayStartWhileT3346 c)
    && (!(c.t3447Running && r.followOn) || mayStartWhileT3447 c)
    && (!(c.t3448Running && r.followOnPending && !c.connected) || mayStartWhileT3448 c)

/-- Case a: the upper layers are told that the procedure was not initiated
due to network congestion when it was for an MO MMTEL voice or video call or
MO IMS registration related signalling (access categories 4, 5 and 9). -/
@[req "REQ-24501-5.5.1.3.7-013"]
def congestionNotified (c : StartCtx) (r : Req) : Bool :=
  c.t3346Running && !mayStartWhileT3346 c && (r.accessCategory == 4 || r.accessCategory == 5 || r.accessCategory == 9)

/-! ## Messages, inputs, outputs -/

inductive Ul where
  | request (periodic : Bool) (ies : Bytes)
  | complete
  deriving DecidableEq, Repr

inductive Dl where
  | accept (v : AcceptView) (ies : Bytes)
  | reject (cause : Nat) (ies : Bytes)
  deriving DecidableEq, Repr

/-- The EPS update status handling of TS 24.301 in single-registration mode. -/
inductive EpsAction where
  /-- As for a failed normal or periodic tracking area updating with the
  tracking area attempt counter below 5 and the EPS update status different
  from EU1 UPDATED. -/
  | taFailedBelowFive
  /-- As for a failed tracking area updating with the counter equal to 5 (via
  satellite E-UTRA access if `satellite`, then also the other EMM
  parameters). -/
  | taFailedAtFive (satellite : Bool)
  deriving DecidableEq, Repr

inductive UeIn where
  /-- Start a registration update, with the conditions of cases a, m, n. -/
  | update (r : Req) (c : StartCtx := {})
  /-- Cases b and ba. -/
  | barred (b : Barring) (cat : Nat) (requestSent : Bool)
  | barringAlleviated
  /-- The 5GMM layer updates the start conditions (for instance T3447 or
  T3448 stopped or expired). -/
  | startConditions (c : StartCtx)
  /-- Lower layer failure or release before the ACCEPT or REJECT (e); `d1`
  when the RRC connection could not be established with the conditions of
  case d1 met. -/
  | lowerLayerFailure (d1 : Bool)
  /-- The RRC connection was suspended (e1 without cell change, i with cell
  change). -/
  | rrcSuspended (cellChange : Bool)
  /-- Transmission failure of the REGISTRATION REQUEST (i). -/
  | requestTransmissionFailure
  /-- The current TAI changed; `inList` when the new TAI is in the TAI list
  (f, and j after an ACCEPT). -/
  | taiChanged (inList : Bool)
  /-- Transmission failure of the REGISTRATION COMPLETE (j with `taiChanged`,
  k without). -/
  | completeTransmissionFailure
  /-- A DEREGISTRATION REQUEST from the network (g): its 5GMM cause, if any,
  and whether its access type is the access of the update. -/
  | deregistrationRequest (cause : Option Nat) (sameAccess : Bool)
  /-- UE-initiated de-registration required (l): `immediate` for the removal
  of the USIM, an entry update in the "list of subscriber data" or switch off;
  `sameAccess` when the de-registration is for the access of the update. -/
  | deregistrationRequired (immediate sameAccess : Bool)
  /-- The last running Tsor-cm expired or was stopped (q). -/
  | tsorCmEnded
  /-- Access for localized services in the current SNPN is no longer allowed
  (p, with the conditions met); `plmnSearch` is the UE's choice of state. -/
  | localizedAccessLost (plmnSearch : Bool)
  deriving DecidableEq, Repr

inductive UeOut where
  | releaseLocally
  /-- Perform the UE-initiated de-registration with this 5GS mobile
  identity (case l). -/
  | deregister (identity : Bytes)
  /-- Both the de-registration and the update progress (l, other access). -/
  | deregisterOtherAccess
  /-- Initiate the UE-initiated de-registration now that the update has
  completed (cases l and q). -/
  | deregisterAfterUpdate
  /-- Case g: the de-registration procedure progresses (the update is
  aborted), or is aborted (the update progresses). -/
  | progressDeregistration
  | abortDeregistration
  | updated
  | rejected (cause : Nat)
  /-- The upper layers are told that the emergency services fallback failed
  (case c). -/
  | esFallbackFailed
  /-- The upper layers are told that the procedure was not initiated due to
  network congestion (case a). -/
  | notInitiatedCongestion
  /-- T3511 may be stopped on entering 5GMM-CONNECTED mode or at an
  inter-system change from N1 mode to S1 mode. -/
  | t3511MayBeStopped
  /-- The EPS update status handling of TS 24.301. -/
  | eps (a : EpsAction)
  | selectEutran
  /-- The UE may select NG-RAN over non-satellite cells or E-UTRAN. -/
  | maySelectNgRanOrEutran
  | disableN1
  | disableSatelliteNgRan
  /-- It is up to the UE implementation how to re-run the procedure (j with
  the TAI still in the list, k). -/
  | rerunByImplementation
  deriving DecidableEq, Repr

/-- The UE's procedure state. -/
structure UpdUe where
  attempts : Nat := 0
  /-- The UE implementation specific attempt counter for lower layer
  failure (case d1). -/
  llf : Nat := 0
  ongoing : Option Req := none
  waitingBarring : Option Req := none
  retry : Option Req := none
  t3502 : Option Nat := none
  before : UeState := .registered .normalService
  identity : Bytes := []
  startCtx : StartCtx := {}
  /-- The current TAI is in the TAI list. -/
  taiInList : Bool := true
  /-- The REGISTRATION COMPLETE of this request was sent (cases j, k). -/
  completeSent : Option Req := none
  /-- A UE-initiated de-registration waits for the completion of the update
  (cases l and q). -/
  pendingDeregistration : Bool := false
  /-- An update not started because of T3346, T3447 or T3448 (cases a, m,
  n): started, if still needed, when the start conditions allow it. -/
  blocked : Option Req := none
  deriving DecidableEq, Repr

/-- The parts of clauses 5.5.1.3.2, 5.5.1.3.4 and 5.5.1.3.5 given by other
modules. -/
structure Hooks where
  request : UeMm → Req → Bytes × UeMm × List (TimerCmd UeTimer)
  accept : UeMm → AcceptView → Bytes → UeMm
  reject : UeMm → Nat → Bytes → UeMm × RejectOutcome
  identity : Bytes → Bytes := id

structure Config where
  hooks : Hooks
  timers : TimerConfig UeTimer
  access : Access
  /-- Single-registration mode. -/
  singleRegistration : Bool := false
  /-- The procedure runs via satellite NG-RAN access. -/
  satellite : Bool := false
  samePlmnBothAccesses : Bool := false
  maxMinRetry : Nat := 0
  minRetryTimer : Nat := 0
  maxRetryTimer : Nat := 0
  /-- Whether the update is still needed when it would be restarted. -/
  stillRequired : UeMm → Req → Bool := fun _ _ => true
  /-- The current TAI is in a non-allowed area (clause 5.3.5.2): the UE then
  enters 5GMM-REGISTERED.NON-ALLOWED-SERVICE instead of NORMAL-SERVICE. -/
  nonAllowedArea : UeMm → Bool := fun _ => false
  /-- The UE's choices at the fifth failure: enter PLMN-SEARCH, disable N1
  mode or the satellite NG-RAN capability. -/
  plmnSearchAtFive : Bool := false
  disableN1AtFive : Bool := false
  disableSatAtFive : Bool := false

def state (cfg : Config) (u : UeMm) : UeState := (u.acc cfg.access).state

def setState (cfg : Config) (u : UeMm) (s : UeState) : UeMm :=
  u.modAcc cfg.access fun d => { d with state := s }

def setStatus (cfg : Config) (u : UeMm) (st : UpdateStatus) : UeMm :=
  u.modAcc cfg.access fun d => { d with updateStatus := st }

/-- Send the REGISTRATION REQUEST: start T3510, stop T3502 and T3511, enter
5GMM-REGISTERED-INITIATED (clause 5.5.1.3.2). -/
@[req "REQ-24501-5.5.1.3.2-033" "REQ-24501-5.5.1.3.2-034" "REQ-24501-5.5.1.3.2-035"]
def send (cfg : Config) (u : UeMm) (r : UpdUe) (q : Req) :
    (UeMm × UpdUe) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  let x := cfg.hooks.request u q
  let bf := if r.ongoing.isSome then r.before else state cfg u
  ((setState cfg x.2.1 .registeredInitiated, { r with ongoing := some q, retry := none, completeSent := none, before := bf, identity := cfg.hooks.identity x.1 }),
    [.stop .t3502, .stop .t3511, .start .t3510 (cfg.timers .t3510)] ++ x.2.2, [.inl (.request q.periodic x.1)])

/-- Abort and re-initiate immediately with the 5GS update status set to 5U2
NOT UPDATED (cases e1, f, i, j). -/
def resend (cfg : Config) (u : UeMm) (r : UpdUe) (q : Req) :
    (UeMm × UpdUe) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  let x := send cfg (setStatus cfg u .notUpdated) r q
  (x.1, .stop .t3510 :: x.2.1, x.2.2)

/-- The common handling of the cases c, d, d1 and e (clause 5.5.1.3.7). `bump`
is false for case d1, which manages the counter; `t3511` and `t3502` override
the timer values (case d1). -/
@[req "REQ-24501-5.5.1.3.7-057" "REQ-24501-5.5.1.3.7-058" "REQ-24501-5.5.1.3.7-059"
  "REQ-24501-5.5.1.3.7-060" "REQ-24501-5.5.1.3.7-061" "REQ-24501-5.5.1.3.7-062"
  "REQ-24501-5.5.1.3.7-063" "REQ-24501-5.5.1.3.7-064" "REQ-24501-5.5.1.3.7-065"
  "REQ-24501-5.5.1.3.7-066" "REQ-24501-5.5.1.3.7-067" "REQ-24501-5.5.1.3.7-068"
  "REQ-24501-5.5.1.3.7-069" "REQ-24501-5.5.1.3.7-070" "REQ-24501-5.5.1.3.7-071"
  "REQ-24501-5.5.1.3.7-072" "REQ-24501-5.5.1.3.7-073" "REQ-24501-5.5.1.3.7-074"
  "REQ-24501-5.5.1.3.7-075"]
def fail (cfg : Config) (u : UeMm) (r : UpdUe) (q : Req) (bump : Bool) (t3511 t3502 : Option Nat) :
    (UeMm × UpdUe) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  let n := if bump && q.counted && r.attempts < 5 then r.attempts + 1 else r.attempts
  let r1 : UpdUe := { r with attempts := n, ongoing := none, retry := some q }
  let eps3gpp := cfg.singleRegistration && cfg.access == .threeGpp
  if n < 5 then
    let start : TimerCmd UeTimer := .start .t3511 (t3511.getD (cfg.timers .t3511))
    let epsOut : List (Ul ⊕ UeOut) := if eps3gpp then [.inr (.eps .taFailedBelowFive)] else []
    let status := (u.acc cfg.access).updateStatus
    if !r.taiInList || status != .updated || q.forcesAttempting || q.afterS1ToN1 then
      let u1 := setState cfg (setStatus cfg u .notUpdated) (.registered .attemptingRegistrationUpdate)
      ((u1, r1), [.stop .t3510, start], epsOut)
    else
      let sub : RegSub := if cfg.nonAllowedArea u then .nonAllowedService else .normalService
      let mayStop : List (Ul ⊕ UeOut) := if q.t3511Stoppable then [.inr .t3511MayBeStopped] else []
      ((setState cfg u (.registered sub), r1), [.stop .t3510, start], epsOut ++ mayStop)
  else
    let u1 := setStatus cfg u .notUpdated
    let u2 := if cfg.samePlmnBothAccesses then u1 else { u1 with ePlmns := [], eSnpns := [] }
    let st : UeState := .registered (if cfg.plmnSearchAtFive then .plmnSearch else .attemptingRegistrationUpdate)
    let u3 := setState cfg u2 st
    let fifth : List (Ul ⊕ UeOut) :=
      if !(cfg.singleRegistration && cfg.access == .threeGpp) then []
      else if cfg.satellite then
        [.inr (.eps (.taFailedAtFive true)), .inr .maySelectNgRanOrEutran] ++ (if cfg.disableSatAtFive then [.inr .disableSatelliteNgRan] else [])
      else
        [.inr (.eps (.taFailedAtFive false))] ++ (if cfg.plmnSearchAtFive then [] else [.inr .selectEutran])
          ++ (if cfg.disableN1AtFive then [.inr .disableN1] else [])
    let v := t3502.getD (r.t3502.getD (cfg.timers .t3502))
    if v = 0 then
      -- T3502 value zero: act as on its expiry.
      if cfg.stillRequired u3 q && mayStart r.startCtx q then
        let x := send cfg u3 { r1 with attempts := 0 } q
        (x.1, .stop .t3510 :: x.2.1, fifth ++ x.2.2)
      else ((u3, { r1 with attempts := 0 }), [.stop .t3510], fifth)
    else
      ((u3, r1), [.stop .t3510, .start .t3502 v], fifth)

/-- A restart (T3511 or T3502 expiry, barring alleviated) happens only if the
update is still needed and the conditions of cases a, m and n allow it. -/
def restartAllowed (cfg : Config) (s : UeMm × UpdUe) (q : Req) : Bool :=
  cfg.stillRequired s.1 q && mayStart s.2.startCtx q

/-- The causes of a DEREGISTRATION REQUEST for which the update progresses
(case g). -/
def progressCauses : List Nat := [11, 12, 13, 15, 36, 62, 74, 75, 78]

/-- The UE handler. -/
@[req "REQ-24501-5.5.1.3.7-014" "REQ-24501-5.5.1.3.7-015" "REQ-24501-5.5.1.3.7-016"
  "REQ-24501-5.5.1.3.7-017" "REQ-24501-5.5.1.3.7-018" "REQ-24501-5.5.1.3.7-019"
  "REQ-24501-5.5.1.3.7-020" "REQ-24501-5.5.1.3.7-021" "REQ-24501-5.5.1.3.7-022"
  "REQ-24501-5.5.1.3.7-023" "REQ-24501-5.5.1.3.7-024" "REQ-24501-5.5.1.3.7-025"
  "REQ-24501-5.5.1.3.7-026" "REQ-24501-5.5.1.3.7-027" "REQ-24501-5.5.1.3.7-028"
  "REQ-24501-5.5.1.3.7-029" "REQ-24501-5.5.1.3.7-030" "REQ-24501-5.5.1.3.7-031"
  "REQ-24501-5.5.1.3.7-032" "REQ-24501-5.5.1.3.7-033" "REQ-24501-5.5.1.3.7-034"
  "REQ-24501-5.5.1.3.7-035" "REQ-24501-5.5.1.3.7-036" "REQ-24501-5.5.1.3.7-037"
  "REQ-24501-5.5.1.3.7-038" "REQ-24501-5.5.1.3.7-039" "REQ-24501-5.5.1.3.7-040"
  "REQ-24501-5.5.1.3.7-055" "REQ-24501-5.5.1.3.7-056"]
def ueHandle (cfg : Config) (_ : TCtx UeTimer) (s : UeMm × UpdUe) :
    TEvent (Dl ⊕ UeIn) UeTimer → (UeMm × UpdUe) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut)
  | .input (.inr (.update q c)) =>
    let s1 := (s.1, { s.2 with startCtx := c, taiInList := s.2.taiInList && !q.taiNotInList })
    if s.2.ongoing.isNone && s.2.waitingBarring.isNone && mayStart c q
        && ((state cfg s.1).mayInitiate cfg.access false (if q.periodic then .periodicRegistration else .mobilityRegistration)) then
      send cfg s1.1 { s1.2 with blocked := none } q
    else
      let s2 := if s.2.ongoing.isNone && !mayStart c q then (s1.1, { s1.2 with blocked := some q }) else s1
      (s2, [], if congestionNotified c q then [.inr .notInitiatedCongestion] else [])
  | .input (.inr (.startConditions c)) =>
    let s1 := (s.1, { s.2 with startCtx := c })
    match s.2.blocked, s.2.ongoing with
    | some q, none =>
      if restartAllowed cfg s1 q then send cfg s1.1 { s1.2 with blocked := none } q else (s1, [], [])
    | _, _ => (s1, [], [])
  | .input (.inr (.barred b cat sent)) =>
    match s.2.ongoing with
    | some q =>
      match barringReaction b cat sent with
      | .asCaseB => ((setState cfg s.1 s.2.before, { s.2 with ongoing := none, waitingBarring := some q }), [.stop .t3510], [])
      | .asCaseEAndRestart =>
        let x := fail cfg s.1 s.2 q true none none
        ((x.1.1, { x.1.2 with waitingBarring := some q }), x.2.1, x.2.2)
      | .none => (s, [], [])
    | none => (s, [], [])
  | .input (.inr .barringAlleviated) =>
    match s.2.waitingBarring with
    | some q => if restartAllowed cfg s q then send cfg s.1 { s.2 with waitingBarring := none } q else ((s.1, { s.2 with waitingBarring := none }), [], [])
    | none => (s, [], [])
  | .input (.inr (.lowerLayerFailure d1)) =>
    match s.2.ongoing with
    | some q =>
      if d1 && q.counted then
        if s.2.llf + 1 < cfg.maxMinRetry then
          fail cfg s.1 { s.2 with llf := s.2.llf + 1 } q false (some cfg.minRetryTimer) none
        else fail cfg s.1 { s.2 with llf := s.2.llf + 1, attempts := 5 } q false none (some cfg.maxRetryTimer)
      else fail cfg s.1 s.2 q true none none
    | none => (s, [], [])
  | .input (.inr (.rrcSuspended _)) =>
    match s.2.ongoing with
    | some q => resend cfg s.1 s.2 q
    | none => (s, [], [])
  | .input (.inr .requestTransmissionFailure) =>
    match s.2.ongoing with
    | some q => resend cfg s.1 s.2 q
    | none => (s, [], [])
  | .input (.inr (.taiChanged inList)) =>
    let s1 := (s.1, { s.2 with taiInList := inList })
    match s.2.ongoing with
    | some q => resend cfg s1.1 s1.2 q
    | none => (s1, [], [])
  | .input (.inr .completeTransmissionFailure) =>
    match s.2.completeSent with
    | some q =>
      if s.2.taiInList then (s, [], [.inr .rerunByImplementation])
      else resend cfg s.1 { s.2 with completeSent := none } q
    | none => (s, [], [])
  | .input (.inr (.deregistrationRequest cause sameAccess)) =>
    match s.2.ongoing with
    | some _ =>
      if !sameAccess then (s, [], [.inr .progressDeregistration])
      else if cause.any (· ∈ progressCauses) then (s, [], [.inr .abortDeregistration])
      else ((s.1, { s.2 with ongoing := none }), [.stop .t3510], [.inr .progressDeregistration])
    | none => (s, [], [])
  | .input (.inr (.deregistrationRequired immediate sameAccess)) =>
    match s.2.ongoing with
    | some _ =>
      if immediate then
        if sameAccess then ((s.1, { s.2 with ongoing := none }), [.stop .t3510], [.inr (.deregister s.2.identity)])
        else (s, [], [.inr .deregisterOtherAccess])
      else ((s.1, { s.2 with pendingDeregistration := true }), [], [])
    | none => (s, [], [])
  | .input (.inr .tsorCmEnded) =>
    match s.2.ongoing with
    | some _ => ((s.1, { s.2 with pendingDeregistration := true }), [], [])
    | none => (s, [], [])
  | .input (.inr (.localizedAccessLost plmnSearch)) =>
    match s.2.ongoing with
    | some q =>
      if q.emergencyPdu then (s, [], [])
      else
        let st : UeState := .registered (if plmnSearch then .plmnSearch else .limitedService)
        ((setState cfg s.1 st, { s.2 with attempts := 0, ongoing := none, retry := none }), [.stop .t3510], [.inr .releaseLocally])
    | none => (s, [], [])
  | .expiry .t3510 =>
    match s.2.ongoing with
    | some q =>
      if q.esFallback then
        ((setState cfg s.1 s.2.before, { s.2 with ongoing := none }), [.stop .t3510], [.inr .releaseLocally, .inr .esFallbackFailed])
      else
        let x := fail cfg s.1 s.2 q true none none
        (x.1, x.2.1, .inr .releaseLocally :: x.2.2)
    | none => (s, [], [])
  | .expiry .t3511 =>
    match s.2.retry, s.2.ongoing with
    | some q, none => if restartAllowed cfg s q then send cfg s.1 s.2 q else (s, [], [])
    | _, _ => (s, [], [])
  | .expiry .t3502 =>
    match s.2.retry, s.2.ongoing with
    | some q, none => if restartAllowed cfg s q then send cfg s.1 { s.2 with attempts := 0 } q else ((s.1, { s.2 with attempts := 0 }), [], [])
    | _, _ => (s, [], [])
  | .expiry _ => (s, [], [])
  | .input (.inl (.accept v ies)) =>
    match s.2.ongoing with
    | some q =>
      let u := cfg.hooks.accept s.1 v ies
      let st : UeState := match (u.acc cfg.access).state with
        | .registered sub => .registered sub
        | _ => .registered .normalService
      let u' := u.modAcc cfg.access fun d => { d with state := st, updateStatus := .updated }
      let dereg : List (Ul ⊕ UeOut) := if s.2.pendingDeregistration then [.inr .deregisterAfterUpdate] else []
      ((u', { s.2 with attempts := 0, llf := 0, ongoing := none, retry := none, pendingDeregistration := false, taiInList := true, completeSent := (if v.needsComplete then some q else none), t3502 := v.t3502.orElse fun _ => s.2.t3502 }),
        [.stop .t3510], (if v.needsComplete then [.inl .complete] else []) ++ [.inr .updated] ++ dereg)
    | none => (s, [], [])
  | .input (.inl (.reject cause ies)) =>
    match s.2.ongoing with
    | some q =>
      match cfg.hooks.reject s.1 cause ies with
      | (_, .discarded) => (s, [], [])
      | (u, .handled) =>
        -- A cause handling that leaves the state unchanged only aborts the
        -- procedure: the UE returns to its state before the procedure.
        let u1 := if state cfg u = .registeredInitiated then setState cfg u s.2.before else u
        ((u1, { s.2 with attempts := 0, llf := 0, ongoing := none, retry := none }), [.stop .t3510], [.inr (.rejected cause)])
      | (u, .abnormal toMax) =>
        let r := if toMax then { s.2 with attempts := 5 } else s.2
        let x := fail cfg u r q (!toMax) none none
        (x.1, x.2.1, .inr (.rejected cause) :: x.2.2)
    | none => (s, [], [])

/-- The UE. -/
def ue (cfg : Config) (u0 : UeMm) : TimedMachine (UeMm × UpdUe) (Dl ⊕ UeIn) (Ul ⊕ UeOut) UeTimer :=
  { init := (u0, {}), handle := ueHandle cfg }

end FiveGLean.TS24501.MM.Upd
