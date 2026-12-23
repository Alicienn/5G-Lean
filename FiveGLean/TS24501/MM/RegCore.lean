/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.State
import FiveGLean.TS24501.MM.Timers
import FiveGLean.Core.Compose

/-!
# TS 24.501 clause 5.5.1.2: registration procedure for initial registration (UE core)

The UE sends a REGISTRATION REQUEST, starts T3510 and enters
5GMM-REGISTERED-INITIATED. The procedure ends with a REGISTRATION ACCEPT, a
REGISTRATION REJECT, or one of the abnormal cases of clause 5.5.1.2.7. On
T3510 expiry, lower layer failure, release, or a reject treated as abnormal,
the registration attempt counter is incremented; below 5 the UE retries when
T3511 expires; at 5 it starts T3502 instead and deletes its registration data.

This module is the procedure's control skeleton. The content of the
REGISTRATION REQUEST (clause 5.5.1.2.2), the handling of the REGISTRATION
ACCEPT (clause 5.5.1.2.4) and the handling of each 5GMM cause of the
REGISTRATION REJECT (clause 5.5.1.2.5) are parameters (`Hooks`), given by
`MM/RegRequest.lean`, `MM/RegAccept.lean` and `MM/RegReject.lean`.

Theorems (`MM/RegProofs.lean`): the registration attempt counter never exceeds
5; every REGISTRATION REQUEST is sent with T3510 started and the UE in
5GMM-REGISTERED-INITIATED; T3510 expiry always ends the attempt; T3511 is never
started once the counter has reached 5. With `Core.Timer`, this gives the
termination of the procedure: each attempt ends within T3510, and at most five
attempts are made before T3502.
-/

namespace FiveGLean.TS24501.MM.Reg

open FiveGLean.Core FiveGLean.TS24501.Security

/-- The registration types of an initial registration (clause 5.5.1.2.1). -/
inductive Kind where
  | initial
  | emergency
  | snpnOnboarding
  | disasterRoaming
  /-- An initial registration (5GS registration type "initial registration")
  for initiating an emergency PDU session, at the request of the upper layers;
  `existing` when the PDU session is requested with request type "existing
  emergency PDU session" (clause 5.5.1.2.7, cases a, c, d and d1). -/
  | emergencyPdu (existing : Bool)
  deriving DecidableEq, Repr

/-- The values of the 5GS registration type IE for an initial registration. -/
inductive RegistrationTypeValue where
  | initialRegistration
  | emergencyRegistration
  | snpnOnboardingRegistration
  | disasterRoamingInitialRegistration
  deriving DecidableEq, Repr

/-- The 5GS registration type indicated for each kind of initial registration
(clause 5.5.1.2.1); a registration for initiating an emergency PDU session is an
"initial registration". -/
@[req "REQ-24501-5.5.1.2.1-001" "REQ-24501-5.5.1.2.1-002" "REQ-24501-5.5.1.2.1-003"
  "REQ-24501-5.5.1.2.1-004"]
def Kind.registrationType : Kind → RegistrationTypeValue
  | .initial | .emergencyPdu _ => .initialRegistration
  | .emergency => .emergencyRegistration
  | .snpnOnboarding => .snpnOnboardingRegistration
  | .disasterRoaming => .disasterRoamingInitialRegistration

/-- The registration is for emergency services or for an emergency PDU
session. -/
def Kind.emergencyLike : Kind → Bool
  | .emergency | .emergencyPdu _ => true
  | _ => false

/-- The registration is for emergency services or for an emergency PDU session
with request type "existing emergency PDU session" (cases c and d). -/
def Kind.emergencyOrExisting : Kind → Bool
  | .emergency | .emergencyPdu true => true
  | _ => false

/-- What the REGISTRATION ACCEPT says that the core needs; the full handling
is the `accept` hook. -/
structure AcceptView where
  /-- The T3502 value indicated by the network, in ticks, if any. -/
  t3502 : Option Nat
  /-- The message requires a REGISTRATION COMPLETE. -/
  needsComplete : Bool
  deriving DecidableEq, Repr

/-- How a REGISTRATION REJECT cause is handled (clause 5.5.1.2.5): either
completely by the cause handler (the procedure ends, the cause handler sets
the state), or as an abnormal case d of clause 5.5.1.2.7, possibly setting the
registration attempt counter to 5 first. -/
inductive RejectOutcome where
  /-- The message is discarded: the attempt goes on (for instance a cause
  that requires integrity protection received without it). -/
  | discarded
  | handled
  | abnormal (setAttemptsToMax : Bool)
  deriving DecidableEq, Repr

/-- Abstract messages of the procedure (the J4-a message layer provides the
wire formats). The request carries the registration type; its IEs are built by
the `request` hook. -/
inductive Ul where
  | request (k : Kind) (ies : Bytes)
  | complete
  deriving DecidableEq, Repr

inductive Dl where
  | accept (v : AcceptView) (ies : Bytes)
  | reject (cause : Nat) (ies : Bytes)
  deriving DecidableEq, Repr

/-! ## Case a: T3346 and T3447 are running -/

/-- The conditions under which an initial registration may start (clause
5.5.1.2.7, cases a and l). T3346 and T3447 are run by the 5GMM layer (they are
shared with the other procedures), so whether they run is part of the request. -/
structure StartCtx where
  t3346Running : Bool := false
  t3447Running : Bool := false
  /-- The request would carry "Follow-on request pending". -/
  followOn : Bool := false
  /-- UE configured for high priority access in the selected PLMN or SNPN. -/
  highPriority : Bool := false
  /-- A DEREGISTRATION REQUEST with "re-registration required" was received. -/
  reRegistrationRequired : Bool := false
  /-- NB-N1 mode, the upper layer requests data of an exceptional event. -/
  exceptionDataRequested : Bool := false
  exceptionDataAllowed : Bool := false
  /-- T3346 was started when the N1 NAS signalling connection was established
  with RRC establishment cause "mo-ExceptionData". -/
  t3346StartedForExceptionData : Bool := false
  deriving DecidableEq, Repr

/-- While T3346 is running the UE does not start the registration procedure for
initial registration unless one of the five conditions holds. -/
@[req "REQ-24501-5.5.1.2.7-001" "REQ-24501-5.5.1.2.7-002" "REQ-24501-5.5.1.2.7-003"
  "REQ-24501-5.5.1.2.7-004" "REQ-24501-5.5.1.2.7-005" "REQ-24501-5.5.1.2.7-006"
  "REQ-24501-5.5.1.2.7-007"]
def mayStartWhileT3346 (c : StartCtx) (k : Kind) : Bool :=
  c.highPriority || k == .emergency || c.reRegistrationRequired
    || (c.exceptionDataRequested && c.exceptionDataAllowed && !c.t3346StartedForExceptionData)
    || (match k with | .emergencyPdu _ => true | _ => false)

/-- While T3447 is running the UE does not start the registration procedure for
initial registration with "Follow-on request pending" unless one of the three
conditions holds. -/
@[req "REQ-24501-5.5.1.2.7-030" "REQ-24501-5.5.1.2.7-031" "REQ-24501-5.5.1.2.7-032"
  "REQ-24501-5.5.1.2.7-033"]
def mayStartFollowOnWhileT3447 (c : StartCtx) (k : Kind) : Bool :=
  c.highPriority || k == .emergency || (c.exceptionDataRequested && c.exceptionDataAllowed)

/-- The timer conditions of cases a and l. -/
def mayStart (c : StartCtx) (k : Kind) : Bool :=
  (!c.t3346Running || mayStartWhileT3346 c k) && (!(c.t3447Running && c.followOn) || mayStartFollowOnWhileT3447 c k)

/-! ## Cases b and ba: access barring -/

/-- The barring indication of the lower layers. -/
inductive Barring where
  /-- Barred for the access category of the attempt (case b). -/
  | category
  /-- Applicable to all access categories except 0 and 2 (case ba 1). -/
  | allExcept0And2
  /-- Applicable to all access categories except 0 (case ba 2). -/
  | allExcept0
  deriving DecidableEq, Repr

/-- The barring applies to the access attempt of the given access category. -/
def Barring.applies : Barring → Nat → Bool
  | .category, _ => true
  | .allExcept0And2, cat => cat != 0 && cat != 2
  | .allExcept0, cat => cat != 0

/-- How the UE proceeds on a barring indication. -/
inductive BarringReaction where
  /-- Do not start the registration; start it, if still needed, when the barring
  is alleviated for the access category (case b). -/
  | asCaseB
  /-- Proceed as for case e (abort, count the attempt) and additionally start
  the registration when the barring is alleviated (case ba, request sent). -/
  | asCaseEAndRestart
  /-- The indication does not apply to this attempt. -/
  | none
  deriving DecidableEq, Repr

/-- The reaction to a barring indication: for the ba indications, if the
REGISTRATION REQUEST has not been sent as for case b, otherwise as for case e and,
additionally, started again when the barring is alleviated. -/
@[req "REQ-24501-5.5.1.2.7-010" "REQ-24501-5.5.1.2.7-011"]
def barringReaction (b : Barring) (cat : Nat) (requestSent : Bool) : BarringReaction :=
  if !b.applies cat then .none
  else match b with
    | .category => .asCaseB
    | _ => if requestSent then .asCaseEAndRestart else .asCaseB

/-! ## The fifth failure in single-registration mode -/

/-- Actions after the fifth failed attempt in single-registration mode. -/
inductive FifthAction where
  /-- Handle the EMM parameters as for an EPS attach that fails with the attach
  attempt counter equal to 5 (via satellite E-UTRA access if `satellite`). -/
  | emmAttachFailedAtFive (satellite : Bool)
  | selectEutran
  | maySelectNgRanOrEutran
  | disableN1
  | disableSatelliteNgRan
  deriving DecidableEq, Repr

/-- The additional actions of the UE when the registration attempt counter is
5 in single-registration mode: over non-satellite NG-RAN, handle the EMM
parameters, select E-UTRAN and optionally disable N1 mode (`disableN1`, the
UE's choice); over satellite NG-RAN, handle the EMM parameters as for satellite
E-UTRA access, optionally select NG-RAN over non-satellite cells or E-UTRAN,
and optionally disable satellite NG-RAN capability (`disableSat`). -/
@[req "REQ-24501-5.5.1.2.7-043" "REQ-24501-5.5.1.2.7-044" "REQ-24501-5.5.1.2.7-045"
  "REQ-24501-5.5.1.2.7-046" "REQ-24501-5.5.1.2.7-047" "REQ-24501-5.5.1.2.7-048"]
def fifthFailure (singleRegistration satellite disableN1 disableSat : Bool) : List FifthAction :=
  if !singleRegistration then []
  else if satellite then
    [.emmAttachFailedAtFive true, .maySelectNgRanOrEutran] ++ (if disableSat then [.disableSatelliteNgRan] else [])
  else
    [.emmAttachFailedAtFive false, .selectEutran] ++ (if disableN1 then [.disableN1] else [])

/-- Inputs from the upper layers, the 5GMM layer and the lower layers. -/
inductive UeIn where
  /-- Register (initial registration of the given type), with the conditions
  of cases a and l. -/
  | register (k : Kind) (c : StartCtx := {})
  /-- The lower layers indicate that the access attempt is barred (cases b
  and ba): the barring, the access category of the attempt and whether the
  REGISTRATION REQUEST has been sent; or that barring is alleviated. -/
  | barred (b : Barring) (cat : Nat) (requestSent : Bool)
  | barringAlleviated
  /-- The 5GMM layer updates the start conditions (T3346, T3447 started or
  stopped). -/
  | startConditions (c : StartCtx)
  /-- Lower layer failure or release of the NAS signalling connection before
  the ACCEPT or REJECT (e); `d1` for a failure to establish the
  RRC connection with the conditions of case d1 met. -/
  | lowerLayerFailure (d1 : Bool)
  /-- Transmission failure of the REGISTRATION REQUEST (k). -/
  | requestTransmissionFailure
  /-- The current TAI changed before the procedure completed (h). -/
  | taiChanged
  /-- UE initiated de-registration required (f). -/
  | deregistrationRequired
  deriving DecidableEq, Repr

/-- Outputs to the 5GMM layer and lower layers. -/
inductive UeOut where
  | releaseLocally
  /-- Perform the UE-initiated de-registration with the identity of the
  aborted request (f): the 5GS mobile identity used in its REGISTRATION
  REQUEST. -/
  | deregister (identity : Bytes)
  /-- The procedure ended (accepted, or rejected and handled). -/
  | registered
  | rejected (cause : Nat)
  /-- Optional PLMN, SNPN or disaster selection after the fifth failure. -/
  | mayReselect
  /-- Single-registration mode, fifth failure (EMM handling, RAT
  selection, optional disabling of capabilities). -/
  | fifth (a : FifthAction)
  deriving DecidableEq, Repr

/-- The UE's procedure state. -/
structure RegUe where
  /-- The registration attempt counter. -/
  attempts : Nat
  /-- The UE implementation specific attempt counter for lower layer failure
  (case d1). -/
  llf : Nat
  /-- The registration in progress, if any. -/
  ongoing : Option Kind
  /-- A registration waits for the barring to be alleviated (b). -/
  waitingBarring : Option Kind
  /-- The kind to retry on T3511 or T3502 expiry. -/
  retry : Option Kind
  /-- The T3502 value indicated by the network, if any. -/
  t3502 : Option Nat
  /-- The 5GMM state before the procedure was started (restored when the
  request could not be sent, case b). -/
  before : UeState := .deregistered .normalService
  /-- The 5GS mobile identity of the last REGISTRATION REQUEST sent (case f). -/
  identity : Bytes := []
  /-- The latest start conditions (cases a and l), checked again when the
  procedure is restarted on T3511 or T3502 expiry or barring alleviation. -/
  startCtx : StartCtx := {}
  deriving DecidableEq, Repr

/-- The initial procedure state. -/
def RegUe.init : RegUe := { attempts := 0, llf := 0, ongoing := none, waitingBarring := none, retry := none, t3502 := none }

/-- The parts of clauses 5.5.1.2.2, 5.5.1.2.4 and 5.5.1.2.5 given by other
modules. -/
structure Hooks where
  /-- The IEs of the REGISTRATION REQUEST (clause 5.5.1.2.2), the UE context
  after building it (for instance the stored SUCI) and the timer commands of
  the initiation (for instance the start of T3519). -/
  request : UeMm → Kind → Bytes × UeMm × List (TimerCmd UeTimer)
  /-- The UE's handling of the REGISTRATION ACCEPT (clause 5.5.1.2.4). -/
  accept : UeMm → AcceptView → Bytes → UeMm
  /-- The UE's handling of a REGISTRATION REJECT cause (clause 5.5.1.2.5). -/
  reject : UeMm → Nat → Bytes → UeMm × RejectOutcome
  /-- The 5GS mobile identity IE of the REGISTRATION REQUEST IEs (the
  identity of the de-registration of case f). -/
  identity : Bytes → Bytes := id

/-- Model parameters. -/
structure Config where
  hooks : Hooks
  timers : TimerConfig UeTimer
  access : Access
  /-- The registration is over NG-RAN in single-registration mode (fifth
  failure: EMM handling and RAT selection, clause 5.5.1.2.7). -/
  singleRegistrationNgRan : Bool
  /-- The registration is via satellite NG-RAN access. -/
  satellite : Bool := false
  /-- The UE's choices at the fifth failure in single-registration mode:
  disable the N1 mode capability (non-satellite) or the satellite NG-RAN
  capability (satellite). -/
  disableN1AtFifth : Bool := false
  disableSatAtFifth : Bool := false
  /-- The UE is registering or registered to the same PLMN over both
  accesses (fifth failure: the 5G-GUTI, ngKSI and lists are kept). -/
  samePlmnBothAccesses : Bool
  /-- MaxMinRetry, MinRetryTimer and MaxRetryTimer of CustomLLFailureRetry5G
  (TS 24.368), in ticks for the timers. -/
  maxMinRetry : Nat
  minRetryTimer : Nat
  maxRetryTimer : Nat
  /-- Whether the initial registration is still required (or needed) when it
  would be restarted (T3511 expiry, T3502 expiry, barring alleviated): an
  oracle of the 5GMM layer. -/
  stillRequired : UeMm → Kind → Bool := fun _ _ => true

/-- The 5GMM state of the access. -/
def state (cfg : Config) (u : UeMm) : UeState := (u.acc cfg.access).state

def setState (cfg : Config) (u : UeMm) (s : UeState) : UeMm :=
  u.modAcc cfg.access fun d => { d with state := s }

/-- Is this registration counted in the registration attempt counter? Neither
an initial registration for emergency services nor one for establishing an
emergency PDU session (clause 5.5.1.2.7). -/
def counted (k : Kind) : Bool := !k.emergencyLike

/-- Send the REGISTRATION REQUEST: stop T3502 and T3511, start T3510, enter
5GMM-REGISTERED-INITIATED (clause 5.5.1.2.2). -/
@[req "REQ-24501-5.5.1.2.2-003" "REQ-24501-5.5.1.2.2-004"]
def send (cfg : Config) (u : UeMm) (r : RegUe) (k : Kind) :
    (UeMm × RegUe) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  let q := cfg.hooks.request u k
  ((setState cfg q.2.1 .registeredInitiated, { r with ongoing := some k, retry := none, before := if r.ongoing.isSome then r.before else state cfg u, identity := cfg.hooks.identity q.1 }),
    [.stop .t3502, .stop .t3511, .start .t3510 (cfg.timers .t3510)] ++ q.2.2, [.inl (.request k q.1)])

/-- A restart of the procedure (T3511 or T3502 expiry, barring alleviated)
happens only if the registration is still required and the conditions of
cases a and l still allow it (clause 5.5.1.2.7). -/
def restartAllowed (cfg : Config) (s : UeMm × RegUe) (k : Kind) : Bool :=
  cfg.stillRequired s.1 k && mayStart s.2.startCtx k

/-- The common handling of the cases c, d, d1 and e of clause 5.5.1.2.7: stop
T3510; increment the counter for a counted registration unless it is already
5; below 5, start T3511 (not for emergency) and enter
5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION; at 5, delete the TAI list and the
last visited registered TAI, set 5U2, start T3502 (or act as on its expiry
when its value is zero), delete the 5G-GUTI, the ngKSI and the lists of
equivalent networks unless registered to the same PLMN over both accesses,
and enter 5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION. `bump` is false for case
d1, which manages the counter itself, and `t3511` overrides the T3511 value
(case d1). -/
@[req "REQ-24501-5.5.1.2.7-036" "REQ-24501-5.5.1.2.7-037" "REQ-24501-5.5.1.2.7-038"
  "REQ-24501-5.5.1.2.7-040" "REQ-24501-5.5.1.2.7-041" "REQ-24501-5.5.1.2.7-042"]
def fail (cfg : Config) (u : UeMm) (r : RegUe) (k : Kind) (bump : Bool) (t3511 t3502 : Option Nat) :
    (UeMm × RegUe) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  let n := if bump && counted k && r.attempts < 5 then r.attempts + 1 else r.attempts
  let r1 : RegUe := { r with attempts := n, ongoing := none, retry := some k }
  if n < 5 then
    let cmds : List (TimerCmd UeTimer) :=
      if k = .emergency then [.stop .t3510]
      else [.stop .t3510, .start .t3511 (t3511.getD (cfg.timers .t3511))]
    ((setState cfg u (.deregistered .attemptingRegistration), r1), cmds, [])
  else
    let keep := cfg.samePlmnBothAccesses
    let u1 := u.modAcc cfg.access fun d =>
      { d with taiList := [], lastVisitedTai := none, updateStatus := .notUpdated, state := .deregistered .attemptingRegistration }
    let u2 := if keep then u1 else
      { (u1.modAcc cfg.access fun d => { d with guti := none, store := d.store.deleteKsi }) with ePlmns := [], eSnpns := [] }
    let v := t3502.getD (r.t3502.getD (cfg.timers .t3502))
    let emm : List (Ul ⊕ UeOut) :=
      (fifthFailure cfg.singleRegistrationNgRan cfg.satellite cfg.disableN1AtFifth cfg.disableSatAtFifth).map fun a => .inr (.fifth a)
    if v = 0 then
      -- T3502 value zero: act as on its expiry: retry the registration if a restart
      -- is allowed, otherwise only reset the registration attempt counter.
      let r2 : RegUe := { r1 with attempts := 0 }
      if restartAllowed cfg (u2, r2) k then
        let x := send cfg u2 r2 k
        (x.1, .stop .t3510 :: x.2.1, emm ++ [.inr .mayReselect] ++ x.2.2)
      else ((u2, r2), [.stop .t3510], emm ++ [.inr .mayReselect])
    else
      ((u2, r1), [.stop .t3510, .start .t3502 v], emm ++ [.inr .mayReselect])

/-- The UE handler. -/
@[req "REQ-24501-5.5.1.2.7-008" "REQ-24501-5.5.1.2.7-009" "REQ-24501-5.5.1.2.7-011"
  "REQ-24501-5.5.1.2.7-012" "REQ-24501-5.5.1.2.7-016" "REQ-24501-5.5.1.2.7-017"
  "REQ-24501-5.5.1.2.7-018" "REQ-24501-5.5.1.2.7-019" "REQ-24501-5.5.1.2.7-020"
  "REQ-24501-5.5.1.2.7-021" "REQ-24501-5.5.1.2.7-022" "REQ-24501-5.5.1.2.7-025"
  "REQ-24501-5.5.1.2.7-029"]
def ueHandle (cfg : Config) (_ : TCtx UeTimer) (s : UeMm × RegUe) :
    TEvent (Dl ⊕ UeIn) UeTimer → (UeMm × RegUe) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut)
  | .input (.inr (.register k c)) =>
    if s.2.ongoing.isNone && s.2.waitingBarring.isNone
        && (state cfg s.1).mayInitiate cfg.access false .initialRegistration && mayStart c k then
      send cfg s.1 { s.2 with startCtx := c } k
    else ((s.1, { s.2 with startCtx := c }), [], [])
  | .input (.inr (.barred b cat sent)) =>
    match s.2.ongoing with
    | some k =>
      match barringReaction b cat sent with
      | .asCaseB =>
        -- The procedure is not started: the UE stays in its previous state.
        ((setState cfg s.1 s.2.before, { s.2 with ongoing := none, waitingBarring := some k }), [.stop .t3510], [])
      | .asCaseEAndRestart =>
        let x := fail cfg s.1 s.2 k true none none
        ((x.1.1, { x.1.2 with waitingBarring := some k }), x.2.1, x.2.2)
      | .none => (s, [], [])
    | none => (s, [], [])
  | .input (.inr .barringAlleviated) =>
    match s.2.waitingBarring with
    | some k => if restartAllowed cfg s k then send cfg s.1 { s.2 with waitingBarring := none } k else ((s.1, { s.2 with waitingBarring := none }), [], [])
    | none => (s, [], [])
  | .input (.inr (.startConditions c)) => ((s.1, { s.2 with startCtx := c }), [], [])
  | .input (.inr (.lowerLayerFailure d1)) =>
    match s.2.ongoing with
    | some k =>
      if d1 && !k.emergencyLike then
        if s.2.llf + 1 < cfg.maxMinRetry then
          fail cfg s.1 { s.2 with llf := s.2.llf + 1 } k false (some cfg.minRetryTimer) none
        else fail cfg s.1 { s.2 with llf := s.2.llf + 1, attempts := 5 } k false none (some cfg.maxRetryTimer)
      else
        let x := fail cfg s.1 s.2 k true none none
        (x.1, x.2.1, x.2.2)
    | none => (s, [], [])
  | .input (.inr .requestTransmissionFailure) =>
    match s.2.ongoing with
    | some k => send cfg s.1 s.2 k
    | none => (s, [], [])
  | .input (.inr .taiChanged) =>
    match s.2.ongoing with
    | some k => send cfg s.1 s.2 k
    | none => (s, [], [])
  | .input (.inr .deregistrationRequired) =>
    match s.2.ongoing with
    | some _ => ((s.1, { s.2 with ongoing := none }), [.stop .t3510], [.inr (.deregister s.2.identity)])
    | none => (s, [], [])
  | .expiry .t3510 =>
    match s.2.ongoing with
    | some k =>
      let x := fail cfg s.1 s.2 k true none none
      (x.1, x.2.1, if k.emergencyOrExisting then x.2.2 else .inr .releaseLocally :: x.2.2)
    | none => (s, [], [])
  | .expiry .t3511 =>
    match s.2.retry, s.2.ongoing with
    | some k, none => if restartAllowed cfg s k then send cfg s.1 s.2 k else (s, [], [])
    | _, _ => (s, [], [])
  | .expiry .t3502 =>
    match s.2.retry, s.2.ongoing with
    | some k, none => if restartAllowed cfg s k then send cfg s.1 { s.2 with attempts := 0 } k else ((s.1, { s.2 with attempts := 0 }), [], [])
    | _, _ => (s, [], [])
  | .expiry _ => (s, [], [])
  | .input (.inl (.accept v ies)) =>
    match s.2.ongoing with
    | some _ =>
      let u := cfg.hooks.accept s.1 v ies
      let st : UeState := match (u.acc cfg.access).state with
        | .registered sub => .registered sub
        | _ => .registered .normalService
      let u' := u.modAcc cfg.access fun d => { d with state := st, updateStatus := .updated }
      ((u', { s.2 with attempts := 0, llf := 0, ongoing := none, retry := none, t3502 := v.t3502.orElse fun _ => s.2.t3502 }),
        [.stop .t3510], (if v.needsComplete then [.inl .complete] else []) ++ [.inr .registered])
    | none => (s, [], [])
  | .input (.inl (.reject cause ies)) =>
    match s.2.ongoing with
    | some k =>
      match cfg.hooks.reject s.1 cause ies with
      | (_, .discarded) => (s, [], [])
      | (u, .handled) =>
        ((u, { s.2 with attempts := 0, llf := 0, ongoing := none, retry := none }), [.stop .t3510],
          [.inr (.rejected cause)])
      | (u, .abnormal toMax) =>
        let r := if toMax && !k.emergencyOrExisting then { s.2 with attempts := 5 } else s.2
        let x := fail cfg u r k (!toMax) none none
        (x.1, x.2.1, .inr (.rejected cause) :: x.2.2)
    | none => (s, [], [])

/-- The UE. -/
def ue (cfg : Config) (u0 : UeMm) : TimedMachine (UeMm × RegUe) (Dl ⊕ UeIn) (Ul ⊕ UeOut) UeTimer :=
  { init := (u0, RegUe.init), handle := ueHandle cfg }

end FiveGLean.TS24501.MM.Reg
