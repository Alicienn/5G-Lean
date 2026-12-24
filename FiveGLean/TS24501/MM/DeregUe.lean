/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.DeregNet
import FiveGLean.TS24501.MM.RegCore

/-!
# TS 24.501 clauses 5.5.2.1 and 5.5.2.2: UE-initiated de-registration

The UE sends a DEREGISTRATION REQUEST (clause 5.5.2.2.1): with "switch off" it
starts no timer and tries for 5 seconds to send the message; otherwise it starts
T3521 and enters 5GMM-DEREGISTERED-INITIATED. The DEREGISTRATION ACCEPT
(clause 5.5.2.2.2) completes the procedure: the UE stops T3521 and T3519,
deletes the stored SUCI, releases the PDU sessions locally and enters
5GMM-DEREGISTERED (5GMM-NULL when 5GS services are disabled), for each access
of the access type of the request (clauses 5.5.2.2.3 to 5.5.2.2.5). The
abnormal cases of clause 5.5.2.2.6 are the lower layer failure, barring,
T3521 expiry (four retransmissions, then local de-registration), collisions,
change of the TAI, transmission failure and RRC suspension. The AMF side of
clauses 5.5.2.2.2 to 5.5.2.2.4 and 5.5.2.2.7 is `Amf` below.

* `Req`: a UE-initiated de-registration, with the reason of the trigger.
* `ueHandle`, `ue`: the UE as a `TimedMachine` over the UE's 5GMM context
  (`UeMm`) and the procedure state `St`.
* `Amf.onRequest`, `Amf.onRegistration`: the AMF on a DEREGISTRATION REQUEST and
  on a REGISTRATION REQUEST during the procedure.

Theorems: `MM/DeregUeProofs.lean`. Tests: `MM/DeregUeTests.lean`.
-/

namespace FiveGLean.TS24501.MM.Dereg.Ue

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg (Barring BarringReaction barringReaction)

/-! ## Access type -/

/-- The access type of a DEREGISTRATION REQUEST (clauses 5.5.2.1, 5.5.2.2.1):
3GPP access, non-3GPP access, or both when the UE is registered in the same PLMN
over both accesses. -/
inductive Scope where
  | threeGpp
  | nonThreeGpp
  | both
  deriving DecidableEq, Repr

/-- Does the access type include an access? -/
def Scope.covers : Scope → Access → Bool
  | .both, _ => true
  | .threeGpp, .threeGpp => true
  | .nonThreeGpp, .nonThreeGpp => true
  | _, _ => false

/-- The accesses of an access type. -/
def Scope.accesses (s : Scope) : List Access :=
  [Access.threeGpp, Access.nonThreeGpp].filter s.covers

/-- Set the state of the accesses of an access type. -/
def setScope (u : UeMm) (s : Scope) (st : UeState) : UeMm :=
  let u1 := if s.covers .threeGpp then u.modAcc .threeGpp fun d => { d with state := st } else u
  if s.covers .nonThreeGpp then u1.modAcc .nonThreeGpp fun d => { d with state := st } else u1

/-- The MA PDU session and MBS facts of a UE that decide which sessions a
de-registration releases (clauses 5.5.2.2.3 and 5.5.2.2.4). -/
structure Sessions where
  /-- An MA PDU session with user plane resources on both accesses. -/
  maBoth : Bool := false
  /-- An MA PDU session with a PDN connection as a user-plane resource and user
  plane resources on non-3GPP access. -/
  maPdnConn : Bool := false
  /-- An MA PDU session with user plane resources on 3GPP access only. -/
  maOnlyTg : Bool := false
  /-- An MA PDU session with user plane resources on non-3GPP access only. -/
  maOnlyNtg : Bool := false
  /-- A PDU session is associated with multicast MBS sessions. -/
  mbsPdu : Bool := false
  /-- An MA PDU session is associated with multicast MBS sessions. -/
  mbsMa : Bool := false
  deriving DecidableEq, Repr

/-- Only the user plane resources over this access are released. -/
def Sessions.upOnly (ss : Sessions) : Access → Bool
  | .threeGpp => ss.maBoth
  | .nonThreeGpp => ss.maBoth || ss.maPdnConn

/-- An MA PDU session with user plane resources over this access only (it is
released locally in full). -/
def Sessions.maOnly (ss : Sessions) : Access → Bool
  | .threeGpp => ss.maOnlyTg
  | .nonThreeGpp => ss.maOnlyNtg

/-! ## The request and its triggers -/

/-- A UE-initiated de-registration, with the facts of its trigger. -/
structure Req where
  scope : Scope := .threeGpp
  /-- The De-registration type IE indicates "switch off". -/
  switchOff : Bool := false
  /-- Due to disabling of 5GS services (the UE enters 5GMM-NULL). -/
  disable5gs : Bool := false
  /-- Due to USIM removal (the UE indicates "switch off"). -/
  usimRemoval : Bool := false
  /-- Due to the last running Tsor-cm timer expired or was stopped. -/
  tsorCmEnded : Bool := false
  /-- Performed based on the conditions of 3GPP TS 23.122 annex C (SOR). -/
  annexC : Bool := false
  /-- As part of the eCall inactivity procedure. -/
  ecallInactivity : Bool := false
  /-- The UE has a valid SUCI. -/
  suciValid : Bool := true
  /-- The UE sends the message from 5GMM-IDLE mode. -/
  idle : Bool := false
  /-- Non-cleartext IEs have to be sent. -/
  needsNonCleartext : Bool := false
  /-- The event that makes the UE unavailable for a period of this duration. -/
  unavailability : Option Nat := none
  /-- The UE is unable to store its 5GMM and 5GSM contexts. -/
  unableToStoreContexts : Bool := false
  /-- The use of the unavailability period is due to NR satellite access
  discontinuous coverage. -/
  satelliteDiscontinuous : Bool := false
  /-- For a 5G-RG: the AUN3 devices not yet de-registered. -/
  remainingAun3 : Nat := 0
  deriving DecidableEq, Repr

/-- The kinds of triggers of the UE-initiated de-registration. -/
inductive Trigger where
  | switchOff
  | usimRemoval
  | ecallInactivity
  /-- Upper layers: emergency services are no longer required. -/
  | emergencyNoLongerRequired
  /-- After configuring entries of the "list of subscriber data" (onboarding). -/
  | onboardingConfigured
  /-- UE in 5GMM-CONNECTED mode: service on a higher priority PLMN due to SOR. -/
  | sorHigherPriority
  /-- "Disaster roaming is disabled in the UE" received. -/
  | disasterRoamingDisabled
  /-- Registered for disaster roaming over 3GPP access and successfully
  registered over non-3GPP access on another PLMN: de-register over 3GPP
  access. -/
  | disasterRoamingElsewhere
  deriving DecidableEq, Repr

/-- The facts the triggers depend on. -/
structure TriggerCtx where
  connected : Bool := false
  registeredEmergency : Bool := false
  inSuitableCell : Bool := true
  registeredOnboarding : Bool := false
  entriesConfigured : Bool := false
  /-- The conditions of 3GPP TS 23.122 annex C are met. -/
  sorConditions : Bool := false
  registeredDisaster : Bool := false
  indicationDisabled : Bool := false
  /-- Registered for disaster roaming over 3GPP access. -/
  disasterOver3gpp : Bool := false
  /-- Successfully registered over non-3GPP access on another PLMN. -/
  nonThreeGppOtherPlmn : Bool := false
  deriving DecidableEq, Repr

/-- The UE's choices ("may", "should"). -/
structure TriggerPolicy where
  /-- De-register, then re-register, after emergency services (may). -/
  deregAfterEmergency : Bool := false
  /-- De-register after the onboarding configuration (should). -/
  deregAfterOnboarding : Bool := true
  deriving DecidableEq, Repr

/-- Is the de-registration procedure invoked by this trigger? -/
@[req "REQ-24501-5.5.2.1-002" "REQ-24501-5.5.2.1-003" "REQ-24501-5.5.2.1-010"
  "REQ-24501-5.5.2.1-018" "REQ-24501-5.5.2.1-022" "REQ-24501-5.5.2.1-023"]
def Trigger.invoked (p : TriggerPolicy) (c : TriggerCtx) : Trigger → Bool
  | .switchOff => true
  | .usimRemoval => true
  | .ecallInactivity => true
  | .emergencyNoLongerRequired => c.registeredEmergency && c.inSuitableCell && p.deregAfterEmergency
  | .onboardingConfigured => c.registeredOnboarding && c.entriesConfigured && p.deregAfterOnboarding
  | .sorHigherPriority => c.connected && c.sorConditions
  | .disasterRoamingDisabled => c.registeredDisaster && c.indicationDisabled
  | .disasterRoamingElsewhere => c.disasterOver3gpp && c.nonThreeGppOtherPlmn

/-- The request that a trigger gives rise to. -/
def Trigger.req (scope : Scope) : Trigger → Req
  | .switchOff => { scope := scope, switchOff := true }
  | .usimRemoval => { scope := scope, usimRemoval := true }
  | .ecallInactivity => { scope := scope, ecallInactivity := true }
  | .sorHigherPriority => { scope := scope, annexC := true }
  | .disasterRoamingElsewhere => { scope := .threeGpp }
  | _ => { scope := scope }

/-- Identity in the 5GS mobile identity IE. -/
inductive Identity where
  | guti (b : Bytes)
  | suci (b : Bytes)
  | pei (b : Bytes)
  deriving DecidableEq, Repr

/-- The DEREGISTRATION REQUEST message. -/
structure ReqMsg where
  scope : Scope
  switchOff : Bool
  identity : Identity
  /-- Sent in the NAS message container IE (clause 4.4.6). -/
  nasContainer : Bool
  /-- The Unavailability information IE (duration). -/
  unavailability : Option Nat
  /-- The Unavailability type is "unavailability due to UE reasons" (set
  whenever the Unavailability information IE is present). -/
  unavailabilityUeReasons : Bool := false
  deriving DecidableEq, Repr

/-! ## Inputs, outputs, state -/

/-- The kinds of 5GMM common procedure messages of the collision case e. -/
inductive CommonKind where
  | configurationUpdateCommand
  | serviceLevelAaTransport
  | other
  deriving DecidableEq, Repr

inductive In where
  /-- Start a de-registration. -/
  | start (r : Req)
  /-- The lower layers report that the DEREGISTRATION REQUEST has been sent
  (clause 5.5.2.2.1, switch off). -/
  | requestSent
  /-- The 5 seconds of the switch off have elapsed. -/
  | switchOffWindowExpired
  /-- Access barring (cases b and ba). -/
  | barred (b : Barring) (cat : Nat) (requestSent : Bool)
  | barringAlleviated
  /-- Lower layer failure or release of the N1 NAS signalling connection
  before the DEREGISTRATION ACCEPT (case a). -/
  | lowerLayerFailure
  /-- The current TAI changed (case f): is it in the stored TAI list? -/
  | taiChanged (inList : Bool)
  /-- Transmission failure of the DEREGISTRATION REQUEST (cases g and h): with a
  change of the current TAI, is the new TAI in the TAI list? -/
  | transmissionFailure (taiChanged : Bool) (inList : Bool)
  /-- The RRC connection has been suspended (case i). -/
  | rrcSuspended
  /-- An implementation-dependent time has elapsed (cases b and i). -/
  | implementationTime
  /-- The registration procedure for mobility updating completed (cases f
  and g). -/
  | registrationCompleted
  /-- Upper layers request an emergency PDU session. -/
  | emergencyPduRequested
  | dlAccept
  /-- A DEREGISTRATION REQUEST from the network (case d), with what its handling
  depends on (clause 5.5.2.3.2). -/
  | dlDeregistrationRequest (msg : Net.DFacts)
  /-- A 5GMM common procedure message (case e). -/
  | commonMessage (k : CommonKind)

inductive Out where
  | request (m : ReqMsg)
  /-- What the UE does on a DEREGISTRATION REQUEST of the network received
  during its own procedure (collision, clause 5.5.2.3.2). -/
  | network (a : Net.DeregAction)
  /-- Try for this many seconds to send the DEREGISTRATION REQUEST. -/
  | switchOffWindow (seconds : Nat)
  | mayPowerOff
  /-- Local release of the PDU sessions of an access (and of the MA PDU
  sessions and leave of the multicast MBS sessions as specified). -/
  | releaseSessions (a : Access)
  /-- Consider the user plane resources of the MA PDU sessions over an access
  as released (the MA PDU sessions stay). -/
  | releaseMaUserPlane (a : Access)
  /-- Locally release the MA PDU sessions that have user plane resources over
  this access only. -/
  | releaseMaSession (a : Access)
  /-- Locally leave the associated multicast MBS sessions (of PDU sessions, or
  of MA PDU sessions when the flag is set). -/
  | leaveMulticast (a : Access) (ma : Bool)
  /-- Locally release the N1 NAS signalling connection. -/
  | releaseN1
  | localDeregistration
  /-- Proceed as in 3GPP TS 24.301 clause 5.5.2.2.2 (DETACH ACCEPT). -/
  | procedureAsDetachAccept
  | disableN1Mode
  | initialRegistration (a : Access)
  /-- Registration for mobility updating, then the de-registration again. -/
  | mobilityRegistrationFirst
  /-- Abort, and initiate a registration procedure (emergency PDU session). -/
  | registerForEmergency
  /-- The common procedure continues with the de-registration. -/
  | continueCommonProcedure
  deriving DecidableEq, Repr

/-- The procedure state. -/
structure St where
  ongoing : Option Req := none
  /-- The number of retransmissions of the DEREGISTRATION REQUEST. -/
  retx : Nat := 0
  msg : Option ReqMsg := none
  beforeTg : UeState := .registered .normalService
  beforeNtg : UeState := .registered .normalService
  waitingBarring : Option Req := none
  waitRestart : Option Req := none
  afterRegistration : Option Req := none
  deriving DecidableEq, Repr

structure Config where
  timers : TimerConfig UeTimer
  /-- A fresh SUCI (3GPP TS 33.501). -/
  freshSuci : UeMm → Bytes := fun _ => []
  pei : Bytes := []
  /-- The substate of 5GMM-DEREGISTERED the UE enters. -/
  deregSub : DeregSub := .normalService
  singleRegistration : Bool := false
  /-- The UE supports A/Gb or Iu mode. -/
  supportsAGbIu : Bool := false
  /-- The UE is registered in the same PLMN over both accesses. -/
  samePlmnBothAccesses : Bool := true
  networkSupportsUnavailability : Bool := false
  fiveGRg : Bool := false
  /-- Perform the local de-registration at once when barred (case b) or
  suspended with "switch off" (case i); otherwise after
  `In.implementationTime` (may). -/
  localDeregImmediate : Bool := false
  /-- The MA PDU session and MBS facts of the UE. -/
  sessions : Sessions := {}
  /-- The UE supports N1 mode only (clause 5.5.2.2.3). -/
  n1ModeOnly : Bool := true
  /-- Is the de-registration still needed when it would be restarted? -/
  stillNeeded : UeMm → Req → Bool := fun _ _ => true
  /-- The configuration used to handle a DEREGISTRATION REQUEST of the network. -/
  network : Net.DConfig := {}

/-! ## Building the request -/

/-- The Unavailability information IE: included when the network indicated
support, an event makes the UE unavailable, it is not due to NR satellite
discontinuous coverage and the UE cannot store its contexts. -/
def unavailabilityIe (cfg : Config) (r : Req) : Option Nat :=
  if cfg.networkSupportsUnavailability && r.unableToStoreContexts && !r.satelliteDiscontinuous
  then r.unavailability else none

/-- The effective request: "switch off" for the USIM removal, "normal
de-registration" with the Unavailability information IE. -/
@[req "REQ-24501-5.5.2.1-013"]
def norm (cfg : Config) (r : Req) : Req :=
  let ie := unavailabilityIe cfg r
  if r.usimRemoval then { r with switchOff := true, unavailability := none }
  else { r with switchOff := r.switchOff && ie.isNone, unavailability := ie }

/-- The 5GS mobile identity IE: the valid 5G-GUTI; otherwise the SUCI (a fresh
one, with T3519 started and the SUCI stored, if T3519 is not running and the
de-registration is not due to USIM removal; the stored one if T3519 is
running); otherwise the PEI. -/
@[req "REQ-24501-5.5.2.2.1-001" "REQ-24501-5.5.2.2.1-003"]
def selectIdentity (cfg : Config) (u : UeMm) (r : Req) (t3519Running : Bool) :
    Identity × UeMm × List (TimerCmd UeTimer) :=
  let a : Access := if r.scope == .nonThreeGpp then .nonThreeGpp else .threeGpp
  match (u.acc a).guti with
  | some g => (.guti g, u, [])
  | none =>
    if !r.suciValid then (.pei cfg.pei, u, [])
    else if t3519Running then (.suci (u.suci.getD []), u, [])
    else
      let f := cfg.freshSuci u
      if r.usimRemoval then (.suci f, u, [])
      else (.suci f, { u with suci := some f }, [.start .t3519 (cfg.timers .t3519)])

/-- The 5G-RG does not de-register itself until its AUN3 devices are
de-registered. -/
@[req "REQ-24501-5.5.2.2.1-011"]
def rgMayInitiate (cfg : Config) (r : Req) : Bool := !(cfg.fiveGRg && r.remainingAun3 != 0)

/-- Can a de-registration start in this state: the UE is in 5GMM-REGISTERED or
5GMM-REGISTERED-INITIATED for the accesses (and the access type is valid). -/
@[req "REQ-24501-5.5.2.1-007" "REQ-24501-5.5.2.1-008" "REQ-24501-5.5.2.1-009"]
def canStart (cfg : Config) (u : UeMm) (s : St) (r : Req) : Bool :=
  s.ongoing.isNone && s.waitingBarring.isNone && s.waitRestart.isNone && rgMayInitiate cfg r
    && (r.scope != .both || cfg.samePlmnBothAccesses)
    && r.scope.accesses.all fun a =>
      ((u.acc a).state).mayInitiate a false .deregistration || (u.acc a).state == .registeredInitiated

/-- The DEREGISTRATION REQUEST for a normalized request. -/
@[req "REQ-24501-5.5.2.2.1-010"]
def message (cfg : Config) (u : UeMm) (r : Req) (t3519Running : Bool) :
    ReqMsg × UeMm × List (TimerCmd UeTimer) :=
  let x := selectIdentity cfg u r t3519Running
  ({ scope := r.scope, switchOff := r.switchOff, identity := x.1,
     nasContainer := r.idle && r.needsNonCleartext, unavailability := r.unavailability, unavailabilityUeReasons := r.unavailability.isSome }, x.2.1, x.2.2)

/-- Send the DEREGISTRATION REQUEST: with "switch off" no timer is started and the
UE tries for 5 seconds; otherwise T3521 is started. The UE enters
5GMM-DEREGISTERED-INITIATED. -/
@[req "REQ-24501-5.5.2.2.1-004" "REQ-24501-5.5.2.2.1-005" "REQ-24501-5.5.2.2.1-006"
  "REQ-24501-5.5.2.2.1-009"]
def send (cfg : Config) (u : UeMm) (s : St) (t3519Running : Bool) (r0 : Req) :
    (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  let r := norm cfg r0
  let x := message cfg u r t3519Running
  let u1 := setScope x.2.1 r.scope .deregisteredInitiated
  let t3521 : List (TimerCmd UeTimer) := if r.switchOff then [] else [.start .t3521 (cfg.timers .t3521)]
  let fresh := s.ongoing.isNone
  ((u1, { s with ongoing := some r, retx := 0, msg := some x.1, waitingBarring := none, waitRestart := none, afterRegistration := none, beforeTg := if fresh then (u.acc .threeGpp).state else s.beforeTg, beforeNtg := if fresh then (u.acc .nonThreeGpp).state else s.beforeNtg }),
    t3521 ++ x.2.2, .request x.1 :: (if r.switchOff then [.switchOffWindow 5] else []))

/-! ## Completion -/

/-- The state the UE enters at the end of the procedure: 5GMM-NULL when 5GS
services are disabled, otherwise 5GMM-DEREGISTERED. -/
@[req "REQ-24501-5.5.2.2.3-008" "REQ-24501-5.5.2.2.3-009"]
def finalState (cfg : Config) (r : Req) : UeState :=
  if cfg.n1ModeOnly && r.disable5gs && !r.switchOff then .null else .deregistered cfg.deregSub

/-- The state after an aborted procedure of cases a and c (lower layer failure,
fifth expiry of T3521): 5GMM-NULL when due to disabling of 5GS services, with no
exception for "switch off" (clause 5.5.2.2.6). -/
@[req "REQ-24501-5.5.2.2.6-002" "REQ-24501-5.5.2.2.6-003" "REQ-24501-5.5.2.2.6-013"
  "REQ-24501-5.5.2.2.6-014"]
def abortState (cfg : Config) (r : Req) : UeState :=
  if r.disable5gs then .null else .deregistered cfg.deregSub

def idle (s : St) : St :=
  { s with ongoing := none, retx := 0, msg := none, waitingBarring := none, waitRestart := none, afterRegistration := none }

/-- Local de-registration: the accesses of the request enter the final state,
the timer T3521 is stopped. -/
@[req "REQ-24501-5.5.2.2.6-032"]
def finishAs (st : UeState) (u : UeMm) (s : St) (r : Req) (extra : List Out) :
    (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  ((setScope u r.scope st, idle s), [.stop .t3521], extra)

/-- The state an access takes when the procedure completes: an access that a
colliding DEREGISTRATION REQUEST of the network has already taken to
5GMM-DEREGISTERED keeps its substate. -/
def keepSubstate (current final : UeState) : UeState :=
  match current, final with
  | .deregistered sub, .deregistered _ => .deregistered sub
  | _, _ => final

/-- The accesses of an access type enter the final state (`keepSubstate`). -/
def enterFinal (u : UeMm) (sc : Scope) (st : UeState) : UeMm :=
  sc.accesses.foldl (fun v a => v.modAcc a fun d => { d with state := keepSubstate d.state st }) u

/-- Local de-registration ending in the final state of the request. -/
def finish (cfg : Config) (u : UeMm) (s : St) (r : Req) (extra : List Out) :
    (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  finishAs (finalState cfg r) u s r extra

/-- The sessions released on completion, for each access of the access type
(PDU sessions, MBS multicast sessions, MA PDU sessions and the user plane
resources over the access). -/
@[req "REQ-24501-5.5.2.2.3-002" "REQ-24501-5.5.2.2.3-003" "REQ-24501-5.5.2.2.3-004"
  "REQ-24501-5.5.2.2.3-005" "REQ-24501-5.5.2.2.3-006" "REQ-24501-5.5.2.2.4-002"
  "REQ-24501-5.5.2.2.4-003" "REQ-24501-5.5.2.2.4-004" "REQ-24501-5.5.2.2.4-005"]
def releasesScope (ss : Sessions) (sc : Scope) : List Out :=
  sc.accesses.flatMap fun a =>
    [Out.releaseSessions a]
      ++ (if ss.mbsPdu then [Out.leaveMulticast a false] else [])
      ++ (if ss.upOnly a then [Out.releaseMaUserPlane a] else [])
      ++ (if ss.maOnly a then [Out.releaseMaSession a] ++ (if ss.mbsMa then [Out.leaveMulticast a true] else []) else [])

def releases (ss : Sessions) (r : Req) : List Out := releasesScope ss r.scope

/-- The additional actions on completion over 3GPP access. -/
@[req "REQ-24501-5.5.2.2.3-010" "REQ-24501-5.5.2.2.3-011"]
def threeGppExtras (cfg : Config) (r : Req) : List Out :=
  if !r.scope.covers .threeGpp then []
  else
    (if cfg.singleRegistration then [.procedureAsDetachAccept] else [])
      ++ (if cfg.supportsAGbIu && !r.tsorCmEnded && !r.ecallInactivity && !r.switchOff then [.disableN1Mode] else [])

/-- The DEREGISTRATION ACCEPT: stop T3521 and T3519, delete the stored SUCI,
release the sessions, enter the final state of each access. -/
@[req "REQ-24501-5.5.2.2.2-002" "REQ-24501-5.5.2.2.5-001"]
def onAccept (cfg : Config) (u : UeMm) (s : St) : (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  match s.ongoing with
  | some r =>
    if r.switchOff then ((u, s), [], [])
    else
      let u1 := enterFinal { u with suci := none } r.scope (finalState cfg r)
      ((u1, idle s), [.stop .t3519, .stop .t3521], releases cfg.sessions r ++ threeGppExtras cfg r)
  | none => ((u, s), [], [])

/-- The UE has been switched off, or the request has been sent: the procedure
ends and the UE may be switched off (it is not for the USIM removal). -/
@[req "REQ-24501-5.5.2.2.1-007"]
def onSent (cfg : Config) (u : UeMm) (s : St) : (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  match s.ongoing with
  | some r =>
    if r.switchOff then finish cfg u s r (releases cfg.sessions r ++ (if r.usimRemoval then [] else [.mayPowerOff]))
    else ((u, s), [], [])
  | none => ((u, s), [], [])

/-- The 5 seconds have elapsed without sending the message: local
de-registration. -/
def onWindow (cfg : Config) (u : UeMm) (s : St) : (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  match s.ongoing with
  | some r => if r.switchOff then finish cfg u s r [.localDeregistration] else ((u, s), [], [])
  | none => ((u, s), [], [])

/-! ## Abnormal cases (clause 5.5.2.2.6) -/

/-- Case c: expiry of T3521. With the conditions of annex C of TS 23.122 the
procedure is aborted, the N1 NAS signalling connection released locally and the
UE enters 5GMM-DEREGISTERED. Otherwise the first four expiries retransmit the
request and restart T3521; the fifth aborts the procedure. -/
@[req "REQ-24501-5.5.2.2.6-010" "REQ-24501-5.5.2.2.6-011" "REQ-24501-5.5.2.2.6-012"]
def onT3521 (cfg : Config) (u : UeMm) (s : St) : (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  match s.ongoing, s.msg with
  | some r, some m =>
    if r.switchOff then ((u, s), [], [])
    else if r.annexC then
      ((setScope u r.scope (.deregistered cfg.deregSub), idle s), [.stop .t3521], [.releaseN1, .localDeregistration])
    else if s.retx < 4 then
      ((u, { s with retx := s.retx + 1 }), [.start .t3521 (cfg.timers .t3521)], [.request m])
    else finishAs (abortState cfg r) u s r [.localDeregistration]
  | _, _ => ((u, s), [], [])

/-- Case a: lower layer failure or release of the N1 NAS signalling connection. -/
@[req "REQ-24501-5.5.2.2.6-001"]
def onLowerLayerFailure (cfg : Config) (u : UeMm) (s : St) : (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  match s.ongoing with
  | some r => finishAs (abortState cfg r) u s r [.localDeregistration]
  | none => ((u, s), [], [])

/-- The state of the accesses before the procedure. -/
def revert (u : UeMm) (s : St) (r : Req) : UeMm :=
  let u1 := if r.scope.covers .threeGpp then u.modAcc .threeGpp fun d => { d with state := s.beforeTg } else u
  if r.scope.covers .nonThreeGpp then u1.modAcc .nonThreeGpp fun d => { d with state := s.beforeNtg } else u1

/-- Cases b and ba: access barring. If the request has not been sent, the UE
does not start the signalling (it returns to its state, and may perform the
local de-registration at once or after an implementation-dependent time; it
starts the signalling, if still needed, when the barring is alleviated); if it
has been sent, as for case a. -/
@[req "REQ-24501-5.5.2.2.6-005" "REQ-24501-5.5.2.2.6-007" "REQ-24501-5.5.2.2.6-008"
  "REQ-24501-5.5.2.2.6-009"]
def onBarred (cfg : Config) (u : UeMm) (s : St) (b : Barring) (cat : Nat) (sent : Bool) :
    (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  match s.ongoing with
  | some r =>
    match barringReaction b cat sent with
    | .asCaseB =>
      if cfg.localDeregImmediate then finish cfg u s r [.localDeregistration]
      else ((revert u s r, { s with ongoing := none, retx := 0, msg := none, waitingBarring := some r }), [.stop .t3521], [])
    | .asCaseEAndRestart => onLowerLayerFailure cfg u s
    | .none => ((u, s), [], [])
  | none => ((u, s), [], [])

/-- The barring is alleviated: the signalling is started, if still needed. -/
def onAlleviated (cfg : Config) (u : UeMm) (s : St) (t3519 : Bool) :
    (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  match s.waitingBarring with
  | some r => if cfg.stillNeeded u r then send cfg u { s with waitingBarring := none } t3519 r else ((u, { s with waitingBarring := none }), [], [])
  | none => ((u, s), [], [])

/-- Is the de-registration of this request due to USIM removal, switch off or the
last Tsor-cm timer? Then it is not re-initiated. -/
def immediateKind (r : Req) : Bool := r.usimRemoval || r.switchOff || r.tsorCmEnded

/-- The TAI is not in the TAI list (cases f and g): the de-registration is
aborted and re-initiated after a registration for mobility updating; for the
USIM removal, switch off or Tsor-cm it is aborted with a local de-registration. -/
@[req "REQ-24501-5.5.2.2.6-024" "REQ-24501-5.5.2.2.6-025" "REQ-24501-5.5.2.2.6-026"
  "REQ-24501-5.5.2.2.6-027"]
def abortTaiOut (cfg : Config) (u : UeMm) (s : St) (r : Req) :
    (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  if immediateKind r then finishAs (.deregistered cfg.deregSub) u s r [.localDeregistration]
  else ((revert u s r, { idle s with afterRegistration := some r }), [.stop .t3521], [.mobilityRegistrationFirst])

/-- Case f: change in the current TAI. -/
def onTaiChanged (cfg : Config) (u : UeMm) (s : St) (inList : Bool) :
    (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  match s.ongoing with
  | some r => if inList then ((u, s), [], []) else abortTaiOut cfg u s r
  | none => ((u, s), [], [])

/-- Cases g and h: transmission failure of the DEREGISTRATION REQUEST, with or
without a change of the current TAI. -/
@[req "REQ-24501-5.5.2.2.6-028" "REQ-24501-5.5.2.2.6-029"]
def onTransmissionFailure (cfg : Config) (u : UeMm) (s : St) (t3519 : Bool) (changed inList : Bool) :
    (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  match s.ongoing with
  | some r =>
    if changed && !inList then abortTaiOut cfg u s r
    else
      let x := send cfg u s t3519 r
      (x.1, .stop .t3521 :: x.2.1, x.2.2)
  | none => ((u, s), [], [])

/-- Case i: RRC connection suspended. With "switch off" the UE may perform the
local de-registration at once or after an implementation-dependent time;
otherwise it waits for an implementation-dependent time and restarts. -/
@[req "REQ-24501-5.5.2.2.6-030"]
def onSuspended (cfg : Config) (u : UeMm) (s : St) : (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  match s.ongoing with
  | some r =>
    if r.switchOff then
      if cfg.localDeregImmediate then finish cfg u s r [.localDeregistration]
      else ((u, { s with waitRestart := some r }), [.stop .t3521], [])
    else ((revert u s r, { idle s with waitRestart := some r }), [.stop .t3521], [])
  | none => ((u, s), [], [])

/-- The implementation-dependent time elapsed: a waiting de-registration is
restarted if still needed (with "switch off": local de-registration), a barred
one is de-registered locally. -/
@[req "REQ-24501-5.5.2.2.6-031"]
def onTime (cfg : Config) (u : UeMm) (s : St) (t3519 : Bool) :
    (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  match s.waitRestart, s.waitingBarring, s.ongoing with
  | some r, _, _ =>
    if r.switchOff then finish cfg u { s with ongoing := some r } r [.localDeregistration]
    else if cfg.stillNeeded u r then send cfg u { s with waitRestart := none } t3519 r
    else ((u, { s with waitRestart := none }), [], [])
  | none, some r, _ => finish cfg u { s with ongoing := some r } r [.localDeregistration]
  | none, none, _ => ((u, s), [], [])

/-- The registration for mobility updating completed: the aborted
de-registration is initiated again (cases f and g have no "if still needed"). -/
def onRegistered (cfg : Config) (u : UeMm) (s : St) (t3519 : Bool) :
    (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  match s.afterRegistration with
  | some r => send cfg u { s with afterRegistration := none } t3519 r
  | none => ((u, s), [], [])

/-- Upper layers request an emergency PDU session before the de-registration
(not due to switch off) is completed: abort, perform local de-registration and
register. -/
@[req "REQ-24501-5.5.2.1-021"]
def onEmergency (cfg : Config) (u : UeMm) (s : St) : (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  match s.ongoing with
  | some r => if r.switchOff then ((u, s), [], []) else finish cfg u s r [.localDeregistration, .registerForEmergency]
  | none =>
    match s.waitingBarring.orElse fun _ => s.waitRestart.orElse fun _ => s.afterRegistration with
    | some r => if r.switchOff then ((u, s), [], []) else finish cfg u s r [.localDeregistration, .registerForEmergency]
    | none => ((u, s), [], [])

/-- The access types the network indicated that the UE did not. -/
def onlyNetwork (own net : Scope) : List Access :=
  net.accesses.filter fun a => !own.covers a

/-- The access type of the request of the network. -/
def scopeOfTarget : Net.Target → Scope
  | .threeGpp => .threeGpp
  | .nonThreeGpp => .nonThreeGpp
  | .both => .both

/-- The modification of case d: the initial registration of clause 5.5.2.3.2 is
replaced by the one for the accesses that only the network indicated (added by
`onNetworkRequest`), and the sessions are re-established over those accesses
only. -/
def keptInCollision (own : Scope) : Net.DeregAction → Bool
  | .afterReleaseInitialRegistration _ => false
  | .reestablishPdu a => !own.covers a
  | .reestablishMa a => !own.covers a
  | _ => true

/-- Case d: collision with a DEREGISTRATION REQUEST of the network. With "switch
off" it is ignored. Otherwise the UE treats it as in clause 5.5.2.3.2
(`Net.ueHandle`: DEREGISTRATION ACCEPT, release of the sessions, 5GMM cause,
rejected NSSAI), except for the initial registration when "re-registration
required": it is initiated for the accesses that the network indicated and the UE
did not. The UE's own procedure goes on until the DEREGISTRATION ACCEPT of the
network (clause 5.5.2.3.5 c). -/
@[req "REQ-24501-5.5.2.2.6-016" "REQ-24501-5.5.2.2.6-017" "REQ-24501-5.5.2.2.6-018"]
def onNetworkRequest (cfg : Config) (u : UeMm) (s : St) (msg : Net.DFacts) :
    (UeMm × St) × List (TimerCmd UeTimer) × List Out :=
  match s.ongoing with
  | some r =>
    if r.switchOff then ((u, s), [], [])
    else
      let h := Net.ueHandle cfg.network msg u
      let regs : List Out :=
        if msg.reReg then (onlyNetwork r.scope (scopeOfTarget msg.target)).map .initialRegistration else []
      ((h.1, { s with beforeTg := (h.1.acc .threeGpp).state, beforeNtg := (h.1.acc .nonThreeGpp).state }),
        [], (h.2.filter (keptInCollision r.scope)).map .network ++ regs)
  | none => ((u, s), [], [])

/-- Case e: collision with a 5GMM common procedure. With "switch off" every
common message is ignored. Otherwise a CONFIGURATION UPDATE COMMAND and a DL NAS
TRANSPORT with a Service-level-AA container are ignored, and any other common
procedure continues together with the de-registration. -/
@[req "REQ-24501-5.5.2.2.6-020" "REQ-24501-5.5.2.2.6-021" "REQ-24501-5.5.2.2.6-022"
  "REQ-24501-5.5.2.2.6-023"]
def onCommon (s : St) (k : CommonKind) : List Out :=
  match s.ongoing with
  | some r => if !r.switchOff && k == .other then [.continueCommonProcedure] else []
  | none => []

/-- The UE handler. -/
def ueHandle (cfg : Config) (tc : TCtx UeTimer) (s : UeMm × St) :
    TEvent In UeTimer → (UeMm × St) × List (TimerCmd UeTimer) × List Out
  | .input (.start r) =>
    if canStart cfg s.1 s.2 r then send cfg s.1 s.2 (tc.timers.isRunning .t3519) r else (s, [], [])
  | .input .requestSent => onSent cfg s.1 s.2
  | .input .switchOffWindowExpired => onWindow cfg s.1 s.2
  | .input (.barred b cat sent) => onBarred cfg s.1 s.2 b cat sent
  | .input .barringAlleviated => onAlleviated cfg s.1 s.2 (tc.timers.isRunning .t3519)
  | .input .lowerLayerFailure => onLowerLayerFailure cfg s.1 s.2
  | .input (.taiChanged inList) => onTaiChanged cfg s.1 s.2 inList
  | .input (.transmissionFailure ch inList) => onTransmissionFailure cfg s.1 s.2 (tc.timers.isRunning .t3519) ch inList
  | .input .rrcSuspended => onSuspended cfg s.1 s.2
  | .input .implementationTime => onTime cfg s.1 s.2 (tc.timers.isRunning .t3519)
  | .input .registrationCompleted => onRegistered cfg s.1 s.2 (tc.timers.isRunning .t3519)
  | .input .emergencyPduRequested => onEmergency cfg s.1 s.2
  | .input .dlAccept => onAccept cfg s.1 s.2
  | .input (.dlDeregistrationRequest msg) => onNetworkRequest cfg s.1 s.2 msg
  | .input (.commonMessage k) => (s, [], onCommon s.2 k)
  | .expiry .t3521 => onT3521 cfg s.1 s.2
  | .expiry _ => (s, [], [])

/-- The UE. -/
def ue (cfg : Config) (u0 : UeMm) : TimedMachine (UeMm × St) In Out UeTimer :=
  { init := (u0, {}), handle := ueHandle cfg }

/-! ## The AMF side (clauses 5.5.2.1, 5.5.2.2.2 to 5.5.2.2.4 and 5.5.2.2.7) -/

namespace Amf

/-- The cell and subscription facts of the abnormal cases of clause 5.5.2.2.7. -/
inductive Cell where
  | normal
  /-- A cell of an SNPN with a non-globally-unique SNPN identity, no valid
  subscription (case a). -/
  | snpnLocalNoSubscription
  /-- A cell of an SNPN with a globally-unique SNPN identity, no valid
  subscription (case b). -/
  | snpnGlobalNoSubscription
  /-- A CAG cell none of whose CAG IDs is in the "allowed CAG list" (case c). -/
  | cagNotAllowed
  /-- A non-CAG cell, the UE is only allowed to access 5GS via CAG cells (case
  d). -/
  | nonCagOnlyCag
  deriving DecidableEq, Repr

structure Config where
  /-- The non-3GPP de-registration timer the AMF provides (seconds). -/
  nonThreeGppTimer : Nat := 3240

/-- The AMF's per-access state and the UE context it keeps. -/
structure St where
  tg : AmfState := .registered
  ntg : AmfState := .registered
  /-- The stored UE radio capability information or ID. -/
  radioCapability : Option Bytes := none
  /-- UE-initiated de-registration not completed (the AMF started the
  network-initiated procedure); the request. -/
  pending : Option ReqMsg := none
  /-- The MA PDU session and MBS facts of the UE. -/
  sessions : Sessions := {}
  deriving DecidableEq, Repr

inductive Out where
  | accept
  /-- A DEREGISTRATION REQUEST of the network, with its 5GMM cause. -/
  | deregistrationRequest (cause : Nat)
  /-- Operate as in bullet g of clause 5.5.2.3.5. -/
  | asNetworkInitiatedBulletG
  | triggerSmfLocalRelease (a : Access)
  /-- Trigger the SMF to release the user plane resources of the MA PDU
  sessions over an access (the sessions stay). -/
  | triggerSmfReleaseUserPlane (a : Access)
  /-- Trigger the SMF to perform a local release of the MA PDU sessions with
  user plane resources over this access only. -/
  | triggerSmfLocalReleaseMa (a : Access)
  /-- The SMF considers the UE as removed from the associated multicast MBS
  sessions. -/
  | smfRemoveFromMbs (a : Access)
  /-- Indicate to the SMF to release all non-emergency PDU sessions. -/
  | smfReleaseNonEmergency
  /-- Invoke the network-initiated de-registration procedure with its
  de-registration type ("re-registration required" or not) and access type. -/
  | invokeNetworkInitiated (reRegister : Bool) (scope : Scope)
  /-- The non-3GPP de-registration timer provided to the UE (seconds). -/
  | nonThreeGppTimer (seconds : Nat)
  | markInactive (a : Access)
  | abortDeregistration
  | progressRegistration
  deriving DecidableEq, Repr

/-- The state of an access. -/
def St.state (s : St) : Access → AmfState
  | .threeGpp => s.tg
  | .nonThreeGpp => s.ntg

def St.setState (s : St) (a : Access) (v : AmfState) : St :=
  match a with
  | .threeGpp => { s with tg := v }
  | .nonThreeGpp => { s with ntg := v }

/-- The network-initiated procedure triggered by a UE-initiated one that is not
due to switch off, and its 5GMM cause (clause 5.5.2.2.7). -/
@[req "REQ-24501-5.5.2.2.7-002" "REQ-24501-5.5.2.2.7-004" "REQ-24501-5.5.2.2.7-006"
  "REQ-24501-5.5.2.2.7-007" "REQ-24501-5.5.2.2.7-009" "REQ-24501-5.5.2.2.7-010"]
def abnormal (c : Cell) (ueSupportsCag : Bool) : Option Out :=
  match c with
  | .normal => none
  | .snpnLocalNoSubscription => some (.deregistrationRequest 74)
  | .snpnGlobalNoSubscription => some (.deregistrationRequest 75)
  | .cagNotAllowed | .nonCagOnlyCag =>
    some (if ueSupportsCag then .deregistrationRequest 76 else .asNetworkInitiatedBulletG)

/-- Complete the procedure for an access: release the sessions, mark the UE
inactive, enter 5GMM-DEREGISTERED; over 3GPP access, delete the stored UE radio
capability information or ID. -/
@[req "REQ-24501-5.5.2.2.3-001" "REQ-24501-5.5.2.2.3-004" "REQ-24501-5.5.2.2.3-005"
  "REQ-24501-5.5.2.2.3-007" "REQ-24501-5.5.2.2.4-001" "REQ-24501-5.5.2.2.4-003"
  "REQ-24501-5.5.2.2.4-004" "REQ-24501-5.5.2.2.4-005" "REQ-24501-5.5.2.2.4-006"
  "REQ-24501-5.5.2.1-016" "REQ-24501-5.5.2.2.3-003"]
def enterDeregistered (s : St) (a : Access) : St × List Out :=
  let s1 := s.setState a .deregistered
  let s2 := if a == .threeGpp then { s1 with radioCapability := none } else s1
  let ss := s.sessions
  (s2, [.triggerSmfLocalRelease a]
    ++ (if ss.mbsPdu then [.smfRemoveFromMbs a] else [])
    ++ (if ss.upOnly a then [.triggerSmfReleaseUserPlane a] else [])
    ++ (if ss.maOnly a then [.triggerSmfLocalReleaseMa a] else [])
    ++ [.markInactive a])

/-- Complete the procedure for a list of accesses. -/
def completeAll : List Access → St → List Out → St × List Out
  | [], s, o => (s, o)
  | a :: l, s, o => completeAll l (enterDeregistered s a).1 (o ++ (enterDeregistered s a).2)

/-- The AMF receives a DEREGISTRATION REQUEST: in an abnormal cell (not "switch
off") it initiates the network-initiated procedure; otherwise it completes the
procedure for each access of the access type and sends a DEREGISTRATION ACCEPT
unless the type is "switch off". -/
@[req "REQ-24501-5.5.2.2.2-001" "REQ-24501-5.5.2.2.5-001" "REQ-24501-5.5.2.2.7-001"
  "REQ-24501-5.5.2.2.7-003" "REQ-24501-5.5.2.2.7-005" "REQ-24501-5.5.2.2.7-008"]
def onRequestWith (acceptInAbnormal : Bool) (c : Cell) (ueSupportsCag : Bool) (s : St) (m : ReqMsg) : St × List Out :=
  match (if m.switchOff then none else abnormal c ueSupportsCag) with
  | some o =>
    let s1 := { s with pending := some m }
    (match o with
      | .deregistrationRequest _ => ({ s1 with tg := if m.scope.covers .threeGpp then .deregisteredInitiated else s1.tg, ntg := if m.scope.covers .nonThreeGpp then .deregisteredInitiated else s1.ntg })
      | _ => s1, (if acceptInAbnormal then [Out.accept] else []) ++ [o])
  | none =>
    let x := completeAll m.scope.accesses { s with pending := none } []
    (x.1, x.2 ++ (if m.switchOff then [] else [.accept]))

/-- Literal reading of clause 5.5.2.2.2 and 5.5.2.2.7: the DEREGISTRATION
ACCEPT is sent for every request that is not "switch off", also in the abnormal
cells, followed by the network-initiated procedure (see `onRequestWith` for the
other reading). -/
def onRequest (c : Cell) (ueSupportsCag : Bool) (s : St) (m : ReqMsg) : St × List Out :=
  onRequestWith true c ueSupportsCag s m

/-- The AMF receives a REGISTRATION REQUEST for initial or emergency
registration before a UE-initiated de-registration, not due to switch off, has
completed: the de-registration is aborted and the registration progresses. -/
@[req "REQ-24501-5.5.2.2.7-011"]
def onRegistration (s : St) (initialOrEmergency : Bool) : St × List Out :=
  match s.pending with
  | some m =>
    if initialOrEmergency && !m.switchOff then
      ({ s with pending := none, tg := if s.tg == .deregisteredInitiated then .registered else s.tg, ntg := if s.ntg == .deregisteredInitiated then .registered else s.ntg }, [.abortDeregistration, .progressRegistration])
    else (s, [])
  | none => (s, [])

/-- The AMF invokes the de-registration procedure with the de-registration type
(re-registration required or not) and the access type. For a UE that has an
emergency PDU session it does not send a DEREGISTRATION REQUEST (no invocation);
it indicates to the SMF to release all non-emergency PDU sessions. -/
@[req "REQ-24501-5.5.2.1-005" "REQ-24501-5.5.2.1-014"]
def requestDeregistration (hasEmergencyPduSession reRegister : Bool) (scope : Scope) : List Out :=
  if hasEmergencyPduSession then [.smfReleaseNonEmergency] else [.invokeNetworkInitiated reRegister scope]

/-- The AMF sends the DEREGISTRATION REQUEST only without an emergency PDU
session. -/
def mayRequestDeregistration (hasEmergencyPduSession : Bool) : Bool := !hasEmergencyPduSession

/-- The AMF provides the UE with the non-3GPP de-registration timer. -/
@[req "REQ-24501-5.5.2.1-015"]
def provideNonThreeGppTimer (cfg : Config) : Out := .nonThreeGppTimer cfg.nonThreeGppTimer

/-- The AMF's choice for a de-registration it decides on: locally
de-register an idle UE, use the network-initiated procedure for a connected
one. -/
inductive NetChoice where
  | local
  | networkInitiated
  deriving DecidableEq, Repr

@[req "REQ-24501-5.5.2.1-019" "REQ-24501-5.5.2.1-020"]
def netChoice (connected : Bool) : NetChoice := if connected then .networkInitiated else .local

end Amf

end FiveGLean.TS24501.MM.Dereg.Ue
