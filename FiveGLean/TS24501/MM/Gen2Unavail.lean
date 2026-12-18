/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.State
import FiveGLean.TS24501.MM.Timers

/-!
# TS 24.501 clause 5.3.26: unavailability period

The UE may become unavailable for a period (not due to discontinuous coverage, or
due to discontinuous coverage on a satellite NG-RAN cell). This module models:

* the AMF's handling of the unavailability information (`amfDuration`, `amfStart`,
  `amfTimers`, `mobileReachable`);
* the UE's handling of discontinuous coverage: the time to send the registration
  request before losing coverage (`sendTime`), the discontinuous coverage maximum time
  offset timer (`UeDc`, `UeDc.onReturn`, `UeDc.onEvent`, `UeDc.onExpiry`) and the
  registration after the period (`returnAction`);
* the activation and the end of the unavailability period (`Un`): the timers that
  keep running (`keptTimers`, `activate`), the states entered (`onRegistrationDone`,
  `onStartReached`, `onDeregistrationDone`, `onLocalDereg`) and the end (`comeOut`).

Theorems: `Gen2UnavailProofs.lean`, tests: `Gen2UnavailTests.lean`.
-/

namespace FiveGLean.TS24501.MM.Gen2.Unavail

open FiveGLean.Core FiveGLean.TS24501.MM

/-! ## AMF side -/

/-- The UE may store its 5GMM and 5GSM context in the USIM or non-volatile memory
when the UE and the network support unavailability period and the UE becomes
unavailable for a period for a reason other than discontinuous coverage. -/
@[req "REQ-24501-5.3.26-001"]
def mayStoreContext (bothSupport eventTriggered discontinuous : Bool) : Bool :=
  bothSupport && eventTriggered && !discontinuous

/-- What the AMF provides in the Unavailability configuration IE: the unavailability
period duration, the start, or both ("may", for a UE registered via a satellite
NG-RAN cell for discontinuous coverage). -/
structure Provided where
  duration : Option Nat := none
  start : Option Nat := none
  deriving DecidableEq, Repr

/-- The AMF's choice of what it provides (its own values `own`), if the UE is
registered via a satellite NG-RAN cell and the AMF chooses to provide them. -/
@[req "REQ-24501-5.3.26-002"]
def amfProvides (satellite choose : Bool) (own : Provided) : Provided :=
  if satellite && choose then own else {}

/-- The unavailability period duration the AMF determines: the one provided by the UE
if the AMF considers it ("may") and it is available, otherwise its own value. -/
@[req "REQ-24501-5.3.26-003"]
def amfDuration (consider : Bool) (ue own : Option Nat) : Option Nat :=
  if consider then (match ue with | some d => some d | none => own) else own

/-- The start of the unavailability period the AMF determines, from the UE's value if
the UE included one and the AMF considers it; if the UE did not include a start, the time
at which the AMF received the REGISTRATION REQUEST or DEREGISTRATION REQUEST message
("shall"); if the AMF does not consider the UE's value, its own value, else the reception time. -/
@[req "REQ-24501-5.3.26-004" "REQ-24501-5.3.26-005"]
def amfStart (consider : Bool) (ue own : Option Nat) (received : Nat) : Nat :=
  match ue with
  | none => received
  | some s => if consider then s else own.getD received

/-- The timers the AMF provides to the UE during the registration procedure. -/
structure Timers where
  edrx : Option Nat := none
  t3324 : Option Nat := none
  t3512 : Option Nat := none
  deriving DecidableEq, Repr

/-- The AMF may determine the negotiated eDRX parameters, T3324 and T3512 from the
discontinuous coverage maximum time offset, the unavailability duration and its start
(`derived`, when the AMF makes use of that option); otherwise the usual values
(`usual`). -/
@[req "REQ-24501-5.3.26-006"]
def amfTimers (use : Bool) (derived usual : Timers) : Timers := if use then derived else usual

/-- The AMF sets the mobile reachable timer (and likewise the implicit de-registration
timer) based on the unavailability duration and start, longer than the unavailability
period (NOTE 3): the remaining time until the end of the period, plus one, but not less
than the usual value. -/
@[req "REQ-24501-5.3.26-007"]
def mobileReachable (usual now start : Nat) (duration : Option Nat) : Nat :=
  match duration with
  | some d => Nat.max usual (start + d - now + 1)
  | none => usual

/-! ## UE side: discontinuous coverage -/

/-- The UE sends the REGISTRATION REQUEST for mobility and periodic registration update
indicating out of satellite coverage at the time the UE is about to lose coverage minus
a random value (`rand` reduced modulo the stored maximum + 1, so at most the stored
maximum time offset). -/
@[req "REQ-24501-5.3.26-008"]
def sendTime (aboutToLose : Nat) (stored : Option Nat) (rand : Nat) : Option Nat :=
  match stored with
  | some s => some (aboutToLose - rand % (s + 1))
  | none => none

/-- The discontinuous coverage maximum time offset timer and the UE state. -/
structure UeDc where
  state : UeState
  /-- The remaining time of the timer, `none` if it is not running. -/
  timer : Option Nat := none
  deriving DecidableEq, Repr

/-- Back in satellite coverage of a TA in the registration area, the UE starts the
timer with a random value up to the stored offset and enters
5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE. -/
@[req "REQ-24501-5.3.26-009"]
def UeDc.onReturn (stored : Option Nat) (rand : Nat) (u : UeDc) : UeDc :=
  match stored with
  | some s => { state := .registered .attemptingRegistrationUpdate, timer := some (rand % (s + 1)) }
  | none => u

/-- No NAS signalling is initiated while the timer is running. -/
@[req "REQ-24501-5.3.26-009"]
def UeDc.maySignal (u : UeDc) : Bool := u.timer.isNone

/-- The events that stop the timer and make the UE initiate NAS signalling. -/
inductive StopEvent where
  | paging
  | notificationNon3gpp
  | pendingEmergency
  | emergencyPduSession
  | emergencyFallback
  | taiOutsideRegistrationArea
  | musimNewGuti
  | exceptionData
  | highPriorityAccess
  deriving DecidableEq, Repr

/-- The UE stops the timer on any of the events. -/
@[req "REQ-24501-5.3.26-010"]
def UeDc.onEvent (_ : StopEvent) (u : UeDc) : UeDc := { u with timer := none }

/-- The AMF's Unavailability configuration IE: `some true` is EUPR "UE needs to report
end of unavailability period", `some false` is "UE does not need to report", `none`
the IE is not provided. -/
def needsReport : Option Bool → Bool
  | some false => false
  | _ => true

/-- What the UE has to do. -/
inductive Action where
  /-- Registration procedure for mobility registration update. -/
  | mobilityRegistrationUpdate
  /-- Choose an appropriate substate of 5GMM-REGISTERED without registering. -/
  | chooseRegisteredSubstate
  deriving DecidableEq, Repr

/-- At expiry of the timer, with EUPR set to "UE needs to report", the UE performs a
registration procedure for mobility registration update. -/
@[req "REQ-24501-5.3.26-011"]
def UeDc.onExpiry (eupr : Option Bool) (_ : UeDc) : Option Action :=
  if eupr == some true then some .mobilityRegistrationUpdate else none

/-- Back in coverage of a TA in the registration area: with EUPR "UE does not need to
report" the UE chooses a substate of 5GMM-REGISTERED and need not register; with the IE
absent or EUPR "needs to report", when the unavailability period duration has ended and
the timer (if any) has expired, it registers. -/
@[req "REQ-24501-5.3.26-012" "REQ-24501-5.3.26-013"]
def returnAction (eupr : Option Bool) (periodEnded timerExpiredOrNone : Bool) : Option Action :=
  if !needsReport eupr then some .chooseRegisteredSubstate
  else if periodEnded && timerExpiredOrNone then some .mobilityRegistrationUpdate
  else none

/-! ## UE side: activation of the unavailability period -/

/-- The timers that keep running when the unavailability period is activated; the
slice de-registration inactivity timer only when the registration procedure is used. -/
def keptTimers : List String :=
  ["T3512", "T3324", "T3346", "T3444", "T3445", "T3447", "T3448", "T3396", "T3526", "T3584",
   "T3585", "T3587", "back-off", "T3245", "T3247", "T", "TSENSE", "TF", "TG", "TS", "TNSU",
   "not-allowed-location-entry", "LSP-not-allowed-location-entry"]

/-- The phase of the unavailability period. -/
inductive Phase where
  | inactive
  /-- The UE provided a start of the unavailability period that is not reached yet. -/
  | startPending
  | active
  deriving DecidableEq, Repr

/-- The UE during the unavailability period. -/
structure Un where
  ue : UeMm
  phase : Phase := .inactive
  asActive : Bool := true
  /-- The NAS timers that are running (by name). -/
  running : List String := []
  deriving DecidableEq, Repr

/-- The "may" options of the UE. -/
structure Config where
  /-- Deactivate the AS layer when entering NO-CELL-AVAILABLE. -/
  deactivateAs : Bool := true
  /-- Perform a local de-registration when a de-registration is needed during the
  period. -/
  localDereg : Bool := true
  deriving DecidableEq, Repr

def setState (u : UeMm) (s : UeState) : UeMm := u.modAcc .threeGpp (fun d => { d with state := s })

/-- When the unavailability period is activated, all NAS timers are stopped except the
listed ones; the registration attempt counter and the service request attempt counter
are reset. `viaRegistration`: the period is activated by the registration procedure. -/
@[req "REQ-24501-5.3.26-014"]
def activate (viaRegistration : Bool) (s : Un) : Un :=
  { s with running := s.running.filter (fun t => decide (t ∈ keptTimers) || (viaRegistration && t == "slice-deregistration-inactivity")), ue := { s.ue with registrationAttempts := 0, serviceRequestAttempts := 0 } }

/-- The registration procedure that activates the unavailability period has completed.
Without a start of the period the UE enters 5GMM-REGISTERED.NO-CELL-AVAILABLE and may
deactivate the AS layer; with a start it waits until the period is activated. -/
@[req "REQ-24501-5.3.26-015" "REQ-24501-5.3.26-016"]
def onRegistrationDone (cfg : Config) (providedStart : Bool) (s : Un) : Un :=
  if providedStart then { s with phase := .startPending }
  else
    let s1 := activate true s
    { s1 with phase := .active, ue := setState s1.ue (.registered .noCellAvailable), asActive := !cfg.deactivateAs }

/-- The start of the unavailability period is reached: the UE enters
5GMM-REGISTERED.NO-CELL-AVAILABLE and may deactivate the AS layer, only now. -/
@[req "REQ-24501-5.3.26-016"]
def onStartReached (cfg : Config) (s : Un) : Un :=
  if s.phase == .startPending then
    let s1 := activate true s
    { s1 with phase := .active, ue := setState s1.ue (.registered .noCellAvailable), asActive := !cfg.deactivateAs }
  else s

/-- A de-registration is needed during the unavailability period: the UE may perform a
local de-registration and enter 5GMM-DEREGISTERED.NO-CELL-AVAILABLE. -/
@[req "REQ-24501-5.3.26-017"]
def onLocalDereg (cfg : Config) (s : Un) : Un :=
  if s.phase == .active && cfg.localDereg then { s with ue := setState s.ue (.deregistered .noCellAvailable) } else s

/-- The de-registration procedure that activates the unavailability period has
completed: the UE enters 5GMM-DEREGISTERED.NO-CELL-AVAILABLE and deactivates the AS
layer. -/
@[req "REQ-24501-5.3.26-018"]
def onDeregistrationDone (s : Un) : Un :=
  let s1 := activate false s
  { s1 with phase := .active, ue := setState s1.ue (.deregistered .noCellAvailable), asActive := false }

/-- The UE comes out of the unavailability period: it activates the AS layer if it was
deactivated and performs the registration procedure of clauses 5.5.1.2.2 and
5.5.1.3.2. Returns the new state and whether a registration is to be performed. -/
@[req "REQ-24501-5.3.26-019"]
def comeOut (s : Un) : Un × Bool := ({ s with phase := .inactive, asActive := true }, true)

end FiveGLean.TS24501.MM.Gen2.Unavail
