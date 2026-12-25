/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clauses 4.11.4 and 4.11.5: discontinuous coverage and S&F satellite operation

Computable model of the unavailability period under discontinuous coverage and of the timers
T3451 and T3452 of Store and Forward operation. Every `@[req]` declaration cites at most four
requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Coverage

open FiveGLean.Spec

/-! ## Discontinuous coverage -/

/-- The UE may report unavailability in a tracking area update over satellite access. -/
@[req "REQ-24301-4.11.4-001"]
def mayReport (both satellite : Bool) : Bool := both && satellite

/-- The unavailability information as the MME holds it. -/
structure Info where
  duration : Option Nat
  start : Option Nat
  deriving DecidableEq, Repr

/-- The MME may take over the duration and the start that the UE provided, each on its own, instead
of its own values. -/
@[req "REQ-24301-4.11.4-002", req "REQ-24301-4.11.4-003"]
def mmeDetermines (considerDuration considerStart : Bool) (own report : Info) : Info :=
  { duration := if considerDuration && report.duration.isSome then report.duration else own.duration
    start := if considerStart && report.start.isSome then report.start else own.start }

/-- The accept messages that may carry the unavailability information back. -/
inductive Accept where
  | attachAccept
  | tauAccept
  deriving DecidableEq, Repr

/-- The MME may give the UE the duration, the start or both, in either accept message. -/
@[req "REQ-24301-4.11.4-004"]
def acceptUnavailability (_c : Accept) (sendDuration sendStart : Bool) (period : Info) : Info :=
  { duration := if sendDuration then period.duration else none
    start := if sendStart then period.start else none }

/-- Without a start from the UE, the period starts when the MME received the TRACKING AREA UPDATE
REQUEST. -/
@[req "REQ-24301-4.11.4-005"]
def periodStart (reported : Option Nat) (requestReceivedAt : Nat) : Nat :=
  reported.getD requestReceivedAt

/-- What a UE with a stored maximum time offset schedules before it loses coverage: the offset
value that it takes, and the time at which it sends the message that indicates the start of
unavailability. -/
structure OffsetSend where
  offsetValue : Nat
  sendAt : Nat
  message : String
  deriving DecidableEq, Repr

/-- With a stored maximum time offset the UE takes a random offset up to that maximum and sends the
TRACKING AREA UPDATE REQUEST that much before the coverage is lost. -/
@[req "REQ-24301-4.11.4-007"]
def scheduleUnavailabilityUpdate (lossTime : Nat) (storedMaximum : Option Nat) (random : Nat) :
    Option OffsetSend :=
  storedMaximum.map fun maximum =>
    let value := random % (maximum + 1)
    ⟨value, lossTime - value, "TRACKING AREA UPDATE REQUEST"⟩

/-- While the offset timer runs the UE attempts to update and sends no NAS signalling. -/
def signallingBlocked (offsetRunning : Bool) : Bool := offsetRunning

/-- The reasons that stop the offset timer. -/
inductive Wake where
  | paging
  | emergencyService
  | emergencyPdn
  | emergencyFallback
  | newTrackingArea
  | exceptionData
  | imsiOffset
  | highPriorityAccess
  | other
  deriving DecidableEq, Repr

/-- Network or emergency triggered reasons. -/
@[req "REQ-24301-4.11.4-010", req "REQ-24301-4.11.4-011", req "REQ-24301-4.11.4-012"]
def stopsOffsetBasic : Wake → Bool
  | .paging | .emergencyService | .emergencyPdn => true
  | _ => false

/-- Also an emergency services fallback and a new tracking area, besides the exception data and
IMSI offset cases below. -/
@[req "REQ-24301-4.11.4-013", req "REQ-24301-4.11.4-014"]
def stopsOffsetOther (w : Wake) : Bool :=
  stopsOffsetBasic w || match w with
    | .emergencyFallback | .newTrackingArea | .exceptionData | .imsiOffset => true
    | _ => false

/-- The exception data reason: the UE is allowed to use exception data reporting and has user data
of an exceptional event. -/
@[req "REQ-24301-4.11.4-015"]
def exceptionDataWake (allowed dataOfExceptionalEvent : Bool) : Option Wake :=
  if allowed && dataOfExceptionalEvent then some .exceptionData else none

/-- The IMSI offset reason: a MUSIM UE needs to request an IMSI offset value. -/
@[req "REQ-24301-4.11.4-016"]
def imsiOffsetWake (musim needsImsiOffset : Bool) : Option Wake :=
  if musim && needsImsiOffset then some .imsiOffset else none

/-- A UE using AC 11 to 15 too. -/
@[req "REQ-24301-4.11.4-017"]
def stopsOffset (w : Wake) : Bool := stopsOffsetOther w || w = .highPriorityAccess

/-- What the UE does about the offset timer for a reason to wake up. -/
structure WakeReaction where
  stopsOffsetTimer : Bool
  initiatesNasSignalling : Bool
  deriving DecidableEq, Repr

/-- For each of the reasons the UE stops the timer and initiates NAS signalling. -/
@[req "REQ-24301-4.11.4-009"]
def onWake (w : Wake) : WakeReaction := ⟨stopsOffset w, stopsOffset w⟩

/-- At expiry of the offset timer the UE updates the tracking area. -/
@[req "REQ-24301-4.11.4-018"]
def onOffsetExpiry (expired : Bool) : Option String :=
  if expired then some "TRACKING AREA UPDATE REQUEST" else none

/-- Whether the UE must report the end of the unavailability period: not when the EUPR bit says
it need not, and, if an offset timer was started (`offsetTimerExpired` is then `some`), only once
it has expired. -/
@[req "REQ-24301-4.11.4-020"]
def updateOnReturn (euprNotNeeded periodEnded inRegistrationArea : Bool)
    (offsetTimerExpired : Option Bool) : Bool :=
  !euprNotNeeded && periodEnded && inRegistrationArea && offsetTimerExpired.all id

/-- What a UE that need not report the end of the period does on its return to coverage. -/
structure SilentReturn where
  choosesRegisteredSubstate : Bool
  updateRequiredAtPeriodEnd : Bool
  deriving DecidableEq, Repr

/-- With "UE does not need to report end of unavailability period", on return to coverage in a TAI
of the list. -/
@[req "REQ-24301-4.11.4-019"]
def returnWithoutReport (euprNotNeeded inTaiList : Bool) : Option SilentReturn :=
  if euprNotNeeded && inTaiList then some ⟨true, false⟩ else none

/-- What the UE does when it comes out of the unavailability period. -/
inductive LeavingAction where
  | activateAccessStratum
  | trackingAreaUpdate
  deriving DecidableEq, Repr

/-- It activates a deactivated AS layer and may update the tracking area. -/
@[req "REQ-24301-4.11.4-025"]
def onLeavingPeriod (asDeactivated choosesUpdate : Bool) : List LeavingAction :=
  (if asDeactivated then [.activateAccessStratum] else []) ++
    (if choosesUpdate then [.trackingAreaUpdate] else [])

/-- The NAS timers of clause 4.11.4: those named as kept, and all others. -/
inductive NasTimer where
  | t3451 | t3452 | t3412 | t3324 | t3346 | t3396 | t3444 | t3445 | t3447 | t3448 | backoff
  | t3245 | t3247
  /-- The periodic search for HPLMN, EHPLMN or higher prioritized PLMNs. -/
  | timerT
  | tSense | timerTd | timerTe | timerTh
  /-- The entry of "PLMNs not allowed to operate at the present UE location". -/
  | notAllowedPlmn
  /-- The entry of "LSP PLMNs not allowed to operate at the present UE location". -/
  | notAllowedLspPlmn
  | other
  deriving DecidableEq, Repr

/-- Only the named timers keep running. -/
def keptInUnavailability : NasTimer → Bool
  | .other => false
  | _ => true

/-- The effect of activating the unavailability period. -/
structure Activation where
  running : List NasTimer
  stopped : List NasTimer
  /-- The procedures of the stopped timers. -/
  aborted : List String
  attachAttemptCounter : Nat
  trackingAreaUpdatingAttemptCounter : Nat
  serviceRequestAttemptCounter : Nat
  mayDeactivateAs : Bool
  deriving DecidableEq, Repr

/-- When the period is activated due to discontinuous coverage, the timers not named stop and their
procedures are aborted, the three attempt counters are reset and the AS may be deactivated. Each
running timer comes with the procedure that it belongs to. -/
@[req "REQ-24301-4.11.4-021"]
def onActivation (dueToDiscontinuousCoverage : Bool) (running : List (NasTimer × String)) :
    Option Activation :=
  if dueToDiscontinuousCoverage then
    let timers := running.map Prod.fst
    let ended := running.filter (!keptInUnavailability ·.1)
    some ⟨timers.filter keptInUnavailability, ended.map Prod.fst, ended.map Prod.snd, 0, 0, 0, true⟩
  else none

/-- After the successful update, the UE may deactivate the AS and enter
EMM-REGISTERED.NO-CELL-AVAILABLE: at once without a provided start, else only after the start. -/
@[req "REQ-24301-4.11.4-022", req "REQ-24301-4.11.4-023"]
def mayEnterNoCellAvailable (updateCompleted : Bool) (start : Option Nat) (now : Nat) : Bool :=
  updateCompleted && match start with
    | some s => s ≤ now
    | none => true

/-- The state after a local detach during the unavailability period. -/
inductive AfterLocalDetach where
  | deregisteredNoCellAvailable
  deriving DecidableEq, Repr

/-- A UE in the unavailability period that needs to detach may do so locally. -/
@[req "REQ-24301-4.11.4-024"]
def localDetach (unavailable needsDetach choosesLocal : Bool) : Option AfterLocalDetach :=
  if unavailable && needsDetach && choosesLocal then some .deregisteredNoCellAvailable else none

/-! ## Store and Forward operation -/

/-- The messages the MME stores when a feeder link is needed. -/
inductive Uplink where
  | nasTransport
  | genericNasTransport
  | emmTransport
  | esmDataTransport
  | other
  deriving DecidableEq, Repr

/-- What happens at the MME: an uplink message arrives, or the feeder link becomes available. -/
inductive SfEvent where
  | uplink (m : Uplink) (needsFeeder : Bool)
  | feederAvailable
  deriving DecidableEq, Repr

/-- The messages the MME proceeds with now and those it keeps stored. -/
structure SfStep where
  proceeded : List Uplink
  stored : List Uplink
  deriving DecidableEq, Repr

/-- In S&F mode a listed message that needs the absent feeder link is stored; the stored messages
proceed when the feeder link becomes available. -/
@[req "REQ-24301-4.11.5.1-003"]
def mmeStep (sfMode feederUp : Bool) (stored : List Uplink) : SfEvent → SfStep
  | .uplink m needsFeeder =>
    if sfMode && needsFeeder && !feederUp && m != .other then ⟨[], stored ++ [m]⟩
    else ⟨[m], stored⟩
  | .feederAvailable => ⟨stored, []⟩

/-- The two wait timers. -/
structure Timers where
  t3451 : Option Nat
  t3452 : Option Nat
  deriving DecidableEq, Repr

/-- Which of the two wait timers. -/
inductive WaitTimer where
  | t3451
  | t3452
  deriving DecidableEq, Repr

/-- Starting one of the timers stops the other. -/
@[req "REQ-24301-4.11.5.2-001"]
def startTimer (_old : Timers) (which : WaitTimer) (v : Nat) : Timers :=
  match which with
  | .t3451 => ⟨some v, none⟩
  | .t3452 => ⟨none, some v⟩

/-- The value of T3452 after a reject with cause #83 without integrity protection: the received
one at the first attempt within the maximum, else the received one or a random value between 30
and 60 minutes. -/
@[req "REQ-24301-4.11.5.2-003", req "REQ-24301-4.11.5.2-004", req "REQ-24301-4.11.5.2-005"]
def t3452Value (attempt received maximum random : Nat) (useRandom : Bool) : Nat :=
  if attempt = 1 && received ≤ maximum then received
  else if useRandom then 1800 + random % 1801 else received

/-- A reject with cause #83 without integrity protection that includes the S&F wait time duration:
stop both timers and start T3452. -/
@[req "REQ-24301-4.11.5.2-002"]
def onReject (integrityProtected : Bool) (cause : Nat) (waitTime : Option Nat) (t : Timers) :
    Timers :=
  match waitTime with
  | some v => if !integrityProtected && cause = 83 then ⟨none, some v⟩ else t
  | none => t

/-- Where the UE may look after repeated rejects. -/
inductive Elsewhere where
  | searchCellOfAnotherTrackingArea
  | plmnSelection
  deriving DecidableEq, Repr

/-- After an implementation-specific number of attempts, at least one, the UE may search for a
cell of another tracking area or select a PLMN. -/
@[req "REQ-24301-4.11.5.2-006"]
def afterAttempts (attempts threshold : Nat) (choice : Option Elsewhere) : Option Elsewhere :=
  if 1 ≤ threshold && threshold ≤ attempts then choice else none

/-- The facts about an S&F cell where the UE would start a procedure. -/
structure Cell where
  areaInTaiList : Bool
  inBroadcastAreas : Bool
  /-- Same satellite ID as the cell from which the S&F parameters were received. -/
  sameSatellite : Bool
  /-- Same satellite ID as a cell over which MT signalling or MT data was received. -/
  sameSatelliteAsMt : Bool
  deriving DecidableEq, Repr

/-- While T3451 runs, no procedure in the TAI list unless the satellite is that of the parameters;
MT traffic allows procedures over its satellite too. -/
@[req "REQ-24301-4.11.5.2-007", req "REQ-24301-4.11.5.2-008"]
def blocked3451 (running : Bool) (c : Cell) : Bool :=
  running && c.areaInTaiList && !c.sameSatellite && !c.sameSatelliteAsMt

/-- While T3452 runs, no procedure in the areas broadcast when the parameters were received, or in
the TAI list when those areas were part of it. -/
@[req "REQ-24301-4.11.5.2-009", req "REQ-24301-4.11.5.2-010"]
def blocked3452 (running broadcastWasInList : Bool) (c : Cell) : Bool :=
  running && if broadcastWasInList then c.areaInTaiList else c.inBroadcastAreas

/-- The events that may stop the wait timers. A success is a successful attach or tracking area
update. -/
inductive StopEvent where
  | successNonSfCell
  | successSfCell (inTaiList inBroadcastAreas : Bool)
  | successNewPlmn
  | paging
  | intersystemChangeFromS1
  | detachRequest
  deriving DecidableEq, Repr

/-- The timers stop on the listed events; a success in an S&F cell counts outside the TAI list when
the broadcast areas were part of it, and outside the broadcast areas otherwise. -/
@[req "REQ-24301-4.11.5.2-011", req "REQ-24301-4.11.5.2-012", req "REQ-24301-4.11.5.2-013"]
def onStopEvent (t : Timers) (e : StopEvent) (broadcastWasInList : Bool) : Timers :=
  match e with
  | .successSfCell inTaiList inBroadcastAreas =>
    if (if broadcastWasInList then !inTaiList else !inBroadcastAreas) then ⟨none, none⟩ else t
  | .successNonSfCell | .successNewPlmn | .paging | .intersystemChangeFromS1 | .detachRequest =>
    ⟨none, none⟩

/-- What the UE stores from the S&F parameters. -/
structure Stored where
  monitoringList : Option (List Nat)
  deliveryTime : Option Nat
  deriving DecidableEq, Repr

/-- The SFMLI field: present list replaces the stored one, "delete" removes it. -/
inductive Sfmli where
  | present (list : List Nat)
  | deleteStored
  | unchanged
  deriving DecidableEq, Repr

/-- Store the parameters of the current PLMN. The UE may or may not keep a provided list or
delivery time; the previous value is deleted in both cases. -/
@[req "REQ-24301-4.11.5.3-001", req "REQ-24301-4.11.5.3-002", req "REQ-24301-4.11.5.3-003"]
def storeParameters (s : Stored) (f : Sfmli) (delivery : Option Nat)
    (keepsList keepsDelivery : Bool) : Stored :=
  { monitoringList := match f with
      | .present l => if keepsList then some l else none
      | .deleteStored => none
      | .unchanged => s.monitoringList
    deliveryTime := match delivery with
      | some d => if keepsDelivery then some d else none
      | none => s.deliveryTime }

end FiveGLean.TS24301.Coverage
