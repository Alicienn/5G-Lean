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

/-- The MME takes the values given, a missing start being the reception time, and may send both
back. -/
@[req "REQ-24301-4.11.4-002", req "REQ-24301-4.11.4-003", req "REQ-24301-4.11.4-004",
  req "REQ-24301-4.11.4-005"]
def mmeAccepts (report : Info) (receivedAt : Nat) : Info :=
  { report with start := some (report.start.getD receivedAt) }

/-- The MME may adapt T3412, eDRX and PSM values to the offset and the period. -/
@[req "REQ-24301-4.11.4-006"]
def periodicValue (configured offset : Nat) (info : Info) : Nat :=
  max configured (info.duration.getD 0 + offset)

/-- The random offset is at most the stored maximum; the update is sent that long before the
coverage is lost. -/
@[req "REQ-24301-4.11.4-007"]
def sendTime (lossTime maxOffset random : Nat) : Nat := lossTime - random % (maxOffset + 1)

/-- While the offset timer runs the UE attempts to update and sends no NAS signalling. -/
@[req "REQ-24301-4.11.4-008"]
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
@[req "REQ-24301-4.11.4-009", req "REQ-24301-4.11.4-010", req "REQ-24301-4.11.4-011",
  req "REQ-24301-4.11.4-012"]
def stopsOffsetBasic : Wake → Bool
  | .paging | .emergencyService | .emergencyPdn => true
  | _ => false

/-- All reasons to stop the timer and initiate signalling. -/
@[req "REQ-24301-4.11.4-013", req "REQ-24301-4.11.4-014", req "REQ-24301-4.11.4-015",
  req "REQ-24301-4.11.4-016"]
def stopsOffsetOther (w : Wake) : Bool :=
  stopsOffsetBasic w || match w with
    | .emergencyFallback | .newTrackingArea | .exceptionData | .imsiOffset => true
    | _ => false

/-- A UE using AC 11 to 15 too. -/
@[req "REQ-24301-4.11.4-017"]
def stopsOffset (w : Wake) : Bool := stopsOffsetOther w || w = .highPriorityAccess

/-- At expiry of the offset timer the UE updates the tracking area. -/
@[req "REQ-24301-4.11.4-018"]
def onOffsetExpiry (expired : Bool) : Option String :=
  if expired then some "TRACKING AREA UPDATE REQUEST" else none

/-- Whether the UE must report the end of the unavailability period: not when the EUPR bit says
it need not. -/
@[req "REQ-24301-4.11.4-019", req "REQ-24301-4.11.4-020", req "REQ-24301-4.11.4-025"]
def updateOnReturn (euprNotNeeded periodEnded inRegistrationArea offsetExpired : Bool) : Bool :=
  !euprNotNeeded && periodEnded && inRegistrationArea && offsetExpired

/-- On activation of the period the NAS timers stop, except those listed (here a parameter), and
the attempt counters restart. -/
@[req "REQ-24301-4.11.4-021"]
def onActivation (running : List String) (kept : String → Bool) : List String × (Nat × Nat × Nat) :=
  (running.filter kept, (0, 0, 0))

/-- The AS may be deactivated after the procedure, or only after the start time when one was
given. -/
@[req "REQ-24301-4.11.4-022", req "REQ-24301-4.11.4-023"]
def mayDeactivateAs (start : Option Nat) (now : Nat) : Bool :=
  match start with
  | some s => s ≤ now
  | none => true

/-- A detach during the period may be local. -/
@[req "REQ-24301-4.11.4-024"]
def localDetachAllowed (unavailable needsDetach : Bool) : Bool := unavailable && needsDetach

/-! ## Store and Forward operation -/

/-- Support is optional on both sides. -/
@[req "REQ-24301-4.11.5.1-001", req "REQ-24301-4.11.5.1-002"]
def sfAvailable (ue net : Bool) : Bool := ue && net

/-- The messages the MME stores when a feeder link is needed. -/
inductive Uplink where
  | nasTransport
  | genericNasTransport
  | emmTransport
  | esmDataTransport
  | other
  deriving DecidableEq, Repr

/-- Store and proceed later when the feeder link is missing. -/
@[req "REQ-24301-4.11.5.1-003"]
def mmeStores (sfMode needsFeeder feederAvailable : Bool) (m : Uplink) : Bool :=
  sfMode && needsFeeder && !feederAvailable && m != .other

/-- The two wait timers. -/
structure Timers where
  t3451 : Option Nat
  t3452 : Option Nat
  deriving DecidableEq, Repr

/-- Starting one stops the other. -/
@[req "REQ-24301-4.11.5.2-001"]
def start3451 (_t : Timers) (v : Nat) : Timers := ⟨some v, none⟩

/-- The value of T3452 after a reject with cause #83 without integrity protection: the received
one at the first attempt within the maximum, else the received one or a random value between 30
and 60 minutes. -/
@[req "REQ-24301-4.11.5.2-003", req "REQ-24301-4.11.5.2-004", req "REQ-24301-4.11.5.2-005"]
def t3452Value (attempt received maximum random : Nat) (useRandom : Bool) : Nat :=
  if attempt = 1 && received ≤ maximum then received
  else if useRandom then 1800 + random % 1801 else received

/-- Stop both and start T3452. -/
@[req "REQ-24301-4.11.5.2-002"]
def on83 (_t : Timers) (v : Nat) : Timers := ⟨none, some v⟩

/-- After enough attempts the UE may look elsewhere. -/
@[req "REQ-24301-4.11.5.2-006"]
def mayLeave (attempts threshold : Nat) : Bool := 1 ≤ threshold && threshold ≤ attempts

/-- The facts about an S&F cell where the UE would start a procedure. -/
structure Cell where
  areaInTaiList : Bool
  inBroadcastAreas : Bool
  sameSatellite : Bool
  deriving DecidableEq, Repr

/-- While T3451 runs, no procedure in the TAI list unless the satellite is the same; MT traffic
over that satellite allows it. -/
@[req "REQ-24301-4.11.5.2-007", req "REQ-24301-4.11.5.2-008"]
def blocked3451 (running mtReceived : Bool) (c : Cell) : Bool :=
  running && c.areaInTaiList && !c.sameSatellite && !(mtReceived && c.sameSatellite)

/-- While T3452 runs, no procedure in the areas broadcast when the parameters were received, or in
the TAI list when those areas were part of it. -/
@[req "REQ-24301-4.11.5.2-009", req "REQ-24301-4.11.5.2-010"]
def blocked3452 (running broadcastWasInList : Bool) (c : Cell) : Bool :=
  running && if broadcastWasInList then c.areaInTaiList else c.inBroadcastAreas

/-- Where a successful attach or update took place. -/
inductive Success where
  | nonSfCell
  | sfCellOutsideList
  deriving DecidableEq, Repr

/-- The timers stop on a success through another kind of cell or area. -/
@[req "REQ-24301-4.11.5.2-011", req "REQ-24301-4.11.5.2-012", req "REQ-24301-4.11.5.2-013"]
def onSuccess (t : Timers) (s : Success) (broadcastWasInList : Bool) : Timers :=
  match s with
  | .nonSfCell => ⟨none, none⟩
  | .sfCellOutsideList => if broadcastWasInList then ⟨none, none⟩ else t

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

/-- Store the parameters of the current PLMN. -/
@[req "REQ-24301-4.11.5.3-001", req "REQ-24301-4.11.5.3-002", req "REQ-24301-4.11.5.3-003"]
def storeParameters (s : Stored) (f : Sfmli) (delivery : Option Nat) : Stored :=
  { monitoringList := match f with
      | .present l => some l
      | .deleteStored => none
      | .unchanged => s.monitoringList
    deliveryTime := match delivery with
      | some d => some d
      | none => s.deliveryTime }

end FiveGLean.TS24301.Coverage
