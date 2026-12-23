/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.273 clauses 4.1, 5.5, 5.6 and 5.8: location requests, QoS and events

The kinds of location request, the LCS QoS classes, the deferred events (periodic, area,
motion) with their report timing, the attributes of requests and responses, charging and
the IMS entry point.
-/

namespace FiveGLean.TS23273.Requests

open FiveGLean.Spec

/-! ## Request kinds and requesters (4.1) -/

/-- Who asks for the location: the three kinds of location request. -/
@[req "REQ-23273-4.1-008"]
inductive RequestKind where
  /-- Mobile terminated: an LCS client or AF asks for the location of a target UE. -/
  | mtLr
  /-- Mobile originated: the UE asks. -/
  | moLr
  /-- Network induced: the serving network asks, for regulatory services. -/
  | niLr
  deriving DecidableEq, Repr

/-- Whether a request is answered within a short time or with later event reports. -/
inductive Timing where
  | immediate
  | deferred
  deriving DecidableEq, Repr

/-- An immediate request may be NI-LR, MT-LR or MO-LR; a deferred request is mobile
terminated. -/
@[req "REQ-23273-4.1-009" "REQ-23273-4.1-010" "REQ-23273-4.1-011"]
def admissible : RequestKind → Timing → Bool
  | _, .immediate => true
  | .mtLr, .deferred => true
  | _, .deferred => false

/-- The consumer of a location request. -/
inductive Requester where
  | lcsClient | externalAf | internalAf | controlPlaneNf
  deriving DecidableEq, Repr

/-- The PLMN or SNPN accepts requests for one target UE or a group from any of these. -/
@[req "REQ-23273-4.1-003"]
structure LocationRequest where
  requester : Requester
  kind : RequestKind
  timing : Timing
  targets : List String
  /-- A response time in seconds asked through the QoS. -/
  responseTime : Option Nat := none
  deriving DecidableEq, Repr

/-! ## Target areas (4.1) -/

/-- A target area given by the client as a geographical shape or a geopolitical name. -/
@[req "REQ-23273-4.1-012"]
inductive TargetArea where
  | geographical (shape : List (Int × Int))
  | geopolitical (name : String)
  deriving Repr

/-- The PLMN translates a target area into identities of cells or tracking areas. -/
@[req "REQ-23273-4.1-013"]
def translateArea (cellsOfShape : List (Int × Int) → List Nat)
    (shapeOfName : String → List (Int × Int)) : TargetArea → List Nat
  | .geographical s => cellsOfShape s
  | .geopolitical n => cellsOfShape (shapeOfName n)

/-- The additional check that the UE is within the provisioned target area: a report is
forwarded only when the estimate is inside, if the check was asked. -/
@[req "REQ-23273-4.1-014"]
def passesAreaCheck (checkAsked : Bool) (inArea : Bool) : Bool := !checkAsked || inArea

/-! ## Events and their reports (4.1) -/

/-- The deferred events. -/
inductive EventKind where
  | area | motion | periodic
  deriving DecidableEq, Repr

/-- One report or many. -/
@[req "REQ-23273-4.1-015" "REQ-23273-4.1-022"]
inductive Repetition where
  | once
  | multiple
  deriving DecidableEq, Repr

/-- A report of a detected event. It always says which event occurred; the location
estimate is carried only when it was asked for. -/
@[req "REQ-23273-4.1-016" "REQ-23273-4.1-023"]
structure EventReport where
  event : EventKind
  estimate : Option (Int × Int) := none
  deriving DecidableEq, Repr

/-- Build the report: a motion or area report carries the estimate only when requested. -/
@[req "REQ-23273-4.1-017" "REQ-23273-4.1-024"]
def mkReport (e : EventKind) (wantEstimate : Bool) (estimate : Option (Int × Int)) :
    EventReport :=
  { event := e, estimate := if wantEstimate then estimate else none }

/-- A report without a request for the location never carries it. -/
theorem mkReport_no_estimate (e : EventKind) (l : Option (Int × Int)) :
    (mkReport e false l).estimate = none := rfl

/-- What the UE does with a detected event when it can or cannot send now. -/
structure Pending where
  queue : List EventReport := []
  /-- The periodic timer is running for the next event. -/
  timerRunning : Bool := false
  deriving Repr

/-- A detected event is sent now if possible; otherwise it is kept and sent later, whether
or not the event still applies then. -/
@[req "REQ-23273-4.1-018" "REQ-23273-4.1-025" "REQ-23273-4.1-020"]
def detect (canSend : Bool) (r : EventReport) (p : Pending) : Pending × List EventReport :=
  if canSend then
    ({ queue := [], timerRunning := r.event == .periodic }, p.queue ++ [r])
  else ({ p with queue := p.queue ++ [r] }, [])

/-- When the UE can send again, all kept reports go out and the periodic timer restarts. -/
def flush (p : Pending) : Pending × List EventReport :=
  ({ queue := [], timerRunning := p.queue.any (fun r => r.event == .periodic) }, p.queue)

/-- No detected event is lost: it is either sent or still queued. -/
theorem detect_keeps (c : Bool) (r : EventReport) (p : Pending) :
    r ∈ (detect c r p).1.queue ∨ r ∈ (detect c r p).2 := by
  cases c <;> simp [detect]

/-- After the flush, every report that was waiting has been sent. -/
theorem flush_sends (p : Pending) (r : EventReport) (h : r ∈ p.queue) : r ∈ (flush p).2 := h

/-- The maximum reporting time: silence longer than it means the UE may no longer support
the event, for instance because it was switched off. -/
@[req "REQ-23273-4.1-019" "REQ-23273-4.1-026"]
def eventReportingAborted (lastReport now maxReportingTime : Nat) : Bool :=
  decide (lastReport + maxReportingTime < now)

/-- A report within the maximum reporting time keeps the reporting alive. -/
theorem not_aborted_of_recent (last now T : Nat) (h : now ≤ last + T) :
    eventReportingAborted last now T = false := by
  simp [eventReportingAborted, h]

/-- The duration of periodic reporting is the number of reports times the interval, even
if reports are delayed. -/
@[req "REQ-23273-4.1-021"]
def periodicDuration (numberOfReports interval : Nat) : Nat := numberOfReports * interval

/-! ## QoS (4.1) -/

/-- The three LCS QoS classes. -/
inductive QosClass where
  | bestEffort | multipleQos | assured
  deriving DecidableEq, Repr

/-- The accuracy the client asks for, in metres: a primary value and, for the multiple QoS
class, less stringent values, the last one being the minimum. -/
structure Accuracy where
  horizontal : Nat
  vertical : Option Nat := none
  deriving DecidableEq, Repr

/-- An estimate satisfies an accuracy when its uncertainty is within both bounds. -/
def Accuracy.metBy (a : Accuracy) (h v : Nat) : Bool :=
  decide (h ≤ a.horizontal) && a.vertical.all (fun bound => decide (v ≤ bound))

/-- The QoS of a request: class, primary accuracy, fallbacks from stringent to minimum. -/
structure Qos where
  cls : QosClass
  primary : Accuracy
  fallbacks : List Accuracy := []
  deriving Repr

/-- The accuracies, from the most stringent to the least. Only the multiple QoS class uses
the fallbacks. -/
def Qos.levels (q : Qos) : List Accuracy :=
  match q.cls with
  | .multipleQos => q.primary :: q.fallbacks
  | _ => [q.primary]

/-- The outcome of checking an estimate against the request. -/
inductive Outcome where
  /-- Returned, meeting the accuracy of the given level. -/
  | returned (level : Nat)
  /-- Best effort only: returned with the indication that the QoS was not met. -/
  | returnedNotMet
  /-- Discarded; an error cause is sent instead. -/
  | discarded
  deriving DecidableEq, Repr

/-- Index of the first level that an estimate of uncertainty `h`, `v` meets. -/
def firstMet (levels : List Accuracy) (h v : Nat) : Option Nat :=
  levels.findIdx? (fun a => a.metBy h v)

/-- Evaluate an estimate. Every class tries to meet the accuracy; a best effort estimate is
still returned when it misses, marked as such; assured and multiple discard it. -/
@[req "REQ-23273-4.1-027" "REQ-23273-4.1-028" "REQ-23273-4.1-029" "REQ-23273-4.1-030"]
def evaluate (q : Qos) (h v : Nat) : Outcome :=
  match firstMet q.levels h v with
  | some i => .returned i
  | none =>
    match q.cls with
    | .bestEffort => .returnedNotMet
    | _ => .discarded

/-- Best effort never discards an obtained estimate. -/
@[req "REQ-23273-4.1-028"]
theorem bestEffort_never_discards (q : Qos) (h v : Nat) (hc : q.cls = .bestEffort) :
    evaluate q h v ≠ .discarded := by
  unfold evaluate
  rw [hc]
  split <;> simp

/-- An estimate that is returned at level `i` meets the accuracy of that level. -/
theorem returned_meets (q : Qos) (h v i : Nat) (hr : evaluate q h v = .returned i) :
    ∃ a, q.levels[i]? = some a ∧ a.metBy h v = true := by
  unfold evaluate at hr
  split at hr
  · rename_i j hj
    cases hr
    unfold firstMet at hj
    rw [List.findIdx?_eq_some_iff_getElem] at hj
    obtain ⟨hlt, hm, _⟩ := hj
    exact ⟨q.levels[i], by simp [hlt], hm⟩
  · split at hr <;> simp at hr

/-- With assured or multiple QoS, an estimate meeting no level is discarded. -/
@[req "REQ-23273-4.1-031" "REQ-23273-4.1-032"]
theorem unmet_is_discarded (q : Qos) (h v : Nat) (hc : q.cls ≠ .bestEffort)
    (hn : ∀ a ∈ q.levels, a.metBy h v = false) : evaluate q h v = .discarded := by
  have hf : firstMet q.levels h v = none := by
    rw [firstMet, List.findIdx?_eq_none_iff]
    exact hn
  unfold evaluate
  rw [hf]
  cases hk : q.cls with
  | bestEffort => exact absurd hk hc
  | multipleQos => rfl
  | assured => rfl

/-- The accuracy of an LCS client or an AF, given by value or by a named reference such as a
PLMN identity. -/
@[req "REQ-23273-4.1-033" "REQ-23273-4.1-034"]
inductive RequestedAccuracy where
  | value (a : Accuracy)
  | reference (name : String)
  deriving Repr

/-- An LCS client can only give a value; an AF may also give a reference. -/
def RequestedAccuracy.allowedFor (fromAf : Bool) : RequestedAccuracy → Bool
  | .value _ => true
  | .reference _ => fromAf

/-! ## Access type and capabilities (4.1) -/

/-- The access type used for positioning. -/
inductive AccessType where
  | threeGpp | nonThreeGpp
  deriving DecidableEq, Repr

/-- The access type is chosen among those that can meet the QoS and that the operator
policy allows. -/
@[req "REQ-23273-4.1-002"]
def selectAccess (canMeetQos allowedByPolicy : AccessType → Bool) : Option AccessType :=
  [AccessType.threeGpp, AccessType.nonThreeGpp].find?
    (fun a => canMeetQos a && allowedByPolicy a)

/-- A selected access meets the QoS and the policy. -/
theorem selectAccess_sound (f g : AccessType → Bool) (a : AccessType)
    (h : selectAccess f g = some a) : f a = true ∧ g a = true := by
  have := List.find?_some h
  simpa [Bool.and_eq_true] using this

/-- The position methods: RAT dependent ones use 3GPP measurements, RAT independent ones
may rely on other information. -/
@[req "REQ-23273-4.1-001"]
inductive PositionMethodClass where
  | ratDependent | ratIndependent
  deriving DecidableEq, Repr

/-- The capabilities of a target UE, reported at the AS, NAS and application levels, and
the privacy support a UE may offer on behalf of its user. -/
@[req "REQ-23273-4.1-005" "REQ-23273-4.1-006"]
structure UeCapabilities where
  accessStratum : List String := []
  nas : List String := []
  positioningProtocol : List String := []
  privacyNotification : Bool := false
  deriving Repr

/-! ## Attributes of requests and responses (5.5) -/

/-- The requested type of location. -/
@[req "REQ-23273-5.5-035"]
inductive LocationType where
  | current | currentOrLast | initial
  deriving DecidableEq, Repr

/-- Current location only for a deferred request; the others are for immediate requests. -/
def LocationType.allowedIn : LocationType → Timing → Bool
  | .current, _ => true
  | _, .immediate => true
  | _, .deferred => false

/-- The event definition of a deferred request. -/
@[req "REQ-23273-5.5-007" "REQ-23273-5.5-009" "REQ-23273-5.5-019" "REQ-23273-5.5-028"]
inductive EventDefinition where
  | ueAvailable
  | area (trigger : String) (repetition : Repetition) (minInterval duration maxInterval
      maxSampling : Nat) (wantEstimate : Bool) (checkArea : Bool)
  | motion (linearDistance : Nat) (repetition : Repetition) (minInterval duration
      maxInterval maxSampling : Nat) (wantEstimate : Bool)
  | periodic (interval total : Nat)
  deriving Repr

/-- The consistency rules of an event definition: intervals ordered, and the location
estimate is mandatory when the additional area check is asked. -/
@[req "REQ-23273-5.5-010" "REQ-23273-5.5-011" "REQ-23273-5.5-018"]
def EventDefinition.wellFormed : EventDefinition → Bool
  | .ueAvailable => true
  | .area _ _ mi _ ma _ w c => decide (mi ≤ ma) && (!c || w)
  | .motion _ _ mi _ ma _ _ => decide (mi ≤ ma)
  | .periodic i n => decide (0 < i) && decide (0 < n)

/-- Optional parameters of an area event. -/
@[req "REQ-23273-5.5-012" "REQ-23273-5.5-013" "REQ-23273-5.5-014" "REQ-23273-5.5-015"]
structure AreaParameters where
  repetition : Repetition := .once
  minInterval : Nat := 0
  wantEstimate : Bool := false
  duration : Nat := 0
  deriving Repr

/-- Timing bounds of an area event. -/
@[req "REQ-23273-5.5-016" "REQ-23273-5.5-017"]
structure AreaTiming where
  maxInterval : Nat
  maxSampling : Nat
  deriving Repr

/-- Parameters of a motion event. -/
@[req "REQ-23273-5.5-020" "REQ-23273-5.5-021" "REQ-23273-5.5-022" "REQ-23273-5.5-023"]
structure MotionParameters where
  linearDistance : Nat
  repetition : Repetition := .once
  minInterval : Nat := 0
  deriving Repr

/-- Further parameters of a motion event. -/
@[req "REQ-23273-5.5-024" "REQ-23273-5.5-025" "REQ-23273-5.5-026" "REQ-23273-5.5-027"]
structure MotionReporting where
  wantEstimate : Bool := false
  duration : Nat := 0
  maxInterval : Nat := 0
  maxSampling : Nat := 0
  deriving Repr

/-- Parameters of periodic reporting, with the validity of the request. -/
@[req "REQ-23273-5.5-029" "REQ-23273-5.5-030" "REQ-23273-5.5-031" "REQ-23273-5.5-032"]
structure PeriodicParameters where
  interval : Nat
  total : Nat
  startTime : Option Nat := none
  stopTime : Option Nat := none
  deriving Repr

/-- The request is within its validity time. -/
def PeriodicParameters.valid (p : PeriodicParameters) (now : Nat) : Bool :=
  p.startTime.all (fun s => decide (s ≤ now)) && p.stopTime.all (fun s => decide (now ≤ s))

/-- The attributes identifying the request. -/
@[req "REQ-23273-5.5-002" "REQ-23273-5.5-003" "REQ-23273-5.5-004" "REQ-23273-5.5-005"]
structure RequestIdentity where
  target : String
  clientId : String
  serviceIdentity : Option Nat := none
  codeword : Option String := none
  deriving Repr

/-- The optional quality and result attributes of a request. -/
@[req "REQ-23273-5.5-034" "REQ-23273-5.5-036" "REQ-23273-5.5-037" "REQ-23273-5.5-038"]
structure RequestOptions where
  qos : Option (QosClass × Nat) := none
  supportedShapes : List String := []
  wantVelocity : Bool := false
  priority : Option Nat := none
  deriving Repr

/-- Further optional attributes, mostly for LCS clients using the OMA MLP protocol. -/
@[req "REQ-23273-5.5-039" "REQ-23273-5.5-040" "REQ-23273-5.5-041" "REQ-23273-5.5-047"]
structure ClientOptions where
  serviceCoverage : List Nat := []
  maximumAge : Option Nat := none
  localReference : Option String := none
  responseMethod : Option String := none
  deriving Repr

/-- The area of a request from a client using OMA MLP. -/
@[req "REQ-23273-5.5-042" "REQ-23273-5.5-043" "REQ-23273-5.5-044" "REQ-23273-5.5-045"]
inductive ClientArea where
  | shape (gad : String)
  | localSystem (name : String)
  | countryCode (e164 : Nat)
  | plmn (id : String)
  | geopolitical (name : String)
  deriving Repr

/-- The remaining MLP attributes: a named area, the scheduled time and interval. -/
@[req "REQ-23273-5.5-046" "REQ-23273-5.5-048" "REQ-23273-5.5-033"]
structure ScheduleOptions where
  area : Option ClientArea := none
  scheduledTime : Option Nat := none
  periodicInterval : Option Nat := none
  deriving Repr

/-- User plane reporting from the UE to the client: the request, the client address and the
security information. -/
@[req "REQ-23273-5.5-049" "REQ-23273-5.5-050" "REQ-23273-5.5-051" "REQ-23273-5.5-052"]
structure UserPlaneReporting where
  requested : Bool
  clientAddress : Option String
  securityInfo : Option String
  deriving Repr

/-- A user plane request is usable only with an address and security information. -/
@[req "REQ-23273-5.5-053"]
def UserPlaneReporting.usable (u : UserPlaneReporting) : Bool :=
  u.requested && u.clientAddress.isSome && u.securityInfo.isSome

/-- The location attributes of a response. -/
@[req "REQ-23273-5.5-054" "REQ-23273-5.5-055" "REQ-23273-5.5-056" "REQ-23273-5.5-057"]
structure ResponseLocation where
  estimate : Option (Int × Int)
  velocity : Option (Int × Int) := none
  method : Option String := none
  deriving Repr

/-- The velocity is returned only if asked and available. -/
@[req "REQ-23273-5.5-056"]
def responseVelocity (asked : Bool) (available : Option (Int × Int)) : Option (Int × Int) :=
  if asked then available else none

/-- The status attributes of a response. -/
@[req "REQ-23273-5.5-058" "REQ-23273-5.5-059" "REQ-23273-5.5-060" "REQ-23273-5.5-061"]
structure ResponseStatus where
  timestamp : Option Nat := none
  areaStatus : Option String := none
  deferredAck : Bool := false
  requestId : Option Nat := none
  deriving Repr

/-- The event indications of a response. -/
@[req "REQ-23273-5.5-063" "REQ-23273-5.5-064" "REQ-23273-5.5-065" "REQ-23273-5.5-066"]
inductive ResponseEvent where
  | periodic | motion | deferredActivated | maxIntervalExpired | cumulative
  deriving DecidableEq, Repr

/-- The indication of a cumulative event over the user plane. -/
@[req "REQ-23273-5.5-067"]
def cumulativeIndication (viaUserPlane : Bool) : Option ResponseEvent :=
  if viaUserPlane then some .cumulative else none

/-- "QoS not met" is indicated only for a best effort request whose QoS was not met. -/
@[req "REQ-23273-5.5-062"]
def qosNotMetIndication (q : Qos) (h v : Nat) : Bool := evaluate q h v == .returnedNotMet

/-- Only best effort requests carry the indication. -/
theorem qosNotMet_bestEffort (q : Qos) (h v : Nat) (hn : qosNotMetIndication q h v = true) :
    q.cls = .bestEffort := by
  simp only [qosNotMetIndication, evaluate, beq_iff_eq] at hn
  split at hn
  · simp at hn
  · cases hc : q.cls <;> rw [hc] at hn <;> simp_all

/-- The response may also use the information attributes of the request. -/
@[req "REQ-23273-5.5-068" "REQ-23273-8.5-001"]
structure ResponseAttributes where
  echoed : Option RequestIdentity := none
  location : ResponseLocation
  status : ResponseStatus := {}
  deriving Repr

/-! ## Exposure to AFs, charging, IMS (5.5, 5.6, 5.8) -/

/-- An AF that may not talk to the GMLC or AMF goes through the NEF, possibly with CAPIF. -/
@[req "REQ-23273-5.5-001"]
def afEntryPoint (mayInteractDirectly : Bool) : String :=
  if mayInteractDirectly then "GMLC/AMF" else "NEF (CAPIF)"

/-- The networks that collect charging information: home and visited when roaming. -/
@[req "REQ-23273-5.6-001"]
def chargingCollectors (home visited : String) : List String :=
  if home == visited then [home] else [home, visited]

/-- When roaming, both networks collect charging information. -/
theorem roaming_charges_both (home visited : String) (h : home ≠ visited) :
    home ∈ chargingCollectors home visited ∧ visited ∈ chargingCollectors home visited := by
  have hb : (home == visited) = false := by simpa using h
  simp [chargingCollectors, hb]

/-- The H-GMLC translates a SIP URI or TEL URL of the IMS into the SUPI. -/
@[req "REQ-23273-5.8-001"]
def resolveImsIdentity (directory : List (String × String)) (uri : String) : Option String :=
  directory.lookup uri

/-! ## EPC interworking targets and ML models (4.2.3, 4.3.1, 4.3.2) -/

/-- The core network that serves the target of an MT-LR received at the 5GC GMLC. -/
inductive ServingCore where
  | fiveGc | epc
  deriving DecidableEq, Repr

/-- During interworking one common interface takes the request of the LCS client or AF, and
the 5GC GMLC handles it according to whether the target is served by 5GC or EPC. -/
@[req "REQ-23273-4.1-007" "REQ-23273-4.2.3-001"]
def routeRequest : ServingCore → String
  | .fiveGc => "5GC-MT-LR"
  | .epc => "EPC-MT-LR"

/-- The LMF may use a trained ML model among its positioning methods. -/
@[req "REQ-23273-4.2.3-002"]
inductive Method where
  | classical (name : String)
  | mlModel (modelId : Nat)
  deriving DecidableEq, Repr

/-- The access network supports geographical and local co-ordinates. -/
@[req "REQ-23273-4.3.1-001"]
inductive Coordinates where
  | geographical (lat lon : Int)
  | local_ (x y : Int) (reference : String)
  deriving DecidableEq, Repr

end FiveGLean.TS23273.Requests
