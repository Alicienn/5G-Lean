/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29518.EventExposure

/-!
# TS 23.502: event exposure (clauses 4.15.1 to 4.15.4)

Executable model of the subscription rules of the Event Exposure framework, the
monitoring events through UDM, NEF and AMF, bulk subscriptions, downlink data
delivery status, UE addressing information and UPF event exposure. The AMF event
service itself is modelled in `FiveGLean/TS29518/EventExposure.lean`, whose
identifier types are reused.
-/

namespace FiveGLean.TS23502.Exposure

open FiveGLean.Spec
open FiveGLean.TS29518.EventExposure (SubscriptionId Snssai Dnn Timestamp)

/-- Target of event reporting. -/
inductive Target where
  | ue (id : Nat)
  | pduSession (ue session : Nat)
  | group (id : Nat)
  | anyUe
  deriving DecidableEq, Repr

/-- One subscribed event with its own filter information. -/
structure Event where
  id : Nat
  filter : Option Nat
  deriving DecidableEq, Repr

/-- A subscription: filters per event, one common target and optional reporting
parameters. -/
structure Subscription where
  events : List Event
  target : Target
  expiry : Option Timestamp
  muted : Bool
  maxReports : Option Nat
  maxDuration : Option Nat
  groupGuard : Option Nat
  deriving DecidableEq, Repr

/-- Each event keeps its own filter while all share the subscription's target. -/
@[req "REQ-23502-4.15.1-001" "REQ-23502-4.15.1-002"]
def targetsOf (s : Subscription) : List (Nat × Option Nat × Target) :=
  s.events.map fun e => (e.id, e.filter, s.target)

/-- All events of a subscription have the same target. -/
theorem targetsOf_target (s : Subscription) : ∀ x ∈ targetsOf s, x.2.2 = s.target := by
  intro x hx
  simp only [targetsOf, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

/-- A subscription is active until its expiry time. -/
def active (s : Subscription) (now : Timestamp) : Bool :=
  match s.expiry with
  | some t => now < t
  | none => true

/-- A modification adds or removes events and changes filters. -/
@[req "REQ-23502-4.15.1-005"]
def modify (s : Subscription) (add : List Event) (remove : List Nat) : Subscription :=
  { s with events :=
      (s.events.filter fun e => !(remove.contains e.id || add.any (·.id == e.id))) ++ add }

/-- Removed events are gone. -/
theorem modify_removes (s : Subscription) (rm : List Nat) :
    ∀ e ∈ (modify s [] rm).events, rm.contains e.id = false := by
  intro e he
  simp only [modify, List.any_nil, Bool.or_false, List.append_nil, List.mem_filter] at he
  simpa using he.2

/-- A muted subscription stores events until the retrieval flag is given. -/
@[req "REQ-23502-4.15.1-006"]
def notifyOrStore (muted retrieval : Bool) (stored : List Nat) (event : Nat) :
    List Nat × List Nat :=
  if muted && !retrieval then ([], stored ++ [event]) else (stored ++ [event], [])

/-- When less time than the group reporting guard is left, the guard expires with
the maximum duration. -/
@[req "REQ-23502-4.15.1-010"]
def guardDeadline (now guard : Nat) (maxEnd : Option Nat) : Nat :=
  match maxEnd with
  | some m => min (now + guard) m
  | none => now + guard

/-- The guard never outlives the maximum duration. -/
theorem guardDeadline_le (n g m : Nat) : guardDeadline n g (some m) ≤ m := by
  simp only [guardDeadline]; omega

/-- On expiry of the maximum duration the aggregated reports are sent at once. -/
@[req "REQ-23502-4.15.1-011"]
def flushOnExpiry (now maxEnd : Nat) (aggregated : List Nat) : List Nat × List Nat :=
  if maxEnd ≤ now then (aggregated, []) else ([], aggregated)

/-- Group subscribers may remove the whole group or members, and add new
members. -/
@[req "REQ-23502-4.15.1-014" "REQ-23502-4.15.1-015"]
def updateMembers (members add remove : List Nat) (wholeGroup : Bool) : List Nat :=
  if wholeGroup then [] else (members.filter fun m => !remove.contains m) ++ add

/-- MTC Provider Information comes from the AF or is determined by the NEF. -/
@[req "REQ-23502-4.15.1-016"]
def mtcProvider (fromAf : Option Nat) (nefDerives : Unit → Option Nat) : Option Nat :=
  fromAf.orElse nefDerives

/-- Monitoring request options of the AF. -/
structure Monitoring where
  maxDetectionTime : Option Nat
  idleStatus : Bool
  currentLocation : Bool
  deriving DecidableEq, Repr

/-- The AF asks for the UEs last known to be in the area, or for an active search of
the current ones. -/
@[req "REQ-23502-4.15.3.1-006"]
def locationList (m : Monitoring) (known : List Nat) (search : List Nat) : List Nat :=
  if m.currentLocation then search else known

/-- A UE is considered unreachable after the Maximum Detection Time without
communication. -/
@[req "REQ-23502-4.15.3.1-002"]
def unreachable (m : Monitoring) (silentFor : Nat) : Bool :=
  m.maxDetectionTime.any (· < silentFor)

/-- Notification endpoints of an indirect subscription. -/
structure Endpoints where
  receiving : Nat
  forwarder : Option Nat
  deriving DecidableEq, Repr

/-- A NEF or UDM that is not the receiving NF adds its own endpoint, the same for
all AMFs serving a group. -/
@[req "REQ-23502-4.15.3.2.1-001" "REQ-23502-4.15.3.2.2-002" "REQ-23502-4.15.3.2.3-003"]
def endpoints (receiving self : Nat) : Endpoints :=
  ⟨receiving, if receiving == self then none else some self⟩

/-- The same endpoint is used toward all serving AMFs of a group. -/
@[req "REQ-23502-4.15.3.2.3-004" "REQ-23502-4.15.3.2.2-003"]
def groupSubscriptions (amfs : List Nat) (e : Endpoints) : List (Nat × Endpoints) :=
  amfs.map fun a => (a, e)

/-- The NEF may store the information in the UDR with its time stamp, by creating
or updating the record. -/
@[req "REQ-23502-4.15.3.2.2-004" "REQ-23502-4.15.3.2.3-005" "REQ-23502-4.15.3.2.3-009"]
def storeWithTimestamp (udr : List (Nat × Nat)) (info time : Nat) : List (Nat × Nat) :=
  udr.filter (·.1 != info) ++ [(info, time)]

/-- The NEF takes DNN and S-NSSAI from the AF or maps the AF identifier. -/
@[req "REQ-23502-4.15.3.2.3-002"]
def sessionKey (fromAf : Option (Dnn × Snssai)) (local_ : Dnn × Snssai) : Dnn × Snssai :=
  fromAf.getD local_

/-- Storage of the subscription data in the UDR with a time stamp. -/
@[req "REQ-23502-4.15.3.2.2-008" "REQ-23502-4.15.3.2.3-015" "REQ-23502-4.15.3.2.3-016"
  "REQ-23502-4.15.3.2.4-003"]
def udrStore (table : List (Nat × Timestamp)) (key : Nat) (now : Timestamp) :
    List (Nat × Timestamp) :=
  (key, now) :: table.filter (·.1 != key)

/-- The same storage without a time stamp requirement. -/
@[req "REQ-23502-4.15.3.2.4-004" "REQ-23502-4.15.3.2.11-001"]
def udrUpsert (table : List (Nat × Timestamp)) (key : Nat) (now : Timestamp) :
    List (Nat × Timestamp) :=
  udrStore table key now

/-- Per UE report counters of a group subscription at UDM or AMF. -/
abbrev Counters := List (Nat × Nat)

/-- Removing UEs from a group subscription stops their notifications. -/
@[req "REQ-23502-4.15.3.2.2-005" "REQ-23502-4.15.3.2.2-010"
  "REQ-23502-4.15.3.2.3-006" "REQ-23502-4.15.3.2.3-011"]
def removeUes (c : Counters) (ues : List Nat) : Counters :=
  c.filter fun e => !ues.contains e.1

/-- Adding UEs creates their subscriptions, each with its full number of reports. -/
@[req "REQ-23502-4.15.3.2.2-007" "REQ-23502-4.15.3.2.2-012"]
def addUes (c : Counters) (ues : List Nat) (maxReports : Nat) : Counters :=
  removeUes c ues ++ ues.map fun u => (u, maxReports)

/-- The same creation when the request comes through the NEF. -/
@[req "REQ-23502-4.15.3.2.3-008" "REQ-23502-4.15.3.2.3-013"]
def addUesViaNef (c : Counters) (ues : List Nat) (maxReports : Nat) : Counters :=
  addUes c ues maxReports

/-- Each report decreases the remaining number for the UE. -/
@[req "REQ-23502-4.15.3.2.2-009" "REQ-23502-4.15.3.2.3-010"]
def report (c : Counters) (ue : Nat) : Counters :=
  c.map fun e => if e.1 == ue then (e.1, e.2 - 1) else e

/-- Reports never add UEs. -/
theorem report_ues (c : Counters) (u : Nat) : (report c u).map (·.1) = c.map (·.1) := by
  unfold report
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp]
  split <;> rfl

/-- When the maximum duration expires, NEF, UDM and AMF unsubscribe locally. -/
@[req "REQ-23502-4.15.3.2.2-013" "REQ-23502-4.15.3.2.3-014"]
def expire (now : Nat) (maxEnd : Option Nat) (subscriptions : List Nat) : List Nat :=
  if maxEnd.any (· ≤ now) then [] else subscriptions

/-- Subscribed timers of one UE at the UDM. -/
structure Timers where
  periodicRegistration : Option Nat
  activeTime : Option Nat
  dlPackets : Nat
  deriving DecidableEq, Repr

/-- The periodic registration timer is set from detection time or latency and
only lowered by other subscriptions. -/
@[req "REQ-23502-4.15.3.2.3-021"]
def setPeriodic (t : Timers) (v : Nat) : Timers :=
  { t with periodicRegistration := some (t.periodicRegistration.elim v (min v)) }

/-- The Active Time is raised by a longer Maximum Response Time, and suggested
packets are added while within the operator range. -/
@[req "REQ-23502-4.15.3.2.3-023" "REQ-23502-4.15.3.2.3-024"]
def raiseActive (t : Timers) (resp packets limit : Nat) : Timers :=
  { t with activeTime := some (t.activeTime.elim resp (max resp)),
           dlPackets := if t.dlPackets + packets ≤ limit then t.dlPackets + packets
                        else t.dlPackets }

/-- On unsubscribe the UDM recomputes the timers from what remains. -/
@[req "REQ-23502-4.15.3.2.3-022" "REQ-23502-4.15.3.2.3-025"]
def recompute (remaining : List (Nat × Nat)) (packets : List Nat) : Timers :=
  ⟨remaining.map (·.1) |>.min?, remaining.map (·.2) |>.max?, packets.sum⟩

/-- With bulk subscription the NEF subscribes to all NFs giving the needed
service, according to operator configuration. -/
@[req "REQ-23502-4.15.3.2.4-001" "REQ-23502-4.15.3.2.4-002"]
def bulkTargets (configured : Bool) (nfs : List (Nat × Bool)) : List Nat :=
  if configured then (nfs.filter (·.2)).map (·.1) else []

/-- With a derivable DNN and S-NSSAI the UDM subscribes only at the SMFs with such
sessions. -/
def smfTargets (sessions : List (Nat × Dnn × Snssai)) (dnn : Dnn) (s : Snssai) : List Nat :=
  (sessions.filter fun x => x.2.1 == dnn && x.2.2 == s).map (·.1)

/-- After a DDN failure for an unreachable UE the AMF sets the notify-on-available
flag for the correlation id. -/
@[req "REQ-23502-4.15.3.2.7-002"]
def onDdnFailure (flags : List (Nat × Option Nat)) (correlation : Nat) (ue : Option Nat)
    (reachable : Bool) : List (Nat × Option Nat) :=
  if reachable then flags else (correlation, ue) :: flags

/-- A matching first downlink packet is notified when buffer notification was
asked, and the SMF may then start the network triggered service request. -/
@[req "REQ-23502-4.15.3.2.9-003"]
def onFirstPacket (bufferNotification matches_ startServiceRequest : Bool) : Bool × Bool :=
  (bufferNotification && matches_, bufferNotification && matches_ && startServiceRequest)

/-- One time or immediate reporting may be asked, and the answer carries the
report when available. -/
@[req "REQ-23502-4.15.3.2.10.1-001" "REQ-23502-4.15.3.2.10.1-002"
  "REQ-23502-4.15.3.2.10.1-005"]
def immediateReport (oneTime immediate : Bool) (available : Option Nat) : Option Nat :=
  if oneTime || immediate then available else none

/-- With several NSACFs the NEF may ask for periodic reporting. -/
@[req "REQ-23502-4.15.3.2.10.1-004"]
def reportingFromNsacfs (nsacfs : List Nat) (choose : Bool) : List Nat × Bool :=
  (nsacfs, nsacfs.length > 1 && choose)

/-- Withdrawal for a group member: stop its notifications and keep the group
subscription unless the whole group is withdrawn. -/
@[req "REQ-23502-4.15.3.2.11-002" "REQ-23502-4.15.3.2.11-004"]
def withdrawMember (members : Counters) (ue : Nat) : Counters × Bool :=
  (removeUes members [ue], !(removeUes members [ue]).isEmpty)

/-- How the UE is identified by addressing information. -/
inductive Address where
  | ip (value : Nat)
  | mac (value : Nat)
  deriving DecidableEq, Repr

/-- Identifier returned to the AF. -/
inductive AfUeId where
  | external (value : Nat)
  | msisdn (value : Nat)
  deriving DecidableEq, Repr

/-- The AF keeps no mapping between the identifier and the UE address, which may
change. -/
@[req "REQ-23502-4.15.3.2.13-009"]
def afKeeps (id : AfUeId) (_address : Address) : AfUeId × Option Address := (id, none)

/-- On an AMF change the new AMF creates the missing group subscription and
reports the new correlation id. -/
@[req "REQ-23502-4.15.4.2-001"]
def newAmfSubscriptions (existing : List (Nat × Nat)) (group endpoint fresh : Nat) :
    List (Nat × Nat) × Option Nat :=
  if existing.any (fun e => e.1 == group && e.2 == endpoint) then (existing, none)
  else ((group, endpoint) :: existing, some fresh)

/-- The SMF subscribes to UE reachability unless the session is for a regulatory
prioritized service. -/
@[req "REQ-23502-4.15.4.2-002"]
def subscribeReachability (prioritized : Bool) : Bool := !prioritized

/-- The consumer may suggest an expiry time, which it provides to the producer in its
subscription; without a suggestion the subscription carries none. -/
@[req "REQ-23502-4.15.1-003"]
def suggestExpiry (s : Subscription) (suggests : Bool) (desired : Timestamp) : Subscription :=
  { s with expiry := if suggests then some desired else none }

/-- If operator policy lets the subscription expire, the producer determines the time it
answers with. -/
def expiryAnswer (suggested : Option Timestamp) (mayExpire : Bool)
    (determine : Option Timestamp → Timestamp) : Option Timestamp :=
  if mayExpire then some (determine suggested) else none

/-- Once expired, a consumer that wants more notifications creates a new
subscription. -/
@[req "REQ-23502-4.15.1-004"]
def renewal (s : Subscription) (now : Timestamp) (keepReceiving : Bool)
    (fresh : Option Timestamp) : Option Subscription :=
  if keepReceiving && !active s now then some { s with expiry := fresh } else none

/-- Sampled UEs stay selected, and a newly managed UE may be drawn too. -/
@[req "REQ-23502-4.15.1-007"]
def sampleNewUe (selected : List Nat) (ue : Nat) (drawn : Bool) : List Nat :=
  if drawn then selected ++ [ue] else selected

/-- Partitioning criteria serve a group or any-UE subscription that uses a sampling
ratio. -/
@[req "REQ-23502-4.15.1-008"]
def usesPartitioning (t : Target) (samplingRatio criteria : Option Nat) : Bool :=
  (match t with
    | .group _ | .anyUe => true
    | _ => false) && samplingRatio.isSome && criteria.isSome

/-- Whether a guard time follows the advice to be shorter than the maximum
duration of reporting. -/
@[req "REQ-23502-4.15.1-009"]
def guardAdvised (guard maxDuration : Nat) : Bool := guard < maxDuration

/-- With a granularity of dynamics, a change it describes is not notified; the
first notification is always sent. -/
@[req "REQ-23502-4.15.1-012"]
def dynamicsNotify (granularity : Option (Nat → Nat → Bool)) (previous : Option Nat)
    (current : Nat) : Bool :=
  match previous with
  | none => true
  | some p => granularity.all fun describes => !describes p current

/-- The events that appeared, disappeared and changed, as identifier and value. -/
structure EventDelta where
  appeared : List (Nat × Nat)
  disappeared : List (Nat × Nat)
  changed : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- With a reporting type, notifications after the first one give what appeared,
disappeared and changed since the previous one. -/
@[req "REQ-23502-4.15.1-013"]
def reportedEvents (reportingType : Bool) (previous : Option (List (Nat × Nat)))
    (current : List (Nat × Nat)) : EventDelta :=
  match reportingType, previous with
  | true, some old =>
    ⟨current.filter fun e => (old.lookup e.1).isNone,
      old.filter fun e => (current.lookup e.1).isNone,
      current.filter fun e => (old.lookup e.1).any (· != e.2)⟩
  | _, _ => ⟨current, [], []⟩

/-- The NEF must give access to every capability required for monitoring. -/
@[req "REQ-23502-4.15.3.1-001"]
def nefGivesAccess (required offeredByNef : List Nat) : Bool :=
  required.all offeredByNef.contains

/-- Kinds of monitoring requests. -/
inductive MonitoringKind
  | lossOfConnectivity
  | reachability
  | availabilityAfterDdnFailure
  | location
  deriving DecidableEq, Repr

/-- An Idle Status Indication may be asked with reachability and with availability
after DDN failure monitoring. -/
@[req "REQ-23502-4.15.3.1-004" "REQ-23502-4.15.3.1-005" "REQ-23502-4.15.3.2.7-001"]
def idleStatusAsked (kind : MonitoringKind) (afAsks : Bool) : Bool :=
  afAsks && (kind == .reachability || kind == .availabilityAfterDdnFailure)

/-- A limit or piece of information of a subscription. -/
inductive Limit
  | maxReports (value : Nat)
  | maxDuration (value : Nat)
  | mtcProvider (value : Nat)
  deriving DecidableEq, Repr

/-- A NEF or UDM subscription may carry a maximum number of reports, a maximum
duration and the MTC Provider Information. -/
@[req "REQ-23502-4.15.3.2.2-001" "REQ-23502-4.15.3.2.3-001"]
def reportingLimits (maxReports maxDuration mtc : Option Nat) : List Limit :=
  maxReports.toList.map .maxReports ++ maxDuration.toList.map .maxDuration ++
    mtc.toList.map .mtcProvider

/-- UEs removed from a group subscription with a maximum number of reports count as
having made all of them: nothing is left to report. -/
@[req "REQ-23502-4.15.3.2.2-006" "REQ-23502-4.15.3.2.2-011"
  "REQ-23502-4.15.3.2.3-007" "REQ-23502-4.15.3.2.3-012"]
def completeRemoved (c : Counters) (ues : List Nat) : Counters :=
  c.map fun e => if ues.contains e.1 then (e.1, 0) else e

/-- The same count at the AMF when the UE leaves the group. -/
@[req "REQ-23502-4.15.3.2.11-003"]
def completeWithdrawn (c : Counters) (ue : Nat) : Counters := completeRemoved c [ue]

/-- A parameter of a loss of connectivity or reachability request. -/
inductive ReachParam
  | maxDetectionTime (value : Nat)
  | maxLatency (value : Nat)
  | maxResponseTime (value : Nat)
  | suggestedDlPackets (value : Nat)
  deriving DecidableEq, Repr

/-- Loss of connectivity may carry the Maximum Detection Time; reachability the
latency, the response time and the suggested number of downlink packets. -/
@[req "REQ-23502-4.15.3.2.3-017" "REQ-23502-4.15.3.2.3-018"]
def requestParams (kind : MonitoringKind) (detection latency response packets : Option Nat) :
    List ReachParam :=
  match kind with
  | .lossOfConnectivity => detection.toList.map .maxDetectionTime
  | .reachability => latency.toList.map .maxLatency ++
      response.toList.map .maxResponseTime ++ packets.toList.map .suggestedDlPackets
  | _ => []

/-- The UDM may include the Maximum Response Time in its request to the AMF. -/
@[req "REQ-23502-4.15.3.2.3-019"]
def udmAmfParams (maxResponse : Option Nat) : List ReachParam :=
  maxResponse.toList.map .maxResponseTime

/-- Functions that exchange the messages below. -/
inductive NfKind
  | af
  | nef
  | smf
  | iSmf
  deriving DecidableEq, Repr

/-- When the UDM changed a value, it may tell the NEF, which tells the AF. -/
@[req "REQ-23502-4.15.3.2.3-026"]
def appliedValueNotice (provided applied : Nat) (udmNotifies : Bool) : List (NfKind × Nat) :=
  if provided != applied && udmNotifies then [(.nef, applied), (.af, applied)] else []

/-- A subscription sent by the UDM to an SMF. -/
structure SmfSubscribe where
  smf : Nat
  target : Target
  trafficDescriptor : Nat
  event : Nat
  notificationEndpoint : Nat
  deriving DecidableEq, Repr

/-- Knowing the DNN and S-NSSAI, the UDM may subscribe only at the SMFs with such
sessions, naming the UE or group, descriptor, event and NEF endpoint. -/
@[req "REQ-23502-4.15.3.2.5-001"]
def smfSubscriptions (sessions : List (Nat × Dnn × Snssai)) (dnn : Dnn) (s : Snssai)
    (target : Target) (descriptor event nefEndpoint : Nat) : List SmfSubscribe :=
  (smfTargets sessions dnn s).map fun smf => ⟨smf, target, descriptor, event, nefEndpoint⟩

/-- On a DDN Failure status from the SMF the AMF sets the flag for the correlation
id, with the UE identifier if available. -/
@[req "REQ-23502-4.15.3.2.9-004"]
def onDdnFailureStatus (flags : List (Nat × Option Nat)) (correlation : Nat)
    (ue : Option Nat) : List (Nat × Option Nat) :=
  (correlation, ue) :: flags

/-- A request for N4 information. -/
structure N4Request where
  sender : NfKind
  receiver : NfKind
  activate : Bool
  trafficDescriptor : Nat
  deriving DecidableEq, Repr

/-- With an I-SMF, the I-SMF may ask the SMF for N4 information deactivating the
notifications, giving the traffic descriptor. -/
@[req "REQ-23502-4.15.3.2.9-001"]
def n4Deactivation (hasIsmf iSmfAsks : Bool) (descriptor : Nat) : Option N4Request :=
  if hasIsmf && iSmfAsks then some ⟨.iSmf, .smf, false, descriptor⟩ else none

/-- With an I-SMF, activation is asked for when local configuration says so. -/
@[req "REQ-23502-4.15.3.2.9-002"]
def n4Activation (hasIsmf localConfiguration : Bool) (descriptor : Nat) : Option N4Request :=
  if hasIsmf && localConfiguration then some ⟨.iSmf, .smf, true, descriptor⟩ else none

/-- The NEF may ask the NRF for the NSACFs responsible for the S-NSSAI. -/
@[req "REQ-23502-4.15.3.2.10.1-003"]
def nsacfQuery (queries : Bool) (registered : List (Nat × Snssai)) (s : Snssai) : List Nat :=
  if queries then (registered.filter fun n => n.2 == s).map (·.1) else []

/-- What an AF asks for about one UE. -/
inductive AfService
  | eventExposure
  | parameterProvisioning
  deriving DecidableEq, Repr

/-- Through the NEF the AF may ask for exposure or provisioning for one UE that it
identifies by addressing information. -/
@[req "REQ-23502-4.15.3.2.13-001"]
def addressedRequest (service : AfService) (address : Address) :
    NfKind × AfService × Address :=
  (.nef, service, address)

/-- The address is an IP address allocated by the 5GC, or the MAC address of the UE
when Ethernet PDU Sessions are targeted. -/
@[req "REQ-23502-4.15.3.2.13-002"]
def validAddress (a : Address) (ethernetTargeted : Bool) : Bool :=
  match a with
  | .ip _ => !ethernetTargeted
  | .mac _ => ethernetTargeted

/-- The DNN and the S-NSSAI come from the AF or are found by the NEF from the AF
identity. -/
@[req "REQ-23502-4.15.3.2.13-003"]
def addressSlice (dnn : Option Dnn) (s : Option Snssai) (ofAf : Dnn × Snssai) : Dnn × Snssai :=
  (dnn.getD ofAf.1, s.getD ofAf.2)

/-- The AF specific identifier may be an External Identifier, or an MSISDN only if
its exposure is allowed in the UDM and authorised by the operator. -/
@[req "REQ-23502-4.15.3.2.13-004" "REQ-23502-4.15.3.2.13-005"]
def afUeIdentifier (useMsisdn udmAllows operatorAuthorises : Bool) (external msisdn : Nat) :
    AfUeId :=
  if useMsisdn && udmAllows && operatorAuthorises then .msisdn msisdn else .external external

/-- The 5GC may carry out the action and may give the identifier back to the AF. -/
@[req "REQ-23502-4.15.3.2.13-006"]
def addressedAnswer (carriesOut delivers : Bool) (id : AfUeId) : Bool × Option AfUeId :=
  (carriesOut, if delivers then some id else none)

/-- The AF may use the identifier given back in further requests about the UE. -/
@[req "REQ-23502-4.15.3.2.13-007"]
def furtherRequest (service : AfService) (answer : Bool × Option AfUeId) :
    Option (NfKind × AfService × AfUeId) :=
  answer.2.map fun id => (.nef, service, id)

/-- Behaviour trends an AMF keeps. -/
structure AmfTrends where
  accessBehaviour : Nat
  location : Nat
  deriving DecidableEq, Repr

/-- The AMF may store and update its access behaviour and location trends. -/
@[req "REQ-23502-4.15.4.2-003"]
def amfTrendUpdate (stores : Bool) (t : AmfTrends) (access location : Nat → Nat) : AmfTrends :=
  if stores then ⟨access t.accessBehaviour, location t.location⟩ else t

/-- Behaviour trends an SMF keeps. -/
structure SmfTrends where
  sessionBehaviour : Nat
  communication : Nat
  deriving DecidableEq, Repr

/-- The SMF may store and update its session behaviour and communication trends. -/
@[req "REQ-23502-4.15.4.3-001"]
def smfTrendUpdate (stores : Bool) (t : SmfTrends) (session communication : Nat → Nat) :
    SmfTrends :=
  if stores then ⟨session t.sessionBehaviour, communication t.communication⟩ else t

end FiveGLean.TS23502.Exposure
