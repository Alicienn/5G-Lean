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

/-- The consumer may suggest an expiry, and must create a new subscription to go
on after it. -/
@[req "REQ-23502-4.15.1-003" "REQ-23502-4.15.1-004"]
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

/-- A UE newly managed by the NF may be selected by sampling, and partitioning
applies to group or any-UE targets. -/
@[req "REQ-23502-4.15.1-007" "REQ-23502-4.15.1-008"]
def partitionable (t : Target) : Bool :=
  match t with
  | .group _ | .anyUe => true
  | _ => false

/-- The group reporting guard should be shorter than the maximum duration; when
less time is left, it expires with the duration. -/
@[req "REQ-23502-4.15.1-009" "REQ-23502-4.15.1-010"]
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

/-- With a granularity of dynamics or reporting type, after the first
notification only changes are notified. -/
@[req "REQ-23502-4.15.1-012" "REQ-23502-4.15.1-013"]
def notifyChanges (first : Bool) (previous current : List Nat) :
    List Nat × List Nat :=
  if first then (current, [])
  else (current.filter fun x => !previous.contains x,
    previous.filter fun x => !current.contains x)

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

/-- Monitoring capabilities are reached through the NEF; an AF may give a Maximum
Detection Time and further parameters, request Idle Status Indication for
reachability and availability after DDN failure, and choose last known or current
location. -/
@[req "REQ-23502-4.15.3.1-001" "REQ-23502-4.15.3.1-002" "REQ-23502-4.15.3.1-003"
  "REQ-23502-4.15.3.1-004"]
def monitoring (maxDetection : Option Nat) (idle : Bool) (current : Bool) : Monitoring :=
  ⟨maxDetection, idle, current⟩

/-- Idle Status Indication for availability after DDN failure, and the location
type asked for. -/
@[req "REQ-23502-4.15.3.1-005" "REQ-23502-4.15.3.1-006"]
def locationList (m : Monitoring) (known : List Nat) (search : List Nat) : List Nat :=
  if m.currentLocation then search else known

/-- A UE is considered unreachable after the Maximum Detection Time without
communication. -/
def unreachable (m : Monitoring) (silentFor : Nat) : Bool :=
  m.maxDetectionTime.any (· < silentFor)

/-- Notification endpoints of an indirect subscription. -/
structure Endpoints where
  receiving : Nat
  forwarder : Option Nat
  deriving DecidableEq, Repr

/-- A NEF or UDM that is not the receiving NF adds its own endpoint, the same for
all AMFs serving a group. -/
@[req "REQ-23502-4.15.3.2.1-001" "REQ-23502-4.15.3.2.2-002"
  "REQ-23502-4.15.3.2.2-003" "REQ-23502-4.15.3.2.3-003"]
def endpoints (receiving self : Nat) : Endpoints :=
  ⟨receiving, if receiving == self then none else some self⟩

/-- The same endpoint is used toward all serving AMFs of a group. -/
@[req "REQ-23502-4.15.3.2.3-004"]
def groupSubscriptions (amfs : List Nat) (e : Endpoints) : List (Nat × Endpoints) :=
  amfs.map fun a => (a, e)

/-- The NEF may store the information in the UDR with its time stamp, by creating
or updating the record. -/
@[req "REQ-23502-4.15.3.2.2-004" "REQ-23502-4.15.3.2.3-005" "REQ-23502-4.15.3.2.3-009"]
def storeWithTimestamp (udr : List (Nat × Nat)) (info time : Nat) : List (Nat × Nat) :=
  udr.filter (·.1 != info) ++ [(info, time)]

/-- Subscription limits a NEF or UDM may include. -/
@[req "REQ-23502-4.15.3.2.2-001" "REQ-23502-4.15.3.2.3-001"]
def limits (maxReports maxDuration mtc : Option Nat) : Option Nat × Option Nat × Option Nat :=
  (maxReports, maxDuration, mtc)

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

/-- Adding UEs creates their subscriptions; a maximum number of reports resets
their counters to that maximum. -/
@[req "REQ-23502-4.15.3.2.2-006" "REQ-23502-4.15.3.2.2-007" "REQ-23502-4.15.3.2.2-011"
  "REQ-23502-4.15.3.2.2-012"]
def addUes (c : Counters) (ues : List Nat) (maxReports : Nat) : Counters :=
  removeUes c ues ++ ues.map fun u => (u, maxReports)

/-- The NEF variants of addition and counter setting. -/
@[req "REQ-23502-4.15.3.2.3-007" "REQ-23502-4.15.3.2.3-008" "REQ-23502-4.15.3.2.3-012"
  "REQ-23502-4.15.3.2.3-013"]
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

/-- Optional parameters of loss of connectivity and reachability requests. -/
structure Reachability where
  maxDetection : Option Nat
  maxLatency : Option Nat
  maxResponse : Option Nat
  dlPackets : Option Nat
  idleStatus : Bool
  deriving DecidableEq, Repr

/-- Loss of connectivity may carry the Maximum Detection Time; reachability may
carry latency, response time, suggested packets and idle status. -/
@[req "REQ-23502-4.15.3.2.3-017" "REQ-23502-4.15.3.2.3-018" "REQ-23502-4.15.3.2.3-019"
  "REQ-23502-4.15.3.2.3-020"]
def udmToAmf (r : Reachability) : Option Nat := r.maxResponse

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

/-- A changed value may be told to the NEF, which tells the AF. -/
@[req "REQ-23502-4.15.3.2.3-026"]
def notifyApplied (old new : Timers) : Option Timers := if old == new then none else some new

/-- With bulk subscription the NEF subscribes to all NFs giving the needed
service, according to operator configuration. -/
@[req "REQ-23502-4.15.3.2.4-001" "REQ-23502-4.15.3.2.4-002"]
def bulkTargets (configured : Bool) (nfs : List (Nat × Bool)) : List Nat :=
  if configured then (nfs.filter (·.2)).map (·.1) else []

/-- With a derivable DNN and S-NSSAI the UDM subscribes only at the SMFs with such
sessions. -/
@[req "REQ-23502-4.15.3.2.5-001"]
def smfTargets (sessions : List (Nat × Dnn × Snssai)) (dnn : Dnn) (s : Snssai) : List Nat :=
  (sessions.filter fun x => x.2.1 == dnn && x.2.2 == s).map (·.1)

/-- Availability after DDN failure: the AF may ask for idle status; after a DDN
failure for an unreachable UE the AMF sets the notify-on-available flag per
correlation id. -/
@[req "REQ-23502-4.15.3.2.7-001" "REQ-23502-4.15.3.2.7-002" "REQ-23502-4.15.3.2.9-004"]
def onDdnFailure (flags : List (Nat × Option Nat)) (correlation : Nat) (ue : Option Nat)
    (reachable : Bool) : List (Nat × Option Nat) :=
  if reachable then flags else (correlation, ue) :: flags

/-- With an I-SMF, N4 information is requested from the SMF to activate or
deactivate notifications, passing the traffic descriptor. -/
@[req "REQ-23502-4.15.3.2.9-001" "REQ-23502-4.15.3.2.9-002"]
def iSmfRequest (hasIsmf activate : Bool) (descriptor : Nat) : Option (Bool × Nat) :=
  if hasIsmf then some (activate, descriptor) else none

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

/-- The NEF may look up NSACFs and, with several, ask for periodic reporting. -/
@[req "REQ-23502-4.15.3.2.10.1-003" "REQ-23502-4.15.3.2.10.1-004"]
def reportingFromNsacfs (nsacfs : List Nat) (choose : Bool) : List Nat × Bool :=
  (nsacfs, nsacfs.length > 1 && choose)

/-- Withdrawal for a group member: stop its notifications, reset its counter and
keep the group subscription unless the whole group is withdrawn. -/
@[req "REQ-23502-4.15.3.2.11-002" "REQ-23502-4.15.3.2.11-003" "REQ-23502-4.15.3.2.11-004"]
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

/-- An AF may target a UE by address with DNN and/or S-NSSAI, which it gives or
the NEF derives from the AF identifier. -/
@[req "REQ-23502-4.15.3.2.13-001" "REQ-23502-4.15.3.2.13-002"
  "REQ-23502-4.15.3.2.13-003"]
def addressKey (a : Address) (fromAf : Option (Dnn × Snssai)) (derived : Dnn × Snssai) :
    Address × (Dnn × Snssai) :=
  (a, sessionKey fromAf derived)

/-- The AF specific identifier is an External Identifier, or an MSISDN when its
exposure is allowed and authorised, and is returned to be used later. -/
@[req "REQ-23502-4.15.3.2.13-004" "REQ-23502-4.15.3.2.13-005"
  "REQ-23502-4.15.3.2.13-006" "REQ-23502-4.15.3.2.13-007"]
def afIdentifier (msisdnAllowed authorised : Bool) (external msisdn : Nat) : AfUeId :=
  if msisdnAllowed && authorised then .msisdn msisdn else .external external

/-- The AF may keep the identifier but not a mapping to the UE address, which may
change. -/
@[req "REQ-23502-4.15.3.2.13-008" "REQ-23502-4.15.3.2.13-009"]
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

/-- AMF and SMF may store and update access, location and communication
trends. -/
@[req "REQ-23502-4.15.4.2-003" "REQ-23502-4.15.4.3-001"]
def updateTrend (history : List Nat) (sample : Nat) (store : Bool) : List Nat :=
  if store then sample :: history else history

end FiveGLean.TS23502.Exposure
