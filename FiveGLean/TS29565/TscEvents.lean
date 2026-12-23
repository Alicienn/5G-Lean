/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29565.TscSession

/-!
# TS 29.565 clauses 5.3.2.5 to 5.3.2.7: events of a TSC application session context

The "Events Subscription" sub-resource, the PCF subscriptions it stands for, and the
notifications built from the PCF reports. A notification only carries events that the consumer
subscribed to.
-/

namespace FiveGLean.TS29565

open FiveGLean.Spec
open FiveGLean.TS29514.Update (Change)

/-! ## The PCF events behind a subscription (TS 29.514) -/

/-- The `AfEvent` of TS 29.514 that serves a TSC event. -/
def pcfEvent : TscEvent → String
  | .failedResourcesAllocation => "FAILED_RESOURCES_ALLOCATION"
  | .successfulResourcesAllocation => "SUCCESSFUL_RESOURCES_ALLOCATION"
  | .qosGuaranteed | .qosNotGuaranteed => "QOS_NOTIF"
  | .qosMonitoring => "QOS_MONITORING"
  | .usageReport => "USAGE_REPORT"
  | .batOffsetInfo => "BAT_OFFSET_INFO"
  | .qosMonCapRepo => "QOS_MON_CAP_REPO"

/-- The events that the TSCTSF subscribes to with the PCF. -/
def pcfSubscriptions (events : List TscEvent) : List String := (events.map pcfEvent).eraseDups

theorem mem_pcfSubscriptions (events : List TscEvent) (s : String) :
    s ∈ pcfSubscriptions events ↔ ∃ e ∈ events, pcfEvent e = s := by
  simp [pcfSubscriptions, List.mem_eraseDups]

/-- QoS notification control is set for "QOS_GUARANTEED" or "QOS_NOT_GUARANTEED", and ended by a
list of events without them. -/
@[req "REQ-29565-5.3.2.2.3-001" "REQ-29565-5.3.2.2.3-003" "REQ-29565-5.3.2.3.3-003"
  "REQ-29565-5.3.2.3.3-004"]
def wantsQosNotification (events : List TscEvent) : Bool :=
  events.contains .qosGuaranteed || events.contains .qosNotGuaranteed

theorem wantsQosNotification_iff (events : List TscEvent) :
    wantsQosNotification events = true ↔ "QOS_NOTIF" ∈ pcfSubscriptions events := by
  simp only [wantsQosNotification, Bool.or_eq_true, List.contains_iff_mem, mem_pcfSubscriptions]
  constructor
  · rintro (h | h)
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩
  · rintro ⟨e, he, h⟩
    cases e <;> first | exact Or.inl he | exact Or.inr he | exact absurd h (by decide)

/-- Deactivation of service data flows is set for "FAILED_RESOURCES_ALLOCATION". -/
@[req "REQ-29565-5.3.2.2.4-001" "REQ-29565-5.3.2.2.4-003" "REQ-29565-5.3.2.3.4-003"
  "REQ-29565-5.3.2.3.4-004"]
def wantsDeactivation (events : List TscEvent) : Bool :=
  events.contains .failedResourcesAllocation

/-- The resources allocation outcome is set for either of its two events. -/
@[req "REQ-29565-5.3.2.2.5-001" "REQ-29565-5.3.2.2.5-003" "REQ-29565-5.3.2.3.5-003"
  "REQ-29565-5.3.2.3.5-004"]
def wantsAllocationOutcome (events : List TscEvent) : Bool :=
  events.contains .successfulResourcesAllocation || events.contains .failedResourcesAllocation

theorem wantsDeactivation_allocation {ev : List TscEvent} (h : wantsDeactivation ev = true) :
    wantsAllocationOutcome ev = true := by
  unfold wantsDeactivation at h
  unfold wantsAllocationOutcome
  simp only [h, Bool.or_true]

/-- Alternative QoS needs the subscription to the allocation of resources and to the GBR QoS
targets no longer, or again, being guaranteed. -/
@[req "REQ-29565-5.3.2.2.2-016"]
def alternativeQosSubscribed (r : TscReq) : Bool :=
  if r.altQosReferences.isEmpty && r.altQosReqs.isEmpty then true
  else r.evSubsc.any fun s =>
    wantsAllocationOutcome s.events && wantsQosNotification s.events

/-- QoS monitoring is set for "QOS_MONITORING" with its monitoring information. -/
@[req "REQ-29565-5.3.2.2.6-001" "REQ-29565-5.3.2.2.6-006" "REQ-29565-5.3.2.2.6-008"
  "REQ-29565-5.3.2.3.6-007"]
def qosMonitoringOf (s : EventsSubsc) : Option QosMonInfo :=
  if s.events.contains .qosMonitoring then s.qosMon else none

/-- A modification includes "QOS_MONITORING" with the updated information, or omits it to end
the monitoring. -/
@[req "REQ-29565-5.3.2.3.6-004" "REQ-29565-5.3.2.3.6-005" "REQ-29565-5.3.2.3.6-006"
  "REQ-29565-5.3.2.3.6-003"]
theorem qosMonitoringOf_patch (old : Option EventsSubsc) (s : EventsSubscRm)
    (h : .qosMonitoring ∉ s.events) :
    (patchEvents old (.set s)).bind qosMonitoringOf = none := by
  have : s.events.contains .qosMonitoring = false := by
    rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    exact h
  simp only [patchEvents, Option.bind_some, qosMonitoringOf, this, Bool.false_eq_true,
    ite_false]

/-- Sponsored connectivity information: provider and sponsor identity, with sponsoring status
"SPONSOR_DISABLED" when it is not enabled, and usage thresholds for "USAGE_REPORT". -/
@[req "REQ-29565-5.3.2.2.7-001" "REQ-29565-5.3.2.2.7-002" "REQ-29565-5.3.2.2.7-003"
  "REQ-29565-5.3.2.2.7-008"]
def sponsorInfo (r : TscReq) : Option (String × String × SponsoringStatus) :=
  match r.sponId, r.aspId with
  | some s, some a => some (s, a, r.sponStatus.getD .enabled)
  | _, _ => none

/-- The usage thresholds apply together with the "USAGE_REPORT" event. -/
@[req "REQ-29565-5.3.2.2.7-004" "REQ-29565-5.3.2.2.7-005" "REQ-29565-5.3.2.2.7-006"]
def usageMonitoring (s : EventsSubsc) : Option UsageThreshold :=
  if s.events.contains .usageReport then s.usgThres else none

theorem usageMonitoring_of_valid {s : EventsSubsc} (h : s.valid = true)
    (hu : .usageReport ∈ s.events) : (usageMonitoring s).isSome = true := by
  have := (EventsSubsc.valid_presence h).1 hu
  simp [usageMonitoring, hu, this]

/-- A modification of the sponsored connectivity sets the status "SPONSOR_ENABLED" or
"SPONSOR_DISABLED" and provisions the updated information to the PCF. -/
@[req "REQ-29565-5.3.2.3.7-001" "REQ-29565-5.3.2.3.7-002" "REQ-29565-5.3.2.3.7-003"
  "REQ-29565-5.3.2.3.7-004"]
def sponsorPatch (enable : Bool) : TscPatch :=
  { sponStatus := .set (if enable then .enabled else .disabled) }

@[req "REQ-29565-5.3.2.3.7-009"]
theorem sponsorPatch_status (r : TscReq) (e : Bool) :
    (applyPatch r (sponsorPatch e)).sponStatus = some (if e then .enabled else .disabled) := rfl

/-- The errors of a sponsored connectivity modification are those of the PCF. -/
@[req "REQ-29565-5.3.2.3.3-006" "REQ-29565-5.3.2.3.3-007" "REQ-29565-5.3.2.3.3-008"]
def sponsorModificationError (o : PcfOutcome) : Option (Response TscProblem) := sponsorError o

/-- The usage thresholds of a modification, with "USAGE_REPORT". -/
@[req "REQ-29565-5.3.2.3.7-005" "REQ-29565-5.3.2.3.7-006" "REQ-29565-5.3.2.3.7-007"]
def sponsorThresholds (t : UsageThreshold) : EventsSubscRm :=
  { events := [.usageReport], usgThres := .set t }

/-- The BAT offset subscription of "EnTSCAC". -/
@[req "REQ-29565-5.3.2.2.9-001" "REQ-29565-5.3.2.2.9-003" "REQ-29565-5.3.2.3.9-003"
  "REQ-29565-5.3.2.3.9-004"]
def wantsBatOffset (events : List TscEvent) : Bool := events.contains .batOffsetInfo

theorem wantsBatOffset_of_request {q : TscQosReq} {ev : List TscEvent}
    (h : q.batRequested = true) : wantsBatOffset (withBatEvent true (some q) ev) = true := by
  simp only [wantsBatOffset, List.contains_iff_mem]
  exact withBatEvent_bat h

/-- The report of network support for QoS monitoring: "QOS_MON_CAP_REPO" with the capability type
"PACKET_DELAY". -/
@[req "REQ-29565-5.3.2.2.10-001" "REQ-29565-5.3.2.2.10-002" "REQ-29565-5.3.2.2.10-003"
  "REQ-29565-5.3.2.2.10-005"]
def capabilityReportSubscription (s : EventsSubsc) : List String :=
  if s.events.contains .qosMonCapRepo then s.capTypes.filter (· == "PACKET_DELAY") else []

/-- A modification includes "QOS_MON_CAP_REPO" or omits it to end the subscription. -/
@[req "REQ-29565-5.3.2.3.10-003" "REQ-29565-5.3.2.3.10-004"]
theorem capabilityReport_patch (old : Option EventsSubsc) (s : EventsSubscRm)
    (h : .qosMonCapRepo ∉ s.events) :
    (patchEvents old (.set s)).map capabilityReportSubscription = some [] := by
  have : s.events.contains .qosMonCapRepo = false := by
    rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    exact h
  simp only [patchEvents, Option.map_some, capabilityReportSubscription, this,
    Bool.false_eq_true, ite_false]

/-- A modification of the subscriptions replaces the "evSubsc" attribute of the PATCH. -/
@[req "REQ-29565-5.3.2.3.3-001" "REQ-29565-5.3.2.3.3-002" "REQ-29565-5.3.2.3.4-001"
  "REQ-29565-5.3.2.3.4-002"]
def eventsPatch (s : EventsSubscRm) : TscPatch := { evSubsc := .set s }

/-- The subscription modifications of allocation outcome and QoS monitoring use the same PATCH. -/
@[req "REQ-29565-5.3.2.3.5-001" "REQ-29565-5.3.2.3.5-002" "REQ-29565-5.3.2.3.6-001"
  "REQ-29565-5.3.2.3.6-002"]
def allocationPatch (events : List TscEvent) : TscPatch := eventsPatch { events }

/-- The subscription modifications of BAT offset and capability report use the same PATCH. -/
@[req "REQ-29565-5.3.2.3.9-001" "REQ-29565-5.3.2.3.9-002" "REQ-29565-5.3.2.3.10-001"
  "REQ-29565-5.3.2.3.10-002"]
def batPatch (events : List TscEvent) : TscPatch := eventsPatch { events }

/-- Every subscription or modification is answered as in clause 5.3.2.2.2 and 5.3.2.3.2. -/
@[req "REQ-29565-5.3.2.2.3-002" "REQ-29565-5.3.2.2.4-002" "REQ-29565-5.3.2.2.5-002"
  "REQ-29565-5.3.2.2.6-007"]
theorem subscription_answered_as_creation {env : Env} {a : String} {st : QosState} {r : TscReq}
    {g t : Bool} {n : Nat} (h : r.valid g = true) :
    (createContext env a st r g t n .success).response.status = 201 := by
  simp [createContext_201 h]

/-- The same for the sponsored, BAT offset and capability report subscriptions, and for the
modifications. -/
@[req "REQ-29565-5.3.2.2.7-007" "REQ-29565-5.3.2.2.9-002" "REQ-29565-5.3.2.2.10-004"
  "REQ-29565-5.3.2.3.3-005"]
theorem modification_answered {st : QosState} {id : Nat} {p : TscPatch} {t w : Bool}
    {rec : TscRecord} (hf : st.contexts.find id = some rec) :
    (modifyContext st id p t w .success).response.status = (if w then 200 else 204) := by
  cases w <;> simp [modifyContext, hf, pcfError]

@[req "REQ-29565-5.3.2.3.4-005" "REQ-29565-5.3.2.3.5-005" "REQ-29565-5.3.2.3.6-008"
  "REQ-29565-5.3.2.3.7-008"]
theorem modification_success_ok {st : QosState} {id : Nat} {p : TscPatch} {t w : Bool}
    {rec : TscRecord} (hf : st.contexts.find id = some rec) :
    (modifyContext st id p t w .success).response.ok = true := by
  cases w <;> simp [modifyContext, hf, pcfError, Response.ok]

@[req "REQ-29565-5.3.2.3.9-005" "REQ-29565-5.3.2.3.10-005"]
theorem modification_applies {st : QosState} {id : Nat} {p : TscPatch} {t w : Bool}
    {rec : TscRecord} (hf : st.contexts.find id = some rec) :
    (modifyContext st id p t w .success).actions = rec.sessions.map .pcfUpdate := by
  simp [modifyContext, hf, pcfError]

/-! ## The "Events Subscription" sub-resource (clauses 5.3.2.6 and 5.3.2.7) -/

/-- Subscription to events (PUT on the sub-resource): created with 201 and its URI, or modified
with 200 and the representation, or 204. -/
@[req "REQ-29565-5.3.2.6.2-007" "REQ-29565-5.3.2.6.2-008" "REQ-29565-5.3.2.6.2-009"
  "REQ-29565-5.3.2.6.2-010"]
def subscribeEvents (apiRoot : String) (st : QosState) (id : Nat) (s : EventsSubsc)
    (withContent : Bool) : QosState × Response EventsSubsc × List Action :=
  match st.contexts.find id with
  | none => (st, problem 404, [])
  | some rec =>
    if !s.valid then (st, problem 400, [])
    else
      let st' := { st with contexts := st.contexts.set id { rec with events := some s } }
      match rec.events with
      | none => (st', { status := 201, body := some s, location := some (eventsUri apiRoot id) },
          rec.sessions.map .pcfUpdate)
      | some _ => (st', if withContent then { status := 200, body := some s }
          else { status := 204 }, rec.sessions.map .pcfUpdate)

/-- The answer of a new subscription carries the created sub-resource. -/
@[req "REQ-29565-5.3.2.6.2-001" "REQ-29565-5.3.2.6.2-011" "REQ-29565-5.3.2.6.2-012"
  "REQ-29565-5.3.2.6.2-013"]
theorem subscribeEvents_status {a : String} {st : QosState} {id : Nat} {s : EventsSubsc}
    {w : Bool} {rec : TscRecord} (hf : st.contexts.find id = some rec) (hv : s.valid = true) :
    (subscribeEvents a st id s w).2.1.status =
      (match rec.events with | none => 201 | some _ => if w then 200 else 204) := by
  unfold subscribeEvents
  cases he : rec.events <;> cases w <;> simp [hf, hv, he]

/-- The request content of a subscription: events, notification URI, notification correlation
identifier and the event specific information. -/
@[req "REQ-29565-5.3.2.6.2-002" "REQ-29565-5.3.2.6.2-003" "REQ-29565-5.3.2.6.2-004"
  "REQ-29565-5.3.2.6.2-005"]
theorem subscribeEvents_valid {s : EventsSubsc} (h : s.valid = true) :
    s.events ≠ [] ∧ s.notifUri ≠ "" ∧ s.notifCorreId ≠ "" := by
  simp only [EventsSubsc.valid, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    simp [hc] at h
  · intro hc
    simp [hc] at h
  · intro hc
    simp [hc] at h

/-- A successful subscription of an event specific kind: QoS monitoring with its information. -/
@[req "REQ-29565-5.3.2.6.2-006" "REQ-29565-5.3.2.6.2-014" "REQ-29565-5.3.2.6.3-001"
  "REQ-29565-5.3.2.6.3-002"]
theorem qosMonitoring_subscription {s : EventsSubsc} (h : s.valid = true)
    (hm : .qosMonitoring ∈ s.events) : (qosMonitoringOf s).isSome = true := by
  have := (EventsSubsc.valid_presence h).2 hm
  simp [qosMonitoringOf, hm, this]

/-- QoS monitoring is ended by an "events" array without "QOS_MONITORING". -/
@[req "REQ-29565-5.3.2.6.3-003" "REQ-29565-5.3.2.6.3-004" "REQ-29565-5.3.2.6.3-006"
  "REQ-29565-5.3.2.6.4-003"]
theorem qosMonitoringOf_omitted {s : EventsSubsc} (h : .qosMonitoring ∉ s.events) :
    qosMonitoringOf s = none := by
  unfold qosMonitoringOf
  rw [ite_eq_right]
  simpa [List.contains_iff_mem] using h

/-- Usage monitoring of sponsored data connectivity through the sub-resource. -/
@[req "REQ-29565-5.3.2.6.4-001" "REQ-29565-5.3.2.6.4-002" "REQ-29565-5.3.2.6.4-004"
  "REQ-29565-5.3.2.6.4-006"]
theorem usageMonitoringOf_omitted {s : EventsSubsc} (h : .usageReport ∉ s.events) :
    usageMonitoring s = none := by
  unfold usageMonitoring
  rw [ite_eq_right]
  simpa [List.contains_iff_mem] using h

/-- The report of network support for QoS monitoring through the sub-resource: omitted events end
it. -/
@[req "REQ-29565-5.3.2.6.5-001" "REQ-29565-5.3.2.6.5-002" "REQ-29565-5.3.2.6.5-003"
  "REQ-29565-5.3.2.6.5-004"]
theorem capabilityReport_omitted {s : EventsSubsc} (h : .qosMonCapRepo ∉ s.events) :
    capabilityReportSubscription s = [] := by
  unfold capabilityReportSubscription
  rw [ite_eq_right]
  simpa [List.contains_iff_mem] using h

/-- Ending the capability report sets "capTypes" to null, and the other information of the
sub-resource is included. -/
@[req "REQ-29565-5.3.2.6.5-005" "REQ-29565-5.3.2.6.5-006" "REQ-29565-5.3.2.6.5-007"
  "REQ-29565-5.3.2.6.5-008"]
def endCapabilityReport (s : EventsSubsc) : EventsSubsc :=
  { s with events := s.events.filter (· != .qosMonCapRepo), capTypes := [] }

theorem endCapabilityReport_ends (s : EventsSubsc) :
    capabilityReportSubscription (endCapabilityReport s) = [] :=
  capabilityReport_omitted (by simp [endCapabilityReport])

/-- The other event information is included and the PCF subscriptions are set accordingly, with
the answer of clause 5.3.2.6.1. -/
@[req "REQ-29565-5.3.2.6.3-005" "REQ-29565-5.3.2.6.3-007" "REQ-29565-5.3.2.6.4-005"
  "REQ-29565-5.3.2.6.4-007"]
def pcfSubscriptionsOf (s : EventsSubsc) : List String := pcfSubscriptions s.events

/-- A subscription of the sub-resource is created through the context creation, its modification
or the subscribe operation. -/
@[req "REQ-29565-5.3.2.6.1-001" "REQ-29565-5.3.2.6.1-002" "REQ-29565-5.3.2.6.1-003"
  "REQ-29565-5.3.2.6.1-004"]
theorem subscription_origins {a : String} {st : QosState} {id : Nat} {s : EventsSubsc}
    {w : Bool} {rec : TscRecord} (hf : st.contexts.find id = some rec) (hv : s.valid = true) :
    ∃ rec', (subscribeEvents a st id s w).1.contexts = st.contexts.set id rec' ∧
      rec'.events = some s := by
  refine ⟨{ rec with events := some s }, ?_, rfl⟩
  unfold subscribeEvents
  cases he : rec.events <;> simp [hf, hv, he]

/-- Unsubscription (DELETE on the sub-resource): the sub-resource is deleted with 204 and the
TSCTSF may delete the PCF subscription. -/
@[req "REQ-29565-5.3.2.7.2-001" "REQ-29565-5.3.2.7.2-002" "REQ-29565-5.3.2.7.2-003"
  "REQ-29565-5.3.2.7.2-004"]
def unsubscribeEvents (st : QosState) (id : Nat) : QosState × Response Unit × List Action :=
  match st.contexts.find id with
  | none => (st, problem 404, [])
  | some rec =>
    ({ st with contexts := st.contexts.set id { rec with events := none } }, { status := 204 },
      rec.sessions.map .pcfUpdate)

/-- A rejected or redirected unsubscription or subscription. -/
@[req "REQ-29565-5.3.2.6.2-015" "REQ-29565-5.3.2.6.2-016" "REQ-29565-5.3.2.7.2-005"
  "REQ-29565-5.3.2.7.2-006"]
def eventsRefusal (redirect : Option Redirection) (cause : Option String) : Response Unit :=
  match redirect with
  | some r => redirectResponse r
  | none => problem 400 cause

theorem eventsRefusal_not_ok (r : Option Redirection) (c : Option String) :
    (eventsRefusal r c).ok = false := by
  cases r with
  | none => rfl
  | some r => exact redirectResponse_not_ok r

/-- The subscription is removed by the unsubscribe operation, a modification or the termination
of the context. -/
@[req "REQ-29565-5.3.2.7.1-001" "REQ-29565-5.3.2.7.1-002" "REQ-29565-5.3.2.7.1-003"
  "REQ-29565-5.3.2.7.1-004"]
theorem events_removed (old : Option EventsSubsc) (ts : TsState) (st : QosState) (id : Nat)
    (u : AccumulatedUsage) :
    patchEvents old .remove = none ∧
      (terminateContext ts st id u).state.contexts.find id = none :=
  ⟨rfl, terminateContext_gone ts st id u⟩

/-! ## Notifications (clause 5.3.2.5) -/

/-- One report of QoS monitoring: uplink, downlink and round trip delays. -/
structure QosMonReport where
  ulDelays : List Nat := []
  dlDelays : List Nat := []
  rtDelays : List Nat := []
  deriving DecidableEq, Repr

/-- `CapabilityReport`: whether QoS monitoring of a type is supported. -/
structure CapabilityReport where
  capReport : Bool
  capType : String := "PACKET_DELAY"
  deriving DecidableEq, Repr

/-- `EventNotification` (clause 6.2.6.2.7). -/
structure EventNotification where
  event : TscEvent
  flowIds : List Nat := []
  qosMonReports : List QosMonReport := []
  appliedQosRef : Option String := none
  usgRep : Option AccumulatedUsage := none
  altQosNotSuppInd : Option Bool := none
  batOffsetInfo : Option (Int × Option Nat) := none
  qosMonCapRepos : List (String × CapabilityReport) := []
  deriving DecidableEq, Repr

/-- The presence conditions of an event notification: monitoring reports and capability reports
with their events, `capType` as the key of the map. -/
@[req "REQ-29565-6.2.6.2.7-001" "REQ-29565-6.2.6.2.7-004" "REQ-29565-6.2.6.2.7-005"
  "REQ-29565-6.2.6.2.7-006"]
def EventNotification.valid (n : EventNotification) : Bool :=
  (n.event != .qosMonitoring || !n.qosMonReports.isEmpty) &&
  (n.event != .batOffsetInfo || n.batOffsetInfo.isSome) &&
  (n.event != .qosMonCapRepo || !n.qosMonCapRepos.isEmpty) &&
  n.qosMonCapRepos.all fun e => e.2.capType == e.1

/-- `altQosNotSuppInd` defaults to false and is only meaningful for "QOS_NOT_GUARANTEED". -/
@[req "REQ-29565-6.2.6.2.7-002" "REQ-29565-6.2.6.2.7-003"]
def EventNotification.alternativesUnsupported (n : EventNotification) : Bool :=
  n.event == .qosNotGuaranteed && n.altQosNotSuppInd.getD false

/-- The affected flows are listed only when not all flows are affected. -/
def affectedFlows (all affected : List Nat) : List Nat :=
  if all.all affected.contains then [] else affected

theorem affectedFlows_all (all : List Nat) : affectedFlows all all = [] := by
  simp [affectedFlows, List.all_eq_true]

/-- Report of QoS notification control: whether the targets are guaranteed, the affected flows,
the applied alternative reference and, when the NG-RAN does not support alternative QoS profiles
and "AltQoSProfilesSupportReport" is supported, the indication of it. -/
@[req "REQ-29565-5.3.2.5.4-003" "REQ-29565-5.3.2.5.4-004" "REQ-29565-5.3.2.5.4-005"
  "REQ-29565-5.3.2.5.4-006"]
def qosNotifReport (guaranteed : Bool) (all affected : List Nat) (applied : Option String)
    (altSupported reportSupport : Bool) : EventNotification :=
  { event := if guaranteed then .qosGuaranteed else .qosNotGuaranteed,
    flowIds := affectedFlows all affected, appliedQosRef := applied,
    altQosNotSuppInd :=
      if !guaranteed && !altSupported && reportSupport then some true else none }

/-- The indication is set only when the alternative profiles are unsupported; when they are
supported it is omitted. -/
@[req "REQ-29565-5.3.2.5.4-007" "REQ-29565-5.3.2.5.4-008"]
theorem qosNotifReport_alt (g : Bool) (a f : List Nat) (r : Option String) (s rep : Bool)
    (h : s = true) : (qosNotifReport g a f r s rep).altQosNotSuppInd = none := by
  subst h
  simp [qosNotifReport]

/-- Report of service data flow deactivation. -/
@[req "REQ-29565-5.3.2.5.5-003" "REQ-29565-5.3.2.5.5-004" "REQ-29565-5.3.2.5.5-005"]
def deactivationReport (all affected : List Nat) : EventNotification :=
  { event := .failedResourcesAllocation, flowIds := affectedFlows all affected }

/-- Report of the resources allocation outcome received from the PCF. -/
@[req "REQ-29565-5.3.2.5.6-003" "REQ-29565-5.3.2.5.6-004" "REQ-29565-5.3.2.5.6-005"]
def allocationReport (successful : Bool) (all affected : List Nat) : EventNotification :=
  { event := if successful then .successfulResourcesAllocation else .failedResourcesAllocation,
    flowIds := affectedFlows all affected }

/-- Report of QoS monitoring: the affected flows and the monitored delays. -/
@[req "REQ-29565-5.3.2.5.7-003" "REQ-29565-5.3.2.5.7-004" "REQ-29565-5.3.2.5.7-005"
  "REQ-29565-5.3.2.5.7-006"]
def monitoringReport (all affected : List Nat) (reports : List QosMonReport) :
    EventNotification :=
  { event := .qosMonitoring, flowIds := affectedFlows all affected, qosMonReports := reports }

/-- The monitored delays of a report. -/
@[req "REQ-29565-5.3.2.5.7-007" "REQ-29565-5.3.2.5.7-008" "REQ-29565-5.3.2.5.7-009"]
def delays (r : QosMonReport) : List Nat := r.ulDelays ++ r.dlDelays ++ r.rtDelays

/-- Report of accumulated usage. -/
@[req "REQ-29565-5.3.2.5.8-005" "REQ-29565-5.3.2.5.8-006" "REQ-29565-5.3.2.5.8-007"]
def usageNotification (u : AccumulatedUsage) : EventNotification :=
  { event := .usageReport, usgRep := some u }

/-- The TSCTSF reports the usage when the threshold is reached or the consumer disables the
sponsored connectivity. -/
@[req "REQ-29565-5.3.2.5.8-001" "REQ-29565-5.3.2.5.8-002" "REQ-29565-5.3.2.5.8-003"]
def usageReportDue (enabled thresholds : Bool) (t : UsageThreshold) (u : AccumulatedUsage)
    (disabled : Bool) : Bool :=
  enabled && thresholds &&
    (t.duration.any (· ≤ u.duration) || t.totalVolume.any (· ≤ u.totalVolume) || disabled)

theorem usageReportDue_disabled (t : UsageThreshold) (u : AccumulatedUsage) :
    usageReportDue true true t u true = true := by simp [usageReportDue]

/-- Report of the BAT offset and of the optionally adjusted periodicity, only for a consumer that
asked for BAT adaptation, a BAT window or a periodicity range. -/
@[req "REQ-29565-5.3.2.5.10-001" "REQ-29565-5.3.2.5.10-003" "REQ-29565-5.3.2.5.10-004"
  "REQ-29565-5.3.2.5.10-005"]
def batReport (q : Option TscQosReq) (offset : Int) (period : Option Nat) :
    Option EventNotification :=
  if q.any (·.batRequested) then
    some { event := .batOffsetInfo, batOffsetInfo := some (offset, period) }
  else none

/-- The `BatOffsetInfo` carries the offset and the adjusted periodicity. -/
@[req "REQ-29565-5.3.2.5.10-006" "REQ-29565-5.3.2.3.9-006"]
theorem batReport_content {q : Option TscQosReq} {o : Int} {p : Option Nat}
    {n : EventNotification} (h : batReport q o p = some n) :
    n.batOffsetInfo = some (o, p) ∧ n.event = .batOffsetInfo := by
  unfold batReport at h
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · exact absurd h (by simp)

/-- Report of network support for QoS monitoring. -/
@[req "REQ-29565-5.3.2.5.11-003" "REQ-29565-5.3.2.5.11-004" "REQ-29565-5.3.2.5.11-005"
  "REQ-29565-5.3.2.5.11-006"]
def capabilityNotificationReport (supported : Bool) (all affected : List Nat) :
    EventNotification :=
  { event := .qosMonCapRepo, flowIds := affectedFlows all affected,
    qosMonCapRepos := [("PACKET_DELAY", { capReport := supported })] }

theorem reports_valid (s : Bool) (a f : List Nat) (u : AccumulatedUsage) :
    (capabilityNotificationReport s a f).valid = true ∧
      (usageNotification u).valid = true ∧ (deactivationReport a f).valid = true := by
  simp [capabilityNotificationReport, usageNotification, deactivationReport,
    EventNotification.valid]

/-- `EventsNotification`. -/
structure EventsNotification where
  notifCorreId : String
  events : List EventNotification
  deriving DecidableEq, Repr

/-- The notification of a context: the reports of the subscribed events only, posted to the
notification URI followed by "/notify". -/
@[req "REQ-29565-5.3.2.5.2-001" "REQ-29565-5.3.2.5.2-002" "REQ-29565-5.3.2.5.2-003"
  "REQ-29565-5.3.2.5.2-004"]
def buildNotification (sub : Option EventsSubsc) (reports : List EventNotification) :
    Option (String × EventsNotification) :=
  match sub with
  | none => none
  | some s =>
    let shown := reports.filter fun r => s.events.contains r.event
    if shown.isEmpty then none
    else some (s.notifUri ++ "/notify", { notifCorreId := s.notifCorreId, events := shown })

/-- Every notified event was subscribed to. -/
theorem buildNotification_subscribed {s : Option EventsSubsc} {r : List EventNotification}
    {u : String} {n : EventsNotification} (h : buildNotification s r = some (u, n)) :
    ∃ sub, s = some sub ∧ n.notifCorreId = sub.notifCorreId ∧
      ∀ e ∈ n.events, e.event ∈ sub.events := by
  unfold buildNotification at h
  cases s with
  | none => simp at h
  | some sub =>
    simp only at h
    split at h
    · exact absurd h (by simp)
    · cases h
      exact ⟨sub, rfl, rfl, fun e he => by
        simpa [List.contains_iff_mem] using (List.mem_filter.mp he).2⟩

/-- Without a subscription nothing is notified. -/
theorem buildNotification_none (r : List EventNotification) : buildNotification none r = none :=
  rfl

/-- The reports from the PCF are passed to a consumer that subscribed to them, for QoS
notification control, deactivation, allocation outcome and monitoring. -/
@[req "REQ-29565-5.3.2.5.4-001" "REQ-29565-5.3.2.5.5-001" "REQ-29565-5.3.2.5.6-001"
  "REQ-29565-5.3.2.5.7-001"]
theorem notification_iff_subscribed (s : EventsSubsc) (r : EventNotification) :
    (buildNotification (some s) [r]).isSome = true ↔ r.event ∈ s.events := by
  unfold buildNotification
  by_cases h : r.event ∈ s.events
  · simp [h]
  · simp [h]

/-- The same for the BAT offset, the network support report and requested QoS of UE groups. -/
@[req "REQ-29565-5.3.2.5.10-002" "REQ-29565-5.3.2.5.11-001" "REQ-29565-5.3.2.5.11-002"
  "REQ-29565-5.3.2.5.9-001"]
def pcfReportNotification (sub : Option EventsSubsc) (reports : List EventNotification) :
    Option (String × EventsNotification) := buildNotification sub reports

/-- The notifications of the events of the context use the same POST. -/
@[req "REQ-29565-5.3.2.5.4-002" "REQ-29565-5.3.2.5.5-002" "REQ-29565-5.3.2.5.6-002"
  "REQ-29565-5.3.2.5.7-002"]
theorem notification_uri {s : EventsSubsc} {r : List EventNotification} {u : String}
    {n : EventsNotification} (h : buildNotification (some s) r = some (u, n)) :
    u = s.notifUri ++ "/notify" := by
  unfold buildNotification at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  · cases h
    rfl

/-- The sponsored usage is notified with the same POST, acknowledged with 204. -/
@[req "REQ-29565-5.3.2.5.8-004" "REQ-29565-5.3.2.5.8-008"]
def usageDelivery (sub : Option EventsSubsc) (u : AccumulatedUsage) :
    Option (String × EventsNotification) := buildNotification sub [usageNotification u]

/-- After a usage report the consumer terminates the context, or provides new thresholds with a
PATCH or a PUT. -/
inductive ConsumerFollowUp where
  | terminate
  | patchThresholds (t : UsageThreshold)
  | putSubscription (s : EventsSubsc)
  deriving DecidableEq, Repr

/-- The follow up of a usage report. -/
@[req "REQ-29565-5.3.2.5.8-009"]
def followUpPatch : ConsumerFollowUp → Option TscPatch
  | .patchThresholds t => some (eventsPatch (sponsorThresholds t))
  | _ => none

/-- The consumer acknowledges a notification with 204, rejects it with a cause, or redirects. -/
@[req "REQ-29565-5.3.2.5.2-005" "REQ-29565-5.3.2.5.2-006" "REQ-29565-5.3.2.5.2-007"
  "REQ-29565-5.3.2.5.2-008"]
def answerEventNotification (accept : Bool) (redirect : Option Redirection)
    (cause : Option String) : Response Unit := answerNotification accept redirect cause

/-! ## Termination requests (clause 5.3.2.5.3) -/

/-- `TerminationInfo` (TS 29.514). -/
structure TerminationInfo where
  resUri : String
  termCause : String
  deriving DecidableEq, Repr

/-- When a context is no longer valid the TSCTSF posts to the notification URI followed by
"/terminate", with the resource URI and the cause. -/
@[req "REQ-29565-5.3.2.5.3-001" "REQ-29565-5.3.2.5.3-002" "REQ-29565-5.3.2.5.3-003"
  "REQ-29565-5.3.2.5.3-008"]
def terminationRequest (apiRoot : String) (id : Nat) (rec : TscRecord) (cause : String) :
    String × TerminationInfo :=
  (rec.req.notifUri ++ "/terminate", { resUri := tscUri apiRoot id, termCause := cause })

/-- The consumer acknowledges with 204 and then invokes the deletion, or rejects or redirects. -/
@[req "REQ-29565-5.3.2.5.3-004" "REQ-29565-5.3.2.5.3-005" "REQ-29565-5.3.2.5.3-006"
  "REQ-29565-5.3.2.5.3-007"]
def answerTermination (apiRoot : String) (id : Nat) (accept : Bool)
    (redirect : Option Redirection) (cause : Option String) : Response Unit × Option String :=
  let r := answerNotification accept redirect cause
  (r, if r.ok then some (terminationUri apiRoot id) else none)

/-- An accepted termination request is followed by the deletion, a rejected one is not. -/
theorem answerTermination_accept (a : String) (id : Nat) (c : Option String) :
    answerTermination a id true none c = ({ status := 204 }, some (terminationUri a id)) := rfl

theorem answerTermination_reject (a : String) (id : Nat) (c : Option String) :
    (answerTermination a id false none c).2 = none := rfl

end FiveGLean.TS29565
