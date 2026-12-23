/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29222.Core
import FiveGLean.TS29222.Http

/-!
# TS 29.222 clause 5.4: CAPIF events

Subscription, notification, update and removal of `CAPIF_Events_API` resources, with the event
filters and reporting requirements of the `Enhanced_event_report` feature. The monitoring service
of clause 5.7 uses the same operations.

## Main results

* `subscribe_then_notified`: an accepted subscription receives the events it asks for.
* `unsubscribe_silences`: a removed subscription receives nothing more.
* `reports_bounded`: with `maxReportNbr` no more reports are sent than asked for.
-/

namespace FiveGLean.TS29222

/-! ## Requests -/

/-- A subscription is a POST of `EventSubscription` to the subscriptions collection. -/
@[req "REQ-29222-5.4.2.2.2-001"]
def subscribeRequest : Request :=
  { method := .post, uri := "{apiRoot}/capif-events/v1/{subscriberId}/subscriptions",
    body := some "EventSubscription" }

/-- Unsubscribing is a DELETE of the individual subscription resource. -/
@[req "REQ-29222-5.4.2.3.2-001"]
def unsubscribeRequest : Request :=
  { method := .delete,
    uri := "{apiRoot}/capif-events/v1/{subscriberId}/subscriptions/{subscriptionId}" }

/-- A subscription is replaced by PUT and modified by PATCH on its resource. -/
@[req "REQ-29222-5.4.2.5.2-001" "REQ-29222-5.4.2.5.2-002" "REQ-29222-5.4.2.5.2-003"]
def subscriptionUpdateRequests : List Request :=
  [{ method := .put, uri := "{apiRoot}/capif-events/v1/{subscriberId}/subscriptions/{subscriptionId}",
     body := some "EventSubscription" },
   { method := .patch,
     uri := "{apiRoot}/capif-events/v1/{subscriberId}/subscriptions/{subscriptionId}",
     body := some "EventSubscriptionPatch" }]

/-- A notification is a POST of `EventNotification` to the notification destination received at
creation or update. -/
@[req "REQ-29222-5.4.2.4.2-001" "REQ-29222-8.3.3.2.2.1-001" "REQ-29222-8.3.3.2.2.1-002"]
def notifyRequest (destination : String) : Request :=
  { method := .post, uri := destination, body := some "EventNotification" }

/-! ## Reporting requirements and filters -/

/-- `notifMethod` of the reporting requirements. -/
@[req "REQ-29222-5.4.2.2.2-003"]
inductive NotificationMethod
  | periodic | oneTime | onEventDetection
  deriving DecidableEq, Repr, Inhabited

/-- `eventReq`, the reporting requirements of `Enhanced_event_report`. -/
structure ReportingInformation where
  notifMethod : Option NotificationMethod := none
  maxReportNbr : Option Nat := none
  monDur : Option Time := none
  repPeriod : Option Nat := none
  immRep : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The subscriber may send reporting requirements only with `Enhanced_event_report`. -/
@[req "REQ-29222-5.4.2.2.2-002"]
def reportingAllowed (enhanced : Bool) (r : Option ReportingInformation) : Bool :=
  r.isNone || enhanced

/-- Whether one more report may be sent: the monitoring duration has not passed and, for a one
time or counted subscription, the number of reports is not exhausted. -/
@[req "REQ-29222-5.4.2.2.2-004" "REQ-29222-5.4.2.2.2-005"]
def ReportingInformation.mayReport (r : ReportingInformation) (sent : Nat) (now : Time) : Bool :=
  r.monDur.all (now ≤ ·) && r.maxReportNbr.all (sent < ·) &&
    (r.notifMethod != some .oneTime || sent == 0)

/-- With periodic reporting the next report is due one repetition period after the previous one;
without a period nothing is due by time. -/
@[req "REQ-29222-5.4.2.2.2-006"]
def ReportingInformation.periodicDue (r : ReportingInformation) (last now : Time) : Bool :=
  r.notifMethod == some .periodic && r.repPeriod.any fun p => last + p ≤ now

/-- With the immediate reporting indication the current status is reported at creation. -/
@[req "REQ-29222-5.4.2.2.2-007"]
def ReportingInformation.immediate (r : ReportingInformation) : Bool := r.immRep

/-- The reports sent over a sequence of event times. -/
def reportsSent (r : ReportingInformation) : Nat → List Time → Nat
  | n, [] => n
  | n, t :: ts => reportsSent r (if r.mayReport n t then n + 1 else n) ts

/-- With `maxReportNbr` no more reports are sent than asked for, whatever happens. -/
theorem reports_bounded (r : ReportingInformation) (m : Nat) (h : r.maxReportNbr = some m)
    (ts : List Time) : ∀ n ≤ m, reportsSent r n ts ≤ m := by
  induction ts with
  | nil => intro n hn; exact hn
  | cons t ts ih =>
    intro n hn
    unfold reportsSent
    apply ih
    split
    · rename_i hm
      simp only [ReportingInformation.mayReport, h, Option.all_some, Bool.and_eq_true,
        decide_eq_true_eq] at hm
      exact hm.1.2
    · exact hn

/-- The filter attributes that are meaningful for an event: API identifiers for service API
events, invoker identifiers for invoker events, both for access control policy events, AEF
identifiers too for invocations and failed onboarding criteria. -/
@[req "REQ-29222-5.4.2.2.2-008"]
def filterFor (ext1 : Bool) : CAPIFEvent → CAPIFEventFilter → Bool
  | .serviceApiAvailable, f | .serviceApiUnavailable, f | .serviceApiUpdate, f =>
    f.apiInvokerIds.isEmpty && f.aefIds.isEmpty
  | .apiInvokerOnboarded, f | .apiInvokerOffboarded, f | .apiInvokerUpdated, f
  | .apiInvokerAuthorizationRevoked, f => f.apiIds.isEmpty && f.aefIds.isEmpty
  | .accessControlPolicyUpdate, f | .accessControlPolicyUnavailable, f => f.aefIds.isEmpty
  | .serviceApiInvocationSuccess, _ | .serviceApiInvocationFailure, _ => true
  | .apiInvokerOnboardingCriteriaFailed, f => ext1 || f == {}
  | .serviceApiOnboardedByApiInvokersCount, f | .serviceApiDiscoveryByApiInvokersCount, f =>
    f == {} || ext1 && f.apiInvokerIds.isEmpty && f.aefIds.isEmpty
  | .apiTopologyHidingCreated, _ | .apiTopologyHidingRevoked, _ => true

/-- A subscription is well formed: at least one event, one filter per event when filters are
given, each filter meaningful for its event. -/
def EventSubscription.valid (ext1 : Bool) (e : EventSubscription) : Bool :=
  !e.events.isEmpty &&
    (e.eventFilters.isEmpty || e.eventFilters.length == e.events.length) &&
    (e.events.zip e.eventFilters).all fun p => filterFor ext1 p.1 p.2

/-! ## Operations -/

/-- A subscriber is an onboarded API invoker or a registered API provider domain function. -/
@[req "REQ-29222-5.4.2.2.2-010"]
def Ccf.maySubscribe (s : Ccf) (subscriber : Id) : Bool :=
  s.onboarded subscriber ||
    s.providers.any fun p => p.funcs.any (·.1 == subscriber)

/-- `SubscribeEvent`: `201` with the new subscription; `403` for an unknown subscriber; `400`
for an ill formed request. -/
@[req "REQ-29222-5.4.2.2.2-012" "REQ-29222-5.4.2.2.2-013"]
def Ccf.subscribe (s : Ccf) (ext1 : Bool) (subscriber : Id) (e : EventSubscription) :
    Ccf × Except Err Subscription :=
  if s.maySubscribe subscriber then
    if e.valid ext1 then
      let sub : Subscription := { subscriberId := subscriber, subscriptionId := s.next, body := e }
      ({ s with next := s.next + 1, subs := sub :: s.subs }, .ok sub)
    else (s, .error ⟨400, none⟩)
  else (s, .error ⟨403, none⟩)

/-- The subscription of the subscriber with the identifier. -/
def Ccf.findSubscription (s : Ccf) (subscriber subscription : Id) : Option Subscription :=
  s.subs.find? fun x => x.subscriberId == subscriber && x.subscriptionId == subscription

/-- `UnsubscribeEvent`: deletes the resource (`204`). -/
@[req "REQ-29222-5.4.2.3.2-003" "REQ-29222-5.4.2.3.2-005"]
def Ccf.unsubscribe (s : Ccf) (subscriber subscription : Id) : Ccf × Except Err Unit :=
  match s.findSubscription subscriber subscription with
  | none => (s, .error ⟨404, none⟩)
  | some _ =>
    ({ s with subs := s.subs.filter fun x => x.subscriptionId != subscription }, .ok ())

/-- `UpdateEventSubscription` with PUT: replaces the subscription (`200` or `204`). -/
@[req "REQ-29222-5.4.2.5.2-005" "REQ-29222-5.4.2.5.2-008" "REQ-29222-5.4.2.5.2-007"]
def Ccf.updateSubscription (s : Ccf) (ext1 : Bool) (subscriber subscription : Id)
    (e : EventSubscription) : Ccf × Except Err Subscription :=
  match s.findSubscription subscriber subscription with
  | none => (s, .error ⟨404, none⟩)
  | some old =>
    if e.valid ext1 then
      let sub : Subscription := { old with body := e }
      ({ s with subs := s.subs.map fun x =>
          if x.subscriptionId = subscription then sub else x }, .ok sub)
    else (s, .error ⟨400, none⟩)

/-- The status of a successful update: `200` with the representation, or `204` without. -/
@[req "REQ-29222-5.4.2.5.2-009"]
def updateStatus (withBody : Bool) : Nat := if withBody then 200 else 204

/-- A failed update changes nothing. -/
theorem updateSubscription_error (s : Ccf) (ext1 : Bool) (a b : Id) (e : EventSubscription)
    (err : Err) (h : (s.updateSubscription ext1 a b e).2 = .error err) :
    (s.updateSubscription ext1 a b e).1 = s := by
  revert h
  unfold Ccf.updateSubscription
  split
  · intro _; rfl
  · split
    · intro h; simp at h
    · intro _; rfl

/-! ## Notification -/

/-- `CAPIFEventDetail`, clause 8.3.4.2.5. -/
structure CAPIFEventDetail where
  serviceAPIDescriptions : List ServiceAPIDescription := []
  apiIds : List Id := []
  apiInvokerIds : List Id := []
  accCtrlPolList : Option AccessControlPolicyListExt := none
  invocationLogs : List InvocationLog := []
  apiTopoHide : Option TopologyHiding := none
  onboardingCriteria : List OnboardingCriteria := []
  onboardedCount : List ApiInvokerCount := []
  discoveryCount : List DiscoveryCount := []
  deriving DecidableEq, Repr, Inhabited

/-- The details that accompany each event under `Enhanced_event_report`; `monitoring` is the
`ApiStatusMonitoring` feature and `ext1` the `CAPIF_Ext1` feature. -/
@[req "REQ-29222-5.4.2.4.2-002" "REQ-29222-5.4.2.4.2-003"]
def eventDetail (enhanced monitoring ext1 : Bool) (ev : CAPIFEvent) (x : Facts) :
    Option CAPIFEventDetail :=
  if enhanced then
    some (match ev with
      | .serviceApiAvailable | .serviceApiUnavailable =>
        { apiIds := x.apiIds,
          serviceAPIDescriptions := if monitoring then x.serviceAPIDescriptions else [] }
      | .serviceApiUpdate => { serviceAPIDescriptions := x.serviceAPIDescriptions }
      | .apiInvokerOnboarded | .apiInvokerOffboarded | .apiInvokerUpdated
      | .apiInvokerAuthorizationRevoked => { apiInvokerIds := x.apiInvokerIds }
      | .accessControlPolicyUpdate | .accessControlPolicyUnavailable =>
        { accCtrlPolList := x.accCtrlPolList }
      | .serviceApiInvocationSuccess | .serviceApiInvocationFailure =>
        { invocationLogs := x.invocationLogs }
      | .apiTopologyHidingCreated | .apiTopologyHidingRevoked => { apiTopoHide := x.apiTopoHide }
      | .apiInvokerOnboardingCriteriaFailed => { onboardingCriteria := x.onboardingCriteria }
      | .serviceApiOnboardedByApiInvokersCount =>
        if ext1 then { onboardedCount := x.onboardedCount } else {}
      | .serviceApiDiscoveryByApiInvokersCount =>
        if ext1 then { discoveryCount := x.discoveryCount } else {})
  else none

/-- The subscriber answers `204` to a notification it processed and an error status otherwise. -/
@[req "REQ-29222-5.4.2.4.2-004" "REQ-29222-5.4.2.4.2-005"]
def notificationResponse (processed : Bool) : Nat := if processed then 204 else 400

/-- An accepted subscription is sent every event it asks for, to the notification destination
that it gave. -/
@[req "REQ-29222-8.3.4.2.2-003"]
theorem subscribe_then_notified (s : Ccf) (ext1 : Bool) (a : Id) (e : EventSubscription)
    (sub : Subscription) (h : (s.subscribe ext1 a e).2 = .ok sub) (ev : CAPIFEvent) (x : Facts)
    (hw : e.wants ev x = true) :
    Notification.event sub.subscriptionId e.notificationDestination ev x ∈
      ((s.subscribe ext1 a e).1.emit ev x).outbox := by
  revert h
  unfold Ccf.subscribe
  split
  · split
    · intro h
      simp only [Except.ok.injEq] at h
      subst h
      simp [Ccf.emit, Ccf.notices, hw]
    · intro h; simp at h
  · intro h; simp at h

/-- After unsubscribing, no further notification is produced for that subscription. -/
theorem unsubscribe_silences (s : Ccf) (a b : Id) (h : (s.unsubscribe a b).2 = .ok ())
    (ev : CAPIFEvent) (x : Facts) (d : String) (ev' : CAPIFEvent) (x' : Facts) :
    Notification.event b d ev' x' ∉ (s.unsubscribe a b).1.notices ev x := by
  intro m
  obtain ⟨sub, hsub, _, e⟩ := Ccf.mem_notices _ ev x _ m
  have hid : sub.subscriptionId = b := by
    injection e with e1
    exact e1.symm
  revert h hsub
  unfold Ccf.unsubscribe
  split
  · intro h; simp at h
  · intro _ hsub
    have := (List.mem_filter.mp hsub).2
    simp [hid] at this

/-! ## Monitoring -/

/-- `CAPIF_Monitoring_API`: the events service asked for the events of clause 8.3.4.3.3. -/
@[req "REQ-29222-5.7-001"]
def Ccf.monitor (s : Ccf) (ext1 : Bool) (subscriber : Id) (events : List CAPIFEvent)
    (destination : String) : Ccf × Except Err Subscription :=
  s.subscribe ext1 subscriber { events, notificationDestination := destination }

end FiveGLean.TS29222
