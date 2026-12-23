/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29591.Procedures.Core

/-!
# TS 29.591 clause 4.2: Nnef_EventExposure

The life cycle of an event subscription at the NEF (create, modify, delete, notify) with the
reporting options that change what the consumer receives:

* sampling of the target UEs, optionally partition by partition;
* a group reporting guard time during which reports are accumulated;
* muting of the notifications, with the stored reports and their retrieval.
-/

namespace FiveGLean.TS29591.Procs.EventExposure

open FiveGLean.Spec
open FiveGLean.TS29558
open FiveGLean.TS29122.Procs (Store)
open FiveGLean.TS29591.Procs

/-! ## Targets and subscription contents -/

/-- The target of the reporting: some UEs, a group, or any UE. -/
@[req "REQ-29591-4.2.1.1-001"]
inductive Target where
  | ues (supis : List String)
  | group (id : String)
  | anyUe
  deriving Repr, DecidableEq

/-- Whether a UE with its groups is part of the target. -/
def Target.covers : Target → String → List String → Bool
  | .ues l, u, _ => l.contains u
  | .group g, _, gs => gs.contains g
  | .anyUe, _, _ => true

/-- Mandatory attributes of `NefEventExposureSubsc`: where to notify, the correlation id and
the subscribed events. -/
@[req "REQ-29591-4.2.2.2.2-002" "REQ-29591-4.2.2.2.2-003" "REQ-29591-4.2.2.2.2-004"
  "REQ-29591-4.2.2.2.2-005"]
def subscriptionMandatory : List String := ["notifUri", "notifId", "eventsSubs"]

/-- Optional attributes, with the feature that each one needs, if any. -/
@[req "REQ-29591-4.2.2.2.2-006" "REQ-29591-4.2.2.2.2-007"]
def subscriptionOptional : List (String × Option String) :=
  [("eventsRepInfo", none), ("dataAccProfId", some "DataAccProfileId")]

/-- Whether an optional attribute may be sent with the negotiated features. -/
def optionalAllowed (features : List String) (a : String) : Bool :=
  subscriptionOptional.any fun p => p.1 == a && p.2.all features.contains

/-- The data access profile identifier needs `DataAccProfileId` and a subscription to a media
streaming event. -/
@[req "REQ-29591-4.2.2.2.2-008"]
def dataAccProfAllowed (features events : List String) : Bool :=
  features.contains "DataAccProfileId" &&
    events.any ["MS_QOE_METRICS", "MS_CONSUMPTION", "MS_NET_ASSIST_INVOCATION",
      "MS_DYN_POLICY_INVOCATION", "MS_ACCESS_ACTIVITY"].contains

/-- Mandatory and optional attributes of one `NefEventSubs` entry. -/
@[req "REQ-29591-4.2.2.2.2-009" "REQ-29591-4.2.2.2.2-010" "REQ-29591-4.2.2.2.2-011"]
def eventSubsMandatory : List String := ["event", "eventFilter"]

/-- Event specific reporting information needs `PerEventRepReq`. -/
@[req "REQ-29591-4.2.2.2.2-012" "REQ-29591-4.2.2.2.2-013"]
def eventRepInfoAllowed (features : List String) : Bool := features.contains "PerEventRepReq"

/-- The attributes of `eventsRepInfo`, with the feature or circumstance each one needs. -/
@[req "REQ-29591-4.2.2.2.2-014" "REQ-29591-4.2.2.2.2-015" "REQ-29591-4.2.2.2.2-016"
  "REQ-29591-4.2.2.2.2-017"]
def reportingAttrs : List (String × Option String) :=
  [("notifMethod", none), ("maxReportNbr", none), ("monDur", none)]

/-- Further attributes of `eventsRepInfo`. -/
@[req "REQ-29591-4.2.2.2.2-018" "REQ-29591-4.2.2.2.2-019" "REQ-29591-4.2.2.2.2-020"
  "REQ-29591-4.2.2.2.2-021"]
def reportingSamplingAttrs : List (String × Option String) :=
  [("repPeriod", none), ("immRep", none), ("sampRatio", none), ("partitionCriteria", some "EneNA")]

/-- Guard time, notification flag and muting instructions. -/
@[req "REQ-29591-4.2.2.2.2-022" "REQ-29591-4.2.2.2.2-023" "REQ-29591-4.2.2.2.2-024"]
def reportingMutingAttrs (notifFlagDeactivate : Bool) : List (String × Option String) :=
  [("grpRepTime", none), ("notifFlag", some "EneNA")] ++
    if notifFlagDeactivate then [("notifFlagInstruct", some "EnhDataMgmt")] else []

/-- Muting instructions are only for a subscription that deactivates the notifications. -/
theorem notifFlagInstruct_needs_deactivate :
    ¬("notifFlagInstruct", some "EnhDataMgmt") ∈ reportingMutingAttrs false := by
  decide

/-- With `PerEventRepReq`, the common reporting requirements apply to an event only when it has
none of its own. -/
@[req "REQ-29591-4.2.2.2.2-025"]
def effectiveReporting {α : Type} (perEvent : Bool) (common specific : Option α) : Option α :=
  if perEvent then specific.orElse fun _ => common else common

theorem effectiveReporting_specific {α : Type} (common : Option α) (s : α) :
    effectiveReporting true common (some s) = some s := rfl

theorem effectiveReporting_common {α : Type} (common : Option α) :
    effectiveReporting true common none = common := rfl

/-! ## Sampling -/

/-- The number of UEs out of `n` that a sampling ratio in percent selects, rounded up
(AMB-2959101). -/
def sampleSize (ratio n : Nat) : Nat := (n * min ratio 100 + 99) / 100

theorem sampleSize_le (ratio n : Nat) : sampleSize ratio n ≤ n := by
  unfold sampleSize
  have h : n * min ratio 100 ≤ n * 100 := Nat.mul_le_mul_left n (Nat.min_le_right _ _)
  omega

/-- The random subset selected by the sampling ratio. The random order is the argument. -/
@[req "REQ-29591-4.2.2.2.2-034"]
def sample (ratio : Nat) (shuffled : List String) : List String :=
  shuffled.take (sampleSize ratio shuffled.length)

/-- With partition criteria the UEs are partitioned first and each partition is sampled. -/
@[req "REQ-29591-4.2.2.2.2-035"]
def samplePartitions (ratio : Nat) (partitions : List (List String)) : List String :=
  partitions.flatMap (sample ratio)

/-- Sampling only selects target UEs. -/
theorem sample_subset (r : Nat) (l : List String) (u : String) (h : u ∈ sample r l) : u ∈ l :=
  List.mem_of_mem_take h

/-- A ratio of 100 percent keeps every UE. -/
theorem sample_full (l : List String) : sample 100 l = l := by
  unfold sample sampleSize
  apply List.take_of_length_le
  simp only [Nat.min_self]
  omega

theorem mem_samplePartitions (r : Nat) (ps : List (List String)) (u : String)
    (h : u ∈ samplePartitions r ps) : ∃ p ∈ ps, u ∈ p := by
  obtain ⟨p, hp, hu⟩ := List.mem_flatMap.mp h
  exact ⟨p, hp, sample_subset r p u hu⟩

/-- Every non-empty partition contributes a UE when the ratio is positive. -/
theorem samplePartitions_nonempty (r : Nat) (hr : 0 < r) (ps : List (List String))
    (p : List String) (hp : p ∈ ps) (hne : p ≠ []) :
    ∃ u ∈ p, u ∈ samplePartitions r ps := by
  cases p with
  | nil => exact absurd rfl hne
  | cons u t =>
    refine ⟨u, List.mem_cons_self, List.mem_flatMap.mpr ⟨_, hp, ?_⟩⟩
    have hs : 0 < sampleSize r (u :: t).length := by
      unfold sampleSize
      have h1 : 1 ≤ min r 100 := by omega
      have h2 : 1 * 1 ≤ (u :: t).length * min r 100 :=
        Nat.mul_le_mul (by simp) h1
      omega
    unfold sample
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : sampleSize r (u :: t).length ≠ 0)
    rw [hk, List.take_succ_cons]
    exact List.mem_cons_self

/-! ## Reports and muting -/

/-- One observed event. -/
structure Report where
  event : String
  time : Nat
  ue : String := ""
  deriving Repr, DecidableEq

/-- What the NEF does when its buffer of stored events is full. -/
inductive MutingException where
  | dropOldest
  | sendStored
  deriving Repr, DecidableEq

/-- The reporting state of a subscription. -/
structure Reporting where
  muted : Bool := false
  stored : List Report := []
  /-- How many events the NEF can store while muted. -/
  capacity : Nat := 16
  onFull : MutingException := .dropOldest
  deriving Repr, DecidableEq

/-- The values of the `notifFlag` attribute. -/
inductive NotifFlag where
  | activate
  | deactivate
  | retrieval
  deriving Repr, DecidableEq

/-- An observed event: it is sent at once, or stored while the subscription is muted. When the
store is full, the muting exception of the configuration or of `notifFlagInstruct` applies. -/
@[req "REQ-29591-4.2.2.2.2-038" "REQ-29591-4.2.2.2.2-039"]
def observe (r : Reporting) (e : Report) : Reporting × List Report :=
  if !r.muted then (r, [e])
  else if r.stored.length < r.capacity then ({ r with stored := r.stored ++ [e] }, [])
  else match r.onFull with
    | .dropOldest => ({ r with stored := (r.stored ++ [e]).drop 1 }, [])
    | .sendStored => ({ r with stored := [e] }, r.stored)

/-- The effect of the `notifFlag` of a request on the reporting state, with the reports sent. -/
@[req "REQ-29591-4.2.2.2.3-011"]
def applyFlag (r : Reporting) : NotifFlag → Reporting × List Report
  | .deactivate => ({ r with muted := true }, [])
  | .retrieval => ({ r with muted := true, stored := [] }, r.stored)
  | .activate => ({ r with muted := false, stored := [] }, r.stored)

/-- A muted subscription sends nothing while there is room to store. -/
theorem observe_muted (r : Reporting) (e : Report) (hm : r.muted = true)
    (hr : r.stored.length < r.capacity) : (observe r e).2 = [] := by
  simp [observe, hm, hr]

/-- An unmuted subscription sends every observed event at once. -/
theorem observe_unmuted (r : Reporting) (e : Report) (hm : r.muted = false) :
    observe r e = (r, [e]) := by
  simp [observe, hm]

/-- While there is room, muting loses nothing: the event is stored. -/
theorem observe_stored (r : Reporting) (e : Report) (hm : r.muted = true)
    (hr : r.stored.length < r.capacity) : (observe r e).1.stored = r.stored ++ [e] := by
  simp [observe, hm, hr]

/-- With the `sendStored` exception no report is ever lost: what was stored, together with the
new event, is either sent or still stored. -/
theorem observe_conserves (r : Reporting) (e : Report) (hf : r.onFull = .sendStored)
    (hm : r.muted = true) :
    (observe r e).2 ++ (observe r e).1.stored = r.stored ++ [e] := by
  by_cases hr : r.stored.length < r.capacity <;> simp [observe, hm, hr, hf]

/-- `RETRIEVAL` sends the stored events and mutes again, so that later events are stored. -/
@[req "REQ-29591-4.2.2.2.3-010"]
theorem retrieval_sends_and_mutes (r : Reporting) :
    applyFlag r .retrieval = ({ r with muted := true, stored := [] }, r.stored) := rfl

/-- `ACTIVATE` unmutes and sends what was stored. -/
theorem activate_unmutes (r : Reporting) :
    (applyFlag r .activate).1.muted = false ∧ (applyFlag r .activate).2 = r.stored :=
  ⟨rfl, rfl⟩

/-! ## The group reporting guard time -/

/-- The reports accumulated until the guard time expires. -/
structure Guard where
  until_ : Nat
  held : List Report := []
  deriving Repr, DecidableEq

/-- A report within the guard time is held; at its expiry all held reports are notified. -/
@[req "REQ-29591-4.2.2.2.2-036" "REQ-29591-4.2.2.2.2-037"]
def guardStep (g : Guard) (now : Nat) (e : Option Report) : Guard × List Report :=
  if now < g.until_ then ({ g with held := g.held ++ e.toList }, [])
  else ({ g with held := [] }, g.held ++ e.toList)

/-- Nothing is notified before the guard time expires. -/
theorem guardStep_before (g : Guard) (now : Nat) (e : Option Report) (h : now < g.until_) :
    (guardStep g now e).2 = [] := by
  simp [guardStep, h]

/-- At the expiry every held report is notified. -/
theorem guardStep_after (g : Guard) (now : Nat) (e : Option Report) (h : g.until_ ≤ now) :
    (guardStep g now e).2 = g.held ++ e.toList := by
  simp [guardStep, Nat.not_lt.mpr h]

/-! ## Sampling and guard time on modification -/

/-- On a `PUT` the sampling ratio selects again. -/
@[req "REQ-29591-4.2.2.2.3-006"]
def resample (ratio : Nat) (shuffled : List String) : List String := sample ratio shuffled

/-- On a `PUT` with partition criteria the partitions are sampled. -/
@[req "REQ-29591-4.2.2.2.3-007"]
def resamplePartitions (ratio : Nat) (partitions : List (List String)) : List String :=
  samplePartitions ratio partitions

/-- On a `PUT` the guard time starts again with nothing accumulated. -/
@[req "REQ-29591-4.2.2.2.3-008" "REQ-29591-4.2.2.2.3-009"]
def newGuard (now grpRepTime : Nat) : Guard := { until_ := now + grpRepTime }

/-! ## The muting settings of a request -/

/-- What a request asks about muting and whether the NEF accepts it. -/
structure MutingRequest where
  flag : Option NotifFlag := none
  instructed : Bool := false
  acceptable : Bool := true
  deriving Repr, DecidableEq

/-- Muting instructions that the NEF does not accept are refused with `403` and
`MUTING_INSTR_NOT_ACCEPTED`. -/
@[req "REQ-29591-4.2.2.2.2-041" "REQ-29591-4.2.2.2.3-013"]
def mutingRefusal (m : MutingRequest) : Option Reply :=
  if (m.flag.isSome || m.instructed) && !m.acceptable
  then some (forbidden "MUTING_INSTR_NOT_ACCEPTED") else none

/-- With `EnhDataMgmt` the applied muting settings are indicated in the response. -/
@[req "REQ-29591-4.2.2.2.2-040" "REQ-29591-4.2.2.2.3-012"]
def mutingSettingReturned (enhDataMgmt : Bool) (m : MutingRequest) : Bool :=
  enhDataMgmt && (m.flag.isSome || m.instructed) && m.acceptable

/-- A refused request never reports applied settings. -/
theorem mutingSetting_not_refused (f : Bool) (m : MutingRequest)
    (h : mutingSettingReturned f m = true) : mutingRefusal m = none := by
  simp only [mutingSettingReturned, Bool.and_eq_true] at h
  simp [mutingRefusal, h.2]

/-! ## The subscriptions of the NEF -/

/-- An individual event subscription. -/
structure Subscription where
  notifUri : String
  notifId : String
  target : Target := .anyUe
  events : List String
  immRep : Bool := false
  reporting : Reporting := {}
  deriving Repr, DecidableEq

/-- The subscriptions by identifier. -/
abbrev Subscriptions := Store Subscription

/-- The URI of the collection of subscriptions. -/
def subscriptionsUri : String := "nnef-eventexposure/v1/subscriptions"

/-- To subscribe, the consumer sends a `POST` with a `NefEventExposureSubsc`. -/
@[req "REQ-29591-4.2.2.2.2-001"]
def subscribeRequest : HttpReq :=
  apiRequest .post "nnef-eventexposure" "subscriptions" (some "NefEventExposureSubsc")

/-- Reports that are immediately available and asked for. -/
@[req "REQ-29591-4.2.2.2.2-033" "REQ-29591-4.2.2.2.3-005"]
def immediateReports (immRep : Bool) (available : List Report) : List Report :=
  if immRep then available else []

theorem immediateReports_none (l : List Report) : immediateReports false l = [] := rfl

/-- Create the individual resource and answer `201 Created` with its URI and representation. -/
@[req "REQ-29591-4.2.2.2.2-027" "REQ-29591-4.2.2.2.2-028" "REQ-29591-4.2.2.2.2-029"
  "REQ-29591-4.2.2.2.2-031"]
def create (s : Subscriptions) (id : String) (sub : Subscription) :
    Subscriptions × Reply :=
  createIn s subscriptionsUri id sub

/-- The content of the `201 Created` response: the representation of the created resource with
the immediately available reports. -/
@[req "REQ-29591-4.2.2.2.2-030" "REQ-29591-4.2.2.2.2-032"]
def createdContent (sub : Subscription) (available : List Report) :
    Subscription × List Report :=
  (sub, immediateReports sub.immRep available)

/-- Reception of the subscription request: an unfulfillable request is answered with an error
and creates nothing. -/
@[req "REQ-29591-4.2.2.2.2-026"]
def subscribe (i : Incoming) (s : Subscriptions) (id : String) (sub : Subscription) :
    Subscriptions × Reply :=
  serve i s (create · id sub)

/-- A failed request creates nothing. -/
theorem subscribe_error (r : Reply) (i : Incoming) (s : Subscriptions) (id : String)
    (sub : Subscription) (h : i.screen = some r) : subscribe i s id sub = (s, r) :=
  serve_screened i s _ r h

theorem subscribe_get (s : Subscriptions) (id : String) (sub : Subscription) :
    (subscribe {} s id sub).1.get id = some sub := by
  have h : subscribe {} s id sub = create s id sub := rfl
  rw [h]
  exact createIn_get s subscriptionsUri id sub

/-- A modification is a `PUT` on the individual resource. -/
@[req "REQ-29591-4.2.2.2.3-001"]
def modifyRequest (id : String) : HttpReq :=
  apiRequest .put "nnef-eventexposure" ("subscriptions/" ++ id) (some "NefEventExposureSubsc")

/-- The NEF replaces the subscription and answers `200 OK` with it, or `204 No Content`. -/
@[req "REQ-29591-4.2.2.2.3-004"]
def modify (s : Subscriptions) (id : String) (sub : Subscription) (withBody : Bool) :
    Subscriptions × Answer Subscription :=
  match s.get id with
  | none => (s, { reply := notFound })
  | some _ => (s.put id sub, updated withBody sub)

/-- Reception of the modification: errors and, with `ES3XX`, redirections change nothing. -/
@[req "REQ-29591-4.2.2.2.3-002" "REQ-29591-4.2.2.2.3-003"]
def receiveModify (i : Incoming) (s : Subscriptions) (id : String) (sub : Subscription)
    (withBody : Bool) : Subscriptions × Answer Subscription :=
  match i.screen with
  | some r => (s, { reply := r })
  | none => modify s id sub withBody

theorem receiveModify_redirect (rd : Redirect) (s : Subscriptions) (id : String)
    (sub : Subscription) (b : Bool) :
    receiveModify { redirect := some rd } s id sub b = (s, { reply := rd.reply }) := rfl

theorem modify_applied (s : Subscriptions) (id : String) (old sub : Subscription) (b : Bool)
    (h : s.get id = some old) : (modify s id sub b).1.get id = some sub := by
  simp [modify, h, Store.get_put]

/-- To unsubscribe, the consumer sends a `DELETE` on the individual resource. -/
@[req "REQ-29591-4.2.2.3.2-001"]
def unsubscribeRequest (id : String) : HttpReq :=
  apiRequest .delete "nnef-eventexposure" ("subscriptions/" ++ id)

/-- The NEF removes the subscription and answers `204 No Content`. -/
@[req "REQ-29591-4.2.2.3.2-004"]
def remove (s : Subscriptions) (id : String) : Subscriptions × Reply := deleteIn s id

/-- Reception of the unsubscription. -/
@[req "REQ-29591-4.2.2.3.2-002" "REQ-29591-4.2.2.3.2-003"]
def unsubscribe (i : Incoming) (s : Subscriptions) (id : String) : Subscriptions × Reply :=
  serve i s (remove · id)

/-- After a successful unsubscription the subscription is gone. -/
theorem unsubscribe_gone (s : Subscriptions) (id : String) :
    (unsubscribe {} s id).1.get id = none := by
  have h : unsubscribe {} s id = deleteIn s id := rfl
  rw [h]
  exact deleteIn_get s id

/-! ## Notifications (clause 4.2.2.4) -/

/-- One entry of `eventNotifs`: the event and the time at which it was observed. -/
@[req "REQ-29591-4.2.2.4.2-005" "REQ-29591-4.2.2.4.2-006"]
def notifyEntry (r : Report) : String × Nat := (r.event, r.time)

/-- A `NefEventExposureNotif`: the correlation id and the observed events. -/
structure Notification where
  notifId : String
  eventNotifs : List (String × Nat)
  deriving Repr, DecidableEq

/-- Build the notification of the reports for a subscription. -/
@[req "REQ-29591-4.2.2.4.2-002" "REQ-29591-4.2.2.4.2-003" "REQ-29591-4.2.2.4.2-004"]
def notificationOf (sub : Subscription) (reports : List Report) : Notification :=
  { notifId := sub.notifId, eventNotifs := reports.map notifyEntry }

/-- The NEF sends a `POST` to the notification URI of the subscription for each event of
interest that it observes and does not mute. -/
@[req "REQ-29591-4.2.2.4.2-001"]
def onEvent (s : Subscriptions) (ueGroups : List String) (r : Report) :
    Subscriptions × List (HttpReq × Notification) :=
  let step (e : String × Subscription) :=
    if e.2.events.contains r.event && e.2.target.covers r.ue ueGroups then
      let (rep, out) := observe e.2.reporting r
      ((e.1, { e.2 with reporting := rep }),
        out.map fun x => (notification e.2.notifUri "NefEventExposureNotif",
          notificationOf e.2 [x]))
    else (e, [])
  let stepped := s.map step
  (stepped.map Prod.fst, stepped.flatMap Prod.snd)

/-- Every notification goes to the URI of a subscription that asked for the event. -/
theorem onEvent_notifUri (s : Subscriptions) (g : List String) (r : Report)
    (n : HttpReq × Notification) (h : n ∈ (onEvent s g r).2) :
    ∃ e ∈ s, r.event ∈ e.2.events ∧ n.1.uri = e.2.notifUri ∧ n.2.notifId = e.2.notifId := by
  simp only [onEvent, List.mem_flatMap, List.mem_map] at h
  obtain ⟨p, ⟨e, he, rfl⟩, hn⟩ := h
  refine ⟨e, he, ?_⟩
  split at hn
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    simp only [List.mem_map] at hn
    obtain ⟨x, _, rfl⟩ := hn
    exact ⟨hc.1, rfl, rfl⟩
  · simp at hn

/-- Without any subscription nothing is notified. -/
theorem onEvent_empty (g : List String) (r : Report) : (onEvent [] g r).2 = [] := rfl

/-- The consumer acknowledges a processed notification with `204 No Content`; an unprocessable
one is answered with an error. -/
@[req "REQ-29591-4.2.2.4.2-012" "REQ-29591-4.2.2.4.2-014"]
def consumerAnswer (failure : Option { n : Nat // 400 ≤ n }) : Reply :=
  consumerReply failure none

/-- With `ES3XX`, the consumer may redirect the notification. -/
@[req "REQ-29591-4.2.2.4.2-013"]
def consumerRedirect (rd : Redirect) : Reply := consumerReply none (some rd)

theorem consumerAnswer_ok : consumerAnswer none = noContent := rfl

end FiveGLean.TS29591.Procs.EventExposure
