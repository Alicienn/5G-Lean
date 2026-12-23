/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29122.Procedures.Core

/-!
# TS 29.122 clause 4.4.2: monitoring procedures

The subscription is a state machine: monitoring event reports, the group reporting guard time,
the monitoring duration and the deletion requested by the HSS are its events, and the
notifications sent to the SCS/AS its outputs.
-/

namespace FiveGLean.TS29122.Procs.Monitoring

open FiveGLean.Spec
open FiveGLean.TS29522.Proc (Answer Backend)
open FiveGLean.TS29122.Procs

/-! ## Requesting a subscription (clause 4.4.2.2.1) -/

/-- The body of a `POST` creating a monitoring event subscription. -/
structure CreateBody where
  scsAsId : Option String
  monitoringType : Option String
  notificationDestination : Option String
  externalId : Option String := none
  msisdn : Option String := none
  externalGroupId : Option String := none
  maximumNumberOfReports : Option Nat := none
  monitorExpireTime : Option Nat := none
  groupReportGuardTime : Option Nat := none
  addnMonTypes : List String := []
  deriving Repr, DecidableEq

/-- The identifiers of the targeted UE(s) that the body gives. -/
def CreateBody.targets (b : CreateBody) : List String :=
  [b.externalId, b.msisdn, b.externalGroupId].filterMap id

/-- The mandatory content: the SCS/AS identifier, the monitoring type, the notification
destination address and exactly one identifier of the targeted UE(s). -/
@[req "REQ-29122-4.4.2.2.1-001", req "REQ-29122-4.4.2.2.1-002",
  req "REQ-29122-4.4.2.2.1-003", req "REQ-29122-4.4.2.2.1-004"]
def CreateBody.ok (b : CreateBody) : Bool :=
  b.scsAsId.isSome && b.monitoringType.isSome && b.notificationDestination.isSome &&
    b.targets.length == 1

/-- The notification destination and the identifier are required. -/
@[req "REQ-29122-4.4.2.2.1-005", req "REQ-29122-4.4.2.2.1-006"]
theorem CreateBody.ok_needs (b : CreateBody) (h : b.ok = true) :
    b.notificationDestination.isSome = true ∧ b.targets.length = 1 := by
  simp only [CreateBody.ok, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.2, h.2⟩

/-- An External Group Identifier makes it a subscription for a group of UEs, an External
Identifier or MSISDN one for an individual UE. -/
@[req "REQ-29122-4.4.2.2.1-007"]
def CreateBody.isGroup (b : CreateBody) : Bool := b.externalGroupId.isSome

/-- The optional content does not decide whether the request is acceptable. -/
@[req "REQ-29122-4.4.2.2.1-008", req "REQ-29122-4.4.2.2.1-009",
  req "REQ-29122-4.4.2.2.1-010", req "REQ-29122-4.4.2.2.1-011"]
theorem CreateBody.ok_optional (b : CreateBody) (m e g : Option Nat) (a : List String) :
    ({ b with maximumNumberOfReports := m, monitorExpireTime := e, groupReportGuardTime := g,
              addnMonTypes := a } : CreateBody).ok = b.ok := rfl

/-- Several events can be targeted with additional monitoring types. -/
@[req "REQ-29122-4.4.2.2.1-012"]
def CreateBody.events (b : CreateBody) : List String :=
  b.monitoringType.toList ++ b.addnMonTypes

/-- The methods that modify an individual subscription, according to the features. -/
@[req "REQ-29122-4.4.2.2.1-013", req "REQ-29122-4.4.2.2.1-017"]
def updateMethods (features : List String) : List String :=
  (if features.contains "Subscription_modification" then ["PUT"] else []) ++
    (if features.contains "Subscription_Patch" then ["PATCH"] else [])

/-- The attributes of the creation that no update changes. -/
def fixedAttributes : List String :=
  ["msisdn", "externalId", "externalGroupId", "mtcProviderId", "supportedFeatures"]

/-- The attributes that an update changes neither, when they were provided. -/
def providedAttributes : List String := ["requestTestNotification", "websockNotifConfig"]

/-- A `PUT` keeps the identifiers, the MTC provider and the features, and the test and
websocket attributes when they were given. -/
@[req "REQ-29122-4.4.2.2.1-014", req "REQ-29122-4.4.2.2.1-015"]
def putOk (old new : Doc) : Bool :=
  unchanged fixedAttributes old new &&
    providedAttributes.all fun k => (old.lookup k).isNone || old.lookup k == new.lookup k

/-- A `PATCH` names none of the attributes that cannot be updated, not even to set them to
`null`. -/
@[req "REQ-29122-4.4.2.2.1-018"]
def patchOk (old : Doc) (patch : FiveGLean.Optional.MergePatch String String) : Bool :=
  fixedAttributes.all (fun k => (patch.lookup k).isNone) &&
    providedAttributes.all fun k => (old.lookup k).isNone || (patch.lookup k).isNone

/-- A replacement accepted by `putOk` keeps every fixed attribute. -/
theorem putOk_keeps (old new : Doc) (h : putOk old new = true) :
    ∀ k ∈ fixedAttributes, old.lookup k = new.lookup k := by
  intro k hk
  simp only [putOk, unchanged, Bool.and_eq_true, List.all_eq_true] at h
  simpa using h.1 k hk

/-- A one-time request asks for exactly one report and gives no monitoring duration. -/
@[req "REQ-29122-4.4.2.2.1-016"]
def oneTimeFormOk (b : CreateBody) : Bool :=
  b.maximumNumberOfReports == some 1 && b.monitorExpireTime.isNone

/-- The members of a group that a `PATCH` cancels or adds. -/
structure MemberChange where
  excluded : List String := []
  added : List String := []
  deriving Repr, DecidableEq

/-- Members of an active group may be cancelled or added with the feature for partial group
modification. -/
@[req "REQ-29122-4.4.2.2.1-019"]
def memberChangeAllowed (features : List String) (group : Bool) (c : MemberChange) : Bool :=
  (c.excluded.isEmpty && c.added.isEmpty) ||
    (group && features.contains "Partial_group_modification")

/-- For a reachability event, the idle status indication must be supported by the network. -/
@[req "REQ-29122-4.4.2.2.1-024", req "REQ-29122-4.4.2.2.1-025"]
def idleStatusRefusal (event : String) (idleStatusRequested supported : Bool) :
    Option Answer :=
  if event == "UE_REACHABILITY" && idleStatusRequested && !supported then
    some (.rejected 403 "IDLE_STATUS_UNSUPPORTED")
  else none

/-- What a SCEF knows when it admits a `POST`. -/
structure Admission where
  /-- The requested event, and the feature that it corresponds to. -/
  featureIndicated : Bool
  eventSupported : Bool
  enNB : Bool := false
  moreSubscriptionsAllowed : Bool := true
  duplicate : Bool := false
  deriving Repr, DecidableEq

/-- The refusals of a `POST`: the feature of the event is not indicated, the event is not
supported, and with `enNB`, no more subscriptions or a duplicate one. -/
@[req "REQ-29122-4.4.2.2.1-026", req "REQ-29122-4.4.2.2.1-027",
  req "REQ-29122-4.4.2.2.1-028", req "REQ-29122-4.4.2.2.1-029"]
def admissionRefusal (a : Admission) : Option Answer :=
  if !a.featureIndicated then some (.rejected 400 "EVENT_FEATURE_MISMATCH")
  else if !a.eventSupported then some (.rejected 500 "EVENT_UNSUPPORTED")
  else if a.enNB && !a.moreSubscriptionsAllowed then some (.rejected 403 "RESOURCES_EXCEEDED")
  else if a.enNB && a.duplicate then some (.rejected 400 "DUPLICATE_REQUEST")
  else none

/-- A request that is admitted indicates a supported event. -/
theorem admissionRefusal_none (a : Admission) (h : admissionRefusal a = none) :
    a.featureIndicated = true ∧ a.eventSupported = true := by
  unfold admissionRefusal at h
  cases hf : a.featureIndicated <;> cases he : a.eventSupported <;> simp [hf, he] at h ⊢

/-- How operator policy maps what the request says to what the network can do. -/
structure Mapping where
  granularity : List (String × String)
  /-- Cell, eNodeB, RAI or TAI identifiers of an area, with the MME or SGSN serving each. -/
  areas : List (String × List (String × String))

/-- What the SCEF stores after validation: an optional SCEF Reference ID, the permissible
granularity of the accuracy, and the serving nodes of the location area. -/
structure StoredConfig where
  scefRefId : Option Nat
  granularity : Option String
  cells : List String
  nodes : List String
  deriving Repr, DecidableEq

/-- Store the parameters. -/
@[req "REQ-29122-4.4.2.2.1-030", req "REQ-29122-4.4.2.2.1-031",
  req "REQ-29122-4.4.2.2.1-032", req "REQ-29122-4.4.2.2.1-033"]
def store (m : Mapping) (refId : Option Nat) (accuracy area : Option String) : StoredConfig :=
  let cells := (area.bind fun a => m.areas.lookup a).getD []
  { scefRefId := refId
    granularity := accuracy.bind fun a => m.granularity.lookup a
    cells := cells.map Prod.fst
    nodes := (cells.map Prod.snd).eraseDups }

/-- The nodes are those serving a cell of the area. -/
@[req "REQ-29122-4.4.2.2.1-034"]
theorem store_nodes (m : Mapping) (r : Option Nat) (acc area : Option String) (n : String)
    (h : n ∈ (store m r acc area).nodes) :
    ∃ c ∈ (area.bind fun a => m.areas.lookup a).getD [], c.2 = n := by
  simp only [store, List.mem_eraseDups] at h
  exact List.mem_map.mp h

/-- An authorized `DELETE` of an active subscription removes it. -/
@[req "REQ-29122-4.4.2.2.1-035", req "REQ-29122-4.4.2.2.1-036"]
def deleteRequest {α : Type} (authorized : Bool) (s : Store α) (id : String) :
    Store α × Answer :=
  if !authorized then (s, .failed 403)
  else match s.get id with
    | some _ => (s.del id, noContent)
    | none => (s, .failed 404)

/-- After a successful deletion the subscription cannot be read. -/
theorem deleteRequest_gone {α : Type} (s : Store α) (id : String)
    (h : (deleteRequest true s id).2 = noContent) :
    (deleteRequest true s id).1.get id = none := by
  unfold deleteRequest at h ⊢
  cases hg : s.get id with
  | none => simp [hg, noContent] at h
  | some a => simp [Store.get_del]

/-! ## Individual UE through the HSS (clause 4.4.2.2.2.2) -/

/-- A monitoring event report. -/
structure Report where
  /-- External Identifier or MSISDN. -/
  ue : String
  event : String := ""
  deriving Repr, DecidableEq

/-- The operation requested on an individual configuration. -/
inductive Op where
  | create
  | replace
  | delete
  deriving Repr, DecidableEq

/-- The answer to a configuration request, with what it carries. -/
structure ConfigResponse where
  answer : Answer
  suggested : List String := []
  discarded : List String := []
  reports : List Report := []
  deriving Repr, DecidableEq

/-- The HSS answered: what the SCEF does with the configuration of an individual UE. A
one-time request whose report is already there is answered at once and the configuration is not
kept; otherwise `POST`, `PUT` and `DELETE` create, update and delete the resource. -/
@[req "REQ-29122-4.4.2.2.2.2-001", req "REQ-29122-4.4.2.2.2.2-002",
  req "REQ-29122-4.4.2.2.2.2-003", req "REQ-29122-4.4.2.2.2.2-004"]
def configure {α : Type} (s : Store α) (id : String) (value : α) (op : Op) (oneTime : Bool)
    (hss : Backend) (suggested discarded : List String) (reports : List Report) :
    Store α × ConfigResponse :=
  match hss with
  | .error st c => (s, ⟨(afterBackend (.error st c) s (fun t => t) ok200).2, [], [], []⟩)
  | .success =>
    if oneTime && !reports.isEmpty then (s.del id, ⟨ok200, [], [], reports⟩)
    else match op with
      | .create => (s.put id value, ⟨created, suggested, discarded, reports⟩)
      | .replace =>
        (s.put id value,
          ⟨okOrNoContent (!(suggested.isEmpty && discarded.isEmpty && reports.isEmpty)),
            suggested, discarded, reports⟩)
      | .delete => (s.del id, ⟨okOrNoContent (!reports.isEmpty), [], [], reports⟩)

/-- On an error of the HSS nothing is created, updated or deleted and the failure is relayed. -/
@[req "REQ-29122-4.4.2.2.2.2-007"]
theorem configure_error {α : Type} (s : Store α) (id : String) (v : α) (op : Op) (o : Bool)
    (st : Nat) (c : Option String) (su di : List String) (r : List Report) :
    (configure s id v op o (.error st c) su di r).1 = s ∧
      (configure s id v op o (.error st c) su di r).2.answer =
        match c with | some c => .relayed st c | none => .failed st := by
  cases c <;> exact ⟨rfl, rfl⟩

/-- A `PUT` is answered `200 OK` with what there is to say, or `204 No Content`. -/
@[req "REQ-29122-4.4.2.2.2.2-005"]
theorem configure_replace {α : Type} (s : Store α) (id : String) (v : α) :
    (configure s id v .replace false .success [] [] []).2.answer = noContent ∧
      (configure s id v .replace false .success ["maximumLatency"] [] []).2.answer = ok200 :=
  ⟨rfl, rfl⟩

/-- A `DELETE` is answered `204 No Content`, or `200 OK` with the reports. -/
@[req "REQ-29122-4.4.2.2.2.2-006"]
theorem configure_delete {α : Type} (s : Store α) (id : String) (v : α) :
    (configure s id v .delete false .success [] [] []).2.answer = noContent ∧
      (configure s id v .delete false .success [] [] [⟨"ue1", "LOCATION"⟩]).2.answer = ok200 :=
  ⟨rfl, rfl⟩

/-! ## Groups of UEs through the HSS (clause 4.4.2.2.2.3) -/

/-- A request with an External Group Identifier is a group configuration, sent to the HSS. -/
@[req "REQ-29122-4.4.2.2.2.3-001"]
def forGroup (b : CreateBody) : Bool := b.isGroup

/-- The HSS says that group processing is in progress, before any UE is processed: the answer
acknowledges the request. The `POST` creates the resource, which stores the number of UEs. -/
@[req "REQ-29122-4.4.2.2.2.3-002", req "REQ-29122-4.4.2.2.2.3-003"]
def groupAccepted (s : Store Nat) (id : String) (op : Op) (ueCount : Nat) (hss : Backend) :
    Store Nat × Answer :=
  match op with
  | .create => afterBackend hss s (·.put id ueCount) created
  | .replace => afterBackend hss s (·.put id ueCount) ok200
  | .delete => afterBackend hss s (·.del id) noContent

theorem groupAccepted_stores (s : Store Nat) (id : String) (n : Nat) :
    (groupAccepted s id .create n .success).1.get id = some n := by
  simp [groupAccepted, afterBackend, Store.get_put]

/-- The result of one group member, and when it arrived. -/
structure MemberResult where
  ue : String
  time : Nat
  failed : Bool := false
  report : Option Report := none
  deriving Repr, DecidableEq

/-- The notifications for the results of the group members: each result at once without a
Group Reporting Guard Time, otherwise one notification with everything that arrived before
the guard time expired. -/
@[req "REQ-29122-4.4.2.2.2.3-004", req "REQ-29122-4.4.2.2.2.3-005",
  req "REQ-29122-4.4.2.2.2.3-006", req "REQ-29122-4.4.2.2.2.3-007"]
def groupNotifications (guardExpiry : Option Nat) (results : List MemberResult) :
    List (List MemberResult) :=
  match guardExpiry with
  | none => results.map ([·])
  | some t => [results.filter (·.time < t)]

/-- With a guard time, every result that arrived in time is in the notification. -/
theorem groupNotifications_complete (t : Nat) (rs : List MemberResult) (r : MemberResult)
    (h : r ∈ rs) (ht : r.time < t) : ∃ n ∈ groupNotifications (some t) rs, r ∈ n := by
  refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
  exact List.mem_filter.mpr ⟨h, by simpa using ht⟩

/-- Without a guard time there is one notification per result. -/
theorem groupNotifications_immediate (rs : List MemberResult) :
    (groupNotifications none rs).length = rs.length := by
  simp [groupNotifications]

/-! ## The subscription and its reports (clauses 4.4.2.3 and 4.4.2.4) -/

/-- A subscription held by the SCEF. -/
structure Sub where
  /-- The subscription identifier, and the SCEF Reference ID used with the HSS. -/
  id : String
  scefRefId : Nat
  destination : String
  /-- Group members with the number of reports each has sent. -/
  members : List (String × Nat)
  group : Bool := false
  maxReports : Option Nat := none
  /-- When the Group Reporting Guard Time expires. -/
  guardExpiry : Option Nat := none
  expiry : Option Nat := none
  pending : List Report := []
  viaHss : Bool := true
  reportsViaSgsnMme : Bool := false
  deriving Repr, DecidableEq

/-- A notification to the SCS/AS: the link to the subscription with reports, or with the
cancellation indication. -/
structure Notification where
  destination : String
  subscription : String
  reports : List Report := []
  cancelInd : Bool := false
  cancelledUes : List String := []
  deriving Repr, DecidableEq

/-- What a report or a timer did: the subscription if it still exists, the notifications, and
whether the HSS is asked to delete the configuration. -/
structure Effect where
  sub : Option Sub
  notes : List Notification := []
  deleteAtHss : Bool := false
  deriving Repr, DecidableEq

/-- Count a report of a UE. -/
def Sub.count (s : Sub) (ue : String) : Sub :=
  { s with members := s.members.map fun m => if m.1 == ue then (m.1, m.2 + 1) else m }

/-- Reporting is complete when every member has sent the maximum number of reports. -/
def Sub.completed (s : Sub) : Bool :=
  match s.maxReports with
  | none => false
  | some m => s.members.all fun x => m ≤ x.2

/-- The notification with the accumulated reports. -/
def Sub.flush (s : Sub) : List Notification :=
  if s.pending.isEmpty then [] else [{ destination := s.destination, subscription := s.id,
                                       reports := s.pending }]

/-- The subscription is completed: pending reports are sent, the resource is deleted, and a
cancellation indication set to `true` is sent. The HSS is asked to delete the configuration
when it was made there while the reports came through the SGSN or MME. -/
@[req "REQ-29122-4.4.2.3-005", req "REQ-29122-4.4.2.3-006", req "REQ-29122-4.4.2.3-007"]
def Sub.complete (s : Sub) : Effect :=
  { sub := none
    notes := s.flush ++ [{ destination := s.destination, subscription := s.id,
                           cancelInd := true }]
    deleteAtHss := s.viaHss && s.reportsViaSgsnMme }

/-- A report is associated with the subscription of the UE that sent it. -/
@[req "REQ-29122-4.4.2.3-001"]
def subscriptionFor (subs : List Sub) (r : Report) : Option Sub :=
  subs.find? fun s => s.members.any (·.1 == r.ue)

/-- A monitoring event report arrives: it is sent at once, or accumulated while a group
guard time runs. -/
@[req "REQ-29122-4.4.2.3-002", req "REQ-29122-4.4.2.3-003"]
def Sub.report (s : Sub) (r : Report) : Effect :=
  let s' := s.count r.ue
  let immediate := s'.guardExpiry.isNone || !s'.group
  let sent : List Notification :=
    if immediate then [{ destination := s'.destination, subscription := s'.id, reports := [r] }]
    else []
  let s'' := if immediate then s' else { s' with pending := s'.pending ++ [r] }
  if s''.completed then
    { s''.complete with notes := sent ++ s''.complete.notes }
  else { sub := some s'', notes := sent }

/-- A report of a subscription without guard time and without maximum is sent at once. -/
theorem report_immediate (s : Sub) (r : Report) (hg : s.guardExpiry = none)
    (hm : s.maxReports = none) :
    (s.report r).notes = [{ destination := s.destination, subscription := s.id,
                            reports := [r] }] := by
  simp [Sub.report, Sub.count, Sub.completed, hg, hm]

/-- During a group guard time a report is kept, not sent. -/
theorem report_accumulated (s : Sub) (r : Report) (t : Nat) (hg : s.guardExpiry = some t)
    (hgr : s.group = true) (hm : s.maxReports = none) :
    (s.report r).notes = [] ∧
      (s.report r).sub = some { s.count r.ue with pending := s.pending ++ [r] } := by
  simp [Sub.report, Sub.count, Sub.completed, hg, hgr, hm]

/-- The clock reaches `now`: an expired guard time or monitoring duration sends the accumulated
reports, and an expired monitoring duration deletes the subscription and the configuration. -/
@[req "REQ-29122-4.4.2.3-004", req "REQ-29122-4.4.2.3-009"]
def Sub.tick (s : Sub) (now : Nat) : Effect :=
  let expired := s.expiry.any (· ≤ now)
  let due := expired || s.guardExpiry.any (· ≤ now)
  if expired then { sub := none, notes := s.flush, deleteAtHss := s.viaHss }
  else if due then { sub := some { s with pending := [], guardExpiry := none },
                     notes := s.flush }
  else { sub := some s }

/-- When the monitoring duration ends the subscription is deleted and its reports are sent. -/
theorem tick_expired (s : Sub) (now t : Nat) (h : s.expiry = some t) (hn : t ≤ now) :
    (s.tick now).sub = none ∧ (s.tick now).notes = s.flush := by
  simp [Sub.tick, h, hn]

/-- A deleted subscription is not addressed any more: the resource answers `404`. -/
@[req "REQ-29122-4.4.2.3-010"]
def addressDeleted (s : Store Sub) (id : String) : Answer :=
  match s.get id with
  | some _ => ok200
  | none => .failed 404

theorem addressDeleted_after_del (s : Store Sub) (id : String) :
    addressDeleted (s.del id) id = .failed 404 := by
  simp [addressDeleted, Store.get_del]

/-- The HSS deletes an event: the SCEF finds the subscription by its SCEF Reference ID,
deletes it and sends the cancellation indication. -/
@[req "REQ-29122-4.4.2.4-001", req "REQ-29122-4.4.2.4-002", req "REQ-29122-4.4.2.4-003"]
def hssDelete (subs : List Sub) (scefRefId : Nat) : List Sub × List Notification :=
  match subs.find? (·.scefRefId == scefRefId) with
  | none => (subs, [])
  | some s => (subs.filter (·.scefRefId != scefRefId),
      [{ destination := s.destination, subscription := s.id, cancelInd := true }])

/-- Once found, no subscription with that SCEF Reference ID remains. -/
theorem hssDelete_removes (subs : List Sub) (n : Nat) (x : Sub)
    (hf : subs.find? (·.scefRefId == n) = some x) :
    ∀ s ∈ (hssDelete subs n).1, s.scefRefId ≠ n := by
  intro s hs
  unfold hssDelete at hs
  rw [hf] at hs
  simpa using (List.mem_filter.mp hs).2

/-! ## Partial group modification (clauses 4.4.2.2.2.3, 4.4.2.3 and 4.4.2.4) -/

/-- The members after a cancellation: with a maximum number of reports the count of the
cancelled ones is set to the maximum, otherwise they leave the group. -/
def Sub.remaining (s : Sub) (ues : List String) : List (String × Nat) :=
  match s.maxReports with
  | some m => s.members.map fun x => if ues.contains x.1 then (x.1, m) else x
  | none => s.members.filter fun x => !ues.contains x.1

theorem mem_remaining (s : Sub) (ues : List String) (x : String × Nat) (hx : x ∈ s.members)
    (hu : ues.contains x.1 = false) : x ∈ s.remaining ues := by
  unfold Sub.remaining
  split
  · refine List.mem_map.mpr ⟨x, hx, ?_⟩
    rw [hu]
    rfl
  · exact List.mem_filter.mpr ⟨hx, by rw [hu]; rfl⟩

/-- Cancelled members of an active group: with a maximum number of reports their count is set
to the maximum, so they count as done, otherwise they leave the group. The other members stay.
If reporting is now complete, the subscription is deleted. -/
@[req "REQ-29122-4.4.2.2.2.3-008", req "REQ-29122-4.4.2.2.2.3-009",
  req "REQ-29122-4.4.2.2.2.3-010", req "REQ-29122-4.4.2.2.2.3-011"]
def Sub.cancelMembers (s : Sub) (ues : List String) : Effect :=
  let s' : Sub := { s with members := s.remaining ues }
  if s'.completed then s'.complete else { sub := some s' }

/-- Cancelling keeps the members that are not named. -/
theorem cancelMembers_rest (s : Sub) (ues : List String) (x : String × Nat) (s' : Sub)
    (hx : x ∈ s.members) (hu : ues.contains x.1 = false)
    (h : (s.cancelMembers ues).sub = some s') : x ∈ s'.members := by
  unfold Sub.cancelMembers at h
  simp only at h
  split at h
  · simp [Sub.complete] at h
  · simp only [Option.some.injEq] at h
    subst h
    exact mem_remaining s ues x hx hu

/-- New members of an active group: the existing ones are unchanged, the subscription applies
to the new ones as well. -/
@[req "REQ-29122-4.4.2.2.2.3-013", req "REQ-29122-4.4.2.2.2.3-014",
  req "REQ-29122-4.4.2.2.2.3-015", req "REQ-29122-4.4.2.3-008"]
def Sub.addMembers (s : Sub) (ues : List String) : Sub :=
  { s with members := s.members ++
      (ues.filter fun u => !s.members.any (·.1 == u)).map (·, 0) }

theorem addMembers_keeps (s : Sub) (ues : List String) (x : String × Nat) (hx : x ∈ s.members) :
    x ∈ (s.addMembers ues).members := List.mem_append_left _ hx

theorem addMembers_applies (s : Sub) (ues : List String) (u : String) (hu : u ∈ ues)
    (hn : s.members.any (·.1 == u) = false) : (u, 0) ∈ (s.addMembers ues).members := by
  refine List.mem_append_right _ (List.mem_map.mpr ⟨u, ?_, rfl⟩)
  exact List.mem_filter.mpr ⟨hu, by simp [hn]⟩

/-- The answer of a cancellation or addition: an unsuccessful one gets the error code, with
the additional information in the body of the response. -/
@[req "REQ-29122-4.4.2.2.2.3-012", req "REQ-29122-4.4.2.2.2.3-016"]
def memberChangeAnswer (error : Option (Nat × String)) : Answer :=
  match error with
  | some (st, cause) => .rejected st cause
  | none => ok200

/-- The SCS/AS acknowledges the notification. -/
@[req "REQ-29122-4.4.2.2.2.3-017"]
def groupAck (status : Nat) : Bool := acknowledges status

/-- Members cancelled by the HSS: the maximum is reached for them, they are named in the
notification, and a completed group subscription is deleted. -/
@[req "REQ-29122-4.4.2.4-004", req "REQ-29122-4.4.2.4-005"]
def Sub.hssCancelMembers (s : Sub) (ues : List String) : Effect :=
  let e := s.cancelMembers ues
  { e with notes :=
      { destination := s.destination, subscription := s.id, cancelledUes := ues } :: e.notes }

/-! ## Number of UEs in a geographic area (clause 4.4.2.2.3) -/

/-- The answer of one MME or SGSN. -/
structure NodeAnswer where
  success : Bool
  ues : List String := []
  deriving Repr, DecidableEq

/-- What the SCEF does with a request: resolve the area, ask the HSS for an External Group ID,
and ask the MMEs and SGSNs. -/
@[req "REQ-29122-4.4.2.2.3-001"]
def areaInteractions (withGroup : Bool) : List String :=
  "area resolution" :: (if withGroup then ["S6t"] else []) ++ ["T6a/b"]

/-- One aggregated report: the total number of UEs and their identifiers, when at least one
node answered successfully. -/
@[req "REQ-29122-4.4.2.2.3-002"]
def areaReport (answers : List NodeAnswer) (failureStatus : Nat) :
    Answer × Option (Nat × List String) :=
  if answers.all (fun a => !a.success) then (.failed failureStatus, none)
  else
    let ues := (answers.filter (·.success)).flatMap (·.ues)
    (ok200, some (ues.length, ues))

/-- A single successful node is enough for a report. -/
theorem areaReport_one (answers : List NodeAnswer) (a : NodeAnswer) (h : a ∈ answers)
    (hs : a.success = true) (f : Nat) : (areaReport answers f).1 = ok200 := by
  have : answers.all (fun a => !a.success) = false := by
    rw [List.all_eq_false]
    exact ⟨a, h, by simp [hs]⟩
  simp [areaReport, this]

/-! ## Through the PCRF (clause 4.4.2.2.4) -/

/-- `PUT` is not supported for a configuration made through the PCRF. -/
@[req "REQ-29122-4.4.2.2.4.1-001"]
def pcrfReplaceAnswer : Answer := .rejected 403 "OPERATION_PROHIBITED"

/-- The AF session used for monitoring one UE. -/
structure AfSession where
  id : Nat
  createdForMonitoring : Bool
  usedOnlyForMonitoring : Bool
  deriving Repr, DecidableEq

/-- For an individual UE the SCEF interacts with the PCRF over Rx, through an existing AF
session or a new one, and waits for the report. -/
@[req "REQ-29122-4.4.2.2.4.2-001", req "REQ-29122-4.4.2.2.4.2-002",
  req "REQ-29122-4.4.2.2.4.2-003"]
def afSessionFor (existing : Option AfSession) (newId : Nat) : AfSession :=
  match existing with
  | some s => { s with usedOnlyForMonitoring := false }
  | none => ⟨newId, true, true⟩

/-- Deleting the configuration ends the AF session established and used only for it. -/
@[req "REQ-29122-4.4.2.2.4.2-004"]
def terminateOnDelete (s : AfSession) : Bool := s.createdForMonitoring && s.usedOnlyForMonitoring

theorem terminate_new (n : Nat) : terminateOnDelete (afSessionFor none n) = true := rfl

theorem keep_existing (s : AfSession) (n : Nat) :
    terminateOnDelete (afSessionFor (some s) n) = false := by
  simp [afSessionFor, terminateOnDelete]

/-- For an individual UE, after the AAA message of the PCRF, the SCEF creates the resource of
the configuration under the SCS/AS identifier and a subscription identifier that it creates,
and acknowledges the SCS/AS. -/
@[req "REQ-29122-4.4.2.2.4.2-005", req "REQ-29122-4.4.2.2.4.2-006"]
def ueViaPcrf (aaaReceived : Bool) (s : Store String) (scsAsId subscriptionId body : String) :
    Store String × Option Answer :=
  if aaaReceived then (s.put (scsAsId ++ "/subscriptions/" ++ subscriptionId) body, some created)
  else (s, none)

/-- Nothing is created before the PCRF has answered. -/
theorem ueViaPcrf_waits (s : Store String) (a i b : String) :
    ueViaPcrf false s a i b = (s, none) := rfl

/-- For a group, the SCEF asks every PCRF of the PLMN over Nt, creates the resource once all
of them answered, acknowledges the SCS/AS and waits for the reports. -/
@[req "REQ-29122-4.4.2.2.4.3-001", req "REQ-29122-4.4.2.2.4.3-002",
  req "REQ-29122-4.4.2.2.4.3-003", req "REQ-29122-4.4.2.2.4.3-004"]
def groupViaPcrf (pcrfs answered : List String) (s : Store (List String)) (id : String) :
    Store (List String) × Option Answer :=
  if pcrfs.all answered.contains then (s.put id pcrfs, some created) else (s, none)

/-- Nothing is created while a PCRF has not answered. -/
@[req "REQ-29122-4.4.2.2.4.3-005"]
theorem groupViaPcrf_waits (pcrfs answered : List String) (s : Store (List String))
    (id p : String) (h : p ∈ pcrfs) (hn : answered.contains p = false) :
    groupViaPcrf pcrfs answered s id = (s, none) := by
  have : pcrfs.all answered.contains = false := by
    rw [List.all_eq_false]
    exact ⟨p, h, by rw [hn]; exact Bool.false_ne_true⟩
  unfold groupViaPcrf
  rw [this]
  rfl

/-! ## Applied parameters (clause 4.4.2.5) -/

/-- The parameter configuration applied by the HSS is notified for loss of connectivity and
reachability with `Enhanced_param_config`. -/
@[req "REQ-29122-4.4.2.5-001"]
def notifiesAppliedParam (event : String) (features : List String) (applied : Option String) :
    Bool :=
  (event == "LOSS_OF_CONNECTIVITY" || event == "UE_REACHABILITY") &&
    features.contains "Enhanced_param_config" && applied.isSome

end FiveGLean.TS29122.Procs.Monitoring
