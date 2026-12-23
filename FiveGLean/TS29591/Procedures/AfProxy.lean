/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29591.Procedures.DataSubscriptions

/-!
# TS 29.591 clauses 4.8 to 4.11: subscriptions that the NEF places at an AF

VFL training, training, VFL inference and inference subscriptions of an NWDAF are forwarded by
the NEF to an AF. Before forwarding, the NEF translates internal identifiers (SUPI,
Internal-Group-Id) into external ones (GPSI, External-Group-Id). The NEF keeps a subscription
exactly when the AF has accepted it. The pattern is modelled once and instantiated by the four
services.
-/

namespace FiveGLean.TS29591.Procs.Proxy

open FiveGLean.Spec
open FiveGLean.TS29558
open FiveGLean.TS29122.Procs (Store)
open FiveGLean.TS29591.Procs
open FiveGLean.TS29591.Procs.Data (get_put_of_ne get_del_of_ne)

/-! ## The translation of the target -/

/-- An internal or external identifier of a UE or of a group. -/
inductive Id where
  | supi (v : String)
  | gpsi (v : String)
  | internalGroup (v : String)
  | externalGroup (v : String)
  deriving Repr, DecidableEq

/-- Whether an identifier is internal to the 5GC and must not reach an AF. -/
def Id.internal : Id → Bool
  | .supi _ | .internalGroup _ => true
  | _ => false

/-- The mappings from internal to external identifiers that the NEF knows. -/
structure Mapping where
  gpsiOf : List (String × String) := []
  externalGroupOf : List (String × String) := []
  deriving Repr

/-- Translate one identifier; external identifiers are kept. -/
def translateId (m : Mapping) : Id → Option Id
  | .supi s => (m.gpsiOf.lookup s).map .gpsi
  | .internalGroup g => (m.externalGroupOf.lookup g).map .externalGroup
  | .gpsi g => some (.gpsi g)
  | .externalGroup g => some (.externalGroup g)

/-- Translate the whole target; it fails when an identifier cannot be mapped. -/
def translate (m : Mapping) : List Id → Option (List Id)
  | [] => some []
  | i :: rest => match translateId m i, translate m rest with
    | some j, some js => some (j :: js)
    | _, _ => none

theorem translateId_external (m : Mapping) (i j : Id) (h : translateId m i = some j) :
    j.internal = false := by
  cases i <;> simp only [translateId, Option.map_eq_some_iff, Option.some.injEq] at h
  · obtain ⟨_, _, rfl⟩ := h; rfl
  · subst h; rfl
  · obtain ⟨_, _, rfl⟩ := h; rfl
  · subst h; rfl

/-- A translated target contains no internal identifier. -/
theorem translate_external (m : Mapping) (t u : List Id) (h : translate m t = some u) :
    ∀ i ∈ u, i.internal = false := by
  induction t generalizing u with
  | nil => simp [translate] at h; subst h; simp
  | cons a rest ih =>
    simp only [translate] at h
    split at h
    · rename_i j js hj hjs
      simp only [Option.some.injEq] at h
      subst h
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact translateId_external m a i hj
      · exact ih js hjs i hi
    · simp at h

/-! ## The subscriptions and their operations -/

/-- One of the four services: its name, data type and the AF services that it uses. -/
structure Service where
  api : String
  subscriptionType : String
  afSubscribe : String
  afUnsubscribe : String
  deriving Repr, DecidableEq

/-- A subscription of a consumer. -/
structure Sub where
  notifUri : String
  corrId : String
  target : List Id := []
  server : String := ""
  deriving Repr, DecidableEq

/-- A request of the NEF to the AF, with the translated target. -/
structure AfRequest where
  service : String
  target : List Id
  server : String
  deriving Repr, DecidableEq

/-- The resources of the NEF and the identifiers of the subscriptions that the AF holds. -/
structure State where
  subs : Store Sub := []
  af : List String := []
  deriving Repr

/-- Create at the AF first, then at the NEF. An untranslatable target or a refusal of the AF
creates nothing. -/
def create (v : Service) (m : Mapping) (af : Upstream Unit) (s : State) (id : String)
    (sub : Sub) : State × Answer Sub × Option AfRequest :=
  match translate m sub.target with
  | none => (s, { reply := { status := 403 } }, none)
  | some t =>
    let q : AfRequest := { service := v.afSubscribe, target := t, server := sub.server }
    match af with
    | .refused st c => (s, { reply := relay st.val c }, some q)
    | .accepted _ =>
      ({ subs := s.subs.put id sub, af := id :: s.af.erase id },
       { reply := created (v.api ++ "/v1/subscriptions/" ++ id), body := some sub }, some q)

/-- Modify: forward the update to the AF that manages the subscription, then update. -/
def update (v : Service) (m : Mapping) (af : Upstream Unit) (s : State) (id : String)
    (sub : Sub) (withBody : Bool) : State × Answer Sub × Option AfRequest :=
  match s.subs.get id with
  | none => (s, { reply := notFound }, none)
  | some _ => match translate m sub.target with
    | none => (s, { reply := { status := 403 } }, none)
    | some t =>
      let q : AfRequest := { service := v.afSubscribe, target := t, server := sub.server }
      match af with
      | .refused st c => (s, { reply := relay st.val c }, some q)
      | .accepted _ => ({ s with subs := s.subs.put id sub }, updated withBody sub, some q)

/-- Delete: ask the AF to remove its subscription; only on success remove the resource. -/
def delete (v : Service) (af : Upstream Unit) (s : State) (id : String) :
    State × Reply × Option AfRequest :=
  match s.subs.get id with
  | none => (s, notFound, none)
  | some sub =>
    let q : AfRequest := { service := v.afUnsubscribe, target := [], server := sub.server }
    match af with
    | .refused st c => (s, relay st.val c, some q)
    | .accepted _ =>
      ({ subs := s.subs.del id, af := s.af.filter (· != id) }, noContent, some q)

/-- The NEF has a subscription exactly when the AF holds it. -/
def Synced (s : State) : Prop := ∀ id, (s.subs.get id).isSome = true ↔ id ∈ s.af

theorem synced_empty : Synced {} := by
  intro id
  simp [Store.get]

theorem synced_create (v : Service) (m : Mapping) (af : Upstream Unit) (s : State)
    (id : String) (sub : Sub) (h : Synced s) : Synced (create v m af s id sub).1 := by
  unfold create
  split
  · exact h
  · cases af with
    | refused st c => exact h
    | accepted u =>
      intro k
      by_cases hk : k = id
      · subst hk
        simp [Store.get_put]
      · simp only
        rw [get_put_of_ne _ _ _ _ hk]
        simp only [List.mem_cons, hk, false_or]
        rw [h k, List.mem_erase_of_ne hk]

theorem synced_update (v : Service) (m : Mapping) (af : Upstream Unit) (s : State)
    (id : String) (sub : Sub) (b : Bool) (h : Synced s) :
    Synced (update v m af s id sub b).1 := by
  unfold update
  split
  · exact h
  · rename_i old hg
    split
    · exact h
    · cases af with
      | refused st c => exact h
      | accepted u =>
        intro k
        by_cases hk : k = id
        · subst hk
          have : (s.subs.get k).isSome = true := by rw [hg]; rfl
          simp [Store.get_put, (h k).mp this]
        · simp only
          rw [get_put_of_ne _ _ _ _ hk]
          exact h k

theorem synced_delete (v : Service) (af : Upstream Unit) (s : State) (id : String)
    (h : Synced s) : Synced (delete v af s id).1 := by
  unfold delete
  split
  · exact h
  · cases af with
    | refused st c => exact h
    | accepted u =>
      intro k
      by_cases hk : k = id
      · subst hk
        simp [Store.get_del]
      · simp only
        rw [get_del_of_ne _ _ _ hk, h k]
        simp [List.mem_filter, hk]

/-- No internal identifier ever reaches the AF. -/
theorem create_no_internal (v : Service) (m : Mapping) (af : Upstream Unit) (s : State)
    (id : String) (sub : Sub) (q : AfRequest) (h : (create v m af s id sub).2.2 = some q) :
    ∀ i ∈ q.target, i.internal = false := by
  unfold create at h
  split at h
  · simp at h
  · rename_i t ht
    cases af <;> (simp only [Option.some.injEq] at h; subst h; exact translate_external m _ _ ht)

theorem update_no_internal (v : Service) (m : Mapping) (af : Upstream Unit) (s : State)
    (id : String) (sub : Sub) (b : Bool) (q : AfRequest)
    (h : (update v m af s id sub b).2.2 = some q) : ∀ i ∈ q.target, i.internal = false := by
  unfold update at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i t ht
      cases af <;> (simp only [Option.some.injEq] at h; subst h; exact translate_external m _ _ ht)

/-- A refusal of the AF on delete keeps the resource. -/
theorem delete_refused (v : Service) (s : State) (id : String)
    (st : { n : Nat // 400 ≤ n }) (c : Option String) :
    (delete v (.refused st c) s id).1 = s := by
  unfold delete
  split <;> rfl

/-- The notification of an event that the consumer subscribed. -/
def notify (type : String) (sub : Sub) : HttpReq × String :=
  (notification sub.notifUri type, sub.corrId)

/-! ## VFL training (clause 4.8) -/

/-- `Nnef_VFLTraining`, with the AF as VFL client. -/
def vflTraining : Service :=
  ⟨"nnef-vfl-training", "NefVflTrainSubs", "Naf_VFLTraining_Subscribe",
   "Naf_VFLTraining_Unsubscribe"⟩

/-- Subscribe, or check the training requirements, with a `POST` of a `NefVflTrainSubs`. -/
@[req "REQ-29591-4.8.2.2.2-001"]
def vflTrainingRequest : HttpReq :=
  apiRequest .post vflTraining.api "subscriptions" (some vflTraining.subscriptionType)

/-- The NEF translates the target and subscribes at the AF; only on the AF's success is the
resource created, answered with `201 Created`, its URI and its representation. -/
@[req "REQ-29591-4.8.2.2.2-002" "REQ-29591-4.8.2.2.2-003" "REQ-29591-4.8.2.2.2-004"
  "REQ-29591-4.8.2.2.2-005"]
def vflTrainingCreate (m : Mapping) (af : Upstream Unit) (s : State) (id : String)
    (sub : Sub) : State × Answer Sub × Option AfRequest :=
  create vflTraining m af s id sub

/-- The content of the `201 Created` response: the `Location` header and the representation. -/
@[req "REQ-29591-4.8.2.2.2-006" "REQ-29591-4.8.2.2.2-007" "REQ-29591-4.8.2.2.2-008"]
def vflTrainingCreated (id : String) (sub : Sub) : Answer Sub :=
  { reply := created (vflTraining.api ++ "/v1/subscriptions/" ++ id), body := some sub }

/-- An unfulfillable request is answered with an error and nothing is created. -/
@[req "REQ-29591-4.8.2.2.2-009"]
def vflTrainingReceiveCreate (i : Incoming) (m : Mapping) (af : Upstream Unit) (s : State)
    (id : String) (sub : Sub) : State × Answer Sub × Option AfRequest :=
  match i.screen with
  | some r => (s, { reply := r }, none)
  | none => vflTrainingCreate m af s id sub

/-- A modification is a `PUT` or a `PATCH` on the individual resource. -/
@[req "REQ-29591-4.8.2.2.3-001"]
def vflTrainingModifyRequest (id : String) (patch : Bool) : HttpReq :=
  apiRequest (if patch then .patch else .put) vflTraining.api ("subscriptions/" ++ id)

/-- Modify: translate, update the AF's subscription, then the resource; answer `200 OK` with the
representation or `204 No Content`. -/
@[req "REQ-29591-4.8.2.2.3-002" "REQ-29591-4.8.2.2.3-003" "REQ-29591-4.8.2.2.3-004"
  "REQ-29591-4.8.2.2.3-005"]
def vflTrainingModify (m : Mapping) (af : Upstream Unit) (s : State) (id : String)
    (sub : Sub) (withBody : Bool) : State × Answer Sub × Option AfRequest :=
  update vflTraining m af s id sub withBody

/-- The two answers to a successful modification. -/
@[req "REQ-29591-4.8.2.2.3-006" "REQ-29591-4.8.2.2.3-007"]
def vflTrainingModified (withBody : Bool) (sub : Sub) : Answer Sub := updated withBody sub

/-- A failed or redirected modification changes nothing. -/
@[req "REQ-29591-4.8.2.2.3-008" "REQ-29591-4.8.2.2.3-009"]
def vflTrainingReceiveModify (i : Incoming) (m : Mapping) (af : Upstream Unit) (s : State)
    (id : String) (sub : Sub) (withBody : Bool) : State × Answer Sub × Option AfRequest :=
  match i.screen with
  | some r => (s, { reply := r }, none)
  | none => vflTrainingModify m af s id sub withBody

/-- Unsubscribe with a `DELETE` on the individual resource. -/
@[req "REQ-29591-4.8.2.3.2-001"]
def vflTrainingUnsubscribeRequest (id : String) : HttpReq :=
  apiRequest .delete vflTraining.api ("subscriptions/" ++ id)

/-- The NEF asks the AF to remove the subscription and, on success, removes the resource. -/
@[req "REQ-29591-4.8.2.3.2-002" "REQ-29591-4.8.2.3.2-003"]
def vflTrainingDelete (af : Upstream Unit) (s : State) (id : String) :
    State × Reply × Option AfRequest :=
  delete vflTraining af s id

/-- A failed or redirected unsubscription changes nothing. -/
@[req "REQ-29591-4.8.2.3.2-004" "REQ-29591-4.8.2.3.2-005"]
def vflTrainingReceiveDelete (i : Incoming) (af : Upstream Unit) (s : State) (id : String) :
    State × Reply × Option AfRequest :=
  match i.screen with
  | some r => (s, r, none)
  | none => vflTrainingDelete af s id

/-- Events of interest are notified to the consumer's URI. -/
@[req "REQ-29591-4.8.2.4.2-001"]
def vflTrainingNotify (sub : Sub) : HttpReq × String := notify "VflTrainingNotify" sub

/-- The consumer answers `204 No Content` on success, an error status otherwise, or
redirects. -/
@[req "REQ-29591-4.8.2.4.2-002" "REQ-29591-4.8.2.4.2-003" "REQ-29591-4.8.2.4.2-004"]
def vflTrainingConsumerAnswer (failure : Option { n : Nat // 400 ≤ n })
    (rd : Option Redirect) : Reply := consumerReply failure rd

/-- The NEF may also redirect the notification. -/
@[req "REQ-29591-4.8.2.4.2-005"]
def vflTrainingNotifyRedirect (rd : Redirect) : Reply := rd.reply

/-! ## Training (clause 4.9) -/

/-- `Nnef_Training`, with the AF as VFL server. -/
def training : Service :=
  ⟨"nnef-training", "TrainEventsSubsc", "Naf_Training_Subscribe", "Naf_Training_Unsubscribe"⟩

/-- Subscribe with a `POST` of a `TrainEventsSubsc`. -/
@[req "REQ-29591-4.9.2.2.2-001"]
def trainingRequest : HttpReq :=
  apiRequest .post training.api "subscriptions" (some training.subscriptionType)

/-- On success the resource is created and answered with `201 Created`, its representation and
its URI. -/
@[req "REQ-29591-4.9.2.2.2-002"]
def trainingCreate (m : Mapping) (af : Upstream Unit) (s : State) (id : String) (sub : Sub) :
    State × Answer Sub × Option AfRequest :=
  create training m af s id sub

/-- On failure the status and the error details of the AF are returned. -/
@[req "REQ-29591-4.9.2.2.2-003"]
def trainingError (status : { n : Nat // 400 ≤ n }) (cause : Option String) : Reply :=
  relay status.val cause

/-- An update is a `PUT` of a `TrainEventsSubsc` or a `PATCH` of a `TrainEventsSubscPatch`. -/
@[req "REQ-29591-4.9.2.2.3-001" "REQ-29591-4.9.2.2.3-002" "REQ-29591-4.9.2.2.3-003"]
def trainingModifyRequest (id : String) (patch : Bool) : HttpReq :=
  apiRequest (if patch then .patch else .put) training.api ("subscriptions/" ++ id)
    (some (if patch then "TrainEventsSubscPatch" else "TrainEventsSubsc"))

/-- Update: translate, subscribe at the AF, then update the resource. -/
@[req "REQ-29591-4.9.2.2.3-004" "REQ-29591-4.9.2.2.3-005" "REQ-29591-4.9.2.2.3-006"
  "REQ-29591-4.9.2.2.3-007"]
def trainingModify (m : Mapping) (af : Upstream Unit) (s : State) (id : String) (sub : Sub)
    (withBody : Bool) : State × Answer Sub × Option AfRequest :=
  update training m af s id sub withBody

/-- The two answers to a successful update. -/
@[req "REQ-29591-4.9.2.2.3-008" "REQ-29591-4.9.2.2.3-009"]
def trainingModified (withBody : Bool) (sub : Sub) : Answer Sub := updated withBody sub

/-- A failed or redirected update changes nothing. -/
@[req "REQ-29591-4.9.2.2.3-010" "REQ-29591-4.9.2.2.3-011"]
def trainingReceiveModify (i : Incoming) (m : Mapping) (af : Upstream Unit) (s : State)
    (id : String) (sub : Sub) (withBody : Bool) : State × Answer Sub × Option AfRequest :=
  match i.screen with
  | some r => (s, { reply := r }, none)
  | none => trainingModify m af s id sub withBody

/-- Delete with a `DELETE` on the individual resource. -/
@[req "REQ-29591-4.9.2.3.2-001"]
def trainingUnsubscribeRequest (id : String) : HttpReq :=
  apiRequest .delete training.api ("subscriptions/" ++ id)

/-- The NEF asks the AF to remove the subscription and, on success, removes the resource. -/
@[req "REQ-29591-4.9.2.3.2-002" "REQ-29591-4.9.2.3.2-003"]
def trainingDelete (af : Upstream Unit) (s : State) (id : String) :
    State × Reply × Option AfRequest :=
  delete training af s id

/-- A failed or redirected deletion changes nothing. -/
@[req "REQ-29591-4.9.2.3.2-004" "REQ-29591-4.9.2.3.2-005"]
def trainingReceiveDelete (i : Incoming) (af : Upstream Unit) (s : State) (id : String) :
    State × Reply × Option AfRequest :=
  match i.screen with
  | some r => (s, r, none)
  | none => trainingDelete af s id

/-- Events are notified to the URI given at creation or update. -/
@[req "REQ-29591-4.9.2.4.2-001"]
def trainingNotify (sub : Sub) : HttpReq × String := notify "TrainEventsNotif" sub

/-- The consumer acknowledges, fails or redirects the notification. -/
@[req "REQ-29591-4.9.2.4.2-002" "REQ-29591-4.9.2.4.2-003" "REQ-29591-4.9.2.4.2-004"]
def trainingConsumerAnswer (failure : Option { n : Nat // 400 ≤ n }) (rd : Option Redirect) :
    Reply := consumerReply failure rd

/-! ## VFL inference (clause 4.10) -/

/-- `Nnef_VFLInference`, with the AF as VFL client. -/
def vflInference : Service :=
  ⟨"nnef-vfl-inference", "VflInferSub", "Naf_VFLInference_Subscribe",
   "Naf_VFLInference_Unsubscribe"⟩

/-- Subscribe with a `POST` of a `VflInferSub`. -/
@[req "REQ-29591-4.10.2.2.2-001"]
def vflInferenceRequest : HttpReq :=
  apiRequest .post vflInference.api "subscriptions" (some vflInference.subscriptionType)

/-- Mandatory attributes of a `VflInferSub`. -/
@[req "REQ-29591-4.10.2.2.2-002" "REQ-29591-4.10.2.2.2-003" "REQ-29591-4.10.2.2.2-004"
  "REQ-29591-4.10.2.2.2-005"]
def vflInferenceMandatory : List String := ["notifUri", "notifCorrId", "afId"]

/-- The analytics event subscriptions are mandatory too; reporting information is optional. -/
@[req "REQ-29591-4.10.2.2.2-006" "REQ-29591-4.10.2.2.2-007" "REQ-29591-4.10.2.2.2-008"]
def vflInferenceValid (b : Body) : Bool :=
  carriesAll b (vflInferenceMandatory ++ ["vflInferAnaSubs"])

/-- The optional reporting information does not affect validity. -/
theorem vflInferenceValid_optional (b : Body) (v : String) (h : vflInferenceValid b = true) :
    vflInferenceValid (("reportingReqs", v) :: b) = true :=
  carriesAll_cons _ _ _ _ h

/-- Translate the target and subscribe at the AF; on success create the resource. -/
@[req "REQ-29591-4.10.2.2.2-009" "REQ-29591-4.10.2.2.2-010" "REQ-29591-4.10.2.2.2-011"
  "REQ-29591-4.10.2.2.2-012"]
def vflInferenceCreate (m : Mapping) (af : Upstream Unit) (s : State) (id : String)
    (sub : Sub) : State × Answer Sub × Option AfRequest :=
  create vflInference m af s id sub

/-- The `201 Created` response has the `Location` header and the representation. -/
@[req "REQ-29591-4.10.2.2.2-013" "REQ-29591-4.10.2.2.2-014" "REQ-29591-4.10.2.2.2-015"]
def vflInferenceCreated (id : String) (sub : Sub) : Answer Sub :=
  { reply := created (vflInference.api ++ "/v1/subscriptions/" ++ id), body := some sub }

/-- The `Location` header is the URI of the created resource and the content its
representation. -/
@[req "REQ-29591-4.10.2.2.2-016" "REQ-29591-4.10.2.2.2-017"]
theorem vflInferenceCreated_location (id : String) (sub : Sub) :
    (vflInferenceCreated id sub).reply.location =
      some (vflInference.api ++ "/v1/subscriptions/" ++ id) ∧
    (vflInferenceCreated id sub).body = some sub := ⟨rfl, rfl⟩

/-- An unfulfillable request is answered with an error and nothing is created. -/
@[req "REQ-29591-4.10.2.2.2-018"]
def vflInferenceReceiveCreate (i : Incoming) (m : Mapping) (af : Upstream Unit) (s : State)
    (id : String) (sub : Sub) : State × Answer Sub × Option AfRequest :=
  match i.screen with
  | some r => (s, { reply := r }, none)
  | none => vflInferenceCreate m af s id sub

/-- Modify with a `PUT` or a `PATCH` on the individual resource. -/
@[req "REQ-29591-4.10.2.2.3-001"]
def vflInferenceModifyRequest (id : String) (patch : Bool) : HttpReq :=
  apiRequest (if patch then .patch else .put) vflInference.api ("subscriptions/" ++ id)

/-- Translate, update the AF's subscription, then the resource. -/
@[req "REQ-29591-4.10.2.2.3-002" "REQ-29591-4.10.2.2.3-003" "REQ-29591-4.10.2.2.3-004"
  "REQ-29591-4.10.2.2.3-005"]
def vflInferenceModify (m : Mapping) (af : Upstream Unit) (s : State) (id : String)
    (sub : Sub) (withBody : Bool) : State × Answer Sub × Option AfRequest :=
  update vflInference m af s id sub withBody

/-- A failed or redirected modification changes nothing. -/
@[req "REQ-29591-4.10.2.2.3-006" "REQ-29591-4.10.2.2.3-007"]
def vflInferenceReceiveModify (i : Incoming) (m : Mapping) (af : Upstream Unit) (s : State)
    (id : String) (sub : Sub) (withBody : Bool) : State × Answer Sub × Option AfRequest :=
  match i.screen with
  | some r => (s, { reply := r }, none)
  | none => vflInferenceModify m af s id sub withBody

/-- Unsubscribe with a `DELETE` on the individual resource. -/
@[req "REQ-29591-4.10.2.3.2-001"]
def vflInferenceUnsubscribeRequest (id : String) : HttpReq :=
  apiRequest .delete vflInference.api ("subscriptions/" ++ id)

/-- The NEF asks the AF to remove the subscription and, on success, removes the resource. -/
@[req "REQ-29591-4.10.2.3.2-002" "REQ-29591-4.10.2.3.2-003"]
def vflInferenceDelete (af : Upstream Unit) (s : State) (id : String) :
    State × Reply × Option AfRequest :=
  delete vflInference af s id

/-- A failed or redirected unsubscription changes nothing. -/
@[req "REQ-29591-4.10.2.3.2-004" "REQ-29591-4.10.2.3.2-005"]
def vflInferenceReceiveDelete (i : Incoming) (af : Upstream Unit) (s : State) (id : String) :
    State × Reply × Option AfRequest :=
  match i.screen with
  | some r => (s, r, none)
  | none => vflInferenceDelete af s id

/-- Events of interest are notified to the consumer's URI. -/
@[req "REQ-29591-4.10.2.4.2-001"]
def vflInferenceNotify (sub : Sub) : HttpReq × String := notify "VflInferNotif" sub

/-- The consumer acknowledges, fails or redirects the notification. -/
@[req "REQ-29591-4.10.2.4.2-002" "REQ-29591-4.10.2.4.2-003" "REQ-29591-4.10.2.4.2-004"]
def vflInferenceConsumerAnswer (failure : Option { n : Nat // 400 ≤ n })
    (rd : Option Redirect) : Reply := consumerReply failure rd

/-! ## Inference (clause 4.11) -/

/-- `Nnef_Inference`, with the AF as VFL server. -/
def inference : Service :=
  ⟨"nnef-inference", "InferEventSubsc", "Naf_Inference_Subscribe", "Naf_Inference_Unsubscribe"⟩

/-- Subscribe with a `POST` of an `InferEventSubsc`. -/
@[req "REQ-29591-4.11.2.2.2-001"]
def inferenceRequest : HttpReq :=
  apiRequest .post inference.api "subscriptions" (some inference.subscriptionType)

/-- Mandatory attributes of an `InferEventSubsc`. -/
@[req "REQ-29591-4.11.2.2.2-002" "REQ-29591-4.11.2.2.2-003" "REQ-29591-4.11.2.2.2-004"
  "REQ-29591-4.11.2.2.2-005"]
def inferenceMandatory : List String := ["notifUri", "notifCorrId", "targetServerId"]

/-- The inference events are mandatory too; reporting information is optional. -/
@[req "REQ-29591-4.11.2.2.2-006" "REQ-29591-4.11.2.2.2-007" "REQ-29591-4.11.2.2.2-008"]
def inferenceValid (b : Body) : Bool :=
  carriesAll b (inferenceMandatory ++ ["inferAnaSubs"])

/-- Translate the target and subscribe at the AF named by `targetServerId`; on success create
the resource. -/
@[req "REQ-29591-4.11.2.2.2-009" "REQ-29591-4.11.2.2.2-010" "REQ-29591-4.11.2.2.2-011"
  "REQ-29591-4.11.2.2.2-012"]
def inferenceCreate (m : Mapping) (af : Upstream Unit) (s : State) (id : String) (sub : Sub) :
    State × Answer Sub × Option AfRequest :=
  create inference m af s id sub

/-- The request to the AF goes to the server of the subscription. -/
theorem inferenceCreate_server (m : Mapping) (af : Upstream Unit) (s : State) (id : String)
    (sub : Sub) (q : AfRequest) (h : (inferenceCreate m af s id sub).2.2 = some q) :
    q.server = sub.server := by
  unfold inferenceCreate create at h
  split at h
  · simp at h
  · cases af <;> (simp only [Option.some.injEq] at h; subst h; rfl)

/-- The `201 Created` response has the `Location` header and the representation. -/
@[req "REQ-29591-4.11.2.2.2-013" "REQ-29591-4.11.2.2.2-014" "REQ-29591-4.11.2.2.2-015"]
def inferenceCreated (id : String) (sub : Sub) : Answer Sub :=
  { reply := created (inference.api ++ "/v1/subscriptions/" ++ id), body := some sub }

/-- The `Location` header is the URI of the created resource and the content its
representation. -/
@[req "REQ-29591-4.11.2.2.2-016" "REQ-29591-4.11.2.2.2-017"]
theorem inferenceCreated_location (id : String) (sub : Sub) :
    (inferenceCreated id sub).reply.location =
      some (inference.api ++ "/v1/subscriptions/" ++ id) ∧
    (inferenceCreated id sub).body = some sub := ⟨rfl, rfl⟩

/-- An unfulfillable request is answered with an error and nothing is created. -/
@[req "REQ-29591-4.11.2.2.2-018"]
def inferenceReceiveCreate (i : Incoming) (m : Mapping) (af : Upstream Unit) (s : State)
    (id : String) (sub : Sub) : State × Answer Sub × Option AfRequest :=
  match i.screen with
  | some r => (s, { reply := r }, none)
  | none => inferenceCreate m af s id sub

/-- Modify with a `PUT` or a `PATCH` on the individual resource. -/
@[req "REQ-29591-4.11.2.2.3-001"]
def inferenceModifyRequest (id : String) (patch : Bool) : HttpReq :=
  apiRequest (if patch then .patch else .put) inference.api ("subscriptions/" ++ id)

/-- Translate, update the AF's subscription, then the resource. -/
@[req "REQ-29591-4.11.2.2.3-002" "REQ-29591-4.11.2.2.3-003" "REQ-29591-4.11.2.2.3-004"
  "REQ-29591-4.11.2.2.3-005"]
def inferenceModify (m : Mapping) (af : Upstream Unit) (s : State) (id : String) (sub : Sub)
    (withBody : Bool) : State × Answer Sub × Option AfRequest :=
  update inference m af s id sub withBody

/-- A failed or redirected modification changes nothing. -/
@[req "REQ-29591-4.11.2.2.3-006" "REQ-29591-4.11.2.2.3-007"]
def inferenceReceiveModify (i : Incoming) (m : Mapping) (af : Upstream Unit) (s : State)
    (id : String) (sub : Sub) (withBody : Bool) : State × Answer Sub × Option AfRequest :=
  match i.screen with
  | some r => (s, { reply := r }, none)
  | none => inferenceModify m af s id sub withBody

/-- Unsubscribe with a `DELETE` on the individual resource. -/
@[req "REQ-29591-4.11.2.3.2-001"]
def inferenceUnsubscribeRequest (id : String) : HttpReq :=
  apiRequest .delete inference.api ("subscriptions/" ++ id)

/-- The NEF asks the AF to remove the subscription and, on success, removes the resource. -/
@[req "REQ-29591-4.11.2.3.2-002" "REQ-29591-4.11.2.3.2-003"]
def inferenceDelete (af : Upstream Unit) (s : State) (id : String) :
    State × Reply × Option AfRequest :=
  delete inference af s id

/-- A failed or redirected unsubscription changes nothing. -/
@[req "REQ-29591-4.11.2.3.2-004" "REQ-29591-4.11.2.3.2-005"]
def inferenceReceiveDelete (i : Incoming) (af : Upstream Unit) (s : State) (id : String) :
    State × Reply × Option AfRequest :=
  match i.screen with
  | some r => (s, r, none)
  | none => inferenceDelete af s id

/-- Events of interest are notified to the consumer's URI. -/
@[req "REQ-29591-4.11.2.4.2-001"]
def inferenceNotify (sub : Sub) : HttpReq × String := notify "InferNotif" sub

/-- The consumer acknowledges, fails or redirects the notification. -/
@[req "REQ-29591-4.11.2.4.2-002" "REQ-29591-4.11.2.4.2-003" "REQ-29591-4.11.2.4.2-004"]
def inferenceConsumerAnswer (failure : Option { n : Nat // 400 ≤ n }) (rd : Option Redirect) :
    Reply := consumerReply failure rd

end FiveGLean.TS29591.Procs.Proxy
