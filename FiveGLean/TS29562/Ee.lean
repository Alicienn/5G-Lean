/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29562.Common
import FiveGLean.TS29562.Uecm
import FiveGLean.TS29562.OpsEe

/-!
# TS 29.562 clause 5.7: Nhss_imsEventExposure

Subscriptions of a consumer to IMS events of a subscriber, their deletion and
modification, and the revocation notification. The status codes and causes of the
failures are those of the operation tables of clause 6.6.
-/

namespace FiveGLean.TS29562.Ee

open FiveGLean.Spec FiveGLean.TS29562 FiveGLean.TS29562.Uecm

/-- An event configuration. -/
abbrev EventConfig := String

/-- A stored subscription. -/
structure Subscription where
  id : Nat
  owner : Impu
  callback : String
  /-- Where revocation notifications are sent. -/
  revocationCallback : Option String := none
  /-- Event configurations by Reference ID. -/
  events : List (UInt64 × EventConfig)
  deriving DecidableEq, Repr

structure Hss where
  known : Impu → Bool
  /-- The requesting node may subscribe and modify. -/
  authorized : String → Bool
  /-- The HSS can configure the event. -/
  supported : EventConfig → Bool
  subs : List Subscription := []
  next : Nat := 0
  elsewhere : Option String := none

/-- The subscription request: the IMPU, the callback URIs and the event
configurations keyed by their Reference ID. -/
@[req "REQ-29562-5.7.2.2.2-001" "REQ-29562-5.7.2.2.2-002"]
structure SubscribeRequest where
  imsUeId : ImpuId
  requester : String
  callback : String
  revocationCallback : Option String := none
  subscrImsEvents : List (UInt64 × EventConfig)
  deriving DecidableEq, Repr

/-- Reference IDs are unique among the event configurations of a consumer. -/
@[req "REQ-29562-5.7.2.2.2-003"]
def refIdsUnique (existing new : List (UInt64 × EventConfig)) : Bool :=
  decide ((new.map (·.1)).Nodup) && new.all (fun e => !(existing.map (·.1)).contains e.1)

/-- The map sent on the wire: the Reference ID converted to a string is the key. -/
@[req "REQ-29562-5.7.2.2.2-004"]
def encodeEvents (events : List (UInt64 × EventConfig)) : List (String × EventConfig) :=
  events.map (fun e => (toString e.1.toNat, e.2))

theorem encodeEvents_values (events : List (UInt64 × EventConfig)) :
    (encodeEvents events).map (·.2) = events.map (·.2) := by
  simp [encodeEvents, Function.comp_def]

/-- The URI of the created `ee-subscriptions` resource. -/
def subUri (s : Subscription) : String := s.owner ++ "/ee-subscriptions/" ++ toString s.id

/-- Subscribe: 404 for an unknown identity, 403 when the node may not subscribe,
else 201 with the location of the new resource and the events the HSS
configured. -/
def subscribe (h : Hss) (r : SubscribeRequest) : Hss × Reply Subscription :=
  serve h.elsewhere h <|
    if !h.known r.imsUeId.val then (h, .fail 404 "USER_NOT_FOUND")
    else if !h.authorized r.requester then (h, .fail 403 "OPERATION_NOT_ALLOWED")
    else
      let s : Subscription := ⟨h.next, r.imsUeId.val, r.callback, r.revocationCallback,
        r.subscrImsEvents.filter (fun e => h.supported e.2)⟩
      ({ h with subs := s :: h.subs, next := h.next + 1 }, .created (subUri s) s)

/-- A successful subscription is answered 201 with a `Location` of the resource
the HSS created. -/
@[req "REQ-29562-5.7.2.2.2-005"]
theorem subscribe_created (h : Hss) (r : SubscribeRequest) (he : h.elsewhere = none)
    (hk : h.known r.imsUeId.val = true) (ha : h.authorized r.requester = true) :
    ∃ s, s ∈ (subscribe h r).1.subs ∧ (subscribe h r).2.status = 201 ∧
      (subscribe h r).2.location = some (subUri s) := by
  refine ⟨⟨h.next, r.imsUeId.val, r.callback, r.revocationCallback,
    r.subscrImsEvents.filter (fun e => h.supported e.2)⟩, ?_, ?_, ?_⟩ <;>
    simp only [subscribe, serve, he] <;> simp [hk, ha, Reply.created]

/-- The response holds exactly the event configurations that the HSS could
configure. -/
@[req "REQ-29562-5.7.2.2.2-006"]
theorem subscribe_configured (h : Hss) (r : SubscribeRequest) (s : Subscription)
    (he : h.elsewhere = none) (hs : (subscribe h r).2.body = some s) :
    s.events = r.subscrImsEvents.filter (fun e => h.supported e.2) := by
  unfold subscribe serve at hs
  rw [he] at hs
  dsimp only at hs
  split at hs
  · simp [Reply.fail] at hs
  · split at hs
    · simp [Reply.fail] at hs
    · simp only [Reply.created, Option.some.injEq] at hs
      rw [← hs]

/-- A failure of a subscription has a status code and a cause of Table
6.6.3.2.3.1-3, in a `ProblemDetails` body. -/
@[req "REQ-29562-5.7.2.2.2-007" "REQ-29562-5.7.2.2.2-008"]
theorem subscribe_failures (h : Hss) (r : SubscribeRequest) (hf : 400 ≤ (subscribe h r).2.status) :
    (subscribe h r).2.problem.isSome ∧
      ∃ c, (subscribe h r).2.cause = some c ∧ c ∈ c6_6_3_2_3_1.causesFor (subscribe h r).2.status := by
  unfold subscribe serve at hf ⊢
  cases he : h.elsewhere <;> simp only [he] at hf ⊢
  · split
    · exact ⟨rfl, "USER_NOT_FOUND", rfl, show _ ∈ c6_6_3_2_3_1.causesFor 404 by decide⟩
    · split
      · exact ⟨rfl, "OPERATION_NOT_ALLOWED", rfl, show _ ∈ c6_6_3_2_3_1.causesFor 403 by decide⟩
      · simp_all [Reply.created]
  · simp [Reply.redirect] at hf

@[req "REQ-29562-5.7.2.2.2-009" "REQ-29562-5.7.2.2.2-010"]
theorem subscribe_errors (h : Hss) (r : SubscribeRequest) (he : h.elsewhere = none) :
    (h.known r.imsUeId.val = true → h.authorized r.requester = false →
        (subscribe h r).2.status = 403 ∧ (subscribe h r).2.problem.isSome) ∧
      (h.known r.imsUeId.val = false →
        (subscribe h r).2.status = 404 ∧ (subscribe h r).2.problem.isSome) := by
  refine ⟨fun hk ha => ?_, fun hk => ?_⟩
  · simp [subscribe, serve, he, hk, ha, Reply.fail]
  · simp [subscribe, serve, he, hk, Reply.fail]

@[req "REQ-29562-5.7.2.2.2-011"]
theorem subscribe_answers (h : Hss) (r : SubscribeRequest) :
    Answers h.elsewhere h (subscribe h r) := by
  refine answers_serve ?_
  dsimp only
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_created _ _

/-! ## Unsubscribe (clause 5.7.2.3) -/

@[req "REQ-29562-5.7.2.3.2-001"]
structure UnsubscribeRequest where
  imsUeId : ImpuId
  subscriptionId : Nat

def Hss.find (h : Hss) (u : Impu) (id : Nat) : Option Subscription :=
  h.subs.find? (fun s => s.owner == u && s.id == id)

def unsubscribe (h : Hss) (r : UnsubscribeRequest) : Hss × Reply Unit :=
  serve h.elsewhere h <|
    if !h.known r.imsUeId.val then (h, .fail 404 "USER_NOT_FOUND")
    else
      match h.find r.imsUeId.val r.subscriptionId with
      | none => (h, .fail 404 "SUBSCRIPTION_NOT_FOUND")
      | some _ =>
        let rest := h.subs.filter (fun s => !(s.owner == r.imsUeId.val && s.id == r.subscriptionId))
        ({ h with subs := rest }, .noContent)

/-- A failure of a deletion has a status code and a cause of Table
6.6.3.3.3.1-3, in a `ProblemDetails` body. -/
@[req "REQ-29562-5.7.2.3.2-002" "REQ-29562-5.7.2.3.2-003"]
theorem unsubscribe_failures (h : Hss) (r : UnsubscribeRequest)
    (hf : 400 ≤ (unsubscribe h r).2.status) :
    (unsubscribe h r).2.problem.isSome ∧
      ∃ c, (unsubscribe h r).2.cause = some c ∧
        c ∈ c6_6_3_3_3_1.causesFor (unsubscribe h r).2.status := by
  unfold unsubscribe serve at hf ⊢
  cases he : h.elsewhere <;> simp only [he] at hf ⊢
  · cases hk : h.known r.imsUeId.val <;> simp only [hk, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_true, ite_false] at hf ⊢
    · exact ⟨rfl, "USER_NOT_FOUND", rfl, show _ ∈ c6_6_3_3_3_1.causesFor 404 by decide⟩
    · cases hs : h.find r.imsUeId.val r.subscriptionId <;> simp only [hs] at hf ⊢
      · exact ⟨rfl, "SUBSCRIPTION_NOT_FOUND", rfl, show _ ∈ c6_6_3_3_3_1.causesFor 404 by decide⟩
      · simp [Reply.noContent] at hf
  · simp [Reply.redirect] at hf

@[req "REQ-29562-5.7.2.3.2-004"]
theorem unsubscribe_answers (h : Hss) (r : UnsubscribeRequest) :
    Answers h.elsewhere h (unsubscribe h r) := by
  refine answers_serve ?_
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_noContent

/-! ## Modification of a subscription (clause 5.7.2.4) -/

/-- The operations of the `PATCH` content. -/
inductive PatchOp where
  | add (refId : UInt64) (event : EventConfig)
  | replace (refId : UInt64) (event : EventConfig)
  | delete (refId : UInt64)
  /-- Change an individual parameter of the subscription, the callback URI. -/
  | replaceCallback (uri : String)
  deriving DecidableEq, Repr

def PatchOp.apply (s : Subscription) : PatchOp → Subscription
  | .add i e => { s with events := s.events ++ [(i, e)] }
  | .replace i e => { s with events := s.events.map (fun x => if x.1 == i then (i, e) else x) }
  | .delete i => { s with events := s.events.filter (·.1 != i) }
  | .replaceCallback u => { s with callback := u }

def PatchOp.isDelete : PatchOp → Bool
  | .delete _ => true
  | _ => false

@[req "REQ-29562-5.7.2.4.2-001" "REQ-29562-5.7.2.4.2-002"]
structure ModifyRequest where
  imsUeId : ImpuId
  requester : String
  subscriptionId : Nat
  operations : List PatchOp
  deriving DecidableEq, Repr

/-- Modify: 403 when not authorized, 404 for an unknown identity or subscription,
204 when events are only deleted, else 200 with the new representation. -/
def modify (h : Hss) (r : ModifyRequest) : Hss × Reply Subscription :=
  serve h.elsewhere h <|
    if !h.known r.imsUeId.val then (h, .fail 404 "USER_NOT_FOUND")
    else if !h.authorized r.requester then (h, .fail 403 "MODIFICATION_NOT_ALLOWED")
    else
      match h.find r.imsUeId.val r.subscriptionId with
      | none => (h, .fail 404 "SUBSCRIPTION_NOT_FOUND")
      | some s =>
        let s' := r.operations.foldl PatchOp.apply s
        ({ h with subs := h.subs.map (fun x =>
            if x.owner == r.imsUeId.val && x.id == r.subscriptionId then s' else x) },
          if r.operations.all PatchOp.isDelete then .noContent else .ok s')

/-- An accepted change that only deletes events is answered 204. -/
@[req "REQ-29562-5.7.2.4.2-003"]
theorem modify_delete (h : Hss) (r : ModifyRequest) (s : Subscription) (he : h.elsewhere = none)
    (hk : h.known r.imsUeId.val = true) (ha : h.authorized r.requester = true)
    (hf : h.find r.imsUeId.val r.subscriptionId = some s)
    (hd : r.operations.all PatchOp.isDelete = true) : (modify h r).2.status = 204 := by
  simp only [modify, serve, he]
  simp [hk, ha, hf, hd, Reply.noContent]

/-- An accepted change that adds or updates is answered 200 with the new
representation of the subscription. -/
@[req "REQ-29562-5.7.2.4.2-004" "REQ-29562-5.7.2.4.2-005"]
theorem modify_add (h : Hss) (r : ModifyRequest) (s : Subscription) (he : h.elsewhere = none)
    (hk : h.known r.imsUeId.val = true) (ha : h.authorized r.requester = true)
    (hf : h.find r.imsUeId.val r.subscriptionId = some s)
    (hd : r.operations.all PatchOp.isDelete = false) :
    (modify h r).2.status = 200 ∧ (modify h r).2.body = some (r.operations.foldl PatchOp.apply s) := by
  simp only [modify, serve, he]
  simp [hk, ha, hf, hd, Reply.ok]

/-- A failure of a modification has a status code and a cause of Table
6.6.3.3.3.2-3, in a `ProblemDetails` body. -/
@[req "REQ-29562-5.7.2.4.2-006" "REQ-29562-5.7.2.4.2-007"]
theorem modify_failures (h : Hss) (r : ModifyRequest) (hf : 400 ≤ (modify h r).2.status) :
    (modify h r).2.problem.isSome ∧
      ∃ c, (modify h r).2.cause = some c ∧ c ∈ c6_6_3_3_3_2.causesFor (modify h r).2.status := by
  unfold modify serve at hf ⊢
  cases he : h.elsewhere <;> simp only [he] at hf ⊢
  · cases hk : h.known r.imsUeId.val <;> simp only [hk, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_true, ite_false] at hf ⊢
    · exact ⟨rfl, "USER_NOT_FOUND", rfl, show _ ∈ c6_6_3_3_3_2.causesFor 404 by decide⟩
    · cases ha : h.authorized r.requester <;> simp only [ha, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_true, ite_false] at hf ⊢
      · exact ⟨rfl, "MODIFICATION_NOT_ALLOWED", rfl, show _ ∈ c6_6_3_3_3_2.causesFor 403 by decide⟩
      · cases hs : h.find r.imsUeId.val r.subscriptionId <;> simp only [hs] at hf ⊢
        · exact ⟨rfl, "SUBSCRIPTION_NOT_FOUND", rfl, show _ ∈ c6_6_3_3_3_2.causesFor 404 by decide⟩
        · split at hf <;> simp [Reply.noContent, Reply.ok] at hf
  · simp [Reply.redirect] at hf

@[req "REQ-29562-5.7.2.4.2-008" "REQ-29562-5.7.2.4.2-009"]
theorem modify_errors (h : Hss) (r : ModifyRequest) (he : h.elsewhere = none)
    (hk : h.known r.imsUeId.val = true) :
    (h.authorized r.requester = false →
        (modify h r).2.status = 403 ∧ (modify h r).2.problem.isSome) ∧
      (h.authorized r.requester = true → h.find r.imsUeId.val r.subscriptionId = none →
        (modify h r).2.status = 404 ∧ (modify h r).2.problem.isSome) := by
  refine ⟨fun ha => ?_, fun ha hf => ?_⟩
  · simp [modify, serve, he, hk, ha, Reply.fail]
  · simp [modify, serve, he, hk, ha, hf, Reply.fail]

@[req "REQ-29562-5.7.2.4.2-010"]
theorem modify_answers (h : Hss) (r : ModifyRequest) : Answers h.elsewhere h (modify h r) := by
  refine answers_serve ?_
  dsimp only
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_noContent
    | exact Reply.wf_ok _

/-! ## Revocation notification (clauses 5.7.2.5 and 6.6.5) -/

/-- The revocation is sent with `POST` to the revocation URI of the subscription,
when the consumer gave one. -/
@[req "REQ-29562-6.6.5.2-001"]
def revocation (s : Subscription) : Option (String × String) :=
  s.revocationCallback.map (fun u => ("post", u))

theorem revocation_post (s : Subscription) (n : String × String) (h : revocation s = some n) :
    n.1 = "post" := by
  unfold revocation at h
  cases hc : s.revocationCallback <;> rw [hc] at h
  · simp at h
  · simp at h
    rw [← h]

@[req "REQ-29562-5.7.2.5.2-001" "REQ-29562-5.7.2.5.2-002"]
theorem revocation_answer (a : CallbackAnswer) (h : ∀ s c, a = .failure s c → 400 ≤ s) :
    (callbackReply a).WellFormed := callbackReply_wf a h

/-! ## API root (clause 6.6.3.3.2) -/

/-- The `apiRoot` of the subscription resource is the one of clause 6.6.1. -/
@[req "REQ-29562-6.6.3.3.2-001"]
def subscriptionResourceUri (apiRoot : String) (s : Subscription) : String :=
  apiRoot ++ "/nhss-ims-ee/v1/" ++ subUri s

end FiveGLean.TS29562.Ee
