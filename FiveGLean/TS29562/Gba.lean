/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29562.Auth

/-!
# TS 29.562 clause 5.5: Nhss_gbaSubscriberDataManagement

Retrieval of GBA subscriber data by the GBA BSF, subscriptions to its changes
and their modification, and the notifications.
-/

namespace FiveGLean.TS29562.Gba

open FiveGLean.Spec FiveGLean.TS29562 FiveGLean.TS29562.Auth

structure Subscription where
  id : Nat
  ueId : GbaUeId
  /-- Where the HSS sends the notifications. -/
  callback : String
  expiry : Option Nat := none
  deriving DecidableEq, Repr

structure Hss where
  known : GbaUeId → Bool
  gbaAllowed : GbaUeId → Bool
  /-- The requesting node may fetch or subscribe to the data. -/
  authorized : String → Bool
  data : GbaUeId → String
  subs : List Subscription := []
  next : Nat := 0
  elsewhere : Option String := none

/-- The check common to the operations: 404 for an unknown identity, 403 when the
identity may not use GBA or the node is not authorized. -/
def check {α : Type} (h : Hss) (u : GbaUeId) (requester : String) (k : Hss × Reply α) :
    Hss × Reply α :=
  if !h.known u then (h, .fail 404 "USER_NOT_FOUND")
  else if h.gbaAllowed u && h.authorized requester then k
  else (h, .fail 403 "OPERATION_NOT_ALLOWED")

theorem check_wf {α : Type} (h : Hss) (u : GbaUeId) (r : String) (k : Hss × Reply α)
    (hk : k.2.WellFormed) : (check h u r k).2.WellFormed := by
  unfold check
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact hk

theorem check_errors {α : Type} (h : Hss) (u : GbaUeId) (r : String) (k : Hss × Reply α) :
    (h.known u = true → h.gbaAllowed u = false ∨ h.authorized r = false →
        (check h u r k).2.status = 403 ∧ (check h u r k).2.problem.isSome) ∧
      (h.known u = false →
        (check h u r k).2.status = 404 ∧ (check h u r k).2.problem.isSome) := by
  refine ⟨fun hk hf => ?_, fun hk => ?_⟩
  · rcases hf with hf | hf <;> simp [check, hk, hf, Reply.fail]
  · simp [check, hk, Reply.fail]

/-! ## Retrieval (clause 5.5.2.2) -/

@[req "REQ-29562-5.5.2.2.2-001"]
structure GetRequest where
  ueId : GbaUeId
  requester : String

def get (h : Hss) (r : GetRequest) : Hss × Reply String :=
  serve h.elsewhere h <| check h r.ueId r.requester (h, .ok (h.data r.ueId))

@[req "REQ-29562-5.5.2.2.2-002" "REQ-29562-5.5.2.2.2-003"]
theorem get_errors (h : Hss) (r : GetRequest) (he : h.elsewhere = none) :
    (h.known r.ueId = true → h.gbaAllowed r.ueId = false ∨ h.authorized r.requester = false →
        (get h r).2.status = 403 ∧ (get h r).2.problem.isSome) ∧
      (h.known r.ueId = false → (get h r).2.status = 404 ∧ (get h r).2.problem.isSome) := by
  have := check_errors h r.ueId r.requester (h, Reply.ok (h.data r.ueId))
  simpa only [get, he, serve_here] using this

@[req "REQ-29562-5.5.2.2.2-004"]
theorem get_answers (h : Hss) (r : GetRequest) : Answers h.elsewhere h (get h r) :=
  answers_serve (check_wf _ _ _ _ (Reply.wf_ok _))

/-! ## Subscribe (clause 5.5.2.3) -/

/-- The request identifies the UE and carries the URI for the notifications. -/
@[req "REQ-29562-5.5.2.3.2-001" "REQ-29562-5.5.2.3.2-002"]
structure SubscribeRequest where
  ueId : GbaUeId
  requester : String
  callback : String

/-- The URI of a subscription resource. -/
def subscriptionUri (s : Subscription) : String := "subscriptions/" ++ toString s.id

/-- The answer is `201 Created` with a `Location`, as in Table 6.4.3.3.3.1-3
(clause 5.5.2.3.2 says `200 OK`, AMB-2956204). -/
def subscribe (h : Hss) (r : SubscribeRequest) : Hss × Reply Subscription :=
  serve h.elsewhere h <|
    check h r.ueId r.requester
      (let s : Subscription := ⟨h.next, r.ueId, r.callback, none⟩
       ({ h with subs := s :: h.subs, next := h.next + 1 },
         .created (subscriptionUri s) s))

@[req "REQ-29562-5.5.2.3.2-003" "REQ-29562-5.5.2.3.2-004"]
theorem subscribe_errors (h : Hss) (r : SubscribeRequest) (he : h.elsewhere = none) :
    (h.known r.ueId = true → h.gbaAllowed r.ueId = false ∨ h.authorized r.requester = false →
        (subscribe h r).2.status = 403 ∧ (subscribe h r).2.problem.isSome) ∧
      (h.known r.ueId = false → (subscribe h r).2.status = 404 ∧ (subscribe h r).2.problem.isSome) := by
  simp only [subscribe, he, serve_here]
  exact check_errors h r.ueId r.requester _

@[req "REQ-29562-5.5.2.3.2-005"]
theorem subscribe_answers (h : Hss) (r : SubscribeRequest) :
    Answers h.elsewhere h (subscribe h r) :=
  answers_serve (check_wf _ _ _ _ (Reply.wf_created _ _))

/-! ## Unsubscribe (clause 5.5.2.4) -/

@[req "REQ-29562-5.5.2.4.2-001"]
structure UnsubscribeRequest where
  ueId : GbaUeId
  requester : String
  subscriptionId : Nat

def unsubscribe (h : Hss) (r : UnsubscribeRequest) : Hss × Reply Unit :=
  serve h.elsewhere h <|
    check h r.ueId r.requester
      (match h.subs.find? (·.id == r.subscriptionId) with
       | none => (h, .fail 404 "SUBSCRIPTION_NOT_FOUND")
       | some _ => ({ h with subs := h.subs.filter (·.id != r.subscriptionId) }, .noContent))

@[req "REQ-29562-5.5.2.4.2-002" "REQ-29562-5.5.2.4.2-003"]
theorem unsubscribe_errors (h : Hss) (r : UnsubscribeRequest) (he : h.elsewhere = none) :
    (h.known r.ueId = true → h.gbaAllowed r.ueId = false ∨ h.authorized r.requester = false →
        (unsubscribe h r).2.status = 403 ∧ (unsubscribe h r).2.problem.isSome) ∧
      (h.known r.ueId = false →
        (unsubscribe h r).2.status = 404 ∧ (unsubscribe h r).2.problem.isSome) := by
  simp only [unsubscribe, he, serve_here]
  exact check_errors h r.ueId r.requester _

@[req "REQ-29562-5.5.2.4.2-004"]
theorem unsubscribe_answers (h : Hss) (r : UnsubscribeRequest) :
    Answers h.elsewhere h (unsubscribe h r) := by
  refine answers_serve (check_wf _ _ _ _ ?_)
  split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_noContent

/-! ## Modification of a subscription (clause 5.5.2.5) -/

@[req "REQ-29562-5.5.2.5.2-001"]
structure ModifyRequest where
  ueId : GbaUeId
  requester : String
  subscriptionId : Nat
  /-- The expiry times that the BSF asks for. -/
  expiry : Nat

/-- The HSS accepts an expiry up to `maxExpiry`: 204 when the whole change is
accepted, 200 with the resulting subscription when only part of it is. -/
def modify (maxExpiry : Nat) (h : Hss) (r : ModifyRequest) : Hss × Reply Subscription :=
  serve h.elsewhere h <|
    if !h.authorized r.requester then (h, .fail 403 "MODIFICATION_NOT_ALLOWED")
    else
      match h.subs.find? (·.id == r.subscriptionId) with
      | none => (h, .fail 404 "SUBSCRIPTION_NOT_FOUND")
      | some s =>
        let s' := { s with expiry := some (min r.expiry maxExpiry) }
        ({ h with subs := h.subs.map (fun x => if x.id == r.subscriptionId then s' else x) },
          if r.expiry ≤ maxExpiry then .noContent else .ok s')

@[req "REQ-29562-5.5.2.5.2-002" "REQ-29562-5.5.2.5.2-003"]
theorem modify_errors (m : Nat) (h : Hss) (r : ModifyRequest) (he : h.elsewhere = none) :
    (h.authorized r.requester = false →
        (modify m h r).2.status = 403 ∧ (modify m h r).2.problem.isSome) ∧
      (h.authorized r.requester = true → h.subs.find? (·.id == r.subscriptionId) = none →
        (modify m h r).2.status = 404 ∧ (modify m h r).2.problem.isSome) := by
  refine ⟨fun ha => ?_, fun ha hf => ?_⟩
  · simp [modify, serve, he, ha, Reply.fail]
  · simp [modify, serve, he, ha, hf, Reply.fail]

@[req "REQ-29562-5.5.2.5.2-004"]
theorem modify_answers (m : Nat) (h : Hss) (r : ModifyRequest) :
    Answers h.elsewhere h (modify m h r) := by
  refine answers_serve ?_
  dsimp only
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_noContent
    | exact Reply.wf_ok _

/-! ## Notifications (clauses 5.5.2.5.2 and 6.4.5) -/

/-- The BSF answers a notification: 404 when it does not know the UE identity of
the notification data. -/
structure Bsf where
  known : GbaUeId → Bool
  elsewhere : Option String := none

def Bsf.onNotification (b : Bsf) (u : GbaUeId) : Bsf × Reply Unit :=
  serve b.elsewhere b <|
    if b.known u then (b, .noContent) else (b, .fail 404 "USER_NOT_FOUND")

@[req "REQ-29562-5.5.2.5.2-005"]
theorem Bsf.unknown_identity (b : Bsf) (u : GbaUeId) (he : b.elsewhere = none)
    (hk : b.known u = false) :
    (b.onNotification u).2.status = 404 ∧ (b.onNotification u).2.problem.isSome := by
  simp [Bsf.onNotification, serve, he, hk, Reply.fail]

/-- A redirected notification is answered 307 with the URI of another BSF. -/
@[req "REQ-29562-5.5.2.5.2-006"]
theorem Bsf.redirects (b : Bsf) (u : GbaUeId) (uri : String) (he : b.elsewhere = some uri) :
    (b.onNotification u).2.status = 307 ∧ (b.onNotification u).2.location = some uri := by
  simp [Bsf.onNotification, serve, he, Reply.redirect]

/-- Changes of the GBA data are sent with `POST` to the URI of each subscription of
the UE. -/
@[req "REQ-29562-6.4.5.2-001"]
def dataChanged (h : Hss) (u : GbaUeId) : List (String × String) :=
  (h.subs.filter (·.ueId == u)).map (fun s => ("post", s.callback))

theorem dataChanged_post (h : Hss) (u : GbaUeId) : (dataChanged h u).all (·.1 == "post") := by
  simp [dataChanged, List.all_map, Function.comp_def]

end FiveGLean.TS29562.Gba
