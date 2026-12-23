/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Routing
import FiveGLean.TS29500.RespHeaders

/-!
# TS 29.500: subscribe and notify on the SBI (clause 6.2)

Connections of a subscribe/notify pair, subscription on behalf of a consumer through an
intermediate NF with `3gpp-Sbi-Consumer-Info`, and notification error handling.
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec

/-- The two roles of a subscribe/notify pair. -/
inductive SubRole where
  | consumer
  | producer
  deriving DecidableEq, Repr

/-- The two directions of a subscribe/notify pair. -/
inductive SubDirection where
  | subscribe
  | notify
  deriving DecidableEq, Repr

/-- Clause 6.2.1: who is the HTTP client on the connection of each direction. -/
@[req "REQ-29500-6.2.1-003" "REQ-29500-6.2.1-004"]
def httpClientOf : SubDirection → SubRole
  | .subscribe => .consumer
  | .notify => .producer

theorem httpClientOf_injective : ∀ a b, httpClientOf a = httpClientOf b → a = b := by
  intro a b; cases a <;> cases b <;> simp [httpClientOf]

/-- A subscription's notification target. -/
structure NotificationTarget where
  callbackUri : String
  correlationId : String
  deriving DecidableEq, Repr

/-- Where the callback comes from: an explicit subscription, or a standalone notification
(implicit subscription or default notification, TS 29.501 clause 5.3.7). -/
inductive NotificationOrigin where
  | subscription (t : NotificationTarget)
  | standalone (callbackUri : String)
  deriving DecidableEq, Repr

/-- How a notification sender resolves the callback authority. -/
inductive Resolution where
  | dns
  | literalAddress
  | viaScp
  deriving DecidableEq, Repr

/-- Clause 6.2.1: with direct communication an FQDN authority is resolved by DNS. -/
@[req "REQ-29500-6.2.1-007"]
def resolveCallback (mode : CommMode) (a : UriHost) : Resolution :=
  match mode, a with
  | .viaScp, _ => .viaScp
  | .direct, .fqdn _ _ => .dns
  | .direct, .ip _ => .literalAddress

/-! ## Clause 6.2.2: subscription on behalf of an NF service consumer -/

/- Clause 6.2.2 uses the `3gpp-Sbi-Consumer-Info` entries of clause 5.2.3.3.7
(`ConsumerInfoEntry`): versions, features, encodings and callback roots. -/
/-- Whether a consumer advertises the information used by an intermediate NF. -/
def ConsumerInfoEntry.forIntermediate (e : ConsumerInfoEntry) : Bool :=
  e.isValid && !e.intermediateNf

/-- Clause 6.2.2: the highest API version offered by the target NF that the intermediate NF
and, when it indicated its versions, the consumer support. -/
def invokedVersion (target intermediate : List Nat) (consumer : Option (List Nat)) : Option Nat :=
  (target.filter (fun v => intermediate.contains v && match consumer with
    | some c => c.contains v
    | none => true)).max?

/-- Clause 6.2.2: the API versions the intermediate NF may invoke at the target NF. When the
target shall report directly to the consumer, only the highest common one. -/
@[req "REQ-29500-6.2.2-002"]
def mayInvokeVersion (reportsDirectlyToConsumer : Bool) (target intermediate : List Nat)
    (consumer : Option (List Nat)) (v : Nat) : Bool :=
  if reportsDirectlyToConsumer then invokedVersion target intermediate consumer == some v
  else target.contains v && intermediate.contains v

theorem invokedVersion_supported (t i c : List Nat) (v : Nat)
    (h : invokedVersion t i (some c) = some v) : v ∈ t ∧ v ∈ i ∧ v ∈ c := by
  have := List.max?_mem h
  simp only [List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at this
  exact this

/-- Clause 6.2.2: the intermediate relays every received header and may add one for itself,
marked with the intermediate indication. -/
@[req "REQ-29500-6.2.2-003" "REQ-29500-6.2.2-012" "REQ-29500-6.2.2-013" "REQ-29500-6.2.2-014"]
def relayConsumerInfo (received : List ConsumerInfoEntry) (own : Option ConsumerInfoEntry) :
    List ConsumerInfoEntry :=
  received ++ (own.map (fun o => { o with intermediateNf := true })).toList

theorem relayConsumerInfo_keeps (r : List ConsumerInfoEntry) (o : Option ConsumerInfoEntry) :
    ∀ x ∈ r, x ∈ relayConsumerInfo r o := fun _ h => List.mem_append_left _ h

/-- Features and encodings the target NF uses for notifications sent straight to the
consumer. -/
def directNotificationOptions (info : ConsumerInfoEntry) : Option String × Option String :=
  (info.supportedFeatures, info.acceptEncoding)

/-- Clause 6.2.2: a default callback URI may be given, inter or intra PLMN, per policy. -/
@[req "REQ-29500-6.2.2-005"]
def defaultCallback (policy : Bool) (uri : Option String) : Option String :=
  if policy then uri else none

/-- Clause 6.2.2: adaptation of the callback root by the intermediate NF: the intra PLMN
root towards a target in the HPLMN, unchanged towards a target in the VPLMN. -/
@[req "REQ-29500-6.2.2-009" "REQ-29500-6.2.2-010" "REQ-29500-6.2.2-011"]
def adaptCallbackRoot (targetInHplmn : Bool) (root : CallbackRoot) (info : ConsumerInfoEntry) :
    CallbackRoot :=
  if targetInHplmn then info.intraPlmnCallbackRoot.getD root else root

theorem adaptCallbackRoot_vplmn (r : CallbackRoot) (i : ConsumerInfoEntry) :
    adaptCallbackRoot false r i = r := rfl

/-- Clause 6.2.2: an AMF keeps the headers across inter-AMF mobility. -/
def amfMobilityTransfer (stored : List ConsumerInfoEntry) : List ConsumerInfoEntry := stored

/-- Clause 6.2.2: the target AMF picks the root by the consumer's PLMN. -/
@[req "REQ-29500-6.2.2-016"]
def targetAmfCallbackRoot (samePlmnAsConsumer : Bool) (root : CallbackRoot)
    (info : ConsumerInfoEntry) : CallbackRoot :=
  if samePlmnAsConsumer then info.intraPlmnCallbackRoot.getD root
  else info.interPlmnCallbackRoot.getD root

/-! ## Clause 6.2.3: notification error handling -/

/-- Outcome of a notification as seen by the producer. -/
structure NotifyResponse where
  status : Nat
  cause : Option String := none
  deriving DecidableEq, Repr

/-- What the producer does with the subscription. -/
inductive SubscriptionAction where
  | keep
  /-- Should consider the subscription invalid and terminate it. -/
  | shouldTerminate
  /-- Should stop notifying and may terminate. -/
  | mayTerminate
  deriving DecidableEq, Repr

/-- Clause 6.2.3. -/
@[req "REQ-29500-6.2.3-001" "REQ-29500-6.2.3-002" "REQ-29500-6.2.3-003"]
def onNotifyResponse (r : NotifyResponse) : SubscriptionAction :=
  if r.status = 400 ∧ r.cause = some "RESOURCE_CONTEXT_NOT_FOUND" then .shouldTerminate
  else if r.status = 404 then
    if r.cause = some "SUBSCRIPTION_NOT_FOUND" then .shouldTerminate else .mayTerminate
  else .keep

theorem onNotifyResponse_success (c : Option String) : onNotifyResponse ⟨204, c⟩ = .keep := by
  simp [onNotifyResponse]

end FiveGLean.TS29500
