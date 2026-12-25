/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Stateless
import FiveGLean.TS29500.IndirectErrors

/-!
# TS 29.500: stateless network functions and redirection

Peer changes (clauses 6.5.2 and 6.5.3) and redirection in indirect communication
(clause 6.10.9).
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec
open ReqHeaders (ApiRoot)

/-! ## Clause 6.5.2.2: AMF subscriptions -/

/-- A notification subscription created by an AMF. -/
structure AmfSubscription where
  callbackUri : String
  guami : Option String := none
  backupAmf : Option String := none
  amfService : Option String := none
  deriving DecidableEq, Repr

/-- The AMF provides the callback URI with its GUAMI or a backup AMF; a service name, when
given, is one registered for the AMF in the NRF (produced or custom). -/
def amfSubscriptionOk (registered : List String) (s : AmfSubscription) : Bool :=
  !s.callbackUri.isEmpty && (s.guami.isSome || s.backupAmf.isSome) &&
    s.amfService.all registered.contains

@[req "REQ-29500-6.5.2.2-001"]
theorem amfSubscriptionOk_identifies (reg : List String) (s : AmfSubscription)
    (h : amfSubscriptionOk reg s = true) :
    s.callbackUri.isEmpty = false ∧ (s.guami.isSome = true ∨ s.backupAmf.isSome = true) := by
  simp only [amfSubscriptionOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  exact h.1

/-- The service name is optional, and when present it must be a registered one. -/
@[req "REQ-29500-6.5.2.2-002"]
theorem amfSubscriptionOk_service (reg : List String) (s : AmfSubscription)
    (hc : s.callbackUri.isEmpty = false) (hg : s.guami.isSome = true) :
    amfSubscriptionOk reg s = true ↔ ∀ n, s.amfService = some n → n ∈ reg := by
  cases h : s.amfService <;> simp [amfSubscriptionOk, hc, hg, h]

/-! ## Clauses 6.5.2.2, 6.5.2.3, 6.5.3.2, 6.5.3.3: the URI used after a peer change -/

/-- URIs kept per subscription or resource; later messages are sent to the stored one. -/
abbrev UriStore := List (String × SbiUri)

/-- The URI the next message of a subscription or resource is sent to. -/
def uriFor (store : UriStore) (key : String) : Option SbiUri :=
  (store.find? (·.1 == key)).map (·.2)

/-- Rewrite the stored URI of one key. -/
def rewriteUri (store : UriStore) (key : String) (f : SbiUri → SbiUri) : UriStore :=
  store.map (fun e => if e.1 == key then (e.1, f e.2) else e)

theorem uriFor_rewriteUri (s : UriStore) (k : String) (f : SbiUri → SbiUri) :
    uriFor (rewriteUri s k f) k = (uriFor s k).map f := by
  induction s with
  | nil => rfl
  | cons e l ih =>
    by_cases h : e.1 = k
    · simp [uriFor, rewriteUri, h]
    · have h' : (e.1 == k) = false := beq_false_of_ne h
      simp only [uriFor, rewriteUri, List.map_cons, h', Bool.false_eq_true, ite_false,
        List.find?_cons] at ih ⊢
      exact ih

/-- After a consumer change, the producer or SCP sends the subsequent notifications to the
URI obtained after the change, whether it is the default notification URI or the rewritten one. -/
@[req "REQ-29500-6.5.2.2-012" "REQ-29500-6.5.3.2-011"]
theorem notification_uses_new_consumer (s : UriStore) (k : String)
    (kind : NotificationSubscriptionKind) (new : SetMember) :
    uriFor (rewriteUri s k (notificationUriAfterChange kind · new)) k =
      (uriFor s k).map (notificationUriAfterChange kind · new) :=
  uriFor_rewriteUri s k _

/-- After a producer change, the consumer or SCP replaces the apiRoot of the resource URI with
that of the new producer and sends the subsequent requests to that URI. -/
@[req "REQ-29500-6.5.2.3-007" "REQ-29500-6.5.3.3-007"]
theorem request_uses_new_producer (s : UriStore) (k : String) (new : SetMember) :
    uriFor (rewriteUri s k (moveResourceUri · new)) k =
      (uriFor s k).map fun old =>
        { old with authority := new.authority, port := new.port,
                   pathPrefix := new.pathPrefix.getD "" } :=
  uriFor_rewriteUri s k _

/-- The callback URI updates a new AMF sends to the peers of a UE it received: needed when the
old AMF's set differs, or the new AMF cannot serve notifications addressed to the old one. -/
def updatesFromNewAmf (peers : List String) (callback : String) (sameSet servesOld : Bool) :
    List (String × String) :=
  if sameSet && servesOld then [] else peers.map (·, callback)

@[req "REQ-29500-6.5.2.2-015"]
theorem updatesFromNewAmf_spec (peers : List String) (cb : String) (same serves : Bool)
    (h : same = false ∨ serves = false) :
    ∀ p ∈ peers, (p, cb) ∈ updatesFromNewAmf peers cb same serves := by
  intro p hp
  have hf : (same && serves) = false := by
    rcases h with h | h <;> simp [h]
  simp [updatesFromNewAmf, hf, hp]

/-! ## Clauses 6.5.3.1, 6.5.3.2: sets -/

/-- An NF service instance: its NF, its service and the store holding its context data. -/
structure ServiceInstanceContext where
  nfInstanceId : String
  serviceName : String
  instanceId : String
  contextStore : String
  deriving DecidableEq, Repr

/-- Instances may form an NF Service Set when they are instances of one service of one NF and
all share the same context data. -/
def canFormServiceSet (l : List ServiceInstanceContext) : Bool :=
  l.all (fun a => l.all (fun b => a.nfInstanceId == b.nfInstanceId &&
    a.serviceName == b.serviceName && a.contextStore == b.contextStore))

@[req "REQ-29500-6.5.3.1-004"]
theorem canFormServiceSet_iff (l : List ServiceInstanceContext) :
    canFormServiceSet l = true ↔ ∀ a ∈ l, ∀ b ∈ l, a.nfInstanceId = b.nfInstanceId ∧
      a.serviceName = b.serviceName ∧ a.contextStore = b.contextStore := by
  simp [canFormServiceSet, and_assoc]

/-- The NRF used to reselect a consumer: the one of `3gpp-Sbi-Nrf-Uri-Callback` if the
consumer provided it, else the configured one. -/
@[req "REQ-29500-6.5.3.2-002"]
def nrfForConsumerReselection (callbackHeader : List String) (configured : String) : String :=
  callbackHeader.head?.getD configured

theorem nrfForConsumerReselection_spec (configured uri : String) (rest : List String) :
    nrfForConsumerReselection (uri :: rest) configured = uri ∧
    nrfForConsumerReselection [] configured = configured :=
  ⟨rfl, rfl⟩

/-! ## Clause 6.10.9.1: redirection in indirect communication -/

/-- A redirection to an NF instance. The target instance is named when it differs from the
redirecting one, and may be named otherwise (`indicateAnyway`). -/
def redirectResponse (permanent : Bool) (location currentNf targetNf : String)
    (indicateAnyway : Bool) : Redirect :=
  { status := if permanent then 308 else 307, location := some location,
    targetNfId := if targetNf != currentNf || indicateAnyway then some targetNf else none }

@[req "REQ-29500-6.10.9.1-003"]
theorem redirectResponse_targetNfId (p a : Bool) (loc cur tgt : String) :
    (tgt ≠ cur → (redirectResponse p loc cur tgt a).targetNfId = some tgt) ∧
    (redirectResponse p loc cur cur true).targetNfId = some cur ∧
    (redirectResponse p loc cur cur false).targetNfId = none ∧
    ((redirectResponse p loc cur tgt a).status = 307 ∨
      (redirectResponse p loc cur tgt a).status = 308) := by
  refine ⟨fun h => ?_, by simp [redirectResponse], by simp [redirectResponse], ?_⟩
  · simp [redirectResponse, h]
  · cases p <;> simp [redirectResponse]

/-- What the SCP tells the client after following a redirect itself. -/
structure ScpFollowedReply where
  location : Option String
  targetApiRoot : Option ApiRoot := none
  deriving DecidableEq, Repr

/-- The response the SCP forwards: without `Location` from the new target, it adds
`3gpp-Sbi-Target-apiRoot` with the apiRoot of the target URI. -/
@[req "REQ-29500-6.10.9.1-006"]
def scpFollowedReply (location : Option String) (targetRoot : ApiRoot) : ScpFollowedReply :=
  match location with
  | some l => { location := some l }
  | none => { location := none, targetApiRoot := some targetRoot }

theorem scpFollowedReply_target (loc : Option String) (t : ApiRoot) (h : loc = none) :
    (scpFollowedReply loc t).targetApiRoot = some t := by
  subst h; rfl

end FiveGLean.TS29500
