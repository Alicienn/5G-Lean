/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Stateless
import FiveGLean.TS29500.RespHeaders

/-!
# TS 29.500: binding procedures (clause 6.12)

Binding indications (`ReqHeaders.BindingIndication`, headers of clause 5.2.3) and their
life cycle: establishment in responses, requests, subscriptions and callbacks, update,
removal, and the order in which alternative binding entities are tried.
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec
open ReqHeaders (BindingIndication BindingParamName BindingLevel BindingScope)

/-! ## Clause 6.12.1: general -/

/-- The requests a binding is later used for. -/
inductive BindingUse where
  | requestsOnResource
  | requestsFromContactedProducer
  | notifications
  | subscriptionOperations
  | callbackRequests
  | requestsOnContext
  deriving DecidableEq, Repr

/-- The message that may establish or update a binding. -/
inductive BindingMessage where
  | resourceResponse
  /-- A service request; its sender may also act as a producer later. -/
  | serviceRequest (senderCanProduce : Bool)
  | subscriptionRequest
  | notificationResponse
  | subscriptionResponse
  | notificationRequest
  /-- Request creating a callback (other than notification) resource. -/
  | callbackCreation
  | callbackResponse
  /-- Callback request from the producer updating the binding for the resource context. -/
  | producerCallbackRequest
  deriving DecidableEq, Repr

/-- Clause 6.12.1: what a binding carried by the message is used for, if the message may
establish or update one. -/
@[req "REQ-29500-6.12.1-005" "REQ-29500-6.12.1-009"]
def bindingUse : BindingMessage → Option BindingUse
  | .resourceResponse => some .requestsOnResource
  | .serviceRequest senderCanProduce =>
      if senderCanProduce then some .requestsFromContactedProducer else none
  | .subscriptionRequest | .notificationResponse => some .notifications
  | .subscriptionResponse | .notificationRequest => some .subscriptionOperations
  | .callbackCreation | .callbackResponse => some .callbackRequests
  | .producerCallbackRequest => some .requestsOnContext

/-- Clause 6.12.1: which headers a message may carry: Routing Binding only in requests,
Binding in requests and responses. -/
@[req "REQ-29500-6.12.1-010" "REQ-29500-6.12.1-015"]
def bindingHeadersAllowed (isRequest : Bool) (header : String) : Bool :=
  header == "3gpp-Sbi-Binding" || (isRequest && header == "3gpp-Sbi-Routing-Binding")

/-- Clause 6.12.1: the binding headers of a service request: one or more Binding Indications
and, possibly, a Routing Binding Indication to influence the routing of the request. -/
@[req "REQ-29500-6.12.1-011" "REQ-29500-6.12.1-014"]
def requestBindingHeaders (bindings : List BindingIndication)
    (routing : Option BindingIndication) : List (String × BindingIndication) :=
  bindings.map (("3gpp-Sbi-Binding", ·)) ++
    (routing.map (("3gpp-Sbi-Routing-Binding", ·))).toList

/-- Binding entity identifiers present in an indication. -/
def entityParams : List BindingParamName := [.nfinst, .nfset, .nfservinst, .nfserviceset]

/-- Clause 6.12.1: an indication has a level (by construction) and at least one entity
identifier. -/
@[req "REQ-29500-6.12.2-003" "REQ-29500-6.12.3-003" "REQ-29500-6.12.4-005"]
def hasBindingEntity (b : BindingIndication) : Bool :=
  entityParams.any b.hasParam

/-- Bindings held per resource or scope. -/
abbrev BindingStore := List (String × BindingIndication)

/-- Clause 6.12.1: a message without an indication leaves the stored one unchanged; a new
one replaces it. -/
@[req "REQ-29500-6.12.1-016"]
def updateBinding (store : BindingStore) (key : String) (received : Option BindingIndication) :
    BindingStore :=
  match received with
  | none => store
  | some b => (key, b) :: store.filter (·.1 != key)

theorem updateBinding_absent (s : BindingStore) (k : String) : updateBinding s k none = s := rfl

/-- Clause 6.12.1: on a peer change the old peer's indication is deleted and replaced by the
new one, if any. -/
@[req "REQ-29500-6.12.1-017" "REQ-29500-6.12.1-018"]
def changePeerBinding (store : BindingStore) (key : String) (new : Option BindingIndication) :
    BindingStore :=
  updateBinding (store.filter (·.1 != key)) key new

theorem changePeerBinding_drops (s : BindingStore) (k : String) :
    ∀ e ∈ changePeerBinding s k none, e.1 ≠ k := by
  intro e he
  simpa [changePeerBinding, updateBinding] using (List.mem_filter.mp he).2

/-- Clause 6.12.1: an SCP keeps the Routing Binding towards another SCP and removes it
towards the target NF. -/
@[req "REQ-29500-6.12.1-019" "REQ-29500-6.12.1-020"]
def forwardRoutingBinding {α : Type} (toNextScp : Bool) (routingBinding : Option α) : Option α :=
  if toNextScp then routingBinding else none

/-- Clause 6.12.1: the targets a request for a resource or session context may be sent to,
the one to use first at the head: the URI of `Location` or of the callback if available, and,
with a binding level above the service instance, the available alternative instances of the
preferred binding entity. -/
@[req "REQ-29500-6.12.1-022"]
def allowedFirstTargets (receivedUri : Option String) (level : Option BindingLevel)
    (alternativesInEntity : List String) : List String :=
  match receivedUri with
  | none => alternativesInEntity
  | some uri =>
      uri :: match level with
        | some .nfServiceSet | some .nfInstance | some .nfSet => alternativesInEntity
        | _ => []

/-- What is known about a candidate instance, relative to the bound one: the bound entity is
preferred, then the signalled backups and sets. -/
structure BindingCandidate where
  id : String
  inBackup : Bool := false
  sameServiceSet : Bool := false
  sameNfInstance : Bool := false
  inBackupAmf : Bool := false
  equivalentServiceSet : Bool := false
  sameNfSet : Bool := false
  reachable : Bool := true
  deriving DecidableEq, Repr

/-- Clause 6.12.1: the selection tiers in decreasing priority, each requiring the
corresponding identifier to have been signalled. -/
@[req "REQ-29500-6.12.1-027" "REQ-29500-6.12.1-028" "REQ-29500-6.12.1-029" "REQ-29500-6.12.1-030"]
def selectionTiers (b : BindingIndication) : List (BindingCandidate → Bool) :=
  let has := b.hasParam
  [ fun c => (has .backupnf || has .backupamfinst) && c.inBackup,
    fun c => has .nfserviceset && c.sameServiceSet,
    fun c => has .nfinst && c.sameNfInstance,
    fun c => has .nfserviceset && has .backupamfinst && c.inBackupAmf && c.equivalentServiceSet,
    fun c => has .backupamfinst && c.inBackupAmf,
    fun c => has .nfserviceset && has .nfset && c.sameNfSet && c.equivalentServiceSet,
    fun c => has .nfset && c.sameNfSet ]

/-- Whether the candidate belongs to the binding entity that corresponds to the binding level. -/
def inPreferredEntity (b : BindingIndication) (c : BindingCandidate) : Bool :=
  match b.bl with
  | .nfServiceInstance => b.params.contains (.nfservinst, c.id)
  | .nfServiceSet => b.hasParam .nfserviceset && c.sameServiceSet
  | .nfInstance => b.hasParam .nfinst && c.sameNfInstance
  | .nfSet => b.hasParam .nfset && c.sameNfSet

/-- Select a reachable candidate of the binding entity of the binding level; only when there is
none, the first reachable candidate of the highest priority fallback tier that has one. -/
@[req "REQ-29500-6.12.1-024" "REQ-29500-6.12.2-005" "REQ-29500-6.12.3-010"
  "REQ-29500-6.12.4-013"]
def selectBound (b : BindingIndication) (cands : List BindingCandidate) :
    Option BindingCandidate :=
  (cands.find? (fun c => c.reachable && inPreferredEntity b c)).or
    ((selectionTiers b).findSome? (fun tier => cands.find? (fun c => c.reachable && tier c)))

theorem selectBound_reachable (b : BindingIndication) (l : List BindingCandidate)
    (c : BindingCandidate) (h : selectBound b l = some c) : c ∈ l ∧ c.reachable = true := by
  unfold selectBound at h
  cases h0 : l.find? (fun c => c.reachable && inPreferredEntity b c) with
  | some s =>
    rw [h0, Option.some_or] at h
    cases h
    have h2 := List.find?_some h0
    simp only [Bool.and_eq_true] at h2
    exact ⟨List.mem_of_find?_eq_some h0, h2.1⟩
  | none =>
    rw [h0, Option.none_or] at h
    obtain ⟨tier, _, ht⟩ := List.exists_of_findSome?_eq_some h
    have h2 := List.find?_some ht
    simp only [Bool.and_eq_true] at h2
    exact ⟨List.mem_of_find?_eq_some ht, h2.1⟩

theorem find?_preferred_none (b : BindingIndication) (l : List BindingCandidate)
    (hp : ∀ c ∈ l, c.reachable = true → inPreferredEntity b c = false) :
    l.find? (fun c => c.reachable && inPreferredEntity b c) = none :=
  List.find?_eq_none.mpr (fun x hx => by
    cases hxr : x.reachable
    · simp
    · simp [hp x hx hxr])

/-- Clause 6.12.1: the binding entity of the binding level is selected whenever possible. -/
@[req "REQ-29500-6.12.1-023"]
theorem selectBound_preferred (b : BindingIndication) (l : List BindingCandidate)
    (h : ∃ c ∈ l, c.reachable = true ∧ inPreferredEntity b c = true) :
    ∃ s, selectBound b l = some s ∧ inPreferredEntity b s = true := by
  obtain ⟨c, hc, hr, hi⟩ := h
  have hf : (l.find? (fun c => c.reachable && inPreferredEntity b c)).isSome :=
    List.find?_isSome.mpr ⟨c, hc, by simp [hr, hi]⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hf
  have h2 := List.find?_some hs
  simp only [Bool.and_eq_true] at h2
  exact ⟨s, by simp [selectBound, hs], h2.2⟩

/-- Clause 6.12.1: when the preferred entity cannot be used, a reachable instance of the
signalled backup is selected first. -/
@[req "REQ-29500-6.12.1-025"]
theorem selectBound_backup (b : BindingIndication) (l : List BindingCandidate)
    (hp0 : ∀ c ∈ l, c.reachable = true → inPreferredEntity b c = false)
    (hb : b.hasParam .backupnf = true) (h : ∃ c ∈ l, c.reachable = true ∧ c.inBackup = true) :
    ∃ s, selectBound b l = some s ∧ s.inBackup = true := by
  obtain ⟨c, hc, hr, hi⟩ := h
  have hf : (l.find? (fun c => c.reachable &&
      ((b.hasParam .backupnf || b.hasParam .backupamfinst) && c.inBackup))).isSome :=
    List.find?_isSome.mpr ⟨c, hc, by simp [hr, hb, hi]⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hf
  have hp := List.find?_some hs
  simp only [Bool.and_eq_true] at hp
  exact ⟨s, by simp [selectBound, find?_preferred_none b l hp0, selectionTiers, hs], hp.2.2⟩

/-- Clause 6.12.1: when the preferred entity cannot be used and there is no reachable backup, a
reachable instance of the signalled NF service set is selected. -/
@[req "REQ-29500-6.12.1-026"]
theorem selectBound_serviceSet (b : BindingIndication) (l : List BindingCandidate)
    (hp0 : ∀ c ∈ l, c.reachable = true → inPreferredEntity b c = false)
    (hb : b.hasParam .nfserviceset = true)
    (hno : ∀ c ∈ l, c.reachable = true → c.inBackup = false)
    (h : ∃ c ∈ l, c.reachable = true ∧ c.sameServiceSet = true) :
    ∃ s, selectBound b l = some s ∧ s.sameServiceSet = true := by
  obtain ⟨c, hc, hr, hi⟩ := h
  have h1 : l.find? (fun c => c.reachable &&
      ((b.hasParam .backupnf || b.hasParam .backupamfinst) && c.inBackup)) = none :=
    List.find?_eq_none.mpr (fun x hx => by
      cases hxr : x.reachable
      · simp
      · simp [hno x hx hxr])
  have hf : (l.find? (fun c => c.reachable &&
      (b.hasParam .nfserviceset && c.sameServiceSet))).isSome :=
    List.find?_isSome.mpr ⟨c, hc, by simp [hr, hb, hi]⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hf
  have hp := List.find?_some hs
  simp only [Bool.and_eq_true] at hp
  exact ⟨s, by simp [selectBound, find?_preferred_none b l hp0, selectionTiers, h1, hs], hp.2.2⟩

/-- Clause 6.12.1: when the preferred entity cannot be used and no candidate of the backup, the NF
service set, the NF instance or the backup AMF is reachable, a reachable instance of the
signalled NF set is selected. -/
@[req "REQ-29500-6.12.1-031"]
theorem selectBound_nfSet (b : BindingIndication) (l : List BindingCandidate)
    (hp0 : ∀ c ∈ l, c.reachable = true → inPreferredEntity b c = false)
    (hb : b.hasParam .nfset = true)
    (hno : ∀ c ∈ l, c.reachable = true → c.inBackup = false ∧ c.sameServiceSet = false ∧
      c.sameNfInstance = false ∧ c.inBackupAmf = false)
    (h : ∃ c ∈ l, c.reachable = true ∧ c.sameNfSet = true) :
    ∃ s, selectBound b l = some s ∧ s.sameNfSet = true := by
  obtain ⟨c, hc, hr, hi⟩ := h
  have none_of : ∀ p : BindingCandidate → Bool,
      (∀ x ∈ l, x.reachable = true → p x = false) →
      l.find? (fun c => c.reachable && p c) = none := fun p hp =>
    List.find?_eq_none.mpr (fun x hx => by
      cases hxr : x.reachable
      · simp
      · simp [hp x hx hxr])
  have h1 := none_of (fun c => (b.hasParam .backupnf || b.hasParam .backupamfinst) && c.inBackup)
    (fun x hx hxr => by simp [(hno x hx hxr).1])
  have h2 := none_of (fun c => b.hasParam .nfserviceset && c.sameServiceSet)
    (fun x hx hxr => by simp [(hno x hx hxr).2.1])
  have h3 := none_of (fun c => b.hasParam .nfinst && c.sameNfInstance)
    (fun x hx hxr => by simp [(hno x hx hxr).2.2.1])
  have h4 := none_of (fun c => b.hasParam .nfserviceset && b.hasParam .backupamfinst &&
      c.inBackupAmf && c.equivalentServiceSet)
    (fun x hx hxr => by simp [(hno x hx hxr).2.2.2])
  have h5 := none_of (fun c => b.hasParam .backupamfinst && c.inBackupAmf)
    (fun x hx hxr => by simp [(hno x hx hxr).2.2.2])
  cases h6 : l.find? (fun c => c.reachable &&
      (b.hasParam .nfserviceset && b.hasParam .nfset && c.sameNfSet && c.equivalentServiceSet)) with
  | some s =>
    have hp := List.find?_some h6
    simp only [Bool.and_eq_true] at hp
    exact ⟨s, by simp [selectBound, find?_preferred_none b l hp0, selectionTiers,
      h1, h2, h3, h4, h5, h6], hp.2.1.2⟩
  | none =>
    have hf : (l.find? (fun c => c.reachable && (b.hasParam .nfset && c.sameNfSet))).isSome :=
      List.find?_isSome.mpr ⟨c, hc, by simp [hr, hb, hi]⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hf
    have hp := List.find?_some hs
    simp only [Bool.and_eq_true] at hp
    exact ⟨s, by simp [selectBound, find?_preferred_none b l hp0, selectionTiers,
      h1, h2, h3, h4, h5, h6, hs], hp.2.2⟩

/-- Clause 6.12.1: no binding for a resource only one instance can serve, unless the receiver
supports the no-redundancy indication. -/
@[req "REQ-29500-6.12.1-032"]
def mayUseBinding (contextShared receiverSupportsNoRedundancy : Bool) : Bool :=
  contextShared || receiverSupportsNoRedundancy

/-- Clause 6.12.1: without any indication a resource is bound to one instance, unless that
instance is in a set or its profile declares persistence. -/
@[req "REQ-29500-6.12.1-033"]
def exclusivelyBound (b : Option BindingIndication) (inSet persistence : Bool) : Bool :=
  b.isNone && !inSet && !persistence

/-- Clause 6.12.1: a producer with distinct instance groups (e.g. per slice) names the NF
service set. -/
@[req "REQ-29500-6.12.1-034"]
def differentiatedProducerOk (hasDistinctGroups : Bool) (b : BindingIndication) : Bool :=
  !hasDistinctGroups || b.hasParam .nfserviceset

/-- Clause 6.12.1: a binding shared by several contexts is flagged `group=true`, may carry a
group id, and a new group id accompanies an old one. -/
@[req "REQ-29500-6.12.1-036" "REQ-29500-6.12.1-039"]
def groupBindingOk (sharedContexts : Bool) (b : BindingIndication) : Bool :=
  (!sharedContexts || b.group == some true) &&
  (!b.hasGroupParam .oldgroupid || b.hasGroupParam .groupid)

def affectedContexts (b : BindingIndication) (contexts : List (String × String)) : List String :=
  (contexts.filter (fun c => b.groupParams.any (fun p => p.2 == c.2))).map (·.1)

/-! ## Clauses 6.12.2 to 6.12.5: establishment -/

/-- Clauses 6.12.2 to 6.12.4: content of a `3gpp-Sbi-Binding` header: level and entity
identifiers, with the scope (and service name) given by the situation. -/
@[req "REQ-29500-6.12.2-002" "REQ-29500-6.12.3-002"]
def makeBinding (bl : BindingLevel) (ids : List (BindingParamName × String))
    (scope : Option BindingScope) (serviceName : Option String) : BindingIndication :=
  { bl, params := ids ++ (scope.map (fun s => (.scope, s.print))).toList ++
      (serviceName.map (fun n => (.servname, n))).toList }

/-- Clause 6.12.2: the consumer stores the indication and returns it as Routing Binding, used
by it or the SCP to (re)select. -/
def routingBindingFor (store : BindingStore) (key : String) : Option BindingIndication :=
  (store.find? (·.1 == key)).map (·.2)

theorem routingBindingFor_update (s : BindingStore) (k : String) (b : BindingIndication) :
    routingBindingFor (updateBinding s k (some b)) k = some b := by
  simp [routingBindingFor, updateBinding]

/-- Clause 6.12.1: a request may bind, at the same time, notifications or callbacks and the
other services that its sender can provide later as a producer. -/
@[req "REQ-29500-6.12.1-012"]
def requestBindings
    (callback otherService : Option (BindingLevel × List (BindingParamName × String))) :
    List BindingIndication :=
  (callback.map fun (bl, ids) => makeBinding bl ids (some .callback) none).toList ++
    (otherService.map fun (bl, ids) => makeBinding bl ids (some .otherService) none).toList

/-- Clause 6.12.3: which consumer and producer pairs may bind "other-service" in a request. -/
@[req "REQ-29500-6.12.3-001"]
def otherServiceBindingPair : String → String → Bool
  | "AMF", p => ["SMF", "PCF", "SMSF", "I-SMF", "V-SMF"].contains p
  | "V-SMF", p | "I-SMF", p => p == "SMF"
  | "SMF", p => p == "NEF"
  | _, _ => false

/-- Clause 6.12.3: such a binding applies to the other service's contexts of the same PDU
session (SMF services) or the same UE (AMF services). -/
@[req "REQ-29500-6.12.3-004" "REQ-29500-6.12.3-005"]
def otherServiceBinding (ids : List (BindingParamName × String)) (bl : BindingLevel)
    (serviceName : Option String) : BindingIndication :=
  makeBinding bl ids (some .otherService) serviceName

/-- Correlation of an "other-service" request with the request that carried the binding. -/
inductive ContextKey where
  | pduSession (id : String)
  | ue (id : String)
  deriving DecidableEq, Repr

@[req "REQ-29500-6.12.3-007" "REQ-29500-6.12.3-008"]
def otherServiceKey (targetIsSmfService : Bool) (pduSession ue : String) : ContextKey :=
  if targetIsSmfService then .pduSession pduSession else .ue ue

/-- Clause 6.12.3: the producer keeps it and uses it, as does the SCP, when it later acts as
consumer. -/
def storeOtherService (store : List (ContextKey × BindingIndication)) (k : ContextKey)
    (b : BindingIndication) : List (ContextKey × BindingIndication) := (k, b) :: store

/-- Clause 6.12.4: scope of a subscription related binding: `subscription-events` for change
events, `callback` (or nothing) for notifications. -/
@[req "REQ-29500-6.12.4-006"]
def subscriptionScope (changeEvents : Bool) : Option BindingScope :=
  if changeEvents then some .subscriptionEvents else some .callback

@[req "REQ-29500-6.12.4-007"]
def appliesToNotifications (s : Option BindingScope) : Bool := s.isNone || s == some .callback

/-- Clause 6.12.4: a consumer's subscription binding: level and entities, scope, and
optionally service name and callback URI prefix. -/
@[req "REQ-29500-6.12.4-004" "REQ-29500-6.12.4-008" "REQ-29500-6.12.4-009"]
def subscriptionBinding (bl : BindingLevel) (ids : List (BindingParamName × String))
    (changeEvents : Bool) (serviceName uriPrefix : Option String) : BindingIndication :=
  { makeBinding bl ids (subscriptionScope changeEvents) serviceName with
    callbackUriPrefix := uriPrefix }

/-- Clause 6.12.4: the Routing Binding put on notifications: the stored one, or for default
notifications the one of the consumer's NF profile (fetched by producer or SCP). -/
@[req "REQ-29500-6.12.4-010" "REQ-29500-6.12.4-011"]
def notificationRoutingBinding (isDefault : Bool) (stored profile : Option BindingIndication) :
    Option BindingIndication :=
  if isDefault then profile else stored

/-- Where the alternative endpoint is looked up. -/
inductive LookupLevel where
  | nfService
  | nfProfile
  deriving DecidableEq, Repr

/-- Clause 6.12.4: when the notification endpoint of the subscription is not reachable, an
alternative is looked up at service level if the binding names a service or a service
entity, else at NF profile level; the URI is derived as in clauses 6.5.2.2 and 6.5.3.2. -/
@[req "REQ-29500-6.12.4-014"]
def lookupLevel (endpointReachable : Bool) (b : BindingIndication) : Option LookupLevel :=
  if endpointReachable then none
  else if b.hasParam .servname || b.hasParam .nfservinst || b.hasParam .nfserviceset then
    some .nfService
  else some .nfProfile

/-- Whether `path` is `prefix` or lies below it, segment wise. -/
def underPrefix (pre path : String) : Bool :=
  pre == path || (pre ++ "/").toList.isPrefixOf path.toList ||
  (pre.toList.getLast? == some '/' && pre.toList.isPrefixOf path.toList)

/-- The path of an absolute callback URI, without query and fragment. -/
def callbackPath (uri : String) : String :=
  let rest := match uri.splitOn "://" with
    | [_, r] => r.toList.dropWhile fun c => c != '/' && c != '?' && c != '#'
    | _ => uri.toList
  String.ofList (rest.takeWhile fun c => c != '?' && c != '#')

/-- Clause 6.5.3.3: a new producer may send its updated binding in notifications unless the
consumer restricted it with `3gpp-Sbi-Binding-Indication-Notify-Restricted`. The header without
parameter restricts every notification; `callback-root` (scheme, authority and prefix) is
compared with the callback URI and `callback-uri-prefix` with its path, and every parameter
present has to match. -/
@[req "REQ-29500-6.5.3.3-008"]
def mayNotifyBinding (received : Option BindingNotifyRestricted) (callback : String) : Bool :=
  match received with
  | none => true
  | some h =>
    !(h.callbackRoot.all (fun r => underPrefix r.print callback) &&
      h.callbackUriPrefix.all (fun p => underPrefix p (callbackPath callback)))

/-- Clause 6.12.4: updates of the binding in subscription modification or notification
response, and by the producer in responses; in notification requests only when not
restricted. -/
@[req "REQ-29500-6.12.4-017" "REQ-29500-6.12.4-019"]
def producerMayUpdateInNotification (restricted : Option BindingNotifyRestricted)
    (uri : String) : Bool :=
  mayNotifyBinding restricted uri

/-- Clause 6.12.4: a response binding for a request creating resource and subscription
applies to both. -/
@[req "REQ-29500-6.12.4-020"]
def bindResourceAndSubscription (store : BindingStore) (resource subscription : String)
    (b : BindingIndication) : BindingStore :=
  updateBinding (updateBinding store resource (some b)) subscription (some b)

/-- Clause 6.12.4: default subscription bindings live in the NF profile; a subscription
request may carry a Routing Binding for the SCP. -/
@[req "REQ-29500-6.12.4-022"]
def profileNeedsUpdate (registered current : Option BindingIndication) : Bool :=
  registered != current

/-- A source NF asks an intermediate NF to subscribe at a target NF. -/
structure OnBehalfSubscription where
  source : String
  intermediate : String
  target : String

/-- The source's binding with scope `callback` and every other parameter unchanged. -/
def asEventNotificationBinding (b : BindingIndication) : BindingIndication :=
  { b with params := b.params.filter (·.1 != .scope) ++ [(.scope, BindingScope.callback.print)] }

/-- Clause 6.12.4, case 1: a subscription at an AMF on behalf of another NF may carry two
bindings: change events towards the intermediate NF, then event notifications towards the
source NF, with the parameters of the source's own request. -/
@[req "REQ-29500-6.12.4-026" "REQ-29500-6.12.4-027" "REQ-29500-6.12.4-028" "REQ-29500-6.12.4-029"]
def onBehalfBindings (targetIsAmf : Bool) (intermediate : BindingLevel)
    (intermediateIds : List (BindingParamName × String))
    (fromSource : Option BindingIndication) : List BindingIndication :=
  if targetIsAmf then
    makeBinding intermediate intermediateIds (some .subscriptionEvents) none ::
      (fromSource.map asEventNotificationBinding).toList
  else []

/-- Clause 6.12.4: either may add the notification receiver `nr`; either may update its own
binding in notification responses. -/
@[req "REQ-29500-6.12.4-030" "REQ-29500-6.12.4-036"]
def withNotificationReceiver (uri : Option String) (b : BindingIndication) : BindingIndication :=
  { b with notifReceiver := uri }

/-- Clause 6.12.4: after an inter-AMF change of subscription id the consumer replaces the
source AMF's binding. -/
@[req "REQ-29500-6.12.4-033"]
def onAmfSubscriptionMoved := changePeerBinding

/-- Clause 6.12.4, case 2: towards a target other than an AMF (e.g. a UPF) the intermediate NF
forwards the source's event notification binding, if any, under the rules of case 1. -/
@[req "REQ-29500-6.12.4-034"]
def forwardSourceBinding (targetIsAmf : Bool) (fromSource : Option BindingIndication) :
    List BindingIndication :=
  if targetIsAmf then [] else (fromSource.map asEventNotificationBinding).toList

/-- Clause 6.12.5: callback resources: scope absent or `callback`, updatable in callback
responses; the producer behaves as for notifications. -/
@[req "REQ-29500-6.12.5-001" "REQ-29500-6.12.5-003"]
def callbackBindingOk (scope : Option BindingScope) : Bool := appliesToNotifications scope

end FiveGLean.TS29500
