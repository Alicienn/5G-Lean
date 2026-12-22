/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: NF discovery, delegated discovery, indirect communication and
binding (clause 4.17)
-/

namespace FiveGLean.TS23502.NfDiscovery

open FiveGLean.Spec

/-- NF types relevant to subscriber based discovery. -/
inductive NfType where
  | udm
  | udr
  | ausf
  | chf
  | amf
  | other
  deriving DecidableEq, Repr

/-- An NF instance registered at an NRF. -/
structure NfProfile where
  id : Nat
  nfType : NfType
  supiRange : Option (Nat × Nat) := none
  location : Nat := 0
  snssais : List Nat := []
  chfPair : Option Nat := none
  deriving DecidableEq, Repr

/-- Query parameters of a discovery request. -/
structure Query where
  target : NfType
  supi : Option Nat := none
  snssai : Option Nat := none
  preferredLocation : Option Nat := none
  deriving DecidableEq, Repr

/-- Whether an instance serves the SUPI of the query (no range means all). -/
def serves (p : NfProfile) (supi : Option Nat) : Bool :=
  match supi, p.supiRange with
  | some s, some (lo, hi) => decide (lo ≤ s) && decide (s ≤ hi)
  | _, _ => true

/-- Instances of the target type that match the optional SUPI and S-NSSAI; a UDR,
UDM or AUSF must match an input SUPI, otherwise all applicable ones are
returned. -/
@[req "REQ-23502-4.17.4-001" "REQ-23502-4.17.4-002" "REQ-23502-4.17.4-006"
  "REQ-23502-4.17.4-007"]
def candidates (registry : List NfProfile) (q : Query) : List NfProfile :=
  registry.filter fun p =>
    p.nfType == q.target && serves p q.supi &&
    (match q.snssai with
     | some s => p.snssais.isEmpty || p.snssais.contains s
     | none => true)

/-- A preferred location orders the results but never restricts them. -/
@[req "REQ-23502-4.17.4-003" "REQ-23502-4.17.4-005"]
def discover (registry : List NfProfile) (q : Query) : List NfProfile :=
  match q.preferredLocation with
  | none => candidates registry q
  | some l =>
      let c := candidates registry q
      c.filter (·.location == l) ++ c.filter (·.location != l)

/-- The preferred location never removes a candidate. -/
theorem discover_complete (registry : List NfProfile) (q : Query) (p : NfProfile) :
    p ∈ discover registry q ↔ p ∈ candidates registry q := by
  unfold discover
  split
  · rfl
  · rename_i l _
    simp only [List.mem_append, List.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_cases hl : p.location = l
      · exact Or.inl ⟨h, by simp [hl]⟩
      · exact Or.inr ⟨h, by simp [hl]⟩

/-- CHF instances are returned with their secondary pair, filtered by SUPI when
the request has one. -/
@[req "REQ-23502-4.17.4-008" "REQ-23502-4.17.4-009" "REQ-23502-4.17.4-010"]
def chfAnswer (registry : List NfProfile) (supi : Option Nat) : List (Nat × Option Nat) :=
  (candidates registry { target := .chf, supi }).map fun p => (p.id, p.chfPair)

/-- A request across PLMNs: the NRF of the serving PLMN forwards it to the home
NRF without replacing the identity of the requester. -/
structure DiscoveryRequest where
  requester : Nat
  query : Query
  deriving DecidableEq, Repr

/-- Forwarding by the NRF of the serving PLMN. -/
@[req "REQ-23502-4.17.4-004" "REQ-23502-4.17.5-001" "REQ-23502-4.17.5-002"
  "REQ-23502-4.17.8-001"]
def forward (_vNrf : Nat) (r : DiscoveryRequest) : DiscoveryRequest := r

/-- The requester identity is preserved. -/
theorem forward_keeps_requester (n : Nat) (r : DiscoveryRequest) :
    (forward n r).requester = r.requester := rfl

/-- The home NRF may query another NRF when it has no match itself, using a
configured or discovered endpoint. -/
@[req "REQ-23502-4.17.5-003" "REQ-23502-4.17.5-004"]
def hNrfAnswer (own other : List NfProfile) (q : Query) : List NfProfile :=
  let local_ := discover own q
  if local_.isEmpty then discover other q else local_

/-- Removal of profiles under NRF management policy, and UPF registration. -/
@[req "REQ-23502-4.17.3-001" "REQ-23502-4.17.6.1-002" "REQ-23502-4.17.6.1-003"]
def purge (stale : NfProfile → Bool) (registry : List NfProfile) : List NfProfile :=
  registry.filter fun p => !stale p

/-- UPF selection may follow node level N4 exchanges of features and
capabilities. -/
@[req "REQ-23502-4.17.6.1-001"]
def selectionNeedsNodeSetup (associated : Bool) : Bool := !associated

/-- Load and signalling storm information the SCP gets from the NWDAF. -/
structure Target where
  id : Nat
  stormRisk : Bool := false
  overloaded : Bool := false
  deriving DecidableEq, Repr

/-- The SCP may discover at the NRF or use what it learned earlier, subscribe to
analytics beforehand, and take them into account in selecting. -/
@[req "REQ-23502-4.17.9-001" "REQ-23502-4.17.9-002" "REQ-23502-4.17.9-003"
  "REQ-23502-4.17.9-004"]
def cachedOrFetch (cache : Option (List Target)) (fetch : List Target) : List Target :=
  cache.getD fetch

/-- A producer at risk of a signalling storm is rejected with an error so that the
consumer can mitigate. -/
@[req "REQ-23502-4.17.9-005" "REQ-23502-4.17.9-006" "REQ-23502-4.17.9-007"
  "REQ-23502-4.17.9-008"]
def scpSelect (ts : List Target) : Except String Target :=
  match ts.find? (fun t => !t.stormRisk && !t.overloaded) with
  | some t => .ok t
  | none => .error "no producer without signalling storm risk"

/-- A selected producer carries no storm risk. -/
theorem scpSelect_safe (ts : List Target) (t : Target) (h : scpSelect ts = .ok t) :
    t.stormRisk = false := by
  unfold scpSelect at h
  split at h
  · rename_i x hx
    cases h
    have := List.find?_some hx
    simp at this
    exact this.1
  · cases h

/-- A producer may answer with updated resource information. -/
@[req "REQ-23502-4.17.9-009"]
def updatedResource (stored response : Nat) : Nat := if response == 0 then stored else response

/-- Features the SCP indicates for delegated discovery across PLMNs. -/
structure ScpFeatures where
  modelC : Bool
  modelD : Bool
  deriving DecidableEq, Repr

/-- Where the delegated discovery request is sent. -/
inductive Route where
  | remoteNrf
  | remoteScp (address : Nat)
  | cached
  deriving DecidableEq, Repr

/-- The SCP may address the remote NRF directly, the NRF may cache answers, and
with policy it directs the SCP to an SCP of the other PLMN. -/
@[req "REQ-23502-4.17.10-001" "REQ-23502-4.17.10-002" "REQ-23502-4.17.10-003"
  "REQ-23502-4.17.10-004"]
def delegatedRoute (cacheHit modelD policyRemote : Bool) (scpAddress : Nat) : Route :=
  if cacheHit then .cached
  else if modelD && policyRemote then .remoteScp scpAddress
  else .remoteNrf

/-- The NRF may return the configured SCP address, the SCP may cache it and, if
binding allows, reselect; with model D and no instance yet selected, the remote
SCP selects an instance or a set. -/
@[req "REQ-23502-4.17.10-005" "REQ-23502-4.17.10-006" "REQ-23502-4.17.10-007"
  "REQ-23502-4.17.10-009"]
def reselect (bindingAllows : Bool) (current alternative : Nat) : Nat :=
  if bindingAllows then alternative else current

/-- A model D request without a selected instance makes the target SCP select. -/
@[req "REQ-23502-4.17.10-008"]
def targetSelects (modelD selected : Bool) : Bool := modelD && !selected

/-- Binding Indication levels. -/
inductive BindingLevel where
  | instanceId (serviceInstance : Nat)
  | serviceSet (set : Nat)
  | nfInstance (nf : Nat)
  | nfSet (set : Nat)
  deriving DecidableEq, Repr

/-- Applicability of a binding indication. -/
inductive Applicability where
  | thisService
  | otherService (name : String)
  | subscriptionEvents
  deriving DecidableEq, Repr

/-- A binding indication. -/
structure Binding where
  level : BindingLevel
  applicability : Applicability
  deriving DecidableEq, Repr

/-- A service request towards the address learned from a previous reply, with the
routing binding indication equal to the received one, through the SCP or
directly. -/
@[req "REQ-23502-4.17.11-001" "REQ-23502-4.17.11-002" "REQ-23502-4.17.12.1-001"
  "REQ-23502-4.17.12.2-003"]
def serviceRequest (endpoint : Nat) (binding : Option Binding) (viaScp : Bool) :
    Nat × Option Binding × Bool := (endpoint, binding, viaScp)

/-- A producer may return or update a binding indication. -/
@[req "REQ-23502-4.17.12.2-001" "REQ-23502-4.17.12.2-002" "REQ-23502-4.17.12.2-004"]
def consumerBinding (stored response : Option Binding) : Option Binding :=
  response <|> stored

/-- A consumer that may later be a producer includes a binding with applicability
"other service" and the service name, and the peer then needs to discover the
endpoint itself only without delegated discovery. -/
@[req "REQ-23502-4.17.12.3-001" "REQ-23502-4.17.12.3-002" "REQ-23502-4.17.12.3-003"]
def bindingInRequest (laterProducer : Bool) (level : BindingLevel) (service : String) :
    Option Binding :=
  if laterProducer then some ⟨level, .otherService service⟩ else none

/-- A subscription and its bindings. -/
structure Subscription where
  notificationBinding : Option Binding
  resourceBinding : Option Binding := none
  correlationId : Nat
  target : Nat
  deriving DecidableEq, Repr

/-- The consumer's binding is carried by the subscription request and returned to
it in notifications; binding for the subscription resource is given by the
response. -/
@[req "REQ-23502-4.17.12.4-001" "REQ-23502-4.17.12.4-002" "REQ-23502-4.17.12.4-005"
  "REQ-23502-4.17.12.4-009"]
def subscribe (level : BindingLevel) (corr target : Nat) (producer : Option BindingLevel) :
    Subscription :=
  { notificationBinding := some ⟨level, .subscriptionEvents⟩,
    resourceBinding := producer.map fun l => ⟨l, .subscriptionEvents⟩,
    correlationId := corr, target }

/-- A new subscription or a notification acknowledgement may update the binding,
correlation id and address; the producer may update the resource binding. -/
@[req "REQ-23502-4.17.12.4-003" "REQ-23502-4.17.12.4-004" "REQ-23502-4.17.12.4-006"]
def updateSubscription (s : Subscription) (n r : Option Binding) (corr target : Option Nat) :
    Subscription :=
  { notificationBinding := n <|> s.notificationBinding,
    resourceBinding := r <|> s.resourceBinding,
    correlationId := corr.getD s.correlationId,
    target := target.getD s.target }

/-- One network function may subscribe on behalf of another. -/
@[req "REQ-23502-4.17.12.4-007" "REQ-23502-4.17.12.4-008"]
def onBehalf (requester beneficiary : Nat) : Nat × Nat := (requester, beneficiary)

end FiveGLean.TS23502.NfDiscovery
