/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Indirect
import FiveGLean.TS29501.MethodsMore

/-!
# TS 29.500: delegated discovery and selection through SCPs (clauses 6.10.3 to 6.10.7)

`3gpp-Sbi-Discovery-*` factors, SCP selection and reselection, default notifications,
producer identity headers, resolution of `Location`, feature requirements and callbacks.
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec
open ReqHeaders (ApiRoot)

/-! ## Clause 6.10.3.1, 6.10.3.2: discovery factors -/

/-- The discovery factors carried in `3gpp-Sbi-Discovery-*` headers. -/
structure DiscoveryFactors where
  targetNfType : Option String := none
  serviceNames : List String := []
  preferredApiMajor : Option Nat := none
  targetNfSet : Option String := none
  requiredFeatures : List Nat := []
  notificationType : Option String := none
  n1MsgClass : Option String := none
  n2InfoClass : Option String := none
  requesterPlmns : List PlmnId := []
  targetPlmns : List PlmnId := []
  /-- Factors the SCP does not know, by parameter name. -/
  others : List (String × String) := []
  deriving DecidableEq, Repr

/-- A request towards an SCP in delegated discovery. -/
structure DelegatedRequest where
  factors : DiscoveryFactors
  routingBinding : Option String := none
  selectionInfo : Option String := none
  nrfUris : List String := []
  requestedService : String := ""
  apiMajor : Nat := 1
  deriving DecidableEq, Repr

/-- Clause 6.10.3.2: a consumer configured for delegated discovery includes the factors for
discovery and authorization, at least the target NF type and service, with the requested
service listed first, with or without a routing binding. -/
@[req "REQ-29500-6.10.3.2-003" "REQ-29500-6.10.3.2-006" "REQ-29500-6.10.3.2-007"
  "REQ-29500-6.10.5.1-008"]
def consumerFactorsOk (r : DelegatedRequest) : Bool :=
  r.factors.targetNfType.isSome && r.factors.serviceNames.head? == some r.requestedService

/-- Clause 6.10.3.2: the NRF to use may be indicated in `3gpp-Sbi-Nrf-Uri`. -/
@[req "REQ-29500-6.10.3.2-014" "REQ-29500-6.10.5.1-014"]
def nrfToUse (header : List String) (configured : String) : String := header.head?.getD configured

/-- Whether a request on an existing context must carry discovery headers so that the SCP
can reselect. -/
@[req "REQ-29500-6.10.3.2-005"]
def needsDiscoveryForReselection (delegatesReselection hasRoutingBinding : Bool) : Bool :=
  delegatesReselection && !hasRoutingBinding

/-- Clause 6.10.3.2: a request targeting an existing resource context in the producer also
carries the discovery headers, so that the SCP can perform the service access authorization. -/
@[req "REQ-29500-6.10.3.2-008"]
def contextRequestOk (targetsExistingContext : Bool) (r : DelegatedRequest) : Bool :=
  !targetsExistingContext || consumerFactorsOk r

/-- Clause 6.10.3.2: a producer's notification may carry discovery headers without routing
binding; with or without it, at least the consumer's NF type is included when known. -/
@[req "REQ-29500-6.10.3.2-010"]
def notificationFactorsOk (f : DiscoveryFactors) (consumerTypeKnown : Bool) : Bool :=
  !consumerTypeKnown || f.targetNfType.isSome

/-- Which information the SCP selects with. -/
def selectionInputs (supportsSelectionInfo : Bool) (r : DelegatedRequest) :
    Option String × Option String × DiscoveryFactors :=
  (if supportsSelectionInfo then r.selectionInfo else none, r.routingBinding, r.factors)

/-- Clause 6.10.3.2: delegating further keeps all factors. -/
def delegateToNextScp (r : DelegatedRequest) : DelegatedRequest := r

/-- An NF producer profile as used by the SCP. -/
structure ProducerProfile where
  instanceId : String
  serviceInstanceId : String := ""
  nfType : String
  services : List String
  apiMajors : List Nat
  features : List Nat := []
  nfSet : Option String := none
  nfServiceSet : Option String := none
  nfGroup : Option String := none
  reachable : Bool := true
  deriving DecidableEq, Repr

/-- Clause 6.10.3.2: all discovery factors are taken into account. -/
def matchesFactors (f : DiscoveryFactors) (p : ProducerProfile) : Bool :=
  f.targetNfType.all (· == p.nfType) && f.serviceNames.head?.all p.services.contains &&
  f.targetNfSet.all (fun s => p.nfSet == some s) && f.requiredFeatures.all p.features.contains

/-- Clause 6.10.3.2: unsupported discovery headers go to the NRF query, unless operator
policy rejects them. -/
@[req "REQ-29500-6.10.3.2-015" "REQ-29500-6.10.3.2-016"]
def unsupportedFactors (rejectByPolicy : Bool) (f : DiscoveryFactors) :
    Except (Nat × String) (List (String × String)) :=
  if rejectByPolicy && !f.others.isEmpty then .error (400, "INVALID_DISCOVERY_PARAM")
  else .ok f.others

/-- Result of an SCP selection. -/
inductive ScpOutcome where
  | selected (p : ProducerProfile)
  | error (status : Nat) (cause : String) (supportedMajors : List Nat)
  deriving DecidableEq, Repr

/-- Clause 6.10.3.2: the major version of the request URI (equal to the preferred one when
present) must be supported; else 400 `INVALID_API`, optionally listing the known majors.
When a profile supports it but none is reachable, the error is 504
`TARGET_NF_NOT_REACHABLE`. -/
@[req "REQ-29500-6.10.3.2-017" "REQ-29500-6.10.3.2-019"]
def selectProducer (r : DelegatedRequest) (profiles : List ProducerProfile) : ScpOutcome :=
  let matching := profiles.filter (matchesFactors r.factors)
  let versioned := matching.filter (·.apiMajors.contains r.apiMajor)
  if versioned.isEmpty then
    .error 400 "INVALID_API" (matching.flatMap (·.apiMajors)).eraseDups
  else
    match versioned.find? (·.reachable) with
    | some p => .selected p
    | none => .error 504 "TARGET_NF_NOT_REACHABLE" []

theorem selectProducer_sound (r : DelegatedRequest) (l : List ProducerProfile)
    (p : ProducerProfile) (h : selectProducer r l = .selected p) :
    p ∈ l ∧ matchesFactors r.factors p = true ∧ r.apiMajor ∈ p.apiMajors := by
  unfold selectProducer at h
  simp only at h
  split at h
  · simp at h
  · split at h
    · rename_i q hq
      cases h
      have h1 := List.mem_filter.mp (List.mem_of_find?_eq_some hq)
      have h2 := List.mem_filter.mp h1.1
      exact ⟨h2.1, h2.2, by simpa using h1.2⟩
    · simp at h

/-- The preferred major version header agrees with the request URI. -/
def preferredVersionOk (r : DelegatedRequest) : Bool :=
  r.factors.preferredApiMajor.all (· == r.apiMajor)

/-! ## Clause 6.10.3.3, 6.10.5.2: default notification subscriptions -/

/-- A default notification subscription registered in the NRF. -/
structure DefaultSubscription where
  nfInstanceId : String
  nfType : String
  notificationType : String
  messageClass : Option String := none
  callbackUri : String
  deriving DecidableEq, Repr

/-- The notification request of a producer using a default subscription. -/
structure DefaultNotification where
  /-- `3gpp-Sbi-Callback`: service operation name and major version. -/
  callback : Option (String × Nat)
  factors : DiscoveryFactors
  targetUri : Option String := none
  routingBinding : Option String := none
  callbackUriPrefix : Option String := none
  deriving DecidableEq, Repr

/-- Clause 6.10.3.3: with delegated discovery: callback header, notification type, the N1 or
N2 class when applicable, the consumer NF type, and optional further factors. -/
@[req "REQ-29500-6.10.3.3-003"]
def delegatedDefaultNotificationOk (n : DefaultNotification) : Bool :=
  n.callback.isSome && n.factors.notificationType.isSome &&
  (n.factors.notificationType != some "N1_MESSAGE" || n.factors.n1MsgClass.isSome) &&
  (n.factors.notificationType != some "N2_INFORMATION" || n.factors.n2InfoClass.isSome) &&
  n.factors.targetNfType.isSome

/-- Clause 6.10.3.3: the SCP selects the endpoint from these headers. -/
@[req "REQ-29500-6.10.3.3-009"]
def selectEndpoint (n : DefaultNotification) (subs : List DefaultSubscription) :
    Option DefaultSubscription :=
  subs.find? (fun s =>
    n.factors.notificationType == some s.notificationType &&
    n.factors.targetNfType.all (· == s.nfType) &&
    (n.factors.n1MsgClass.orElse fun _ => n.factors.n2InfoClass).all
      (fun c => s.messageClass == some c))

/-- Clause 6.10.5.2: without delegated discovery the producer discovers the default
subscriptions itself and targets the endpoint. -/
@[req "REQ-29500-6.10.5.2-003"]
def discoveredEndpoints (notificationType : String) (subs : List DefaultSubscription) :
    List String :=
  (subs.filter (·.notificationType == notificationType)).map (·.callbackUri)

/-- Clause 6.10.5.2: callback header and target URI always. When the SCP does the
reselection, also the notification type and class, and the routing binding of the consumer's
NF profile (`binding`) if it has one, else the discovery factors to reselect a consumer and
the callback URI prefix if any. -/
@[req "REQ-29500-6.10.5.2-007"]
def indirectDefaultNotificationOk (scpReselects : Bool) (binding uriPrefix : Option String)
    (n : DefaultNotification) : Bool :=
  n.callback.isSome && n.targetUri.isSome &&
  (!scpReselects || n.factors.notificationType.isSome &&
    (n.factors.notificationType != some "N1_MESSAGE" || n.factors.n1MsgClass.isSome) &&
    (n.factors.notificationType != some "N2_INFORMATION" || n.factors.n2InfoClass.isSome) &&
    match binding with
    | some b => n.routingBinding == some b
    | none => n.factors.targetNfType.isSome && n.callbackUriPrefix == uriPrefix)

/-- Which basis a reselection of the consumer of a default notification uses. -/
inductive ReselectBasis where
  | bindingInformation
  | routingBinding
  | discoveryHeaders
  deriving DecidableEq, Repr

/-- Clause 6.10.5.2: what a reselection is based on. The producer may use the binding information of the default notification; the SCP uses the
routing binding if available, else the discovery and request info headers. -/
@[req "REQ-29500-6.10.5.2-012"]
def reselectionMayUse (byScp hasRoutingBinding : Bool) : ReselectBasis → Bool
  | .bindingInformation => !byScp
  | .routingBinding => byScp && hasRoutingBinding
  | .discoveryHeaders => byScp && !hasRoutingBinding

/-- Clause 6.10.5.2: the SCP locates the default subscription of the alternative consumer
with the notification type and class headers. -/
@[req "REQ-29500-6.10.5.2-015"]
def alternativeEndpoint (n : DefaultNotification) (failed : String)
    (subs : List DefaultSubscription) : Option DefaultSubscription :=
  selectEndpoint n (subs.filter (·.nfInstanceId != failed))

/-- Clause 6.10.5.2: after reselection, the producer or the SCP takes the endpoint from the
default subscription of this type and class registered by the alternative consumer. -/
@[req "REQ-29500-6.10.5.2-014"]
def fetchAlternativeEndpoint (alternative notificationType : String)
    (messageClass : Option String) (subs : List DefaultSubscription) : Option String :=
  (subs.find? (fun s => s.nfInstanceId == alternative &&
    s.notificationType == notificationType &&
    messageClass.all (fun c => s.messageClass == some c))).map (·.callbackUri)

/-! ## Clauses 6.10.3.4, 6.10.3.5: identity headers in responses -/

/-- A response relayed by an SCP. -/
structure RelayedResponse where
  status : Nat
  producerId : Option String := none
  targetNfGroupId : Option String := none
  alternateChfId : Option String := none
  location : Option String := none
  targetApiRoot : Option ApiRoot := none
  /-- `3gpp-Sbi-Response-Info` `context-transferred=true`. -/
  contextTransferred : Bool := false
  deriving DecidableEq, Repr

/-- Clause 6.10.3.4: content of `3gpp-Sbi-Producer-Id`: the instance, service instance and
sets. -/
@[req "REQ-29500-6.10.3.4-003"]
def producerIdValue (p : ProducerProfile) : String :=
  "nfinst=" ++ p.instanceId ++
  (if p.serviceInstanceId.isEmpty then "" else "; nfservinst=" ++ p.serviceInstanceId) ++
  (p.nfSet.map ("; nfset=" ++ ·)).getD "" ++
  (p.nfServiceSet.map ("; nfserviceset=" ++ ·)).getD ""

/-- Clauses 6.10.3.4, 6.10.5.1: after (re)selecting, the SCP adds the producer (and, with
delegated discovery, the group) on success or transferred context; headers already present
pass unmodified. -/
@[req "REQ-29500-6.10.3.4-002" "REQ-29500-6.10.3.4-004" "REQ-29500-6.10.3.4-006"]
def addProducerHeaders (delegated : Bool) (p : ProducerProfile) (r : RelayedResponse) :
    RelayedResponse :=
  if (200 ≤ r.status ∧ r.status < 300) ∨ r.contextTransferred then
    { r with
      producerId := r.producerId.orElse fun _ => some (producerIdValue p),
      targetNfGroupId := r.targetNfGroupId.orElse fun _ =>
        if delegated then p.nfGroup else none }
  else r

theorem addProducerHeaders_keeps (d : Bool) (p : ProducerProfile) (r : RelayedResponse)
    (v : String) (h : r.producerId = some v) : (addProducerHeaders d p r).producerId = some v := by
  unfold addProducerHeaders; split <;> simp [h]

/-- Clause 6.10.3.4: with `no-retries` and a single attempt answered by a 4xx or 5xx, the
response names the producer the SCP selected, unless it already names one. -/
@[req "REQ-29500-6.10.3.4-005"]
def noRetryFailure (noRetries : Bool) (p : ProducerProfile) (r : RelayedResponse) :
    RelayedResponse :=
  if noRetries ∧ 400 ≤ r.status then
    { r with producerId := r.producerId.orElse fun _ => some (producerIdValue p) }
  else r

/-- Clause 6.10.3.5: a CHF, or the SCP that selected it, may name the alternate CHF; an
existing header is forwarded unmodified. -/
@[req "REQ-29500-6.10.3.5-003"]
def addAlternateChf (alternate : Option String) (r : RelayedResponse) : RelayedResponse :=
  { r with alternateChfId := r.alternateChfId.orElse fun _ => alternate }

/-- Clause 6.10.3.5: an SCP that selected a CHF instance may name the other instance of the
primary and secondary pair. -/
@[req "REQ-29500-6.10.3.5-002"]
def scpAlternateChf (names : Bool) (primary secondary selected : String)
    (r : RelayedResponse) : RelayedResponse :=
  addAlternateChf
    (if !names then none
     else if selected = primary then some secondary
     else if selected = secondary then some primary
     else none) r

/-! ## Clause 6.10.4: apiRoot of resource URIs -/

/-- Clause 6.10.4: the SCP may (re)select, so a client accepts a resource URI whose apiRoot
differs from the request URI's. -/
def acceptResourceRoot (_requestRoot returned : ApiRoot) : ApiRoot := returned

/-- Remove the `.` and `..` segments of a path (RFC 3986 clause 5.2.4). `acc` holds the
segments already kept, last first. -/
def dropDotSegments : List String → List String → List String
  | acc, [] => acc.reverse
  | acc, "." :: rest =>
    if rest.isEmpty then ("" :: acc).reverse else dropDotSegments acc rest
  | acc, ".." :: rest =>
    let up := if acc.length ≤ 1 then acc else acc.tail
    if rest.isEmpty then ("" :: up).reverse else dropDotSegments up rest
  | acc, seg :: rest => dropDotSegments (seg :: acc) rest

/-- A URI with the dot segments of its path removed. -/
def normalizeUriPath (uri : String) : String :=
  match uri.splitOn "://" with
  | [scheme, rest] =>
    let chars := rest.toList
    let auth := chars.takeWhile fun c => c != '/' && c != '?' && c != '#'
    let after := chars.drop auth.length
    let path := after.takeWhile fun c => c != '?' && c != '#'
    let tail := after.drop path.length
    scheme ++ "://" ++ String.ofList auth ++
      "/".intercalate (dropDotSegments [] ((String.ofList path).splitOn "/")) ++
      String.ofList tail
  | _ => uri

/-- Clause 6.10.4: an SCP that changed the target URI resolves the `Location` of a created
resource against the URI it sent to the producer (RFC 3986) and returns an absolute URI. -/
@[req "REQ-29500-6.10.4-003"]
def resolveLocation (changed : Bool) (sentUri location : String) : String :=
  if changed then
    normalizeUriPath (FiveGLean.TS29501.resolveLocation sentUri location)
  else location

/-- Clause 6.10.4: without `Location`, a changed target is told in
`3gpp-Sbi-Target-apiRoot` on success or transferred context. -/
@[req "REQ-29500-6.10.4-004"]
def announceTarget (changed : Bool) (target : ApiRoot) (r : RelayedResponse) : RelayedResponse :=
  if changed && r.location.isNone &&
      (decide (200 ≤ r.status ∧ r.status < 300) || r.contextTransferred) then
    { r with targetApiRoot := some target }
  else r

/-! ## Clause 6.10.5.1: indirect communication without delegated discovery -/

/-- What the consumer selected. -/
inductive ConsumerSelection where
  | instance (apiRoot : ApiRoot) (setId : Option String)
  | nfSet (setId : String)
  deriving DecidableEq, Repr

/-- Clause 6.10.5.1: who selects and what the request to the SCP carries: the target header
for a selected instance, with the identity of its set if the consumer selected one; else the
set with type and service (first). -/
@[req "REQ-29500-6.10.5.1-001" "REQ-29500-6.10.5.1-002" "REQ-29500-6.10.5.1-003"]
def withoutDelegationRequest (s : ConsumerSelection) (nfType service : String) :
    Option ApiRoot × DiscoveryFactors :=
  match s with
  | .instance r set => (some r, { targetNfSet := set })
  | .nfSet i => (none, { targetNfType := some nfType, serviceNames := [service],
                         targetNfSet := some i })

/-- Clause 6.10.5.1: with a set only, type, service and S-NSSAI should be sent; the NRF may
be named; the requested service is first. -/
theorem withoutDelegation_set_factors (i t s : String) :
    let q := (withoutDelegationRequest (.nfSet i) t s).2
    q.targetNfType = some t ∧ q.serviceNames.head? = some s := ⟨rfl, rfl⟩

/-- Discovery headers an SCP must support without delegated discovery. -/
def mandatoryScpDiscoveryHeaders : List String :=
  ["target-nf-set-id", "target-nf-service-set-id", "amf-region-id", "amf-set-id",
   "target-nf-type", "service-names", "snssais", "target-plmn-list", "requester-plmn-list",
   "target-nf-instance-id"]

/-- Clause 6.10.5.1: without a usable selected instance, the SCP selects within the set,
using the NRF given in the request. -/
@[req "REQ-29500-6.10.5.1-016"]
def routeWithoutDelegation (selected : Option ApiRoot) (mustReselect : Bool)
    (fromSet : Option ApiRoot) : Option ApiRoot :=
  match selected with
  | some r => if mustReselect then fromSet else some r
  | none => fromSet

/-- Clause 6.10.5.1: an SCP that reselected reports the producer. -/
@[req "REQ-29500-6.10.5.1-015"]
def reportReselection (reselected : Bool) (p : ProducerProfile) (r : RelayedResponse) :
    RelayedResponse :=
  if reselected then addProducerHeaders false p r else r

/-! ## Clauses 6.10.6, 6.10.7: features and callbacks -/

/-- Clause 6.10.6: creation requests needing features carry them in
`3gpp-Sbi-Discovery-required-features` (on top of clause 6.6.2); if no producer supports
them the SCP answers 400 `NF_DISCOVERY_FAILURE`, optionally with `noProfileMatchInfo`. -/
@[req "REQ-29500-6.10.6-003"]
def selectWithFeatures (r : DelegatedRequest) (profiles : List ProducerProfile) : ScpOutcome :=
  if (profiles.filter (matchesFactors r.factors)).isEmpty then
    .error 400 "NF_DISCOVERY_FAILURE" []
  else selectProducer r profiles

/-- The service operation and major version in `3gpp-Sbi-Callback`, omitted when 1. -/
def callbackHeader (operation : String) (major : Nat) : String :=
  if major ≤ 1 then operation else operation ++ "; apiversion=" ++ toString major

/-- Clause 6.10.7: a notification or callback request sent with indirect communication carries the
callback header with the service operation name, and the API major version above 1. -/
@[req "REQ-29500-6.10.7-001"]
def indirectCallbackOk (operation : String) (major : Nat) (headers : List (String × String)) :
    Bool :=
  headers.any fun h =>
    h.1.toLower == "3gpp-sbi-callback" && h.2 == callbackHeader operation major

/-- Clause 6.10.7: the header is how an SCP recognizes a notification or callback. -/
@[req "REQ-29500-6.10.7-002"]
def isNotification (callback : Option String) : Bool := callback.isSome

/-- Clause 6.10.7: the producer passes on the consumer's NRF URIs when the SCP reselects, and
the callback prefix when binding is not supported. -/
@[req "REQ-29500-6.10.7-003" "REQ-29500-6.10.7-004"]
def notificationExtras (scpReselects bindingSupported : Bool) (nrfCallback : List String)
    (callbackPrefix : Option String) : List String × Option String :=
  (if scpReselects then nrfCallback else [], if bindingSupported then none else callbackPrefix)

end FiveGLean.TS29500
