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
@[req "REQ-23502-4.17.4-006" "REQ-23502-4.17.4-007"]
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

/-- Optional parameters of a discovery request. -/
structure DiscoveryOptions where
  producerNfSet : Option Nat := none
  nfServiceSet : Option Nat := none
  supi : Option Nat := none
  dataSetIds : List Nat := []
  externalGroupId : Option Nat := none
  routingIndicator : Option Nat := none
  homeNetworkKeyId : Option Nat := none
  snssai : Option Nat := none
  nsiId : Option Nat := none
  serviceParameters : List Nat := []
  amfRegionId : Option Nat := none
  amfSetId : Option Nat := none
  tai : Option Nat := none
  deriving DecidableEq, Repr

/-- The parameters a consumer includes for a target NF type: External Group ID
for UDM and UDR only, Routing Indicator and Home Network Public Key identifier
for UDM and AUSF only, and AMF Region ID, AMF Set ID and TAI for AMF only. -/
@[req "REQ-23502-4.17.4-001" "REQ-23502-4.17.4-002"]
def discoveryOptions (target : NfType) (p : DiscoveryOptions) : DiscoveryOptions :=
  { p with
    externalGroupId := if target = .udm ∨ target = .udr then p.externalGroupId else none,
    routingIndicator := if target = .udm ∨ target = .ausf then p.routingIndicator else none,
    homeNetworkKeyId := if target = .udm ∨ target = .ausf then p.homeNetworkKeyId else none,
    amfRegionId := if target = .amf then p.amfRegionId else none,
    amfSetId := if target = .amf then p.amfSetId else none,
    tai := if target = .amf then p.tai else none }

/-- A CHF instance of the registry. -/
structure ChfProfile where
  id : Nat
  supis : List Nat
  gpsis : List Nat
  groupId : Option Nat
  plmns : List Nat
  secondary : Option Nat := none
  deriving DecidableEq, Repr

/-- Query parameters towards a CHF. -/
structure ChfQuery where
  supi : Option Nat := none
  gpsi : Option Nat := none
  groupId : Option Nat := none
  plmn : Option Nat := none
  deriving DecidableEq, Repr

/-- The NRF returns the CHF instances matching every query parameter given; with
none, all of them, with the SUPIs, GPSIs, PLMN IDs and group ID they serve. -/
@[req "REQ-23502-4.17.4-008" "REQ-23502-4.17.4-010"]
def chfDiscovery (registry : List ChfProfile) (q : ChfQuery) : List ChfProfile :=
  registry.filter fun c =>
    q.supi.all c.supis.contains && q.gpsi.all c.gpsis.contains &&
    q.groupId.all (fun g => c.groupId == some g) && q.plmn.all c.plmns.contains

/-- CHF instances are returned with their secondary pair, filtered by SUPI when
the request has one. -/
@[req "REQ-23502-4.17.4-009"]
def chfAnswer (registry : List NfProfile) (supi : Option Nat) : List (Nat × Option Nat) :=
  (candidates registry { target := .chf, supi }).map fun p => (p.id, p.chfPair)

/-- A message of one NRF to another on behalf of a consumer. -/
structure NrfMessage where
  operation : String
  requester : Nat
  sender : Nat
  query : Query
  deriving DecidableEq, Repr

/-- The NRF of the serving PLMN sends the discovery or status subscribe request
to the home NRF without replacing the identity of the requester. -/
@[req "REQ-23502-4.17.5-002" "REQ-23502-4.17.8-001"]
def forwardToHomeNrf (vNrf : Nat) (r : NrfMessage) : NrfMessage := { r with sender := vNrf }

/-- The requester identity is preserved. -/
theorem forwardToHomeNrf_requester (n : Nat) (r : NrfMessage) :
    (forwardToHomeNrf n r).requester = r.requester := rfl

/-- Discovery request towards the home PLMN. -/
structure CrossPlmnRequest where
  serviceName : String
  nfType : NfType
  homePlmn : Nat
  servingPlmn : Nat
  consumerType : NfType
  options : DiscoveryOptions
  deriving DecidableEq, Repr

/-- The request of the consumer may also carry the optional parameters. -/
@[req "REQ-23502-4.17.5-001"]
def crossPlmnRequest (serviceName : String) (nfType consumerType : NfType)
    (homePlmn servingPlmn : Nat) (options : DiscoveryOptions) : CrossPlmnRequest :=
  { serviceName, nfType, homePlmn, servingPlmn, consumerType,
    options := discoveryOptions nfType options }

/-- When the NF instances reside in a target PLMN, the NRF of the home PLMN may
further query an NRF of that PLMN. -/
@[req "REQ-23502-4.17.4-004"]
def targetPlmnNrfQuery (homePlmn instancesPlmn : Nat) (query : Bool)
    (nrfOf : Nat → Option Nat) : Option Nat :=
  if instancesPlmn != homePlmn && query then nrfOf instancesPlmn else none

/-- The NRF of the home PLMN may further query another NRF (local, or of a target
PLMN), chosen from the input it received. -/
@[req "REQ-23502-4.17.5-003"]
def furtherNrfQuery (query : Bool) (nrfFor : Query → Option Nat) (received : Query) :
    Option Nat :=
  if query then nrfFor received else none

/-- The discovery endpoint of that NRF is configured, or discovered from the input
information. -/
@[req "REQ-23502-4.17.5-004"]
def nrfEndpoint (configured : Option Nat) (discover : Query → Option Nat) (input : Query) :
    Option Nat :=
  match configured with
  | some e => some e
  | none => discover input

/-- The NRF may remove NF profiles according to its management policy. -/
@[req "REQ-23502-4.17.3-001"]
def purge (stale : NfProfile → Bool) (registry : List NfProfile) : List NfProfile :=
  registry.filter fun p => !stale p

/-- UPF Provisioning Information held by the NRF. -/
structure UpfProvisioningInfo where
  slices : List (Nat × Nat)
  smfArea : Option Nat
  atsssFunctions : List Nat
  deriving DecidableEq, Repr

/-- A UPF may register in the NRF. -/
@[req "REQ-23502-4.17.6.1-002"]
def upfRegister (register : Bool) (upf : Nat) (registry : List (Nat × Option UpfProvisioningInfo)) :
    List (Nat × Option UpfProvisioningInfo) :=
  if register then (upf, none) :: registry else registry

/-- A registered UPF may be associated with UPF Provisioning Information. -/
@[req "REQ-23502-4.17.6.1-003"]
def upfAssociate (registry : List (Nat × Option UpfProvisioningInfo)) (upf : Nat)
    (info : UpfProvisioningInfo) : List (Nat × Option UpfProvisioningInfo) :=
  registry.map fun e => if e.1 = upf then (e.1, some info) else e

/-- Steps around UPF selection. -/
inductive UpfStep where
  | nrfProvisioning
  | n4NodeLevel
  | selectUpf
  deriving DecidableEq, Repr

/-- The optional provisioning step comes before UPF selection and may be followed
by the N4 node level procedures. -/
@[req "REQ-23502-4.17.6.1-001"]
def upfSelectionSteps (provision n4NodeLevel : Bool) : List UpfStep :=
  (if provision then
     .nrfProvisioning :: (if n4NodeLevel then [.n4NodeLevel] else [])
   else []) ++ [.selectUpf]

/-- A request sent to an SCP. -/
structure DelegatedRequest where
  discovery : Option Query
  body : List UInt8
  deriving DecidableEq, Repr

/-- The request may carry the discovery and selection parameters beside the body. -/
@[req "REQ-23502-4.17.9-001"]
def delegatedRequest (withParameters : Bool) (q : Query) (body : List UInt8) :
    DelegatedRequest :=
  { discovery := if withParameters then some q else none, body }

/-- The SCP discovers at the NRF, or may use what it collected from earlier
interactions with an NRF. -/
@[req "REQ-23502-4.17.9-002"]
def scpDiscovery (useCollected : Bool) (collected registry : List NfProfile) (q : Query) :
    List NfProfile :=
  if useCollected then candidates collected q else candidates registry q

/-- The SCP may subscribe at the NWDAF for analytics on abnormal network
behaviour and signalling storms. -/
@[req "REQ-23502-4.17.9-003"]
def scpAnalyticsSubscription (subscribe : Bool) : Option (String × String) :=
  if subscribe then some ("NWDAF", "abnormal network behaviour / signalling storm") else none

/-- The SCP may cache what it receives, also before the request that needs it. -/
@[req "REQ-23502-4.17.9-004" "REQ-23502-4.17.10-006"]
def mayCache {α : Type} (store : Bool) (cache : Option α) (received : α) : Option α :=
  if store then some received else cache

/-- A producer the SCP may target. -/
structure Target where
  id : Nat
  nfSet : Nat
  stormRisk : Bool := false
  deriving DecidableEq, Repr

/-- The SCP selects a producer and may take the NWDAF analytics into account. -/
@[req "REQ-23502-4.17.9-005"]
def scpSelect (considerAnalytics : Bool) (ts : List Target) : Option Target :=
  if considerAnalytics then (ts.find? fun t => !t.stormRisk) <|> ts.head? else ts.head?

/-- What an SCP serves, as its NRF profile says. -/
structure ScpServed where
  /-- NF sets served. -/
  nfSets : List Nat
  /-- SCP domains served. -/
  domains : List Nat
  deriving DecidableEq, Repr

/-- For a producer at risk of a signalling storm, the SCP can reject the request
with an error, and can update its NRF profile so that the NF set, or the SCP
domain, is no longer served: (outcome, what stays served). -/
@[req "REQ-23502-4.17.9-006"]
def scpRejects (reject updateProfile withdrawDomain : Bool) (t : Target) (scpDomain : Nat)
    (served : ScpServed) : Except String Target × ScpServed :=
  (if reject && t.stormRisk then .error "producer at risk of a signalling storm" else .ok t,
   if updateProfile && t.stormRisk then
     if withdrawDomain then { served with domains := served.domains.filter (· != scpDomain) }
     else { served with nfSets := served.nfSets.filter (· != t.nfSet) }
   else served)

/-- The two ends of a delegated request. -/
inductive Party where
  | consumer
  | producer
  deriving DecidableEq, Repr

/-- Where one end may suffer or cause a signalling storm, the SCP may use TS
29.500 overload control to let the other end take mitigation actions. -/
@[req "REQ-23502-4.17.9-007" "REQ-23502-4.17.9-008"]
def scpOverloadControl (use : Bool) (atRisk : Party) : Option (String × Party) :=
  if use then
    some ("TS 29.500 overload control",
      match atRisk with
      | .consumer => .producer
      | .producer => .consumer)
  else none

/-- A producer may answer with updated resource information. -/
@[req "REQ-23502-4.17.9-009"]
def updatedResource (stored response : Nat) : Nat := if response == 0 then stored else response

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

/-- The SCP may query the NRF of the other PLMN directly, if it has its address and
is authorized by it. -/
@[req "REQ-23502-4.17.10-001"]
def directRemoteNrf (query authorized : Bool) (address : Option Nat) : Option Nat :=
  if query && authorized then address else none

/-- Features the SCP indicates for delegated discovery across PLMNs. -/
structure ScpFeatures where
  modelC : Bool
  modelD : Bool
  deriving DecidableEq, Repr

/-- The SCP may indicate support of model C, of model D, or both. -/
@[req "REQ-23502-4.17.10-002"]
def scpFeatureIndication (indicate supportsC supportsD : Bool) : Option ScpFeatures :=
  if indicate && (supportsC || supportsD) then some ⟨supportsC, supportsD⟩ else none

/-- The NRF of PLMN-1 may cache the answer and use it later without interacting
with the NRF of PLMN-2: (answer, new cache, whether PLMN-2 was asked). -/
@[req "REQ-23502-4.17.10-003"]
def nrfRemoteAnswer {Answer : Type} (useCache : Bool) (cache : Option Answer)
    (ask : Unit → Answer) : Answer × Option Answer × Bool :=
  match useCache, cache with
  | true, some a => (a, some a, false)
  | _, _ => let a := ask (); (a, if useCache then some a else cache, true)

/-- With a model D indication, policy and configuration may let the NRF of PLMN-1
decide alone that model D is requested: (requested, whether PLMN-2 is asked). -/
@[req "REQ-23502-4.17.10-004"]
def nrfDecidesModelD (indicatedD policyAllows decideAlone : Bool) : Bool × Bool :=
  if indicatedD && policyAllows && decideAlone then (true, false) else (false, true)

/-- That NRF may then give a configured address of an SCP of PLMN-2. -/
@[req "REQ-23502-4.17.10-005"]
def remoteScpAddress (decidedModelD provide : Bool) (configured : Option Nat) : Option Nat :=
  if decidedModelD && provide then configured else none

/-- An SCP selects an instance when none is selected; if binding information
allows, it may also select another one. -/
@[req "REQ-23502-4.17.10-007" "REQ-23502-4.17.10-009"]
def scpReselect (selected : Option Nat) (bindingAllows reselect : Bool) (choice : Nat) : Nat :=
  match selected with
  | none => choice
  | some s => if bindingAllows && reselect then choice else s

/-- A selected producer: an instance or an NF set. -/
inductive Producer where
  | instanceOf (id : Nat)
  | setOf (id : Nat)
  deriving DecidableEq, Repr

/-- With model C requested and nothing selected yet, the target SCP selects an
instance or a set. -/
@[req "REQ-23502-4.17.10-008"]
def targetScpSelection (modelCRequested : Bool) (selected : Option Producer)
    (pick : Producer) : Option Producer :=
  if modelCRequested && selected.isNone then some pick else selected

/-- The consumer targets the endpoint learned from a previous reply, else one from
discovery. -/
@[req "REQ-23502-4.17.11-001"]
def requestTarget (learned discovered : Option Nat) : Option Nat := learned <|> discovered

/-- A service request. -/
structure ServiceRequest where
  endpoint : Nat
  viaScp : Bool
  routingBinding : Option Binding
  deriving DecidableEq, Repr

/-- The request goes through the SCP and may carry a Routing Binding Indication
with the contents of the previously received Binding Indication. -/
@[req "REQ-23502-4.17.11-002"]
def requestViaScp (endpoint : Nat) (received : Option Binding) (provide : Bool) :
    ServiceRequest :=
  { endpoint, viaScp := true, routingBinding := if provide then received else none }

/-- Hops of a request: direct, or indirect with an SCP in between. -/
@[req "REQ-23502-4.17.12.1-001"]
def requestHops (indirect : Bool) (consumer scp producer : Nat) : List Nat :=
  if indirect then [consumer, scp, producer] else [consumer, producer]

/-- A producer may return a binding indication in its response. -/
@[req "REQ-23502-4.17.12.2-001" "REQ-23502-4.17.12.2-002"]
def producerResponse {Body : Type} (body : Body) (binding : Binding) (withBinding : Bool) :
    Body × Option Binding :=
  (body, if withBinding then some binding else none)

/-- The SCP routes with the Routing Binding Indication and the resource
information sent by the consumer. -/
@[req "REQ-23502-4.17.12.2-003"]
def scpRoute (routing : Option Binding) (resource : Nat)
    (resolve : Binding → Nat → Option Nat) : Option Nat :=
  routing.bind fun b => resolve b resource

/-- Without delegated discovery, a later consumer that does not know the endpoint
discovers it from the binding it received. -/
@[req "REQ-23502-4.17.12.3-003"]
def bindingToDiscover (delegated : Bool) (received : Binding) (known : Option Nat) :
    Option Binding :=
  if !delegated && known.isNone then some received else none

/-- A subscription request may include a binding indication, with the service
name of the consumer. -/
@[req "REQ-23502-4.17.12.4-001"]
def subscriptionBinding (include_ : Bool) (level : BindingLevel) (serviceName : String) :
    Option (BindingLevel × String) :=
  if include_ then some (level, serviceName) else none

/-- In indirect communication the notification goes to the endpoint of the
subscription and may carry the received binding as Routing Binding Indication. -/
@[req "REQ-23502-4.17.12.4-002"]
def notificationRouting (endpoint : Nat) (received : Option Binding) (withRouting : Bool) :
    Nat × Option Binding :=
  (endpoint, if withRouting then received else none)

/-- Messages that carry an updated binding. -/
inductive BindingCarrier where
  | newSubscription
  | notificationAck
  | notificationRequest
  | subscriptionUpdateResponse
  deriving DecidableEq, Repr

/-- To update the binding for notifications, the consumer may send a new
subscription request, or put it in a notification acknowledgement, with the
updated binding indication. -/
@[req "REQ-23502-4.17.12.4-003"]
def consumerUpdateCarrier (needed viaNewSubscription : Bool) (updated : Binding) :
    Option (BindingCarrier × Binding) :=
  if needed then
    some (if viaNewSubscription then .newSubscription else .notificationAck, updated)
  else none

/-- To update the binding of the subscription, the producer may send the updated
binding indication in a notification request or in the response to a
subscription update. -/
@[req "REQ-23502-4.17.12.4-006"]
def producerUpdateCarrier (needed viaNotification : Bool) (updated : Binding) :
    Option (BindingCarrier × Binding) :=
  if needed then
    some (if viaNotification then .notificationRequest else .subscriptionUpdateResponse, updated)
  else none

/-- A consumer may subscribe via another network function: the hops of the
subscription. -/
@[req "REQ-23502-4.17.12.4-007"]
def subscriptionHops (consumer producer : Nat) (via : Option Nat) : List (Nat × Nat) :=
  match via with
  | some f => [(consumer, f), (f, producer)]
  | none => [(consumer, producer)]

/-- A binding indication received in a later response replaces the stored one. -/
@[req "REQ-23502-4.17.12.2-004"]
def consumerBinding (stored response : Option Binding) : Option Binding :=
  response <|> stored

/-- A consumer that may later be a producer includes a binding with applicability
"other service" and the service name. -/
@[req "REQ-23502-4.17.12.3-001" "REQ-23502-4.17.12.3-002"]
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

/-- The subscription binds notifications with applicability "subscription events";
the response may give a binding for the subscription resource. -/
@[req "REQ-23502-4.17.12.4-005" "REQ-23502-4.17.12.4-009"]
def subscribe (level : BindingLevel) (corr target : Nat) (producer : Option BindingLevel) :
    Subscription :=
  { notificationBinding := some ⟨level, .subscriptionEvents⟩,
    resourceBinding := producer.map fun l => ⟨l, .subscriptionEvents⟩,
    correlationId := corr, target }

/-- A subscription request may carry a new Notification Correlation ID and Target
Address, and either side may replace its binding. -/
@[req "REQ-23502-4.17.12.4-004"]
def updateSubscription (s : Subscription) (n r : Option Binding) (corr target : Option Nat) :
    Subscription :=
  { notificationBinding := n <|> s.notificationBinding,
    resourceBinding := r <|> s.resourceBinding,
    correlationId := corr.getD s.correlationId,
    target := target.getD s.target }

end FiveGLean.TS23502.NfDiscovery
