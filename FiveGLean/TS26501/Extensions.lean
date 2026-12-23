/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26501.ServiceAccess

/-!
# TS 26.501 clauses 4.4 to 4.6 and 4.9 to 4.11: slicing, edge, broadcast, Service URL, security
-/

namespace FiveGLean.TS26501

/-! ## Network slicing (clause 4.4) -/

/-- The UE is given slice selection policy by the network; media distribution may start once the
PDU session uses the slice of the Content Hosting Configuration. -/
@[req "REQ-26501-4.4-001" "REQ-26501-4.4-002"]
def mayDistribute (hostingSlice : String) (pduSessionSlice : Option String) : Bool :=
  pduSessionSlice == some hostingSlice

theorem no_session_no_distribution (s : String) : mayDistribute s none = false := by
  simp [mayDistribute]

/-- A slice instance may also be provisioned for processing and edge computing. -/
@[req "REQ-26501-4.4-003"]
structure SliceInstance where
  snssai : String
  qos : String
  processing : Bool := false
  edgeComputing : Bool := false

/-! ## Edge computing (clause 4.5) -/

/-- Who manages the edge resources. -/
inductive EdgeManagement where
  /-- The 5GMS-Aware Application requests an edge resource and discovers the EAS. -/
  | clientDriven
  /-- The 5GMS AF allocates them from the Provisioning Session. -/
  | afDriven
  deriving DecidableEq, Repr

@[req "REQ-26501-4.5.1-001" "REQ-26501-4.5.1-002" "REQ-26501-4.5.1-003" "REQ-26501-4.5.1-004"]
def requester : EdgeManagement → Function
  | .clientDriven => .awareApplication
  | .afDriven => .af

/-- In the AF-driven case new sessions get edge resources from the provisioned information. -/
@[req "REQ-26501-4.5.1-005"]
theorem af_driven_allocates : requester .afDriven = .af := rfl

/-- The interfaces of each edge-enabled function (EDGE-1 to EDGE-9 of TS 23.558). -/
@[req "REQ-26501-4.5.2-001" "REQ-26501-4.5.2-002" "REQ-26501-4.5.2-003" "REQ-26501-4.5.2-004"]
def edgeAfInterfaces : List String := ["EDGE-1", "EDGE-3", "EDGE-6", "EDGE-9"]

@[req "REQ-26501-4.5.2-005" "REQ-26501-4.5.2-006" "REQ-26501-4.5.2-009"]
theorem af_edge_apis : "EDGE-6" ∈ edgeAfInterfaces ∧ "EDGE-9" ∈ edgeAfInterfaces ∧
    "EDGE-3" ∈ edgeAfInterfaces := by
  simp [edgeAfInterfaces]

/-- An edge-enabled Media Session Handler has the EEC functionality. -/
@[req "REQ-26501-4.5.2-010" "REQ-26501-4.5.2-011" "REQ-26501-4.5.2-012" "REQ-26501-4.5.2-013"]
def eecInterfaces : List String := ["EDGE-1", "EDGE-4", "EDGE-5"]

/-- An edge-enabled application is an Application Client that should invoke the ECS; it may also
be unaware of the edge and find the EAS through DNS with the EASDF. -/
@[req "REQ-26501-4.5.2-015" "REQ-26501-4.5.2-017"]
def discovery (aware : Bool) : String :=
  if aware then "EDGE-5" else "DNS with EASDF"

/-- The eligibility criteria for edge resources. -/
structure EdgeCriteria where
  applicationIds : List String := []
  areas : List String := []
  deriving Repr

def EdgeCriteria.met (c : EdgeCriteria) (app area : String) : Bool :=
  (c.applicationIds.isEmpty || c.applicationIds.contains app) &&
    (c.areas.isEmpty || c.areas.contains area)

/-- The AF determines eligibility from the Provisioning Session, and the handler from the Service
Access Information, with the same criteria. -/
@[req "REQ-26501-4.5.2-007" "REQ-26501-4.5.2-014"]
def eligible (c : EdgeCriteria) (app area : String) : Bool := c.met app area

/-- The Application Provider may request edge resources, and an edge-enabled AF may allocate
compute through MnS-C. -/
@[req "REQ-26501-4.5.2-008" "REQ-26501-4.5.2-016"]
def allocateCompute (requested mnsC : Bool) : Bool := requested && mnsC

/-- What is configurable over M1 for edge processing. -/
structure EdgeProvisioning where
  activation : EdgeCriteria
  management : EdgeManagement
  /-- EAS profiles of TS 23.558 clause 8.2.4: KPIs, location, service continuity. -/
  easProfiles : List (String × List (String × String)) := []
  relocationTolerance : Option Nat := none
  deriving Repr

@[req "REQ-26501-4.5.3-001" "REQ-26501-4.5.3-002" "REQ-26501-4.5.3-003" "REQ-26501-4.5.3-004"]
def validEdgeProvisioning (p : EdgeProvisioning) : Bool := !p.easProfiles.isEmpty

@[req "REQ-26501-4.5.3-005" "REQ-26501-4.5.3-006"]
def relocationAllowed (p : EdgeProvisioning) (interruptionMs : Nat) : Bool :=
  p.relocationTolerance.all (interruptionMs ≤ ·)

/-- For client-driven processing the configuration is shared in the Service Access Information. -/
@[req "REQ-26501-4.5.3-007"]
def edgeInServiceAccess (p : EdgeProvisioning) : Option EdgeCriteria :=
  if p.management = .clientDriven then some p.activation else none

/-- The context that may be transferred when an edge-deployed AF instance is relocated. -/
structure AfContext where
  eecContext : String
  sessionContext : List (String × String)
  internal : List String
  deriving Repr, DecidableEq

@[req "REQ-26501-4.5.4.1-001" "REQ-26501-4.5.4.1-002" "REQ-26501-4.5.4.1-003"
  "REQ-26501-4.5.4.1-004"]
def relocateAf (source : AfContext) (_target : Option AfContext) : AfContext := source

/-- The state of an AS instance: the uplink endpoint configuration and collected QoE reports. -/
structure AsContext where
  uplinkEndpoint : String
  qoeReports : List String
  deriving Repr, DecidableEq

@[req "REQ-26501-4.5.4.2-001" "REQ-26501-4.5.4.2-002"]
def relocateAs (source : AsContext) : AsContext := source

/-! ## Delivery through eMBMS and MBS (clauses 4.6 and 4.9) -/

/-- The answer of the Media Server in the broadcast client to a request of the Media Player. -/
inductive BroadcastAnswer where
  | object | partialObject | error
  deriving DecidableEq, Repr

/-- An object received, possibly after repair, is served; one that did not arrive by its
availability time and cannot be repaired yields a partial object or an error. -/
@[req "REQ-26501-4.6.1-001" "REQ-26501-4.6.1-002" "REQ-26501-4.9.1-002"]
def broadcastServe (received repaired havePart : Bool) : BroadcastAnswer :=
  if received || repaired then .object else if havePart then .partialObject else .error

theorem received_served (r p : Bool) : broadcastServe true r p = .object := rfl

/-- An object stays available for a defined time, at the broadcast client or at the AS. -/
@[req "REQ-26501-4.6.1-003" "REQ-26501-4.9.1-004"]
def stillAvailable (availableFrom duration now : Nat) : Bool :=
  availableFrom ≤ now && now ≤ availableFrom + duration

/-- With an object missing the player may fetch it, or ranges of it, from the AS at M4d. -/
@[req "REQ-26501-4.9.1-003"]
def fallbackToAs (a : BroadcastAnswer) (asHasIt : Bool) : Bool := a != .object && asHasIt

/-- The 5GMS System may be external to the MBS System. -/
@[req "REQ-26501-4.9.1-001"]
def mbsCollaboration (externalToMbs : Bool) : Deployment :=
  if externalToMbs then .externalDn else .trustedDn

/-- A broadcast technology. -/
inductive Broadcast where
  | embms | mbs
  deriving DecidableEq, Repr

/-- The content provider authorises distribution over the broadcast system at M1d. -/
@[req "REQ-26501-4.6.2.1-001" "REQ-26501-4.9.2.1-001"]
def mayBroadcast (authorised : List Broadcast) (b : Broadcast) : Bool := authorised.contains b

/-- What the Service Access Information carries about the broadcast service. -/
structure ServiceAnnouncement where
  technology : Broadcast
  serviceId : String
  deriving Repr

/-- The information to bootstrap reception, typically a service identifier. -/
@[req "REQ-26501-4.6.2.5-001" "REQ-26501-4.9.2.5-001" "REQ-26501-4.9.2.5-002"]
def bootstrapId (a : ServiceAnnouncement) : String := a.serviceId

/-- A capable UE invokes the broadcast client when the information is present; the handler passes
it on at MBS-6 or MBMS-API. -/
@[req "REQ-26501-4.6.2.5-002" "REQ-26501-4.9.2.5-003" "REQ-26501-4.9.2.5-004"]
def invokeBroadcastClient (a : Option ServiceAnnouncement) (capable : Bool) : Option String :=
  if capable then a.map bootstrapId else none

theorem not_capable_not_invoked (a : Option ServiceAnnouncement) :
    invokeBroadcastClient a false = none := rfl

/-- The handler also collects metrics and consumption from the broadcast client. -/
@[req "REQ-26501-4.6.2.5-003" "REQ-26501-4.6.2.5-004" "REQ-26501-4.6.2.5-005"]
def broadcastCollection (metricsConfigured consumptionConfigured : Bool) : List String :=
  (if metricsConfigured then ["metrics to the AF"] else []) ++
    (if consumptionConfigured then ["consumption reports to the AF"] else [])

/-- How an AF outside or inside the trusted DN invokes the MBSF. -/
@[req "REQ-26501-4.9.3.1-001" "REQ-26501-4.9.3.1-002"]
def nmbsfReferencePoints (d : Deployment) : List String :=
  match coreAccess d with
  | .direct => ["Nmb10"]
  | .viaNef => ["N33", "Nmb5"]

/-! ## The 3GPP Service URL (clause 4.10) -/

/-- The parameters of a 3GPP Service URL. -/
structure ServiceUrl where
  afAddresses : List String
  externalServiceId : String
  mediaEntry : Option String := none
  serviceOperationPoint : Option String := none
  broadcastInformation : Option String := none
  deriving Repr

/-- Any of the addresses may be used for media session handling; a Service Operation Point takes
precedence over the default of the entry. -/
@[req "REQ-26501-4.10.2-001" "REQ-26501-4.10.2-002" "REQ-26501-4.10.2-003"
  "REQ-26501-4.10.2-004"]
def operationPoint (u : ServiceUrl) (entryDefault : Option String) : Option String :=
  u.serviceOperationPoint.or entryDefault

theorem url_point_wins (u : ServiceUrl) (p : String) (d : Option String)
    (h : u.serviceOperationPoint = some p) : operationPoint u d = some p := by
  simp [operationPoint, h]

/-- What happens to a Service URL request. -/
inductive Resolution where
  | handler (externalServiceId : String) (entry : Option String)
  | endpointOnAf (redirect : Option String)
  deriving DecidableEq, Repr

/-- The Media Session Handler resolves the URL; without it, or if it cannot, the URL resolves to
the AF, which may redirect to a Media Entry Point. -/
@[req "REQ-26501-4.10.1-001" "REQ-26501-4.10.1-002"]
def resolveServiceUrl (handlerAvailable handlerResolves : Bool) (u : ServiceUrl) : Resolution :=
  if handlerAvailable && handlerResolves then .handler u.externalServiceId u.mediaEntry
  else .endpointOnAf u.mediaEntry

theorem without_handler_goes_to_af (r : Bool) (u : ServiceUrl) :
    resolveServiceUrl false r u = .endpointOnAf u.mediaEntry := rfl

/-! ## Security (clause 4.11) -/

/-- The secured invocations across trust boundaries. -/
inductive SecuredPoint where
  /-- Provisioning at M1 by the Application Provider. -/
  | m1
  /-- Configuration of a trusted AS at M3 by the AF. -/
  | m3Configuration
  /-- Media session handling at M5. -/
  | m5
  /-- Media session handling invoked by the AS at M3. -/
  | m3Invocation
  deriving DecidableEq, Repr

/-- The service exposed at each point. -/
@[req "REQ-26501-4.11.2.1-004" "REQ-26501-4.11.2.2-004" "REQ-26501-4.11.2.3-004"
  "REQ-26501-4.11.2.4-004"]
def SecuredPoint.service : SecuredPoint → String
  | .m1 => "Maf_Provisioning"
  | .m3Configuration => "Mas_Configuration"
  | .m5 | .m3Invocation => "Maf_SessionHandling"

/-- The API provider that supports the CAPIF provider domain functions. -/
@[req "REQ-26501-4.11.2.1-003" "REQ-26501-4.11.2.2-003" "REQ-26501-4.11.2.3-003"
  "REQ-26501-4.11.2.4-003"]
def SecuredPoint.provider : SecuredPoint → Function
  | .m3Configuration => .as
  | _ => .af

/-- With CAPIF the invoker is authenticated and authorised by the core function first; without
it, OAuth 2.0 may be used. -/
@[req "REQ-26501-4.11.2.1-002" "REQ-26501-4.11.2.2-002" "REQ-26501-4.11.2.3-002"
  "REQ-26501-4.11.2.4-002"]
def mayInvoke (capif capifAuthorised oauthRequired token : Bool) : Bool :=
  if capif then capifAuthorised else !oauthRequired || token

theorem capif_refuses_unauthorised (o t : Bool) : mayInvoke true false o t = false := rfl

/-- OAuth 2.0 may authorise each of these accesses; CAPIF may be supported. -/
@[req "REQ-26501-4.11.2.1-001" "REQ-26501-4.11.2.2-001" "REQ-26501-4.11.2.3-001"
  "REQ-26501-4.11.2.4-001"]
def authorisationFrameworks (_p : SecuredPoint) : List String := ["OAuth 2.0 (RFC 6749)"]

@[req "REQ-26501-4.11.1-001"]
def supportsCapif (crossesBoundary deployed : Bool) : Bool := crossesBoundary && deployed

end FiveGLean.TS26501
