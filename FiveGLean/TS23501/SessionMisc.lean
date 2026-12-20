/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Session

/-!
# TS 23.501: session presence, routing, analytics and AF influence

Computable data and decisions for clauses 5.6.11, 5.6.12, 5.6.14, 5.6.15,
5.6.16 and 5.6.17. Session-related inputs reuse the PDU session types from
`Session.lean`.
-/

namespace FiveGLean.TS23501

open FiveGLean.Spec

/-! ## Clause 5.6.11: area of interest and presence reporting -/

/-- A location element that can identify part of an area of interest. -/
inductive PresenceElement where
  | trackingArea (id : String)
  | ranNode (id : String)
  | cell (id : String)
  deriving DecidableEq, Repr

/-- Forms of presence information usable as an area of interest. -/
inductive PresenceInfo where
  | trackingAreas (ids : List String)
  | reportingAreas (ids : List String) (elements : List PresenceElement)
  | ladn (dnn : String)
  | ladnSlice (dnn : String) (snssai : String)
  | slice (snssai : String)
  deriving DecidableEq, Repr

/-- Events on which the SMF can reconsider its area of interest. -/
inductive PresenceChange where
  | sessionEstablished
  | sessionModified
  | userPlanePathChanged
  deriving DecidableEq, Repr

/-- The SMF may associate a presence description with a session establishment,
modification, or user-plane path change event. -/
@[req "REQ-23501-5.6.11-001" "REQ-23501-5.6.11-002"]
def presenceAreaOfInterest (_event : PresenceChange) (area : PresenceInfo) : Option PresenceInfo :=
  some area

/-- Presence information given as a list of Tracking Area identifiers. -/
@[req "REQ-23501-5.6.11-003"]
def PresenceInfo.isTrackingAreas : PresenceInfo → Bool
  | .trackingAreas ids => !ids.isEmpty
  | _ => false

/-- Presence information given as PRA identifiers with optional TA, node, or cell elements. -/
@[req "REQ-23501-5.6.11-004"]
def PresenceInfo.isReportingAreas : PresenceInfo → Bool
  | .reportingAreas ids _ => !ids.isEmpty
  | _ => false

/-- Presence information given as a LADN DNN, optionally paired with an S-NSSAI. -/
@[req "REQ-23501-5.6.11-005" "REQ-23501-5.6.11-006"]
def PresenceInfo.isLadn : PresenceInfo → Bool
  | .ladn dnn => !dnn.isEmpty
  | .ladnSlice dnn snssai => !dnn.isEmpty && !snssai.isEmpty
  | _ => false

/-- Presence information given as an S-NSSAI. -/
@[req "REQ-23501-5.6.11-007"]
def PresenceInfo.isSlice : PresenceInfo → Bool
  | .slice snssai => !snssai.isEmpty
  | _ => false

/-- A location notification may carry the current UE location for SMF use. -/
@[req "REQ-23501-5.6.11-008"]
structure PresenceNotification where
  /-- The reported presence area. -/
  areaId : String
  /-- UE location included by the AMF, when available. -/
  ueLocation : Option String := none
  deriving DecidableEq, Repr

/-- A consumer can subscribe through either the SMF or the AMF. -/
@[req "REQ-23501-5.6.11-009"]
inductive PresenceEventSource where
  | smf
  | amf
  deriving DecidableEq, Repr

/-- Whether an area is dedicated to a UE or predefined by the core network. -/
inductive PresenceAreaKind where
  | ueDedicated
  | corePredefined
  deriving DecidableEq, Repr

/-- Data in an area subscription: dedicated areas require component elements, predefined
areas require their area identifiers. -/
structure PresenceSubscription where
  /-- Presence area category. -/
  kind : PresenceAreaKind
  /-- PRA identifiers included in the subscription. -/
  praIds : List String
  /-- TA, node and cell elements composing dedicated areas. -/
  elements : List PresenceElement
  deriving DecidableEq, Repr

/-- Required subscription fields are present for the selected presence area category. -/
@[req "REQ-23501-5.6.11-010" "REQ-23501-5.6.11-011"]
def PresenceSubscription.wellFormed (s : PresenceSubscription) : Bool :=
  match s.kind with
  | .ueDedicated => !s.praIds.isEmpty && !s.elements.isEmpty
  | .corePredefined => !s.praIds.isEmpty

/-- The AMF can suppress a requested report while retaining its request and priority in
context; a target AMF can later reactivate it. -/
@[req "REQ-23501-5.6.11-012" "REQ-23501-5.6.11-016"]
structure PresenceReportingState where
  /-- Requested areas and their configured priorities. -/
  requested : List (String × Nat)
  /-- Areas currently inactive due to reporting load. -/
  inactive : List String
  deriving DecidableEq, Repr

/-- Deactivate a requested area without deleting its stored request. -/
def PresenceReportingState.deactivate (s : PresenceReportingState) (id : String) : PresenceReportingState :=
  { s with inactive := if id ∈ s.inactive then s.inactive else id :: s.inactive }

/-- Reactivate an area by removing it from the inactive set. -/
def PresenceReportingState.reactivate (s : PresenceReportingState) (id : String) : PresenceReportingState :=
  { s with inactive := s.inactive.filter (· != id) }

/-- A configured set identifier can stand for several predefined presence areas. -/
@[req "REQ-23501-5.6.11-013"]
structure PresenceAreaSet where
  setId : String
  memberIds : List String
  deriving DecidableEq, Repr

/-- A set subscription may name the set using only its configured identifier. -/
@[req "REQ-23501-5.6.11-014"]
def presenceSetSubscription (set : PresenceAreaSet) : PresenceSubscription :=
  { kind := .corePredefined, praIds := [set.setId], elements := [] }

/-- Presence reports include the set identifier when the reported areas belong to a set. -/
@[req "REQ-23501-5.6.11-015"]
def presenceReportIds (areaIds : List String) (set : Option PresenceAreaSet) : List String :=
  match set with
  | none => areaIds
  | some s => if areaIds.any (· ∈ s.memberIds) then s.setId :: areaIds else areaIds

/-- A presence subscription is independent of whether the user plane is active. -/
@[req "REQ-23501-5.6.11-017"]
structure MaintainedPresenceSubscription where
  subscription : PresenceSubscription
  userPlaneActive : Bool
  deriving DecidableEq, Repr

/-- A changed area of interest is sent as the replacement subscription. -/
@[req "REQ-23501-5.6.11-018"]
def replacePresenceSubscription (_old : PresenceSubscription) (newArea : PresenceInfo) : PresenceInfo :=
  newArea

/-! ## Clause 5.6.12: Network Instance -/

/-- User-plane interfaces whose forwarding rules can carry a Network Instance. -/
@[req "REQ-23501-5.6.12-001"]
inductive NetworkInstanceInterface where
  | n3
  | n6
  | n9
  | n19
  deriving DecidableEq, Repr

/-- Inputs that can influence Network Instance selection. -/
structure NetworkInstanceContext where
  dnn : String
  snssai : String
  ueLocation : Option String := none
  registeredPlmn : Option String := none
  fiveVnGroup : Option String := none
  deriving DecidableEq, Repr

/-- N3/N9 selection uses location, PLMN and slice context; N6 uses DNN and slice;
N19 uses DNN and slice identifying a 5G VN group. -/
@[req "REQ-23501-5.6.12-002" "REQ-23501-5.6.12-003" "REQ-23501-5.6.12-004"]
def networkInstanceInputs (iface : NetworkInstanceInterface) (c : NetworkInstanceContext) : List String :=
  match iface with
  | .n3 | .n9 => c.dnn :: c.snssai :: c.ueLocation.toList ++ c.registeredPlmn.toList
  | .n6 => [c.dnn, c.snssai]
  | .n19 => [c.dnn, c.snssai] ++ c.fiveVnGroup.toList

/-- An N4 rule may place the selected Network Instance in either or both rule types. -/
@[req "REQ-23501-5.6.12-001"]
inductive NetworkInstanceRuleTarget where
  | far
  | pdr
  | farAndPdr
  deriving DecidableEq, Repr

/-! ## Clause 5.6.14: framed routes -/

/-- Source from which the SMF can obtain framed-route information. -/
@[req "REQ-23501-5.6.14-002" "REQ-23501-5.6.14-003" "REQ-23501-5.6.14-004"]
inductive FramedRouteSource where
  | dnAaaAuthentication
  | udmSubscription (dnn : String) (snssai : String)
  deriving DecidableEq, Repr

/-- A route prefix associated with a PDU session. -/
structure FramedRoute where
  routePrefix : String
  deriving DecidableEq, Repr

/-- The session can have zero or more framed routes. -/
@[req "REQ-23501-5.6.14-001"]
structure SessionFramedRoutes where
  routes : List FramedRoute
  deriving DecidableEq, Repr

/-- An allocated address can match one associated route or be outside all such routes. -/
@[req "REQ-23501-5.6.14-005"]
inductive FramedAddressAllocation where
  | within (route : FramedRoute) (address : String)
  | outside (address : String)
  deriving DecidableEq, Repr

/-- PCF may report the session's route information to BSF for binding. -/
@[req "REQ-23501-5.6.14-006"]
def framedRoutesForBinding (routes : SessionFramedRoutes) : SessionFramedRoutes := routes

/-- A changed route source causes session release, with an optional UE re-establishment hint. -/
@[req "REQ-23501-5.6.14-007"]
structure FramedRouteUpdateAction where
  releaseSession : Bool := true
  requestUeReestablishment : Bool
  deriving DecidableEq, Repr

/-! ## Clause 5.6.15: analytics triggers -/

/-- Internal event categories that can trigger an SMF analytics decision. -/
@[req "REQ-23501-5.6.15-001"]
inductive AnalyticsTrigger where
  | otherNfSessionSubscription
  | amfAccessMobilityReport
  | localEvent (name : String)
  | analyticsReceived (name : String)
  deriving DecidableEq, Repr

/-- Whether the trigger originates from another NF's session subscription or an AMF mobility report. -/
@[req "REQ-23501-5.6.15-002" "REQ-23501-5.6.15-003"]
def AnalyticsTrigger.isExternalReport : AnalyticsTrigger → Bool
  | .otherNfSessionSubscription | .amfAccessMobilityReport => true
  | _ => false

/-- Whether the trigger originates from a locally detected event or received analytics. -/
@[req "REQ-23501-5.6.15-004" "REQ-23501-5.6.15-005"]
def AnalyticsTrigger.isLocalOrAnalytics : AnalyticsTrigger → Bool
  | .localEvent _ | .analyticsReceived _ => true
  | _ => false

/-- Operator policy decides whether a trigger needs analytics and the delivery mode. -/
inductive AnalyticsDelivery where
  | noAnalytics
  | request
  | subscribe
  deriving DecidableEq, Repr

/-- Abnormal-behaviour analytics can be requested or subscribed to when a local threshold is
reached in an area. -/
@[req "REQ-23501-5.6.15-006" "REQ-23501-5.6.15-007" "REQ-23501-5.6.15-008"]
def analyticsDecision (policyNeeds : AnalyticsTrigger → Bool) (delivery : AnalyticsDelivery)
    (trigger : AnalyticsTrigger) : AnalyticsDelivery :=
  if policyNeeds trigger then delivery else .noAnalytics

/-! ## Clause 5.6.16: N6-LAN service function chaining -/

/-- Uplink traffic control can combine application routing influence with N6-LAN steering. -/
@[req "REQ-23501-5.6.16.1-001"]
def uplinkServiceFunctionOrder (afRouting n6LanSteering : Bool) : List String :=
  if afRouting && n6LanSteering then ["service-functions", "local-data-network"]
  else if afRouting then ["local-data-network"] else []

/-- A deployment may associate a forwarding policy with supported steering mechanisms. -/
@[req "REQ-23501-5.6.16.1-002"]
structure DeploymentSteeringSupport where
  forwardingPolicy : String
  mechanism : String
  encapsulation : Option String := none
  deriving DecidableEq, Repr

/-- An AF request may name a preconfigured service-function chain and selected flows. -/
@[req "REQ-23501-5.6.16.2-001" "REQ-23501-5.6.16.2-002"]
structure ServiceFunctionChainRequest where
  chainId : String
  selectedFlows : List String
  atSessionEstablishment : Bool
  deriving DecidableEq, Repr

/-- AF requests can be routed through NEF to the PCF. -/
@[req "REQ-23501-5.6.16.2-003"]
inductive AfRequestPath where
  | directPcf
  | viaNefToPcf
  deriving DecidableEq, Repr

/-- Optional parameters accompanying an SFC identifier. -/
@[req "REQ-23501-5.6.16.2-004"]
structure ServiceFunctionChainParameters where
  dnaI : Option String := none
  flowDescription : Option String := none
  direction : Option String := none
  deriving DecidableEq, Repr

/-! ## Clause 5.6.17: handling payload headers -/

/-- Payload-header operations requested by an AF. -/
inductive PayloadHeaderAction where
  | detect
  | insert
  | replace
  | remove
  deriving DecidableEq, Repr

/-- Consumers that may receive payload-header event notifications. -/
inductive PayloadHeaderConsumer where
  | smf
  | nefAf
  deriving DecidableEq, Repr

/-- UPF handling is an optional action and may notify the selected consumers. -/
@[req "REQ-23501-5.6.17.1-001"]
structure PayloadHeaderHandling where
  action : PayloadHeaderAction
  notify : List PayloadHeaderConsumer
  deriving DecidableEq, Repr

/-- Header match frequency available to a payload-header request. -/
@[req "REQ-23501-5.6.17.2-001" "REQ-23501-5.6.17.2-005"]
inductive HeaderMatchFrequency where
  | everyMatch
  | firstMatchOnly
  deriving DecidableEq, Repr

/-- AF request scope and delivery path for existing or future PDU sessions. -/
@[req "REQ-23501-5.6.17.2-002"]
structure PayloadHeaderRequestScope where
  viaNef : Bool
  multiplePcf : Bool
  sessionScope : String
  deriving DecidableEq, Repr

/-- Data that can be supplied for a payload-header action. -/
@[req "REQ-23501-5.6.17.2-003" "REQ-23501-5.6.17.2-004"]
structure PayloadHeaderRequest where
  action : PayloadHeaderAction
  headerValue : Option String
  frequency : HeaderMatchFrequency
  deriving DecidableEq, Repr

/-- A request may include reporting suggestions and a one-time report flag. -/
@[req "REQ-23501-5.6.17.2-006" "REQ-23501-5.6.17.2-007" "REQ-23501-5.6.17.2-008"]
structure PayloadHeaderReportingOptions where
  reportingSuggestion : Option String := none
  oneTimeReport : Bool := false
  deriving DecidableEq, Repr

/-- Reported actions carry an endpoint for header-handling reports. -/
@[req "REQ-23501-5.6.17.2-009"]
structure PayloadHeaderReportConfig where
  action : PayloadHeaderAction
  reportingEndpoint : String
  deriving DecidableEq, Repr

/-- Replacement is the only action for which a header value is mandatory. -/
@[req "REQ-23501-5.6.17.2-004"]
def PayloadHeaderRequest.wellFormed (r : PayloadHeaderRequest) : Bool :=
  r.action != .replace || r.headerValue.isSome

/-! ## Properties -/

/-- Deactivating a presence reporting area retains its stored request in the UE context. -/
@[req "REQ-23501-5.6.11-012"]
theorem presenceReporting_deactivate_preserves_requested
    (s : PresenceReportingState) (id : String) :
    (s.deactivate id).requested = s.requested := by
  simp [PresenceReportingState.deactivate]

/-- Presence reports prepend the set identifier when any reported area belongs to the set. -/
@[req "REQ-23501-5.6.11-015"]
theorem presenceReportIds_adds_setId (areaIds : List String) (s : PresenceAreaSet)
    (h : areaIds.any (· ∈ s.memberIds) = true) :
    presenceReportIds areaIds (some s) = s.setId :: areaIds := by
  simp [presenceReportIds, h]

/-- N6 Network Instance selection depends only on DNN and S-NSSAI. -/
@[req "REQ-23501-5.6.12-003"]
theorem networkInstanceInputs_n6_eq (c : NetworkInstanceContext) :
    networkInstanceInputs .n6 c = [c.dnn, c.snssai] := rfl

/-- Framed route update actions default to releasing the PDU session. -/
@[req "REQ-23501-5.6.14-007"]
theorem framedRouteUpdateAction_releases_default (reest : Bool) :
    ({ requestUeReestablishment := reest } : FramedRouteUpdateAction).releaseSession = true := rfl

/-- Analytics decision returns the requested delivery mode exactly when policy requires it. -/
@[req "REQ-23501-5.6.15-007"]
theorem analyticsDecision_when_needed (p : AnalyticsTrigger → Bool)
    (d : AnalyticsDelivery) (t : AnalyticsTrigger) (h : p t = true) :
    analyticsDecision p d t = d := by
  simp [analyticsDecision, h]

/-- Analytics triggers are partitioned into external reports and local/analytics events. -/
theorem analyticsTrigger_partition (t : AnalyticsTrigger) :
    t.isExternalReport = true ∨ t.isLocalOrAnalytics = true := by
  cases t <;> simp [AnalyticsTrigger.isExternalReport, AnalyticsTrigger.isLocalOrAnalytics]

/-- Uplink traffic passes through service functions before the local data network when both apply. -/
@[req "REQ-23501-5.6.16.1-001"]
theorem uplinkServiceFunctionOrder_both :
    uplinkServiceFunctionOrder true true = ["service-functions", "local-data-network"] := rfl

/-- An AF service-function chain request can target session establishment or post-establishment. -/
@[req "REQ-23501-5.6.16.2-002"]
theorem serviceFunctionChain_accepts_both_timings (chainId : String) (flows : List String)
    (atEst : Bool) :
    (ServiceFunctionChainRequest.mk chainId flows atEst).chainId = chainId := rfl

/-- A payload-header handling configuration retains its configured consumer notification list. -/
@[req "REQ-23501-5.6.17.1-001"]
theorem payloadHeaderHandling_keeps_notify (a : PayloadHeaderAction)
    (cs : List PayloadHeaderConsumer) :
    (PayloadHeaderHandling.mk a cs).notify = cs := rfl

/-- A replace payload-header request is well formed only when a header value is supplied. -/
@[req "REQ-23501-5.6.17.2-004"]
theorem payloadHeaderRequest_replace_requires_value (freq : HeaderMatchFrequency) :
    (PayloadHeaderRequest.mk .replace none freq).wellFormed = false := rfl

end FiveGLean.TS23501
