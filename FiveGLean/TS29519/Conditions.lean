/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.519 clauses 5.4, 6.4 and 7.3: presence conditions of the data model

A representation is abstracted to the list of the names of the attributes it carries; each
condition of the attribute tables is a decidable check on that list and on the context it names.
-/

namespace FiveGLean.TS29519

/-- The names of the attributes present in a representation. -/
abbrev Attrs := List String

/-- `attr` is present whenever `c` holds. -/
def requiredWhen (c : Bool) (attr : String) (p : Attrs) : Bool := !c || p.contains attr

/-- `attr` is present only when `c` holds. -/
def onlyWhen (c : Bool) (attr : String) (p : Attrs) : Bool := !p.contains attr || c

/-- `attr` is present only together with one of `triggers`. -/
def onlyWith (attr : String) (triggers : List String) (p : Attrs) : Bool :=
  onlyWhen (triggers.any p.contains) attr p

theorem requiredWhen_true (attr : String) (p : Attrs) (h : requiredWhen true attr p = true) :
    attr ∈ p := by simpa [requiredWhen] using h

theorem onlyWhen_false (attr : String) (p : Attrs) (h : onlyWhen false attr p = true) :
    attr ∉ p := by simpa [onlyWhen] using h

/-! ## Feature negotiation attributes -/

/-- The situation of a message carrying a representation. -/
structure Exchange where
  /-- The request carried a list of supported features (attribute or `supp-feat` parameter). -/
  consumerSentFeatures : Bool
  /-- The UDR supports feature negotiation for this data. -/
  udrNegotiates : Bool := true
  deriving DecidableEq, Repr

/-- Feature negotiation takes place when the consumer sent its features and the UDR negotiates. -/
def Exchange.negotiates (x : Exchange) : Bool := x.consumerSentFeatures && x.udrNegotiates

/-- `suppFeat` of AM policy data, sponsor connectivity data and data for one UE: provided when the
consumer provided its features. -/
@[req "REQ-29519-5.4.2.2-005" "REQ-29519-5.4.2.8-001" "REQ-29519-5.4.2.28-001"]
def suppFeatOnRequest (x : Exchange) (p : Attrs) : Bool :=
  requiredWhen x.consumerSentFeatures "suppFeat" p

/-- `suppFeat` is present only when feature negotiation needs to take place (policy data). -/
@[req "REQ-29519-5.4.2.4-006" "REQ-29519-5.4.2.7-001" "REQ-29519-5.4.2.9-004"
  "REQ-29519-5.4.2.33-002"]
def suppFeatPolicy (x : Exchange) (p : Attrs) : Bool := onlyWhen x.negotiates "suppFeat" p

/-- The same for group policy data and application data. -/
@[req "REQ-29519-5.4.2.35-001" "REQ-29519-6.4.2.6-001" "REQ-29519-6.4.2.9-001"
  "REQ-29519-6.4.2.26-001"]
def suppFeatApplication (x : Exchange) (p : Attrs) : Bool := onlyWhen x.negotiates "suppFeat" p

/-- The same for service parameter data, AF requested QoS data and exposure data. -/
@[req "REQ-29519-6.4.2.15-004" "REQ-29519-6.4.2.18-002" "REQ-29519-7.3.2.2-001"
  "REQ-29519-7.3.2.3-001"]
def suppFeatExposure (x : Exchange) (p : Attrs) : Bool := onlyWhen x.negotiates "suppFeat" p

/-- The UDR supplies `suppFeat` when negotiation takes place: SM policy data, slice policy data,
MBS session policy data. -/
@[req "REQ-29519-5.4.2.5-001" "REQ-29519-5.4.2.29-001" "REQ-29519-5.4.2.31-001"
  "REQ-29519-5.2.19.3.1-002"]
def suppFeatSupplied (x : Exchange) (p : Attrs) : Bool := requiredWhen x.negotiates "suppFeat" p

/-- `suppFeat` of the query on AF requested QoS data sets, and of ECS address data echoed in the
response of a POST that carried it. -/
@[req "REQ-29519-6.2.21.3.1-006" "REQ-29519-6.2.11.3.1-007" "REQ-29519-6.4.2.23-002"]
def suppFeatEchoed (x : Exchange) (p : Attrs) : Bool := requiredWhen x.negotiates "suppFeat" p

/-- `supportedFeatures` of an Influence Data or AM Influence Data resource is supplied in the
response to a PUT or GET that carried features. -/
@[req "REQ-29519-6.4.2.2-017" "REQ-29519-6.4.2.2-018" "REQ-29519-6.4.2.16-004"
  "REQ-29519-6.4.2.16-005"]
def supportedFeaturesInResponse (x : Exchange) (p : Attrs) : Bool :=
  requiredWhen x.negotiates "supportedFeatures" p

/-- `supportedFeatures` of a subscription is provided in the POST request and in the creation
response. -/
@[req "REQ-29519-5.4.2.10-012" "REQ-29519-6.4.2.2-029" "REQ-29519-6.4.2.10-007"
  "REQ-29519-7.3.2.4-005"]
def supportedFeaturesInSubscription (p : Attrs) : Bool := requiredWhen true "supportedFeatures" p

/-! ## Attributes that depend on the context -/

/-- The optional echo of `resetIds` in the response of a successful creation: policy data. -/
@[req "REQ-29519-5.4.2.4-005" "REQ-29519-5.4.2.7-002" "REQ-29519-5.4.2.9-005"
  "REQ-29519-5.4.2.33-003"]
def resetIdsPolicy (createResponse : Bool) (p : Attrs) : Bool := onlyWhen createResponse "resetIds" p

/-- The same for subscriptions and Influence Data. -/
@[req "REQ-29519-5.4.2.10-013" "REQ-29519-6.4.2.2-015" "REQ-29519-6.4.2.2-030"
  "REQ-29519-6.4.2.6-002"]
def resetIdsSubscription (createResponse : Bool) (p : Attrs) : Bool :=
  onlyWhen createResponse "resetIds" p

/-- The same for BDT policy, IPTV configuration, application subscription and service parameter
data. -/
@[req "REQ-29519-6.4.2.7-002" "REQ-29519-6.4.2.9-003" "REQ-29519-6.4.2.10-008"
  "REQ-29519-6.4.2.15-006"]
def resetIdsApplication (createResponse : Bool) (p : Attrs) : Bool :=
  onlyWhen createResponse "resetIds" p

/-- The same for AM influence data and exposure data. -/
@[req "REQ-29519-6.4.2.16-007" "REQ-29519-7.3.2.2-002" "REQ-29519-7.3.2.3-002"
  "REQ-29519-7.3.2.4-006"]
def resetIdsExposure (createResponse : Bool) (p : Attrs) : Bool :=
  onlyWhen createResponse "resetIds" p

/-- `resUri` is only included in the HTTP GET response. -/
@[req "REQ-29519-6.4.2.2-014" "REQ-29519-6.4.2.7-001" "REQ-29519-6.4.2.9-002"
  "REQ-29519-6.4.2.15-005"]
def resUriOnlyInGet (getResponse : Bool) (p : Attrs) : Bool := onlyWhen getResponse "resUri" p

/-- `resUri` of AM influence data, and `self` of ECS address data when reading several entries. -/
@[req "REQ-29519-6.4.2.16-006" "REQ-29519-6.4.2.23-001"]
def linkInGet (getResponse multiple : Bool) (p : Attrs) : Bool :=
  onlyWhen getResponse "resUri" p && requiredWhen (getResponse && multiple) "self" p

/-- BDT data: `numOfUes`, `volPerUe` and `bdtpStatus` are present when available; the status is
included when the BDT policy is renegotiated. -/
@[req "REQ-29519-5.4.2.9-001" "REQ-29519-5.4.2.9-002" "REQ-29519-5.4.2.9-003"
  "REQ-29519-5.4.2.27-001"]
def bdtDataPresence (available : Attrs) (renegotiated : Bool) (p : Attrs) : Bool :=
  (["numOfUes", "volPerUe", "bdtpStatus"].all fun a => requiredWhen (available.contains a) a p) &&
    requiredWhen renegotiated "bdtpStatus" p

/-- PDTQ data: `numOfUes` is present when available. -/
@[req "REQ-29519-5.4.2.33-001"]
def pdtqDataPresence (available : Bool) (p : Attrs) : Bool := requiredWhen available "numOfUes" p

/-- Usage monitoring data: the start date is provided with a reset period. -/
@[req "REQ-29519-5.4.2.6-001"]
def usageLimitPresence (p : Attrs) : Bool := requiredWhen (p.contains "resetPeriod") "startDate" p

/-- AM influence data: a notification URI is present with `evSubs`. -/
@[req "REQ-29519-6.4.2.16-003"]
def amInfluenceNotifUri (p : Attrs) : Bool := requiredWhen (p.contains "evSubs") "notifUri" p

/-- What the NEF requests in an Influence Data or service parameter resource. -/
structure NefRequest where
  upPathChange : Bool := false
  uePolicyDelivery : Bool := false
  notAuthorized : Bool := false
  deriving DecidableEq, Repr

/-- UP path change notification: correlation identifier and URI. -/
@[req "REQ-29519-6.4.2.2-001" "REQ-29519-6.4.2.2-006"]
def upPathPresence (r : NefRequest) (p : Attrs) : Bool :=
  requiredWhen r.upPathChange "upPathChgNotifCorreId" p &&
    requiredWhen r.upPathChange "upPathChgNotifUri" p

/-- UE policy delivery outcome and not authorized parameters: correlation identifier and URI. -/
@[req "REQ-29519-6.4.2.15-001" "REQ-29519-6.4.2.15-002" "REQ-29519-6.4.2.15A-002"]
def deliveryPresence (r : NefRequest) (patch : Bool) (p : Attrs) : Bool :=
  let wanted := r.uePolicyDelivery || r.notAuthorized
  if patch then requiredWhen wanted "policDelivNotifUri" p
  else requiredWhen wanted "policDelivNotifCorreId" p &&
    requiredWhen r.uePolicyDelivery "policDelivNotifUri" p

/-- `urspInfluence` is deprecated in favour of `urspGuidance`: a new representation should use the
latter only. -/
@[req "REQ-29519-6.4.2.15A-001"]
def usesDeprecatedUrsp (p : Attrs) : Bool := p.contains "urspInfluence"

/-- `metadata` accompanies a service function chain identifier. -/
@[req "REQ-29519-6.4.2.2-003"]
def metadataPresence (p : Attrs) : Bool := onlyWith "metadata" ["sfcIdDl", "sfcIdUl"] p

/-- `simConnTerm` accompanies `simConnInd = true`. -/
@[req "REQ-29519-6.4.2.2-013"]
def simConnTermPresence (simConnInd : Bool) (p : Attrs) : Bool := onlyWhen simConnInd "simConnTerm" p

/-- Traffic correlation: type and identifier at first provisioning. -/
@[req "REQ-29519-6.4.2.20-001" "REQ-29519-6.4.2.20-002"]
def correlationFirst (first : Bool) (p : Attrs) : Bool :=
  requiredWhen first "corrType" p && requiredWhen first "tfcCorrId" p

/-- The common EAS attributes are provided only for correlation types including `COMMON_EAS`. -/
@[req "REQ-29519-6.4.2.20-003" "REQ-29519-6.4.2.20-004" "REQ-29519-6.4.2.20-005"]
def commonEasPresence (corrTypes : List String) (p : Attrs) : Bool :=
  ["comEasIpv4Addr", "comEasIpv6Addr", "fqdnRange"].all
    fun a => onlyWhen (corrTypes.contains "COMMON_EAS") a p

/-- Traffic filtering: IP packet filters or Ethernet packet filters are included when applicable. -/
@[req "REQ-29519-A.3-036" "REQ-29519-A.3-038" "REQ-29519-A.3-041" "REQ-29519-A.3-043"]
def trafficFiltersPresence (applicable : Bool) (p : Attrs) : Bool :=
  !applicable || p.contains "trafficFilters" || p.contains "ethTrafficFilters"

/-- `n6DelayInd`: whether the N6 delay is considered; absent means it is not. -/
@[req "REQ-29519-A.3-040" "REQ-29519-A.3-045"]
def considersN6Delay (n6DelayInd : Option Bool) : Bool := n6DelayInd.getD false

/-! ## Boolean indications of traffic influence data -/

/-- The boolean indications of `TrafficInfluData` and what `true` means: correlation by a common
DNAI, preservation of the UE IP address, temporary simultaneous connectivity. -/
structure InfluenceIndications where
  traffCorreInd : Option Bool := none
  addrPreserInd : Option Bool := none
  simConnInd : Option Bool := none
  deriving DecidableEq, Repr

/-- Whether the PDU sessions of the group are correlated by a common DNAI. -/
@[req "REQ-29519-6.4.2.2-004" "REQ-29519-6.4.2.2-005" "REQ-29519-6.4.2.2-020"]
def InfluenceIndications.correlate (i : InfluenceIndications) : Bool := i.traffCorreInd.getD false

/-- Whether the UE IP address is preserved. -/
@[req "REQ-29519-6.4.2.2-008" "REQ-29519-6.4.2.2-009" "REQ-29519-6.4.2.2-022"]
def InfluenceIndications.preserveAddress (i : InfluenceIndications) : Bool :=
  i.addrPreserInd.getD false

/-- Whether source and target PSA stay connected temporarily. -/
@[req "REQ-29519-6.4.2.2-011" "REQ-29519-6.4.2.2-012" "REQ-29519-6.4.2.2-024"]
def InfluenceIndications.keepBothPsa (i : InfluenceIndications) : Bool := i.simConnInd.getD false

/-- Edge relocation is needed when the measured user plane latency exceeds `maxAllowedUpLat`. -/
@[req "REQ-29519-6.4.2.2-010" "REQ-29519-6.4.2.2-023"]
def relocationNeeded (latency : Nat) (maxAllowedUpLat : Option Nat) : Bool :=
  maxAllowedUpLat.any (· < latency)

theorem no_relocation_without_limit (latency : Nat) : relocationNeeded latency none = false := rfl

/-- The policy of AM influence data lasts `policyDuration` seconds from `start`. -/
@[req "REQ-29519-6.4.2.16-001" "REQ-29519-6.4.2.17-001"]
def policyEnd (start : Nat) (policyDuration : Option Nat) : Option Nat :=
  policyDuration.map (start + ·)

/-- PFDs with an allowed delay are deployed within that time interval. -/
@[req "REQ-29519-6.4.2.6-003"]
def deployedInTime (received deployed : Nat) (allowedDelay : Option Nat) : Bool :=
  allowedDelay.all fun d => deployed ≤ received + d

/-! ## Presence reporting areas and maps keyed by an attribute -/

/-- A `PresenceInfo` element of a map, with the key under which it is stored. -/
structure PresenceEntry where
  key : String
  praId : Option String
  /-- The elements composing the area (tracking areas, cells, gNB identifiers). -/
  elements : List String := []
  /-- The area is dedicated to one UE (not a set of areas, not predefined). -/
  ueDedicated : Bool := false
  presenceState : Option String := none
  deriving DecidableEq, Repr

/-- Each element has a `praId` that is its key, lists its elements when UE dedicated, and has no
`presenceState`. The `praId` may name a presence reporting area set. -/
def PresenceEntry.wellFormed (e : PresenceEntry) : Bool :=
  e.praId == some e.key && (!e.ueDedicated || !e.elements.isEmpty) && e.presenceState.isNone

/-- `praInfos` of AM policy data. -/
@[req "REQ-29519-5.4.2.2-001" "REQ-29519-5.4.2.2-002" "REQ-29519-5.4.2.2-003"
  "REQ-29519-5.4.2.2-004"]
def amPraInfos (l : List PresenceEntry) : Bool := l.all (·.wellFormed)

/-- `praInfos` of a UE policy set. -/
@[req "REQ-29519-5.4.2.4-001" "REQ-29519-5.4.2.4-002" "REQ-29519-5.4.2.4-003"
  "REQ-29519-5.4.2.4-004"]
def uePolicyPraInfos (l : List PresenceEntry) : Bool := l.all (·.wellFormed)

/-- `praInfos` of SM policy data for a DNN. -/
@[req "REQ-29519-5.4.2.15-002" "REQ-29519-5.4.2.15-003" "REQ-29519-5.4.2.15-004"
  "REQ-29519-5.4.2.15-005"]
def smPraInfos (l : List PresenceEntry) : Bool := l.all (·.wellFormed)

theorem presence_no_state (l : List PresenceEntry) (h : amPraInfos l = true) (e : PresenceEntry)
    (he : e ∈ l) : e.presenceState = none := by
  have := List.all_eq_true.mp h e he
  simp [PresenceEntry.wellFormed] at this
  exact this.2

/-- A map whose keys are the value of an attribute of its values. -/
def keyedBy {α : Type} (key : α → String) (m : List (String × α)) : Bool :=
  m.all fun p => p.1 == key p.2

/-- `trafficDataSets` is keyed by the `setId` of each traffic data set. -/
@[req "REQ-29519-6.4.2.2-002" "REQ-29519-6.4.2.2-019"]
def trafficDataSetsKeyed (m : List (String × String)) : Bool := keyedBy id m

/-- `nscSuppFeats` is keyed by the service name of TS 29.510, such as `nsmf-event-exposure`. -/
@[req "REQ-29519-6.4.2.2-016"]
def nscSuppFeatsKeyed (serviceNames : List String) (m : List (String × String)) : Bool :=
  m.all fun p => serviceNames.contains p.1

/-- References to usage monitoring limits, each with the monitoring keys it may carry. -/
@[req "REQ-29519-5.4.2.15-001"]
def refUsageLimitsResolve (limitIds : List String) (refs : List (String × List String)) : Bool :=
  refs.all fun r => limitIds.contains r.1

/-! ## Identifiers and value formats -/

/-- A SUPI of this data model carries an IMSI or an NAI. -/
@[req "REQ-29519-6.4.1-002"]
def isImsiOrNaiSupi (s : String) : Bool :=
  (s.startsWith "imsi-" || s.startsWith "nai-") && s.length > 5

/-- The `lower-with-hyphen` convention of TS 29.501 for values used in a URI. -/
def isLowerWithHyphen (s : String) : Bool :=
  !s.isEmpty && s.toList.all fun c => ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '-'

/-- Identifiers of applied BDT policy, IPTV configuration, service parameter and AM influence
resources. -/
@[req "REQ-29519-6.2.10.2-002" "REQ-29519-6.2.12.2-002" "REQ-29519-6.2.16.2-002"
  "REQ-29519-6.2.18.2-002"]
def isDataResourceId (s : String) : Bool := isLowerWithHyphen s

/-- Identifiers of influence data and influence data subscriptions. -/
@[req "REQ-29519-6.2.6.2-002" "REQ-29519-6.2.8.2-002"]
def isInfluenceResourceId (s : String) : Bool := isLowerWithHyphen s

#guard isDataResourceId "iptv-config-1"
#guard !isDataResourceId "Config_1"

/-- A header value of RFC 9110 clause 6.3: no CR, LF or NUL. -/
def isHeaderValue (s : String) : Bool := s.toList.all fun c => c != '\r' && c != '\n' && c != '\x00'

/-- The `headers` of traffic influence data. -/
@[req "REQ-29519-6.4.2.2-007" "REQ-29519-6.4.2.2-021"]
def influenceHeaders (hs : List String) : Bool := hs.all isHeaderValue

/-- The `headers` of service parameter and AM influence data. -/
@[req "REQ-29519-6.4.2.15-003" "REQ-29519-6.4.2.15A-003" "REQ-29519-6.4.2.16-002"
  "REQ-29519-6.4.2.17-002"]
def policyHeaders (hs : List String) : Bool := hs.all isHeaderValue

/-- The `headers` of AF requested QoS data. -/
@[req "REQ-29519-6.4.2.18-001" "REQ-29519-6.4.2.19-001"]
def qosHeaders (hs : List String) : Bool := hs.all isHeaderValue

/-- A notification item carries a value of the type of the attribute named by its path, or `null`
(TS 29.519 clause 5.4.2.26). Types are given by their names. -/
@[req "REQ-29519-5.4.2.26-001" "REQ-29519-5.4.2.26-002"]
def notificationValueTyped (typeAtPath : String) (value : Option String) : Bool :=
  value.all (· == typeAtPath)

end FiveGLean.TS29519
