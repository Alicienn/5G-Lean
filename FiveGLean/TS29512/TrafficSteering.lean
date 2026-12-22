/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.PccRules

/-!
# TS 29.512 clause 4.2.6.2.6: traffic steering control

Steering in the N6-LAN and 5G-LAN type of services, and routing of traffic to a
local access of the data network.
-/

namespace FiveGLean.TS29512

/-! ## What the PCF may instruct (4.2.6.2.6) -/

/-- The traffic steering instructions of a decision. -/
structure SteeringRequest where
  /-- Steering to service functions in the N6-LAN or the 5G-LAN. -/
  n6Lan : Bool := false
  /-- Routing to a local data network identified by a DNAI. -/
  localDn : Bool := false
  /-- Whether the service functions come from AF influenced chaining. -/
  afChaining : Bool := false
  payloadHeaders : Bool := false
  deriving DecidableEq, Repr

/-- With "TSC"; both kinds together need "SFC"; in home routed roaming the header
handling is combined with AF influenced chaining only. -/
@[req "REQ-29512-4.2.6.2.6-001" "REQ-29512-4.2.6.2.6-002" "REQ-29512-4.2.6.2.6-003"
  "REQ-29512-4.2.6.2.6-004"]
def steeringAllowed (f : Features) (r : SteeringRequest) : Bool :=
  f.has "TSC" && (!(r.n6Lan && r.localDn) || f.has "SFC") && (!r.afChaining || f.has "SFC")

@[req "REQ-29512-4.2.6.2.6-005" "REQ-29512-4.2.6.2.6-006"]
def headerHandlingAllowed (f : Features) (homeRouted : Bool) (r : SteeringRequest) : Bool :=
  steeringAllowed f r && (!r.payloadHeaders || f.has "HeaderHandling") &&
    (!homeRouted || !r.payloadHeaders || (r.n6Lan && r.afChaining && !r.localDn))

/-- With "UeSatUeComm" the PCF may also subscribe to UP path events. -/
@[req "REQ-29512-4.2.6.2.6-007"]
def maySubscribeUpPath (f : Features) : Bool := f.has "UeSatUeComm"

/-! ## Steering in the N6-LAN (4.2.6.2.6.1) -/

/-- The traffic steering part of traffic control data. -/
structure SteeringPolicy where
  tcId : String
  trafficSteeringPolIdDl : Option String := none
  trafficSteeringPolIdUl : Option String := none
  metadata : Option String := none
  deriving DecidableEq, Repr

/-- A rule that refers to steering data: traffic identified by an application or
flows, with a policy identifier for at least one direction. -/
@[req "REQ-29512-4.2.6.2.6.1-001" "REQ-29512-4.2.6.2.6.1-002" "REQ-29512-4.2.6.2.6.1-004"]
def validSteeringRule (r : PccRuleData) (p : SteeringPolicy) : Bool :=
  r.refTcData == some p.tcId && (r.appId.isSome || !r.flowInfos.isEmpty) &&
    (p.trafficSteeringPolIdDl.isSome || p.trafficSteeringPolIdUl.isSome)

/-- The traffic control decision is included if not yet provided. -/
@[req "REQ-29512-4.2.6.2.6.1-003"]
def steeringDataToInclude (provided : List DataRef) (p : SteeringPolicy) : List DataRef :=
  if provided.contains ⟨.traffContDecs, p.tcId⟩ then [] else [⟨.traffContDecs, p.tcId⟩]

/-- What the PCF knows about an AF request for chaining. -/
structure AfChainingRequest where
  ueAddress : Option String := none
  sfcIds : List String := []
  metadata : Option String := none
  deriving DecidableEq, Repr

/-- The PDU session impacted by a request for an individual UE is found by
session binding on the address. -/
@[req "REQ-29512-4.2.6.2.6.1-005" "REQ-29512-4.2.6.2.6.1-006"]
def impactedSession (bind : String → Option Nat) (r : AfChainingRequest) : Option Nat :=
  r.ueAddress.bind bind

/-- Rules are generated from an AF request only when the subscription allows
chaining; the policy identifiers may come from the SFC identifiers, with the
metadata of the AF. -/
@[req "REQ-29512-4.2.6.2.6.1-007" "REQ-29512-4.2.6.2.6.1-008" "REQ-29512-4.2.6.2.6.1-009"
  "REQ-29512-4.2.6.2.6.1-010"]
def steeringFromAf (subscriptionAllows : Bool) (tcId : String) (dl ul : Bool)
    (r : AfChainingRequest) : Option SteeringPolicy :=
  if subscriptionAllows then
    some { tcId := tcId,
           trafficSteeringPolIdDl := if dl then r.sfcIds.head? else none,
           trafficSteeringPolIdUl := if ul then r.sfcIds.head? else none,
           metadata := r.metadata }
  else none

/-- Predefined rules may also be activated for steering. -/
@[req "REQ-29512-4.2.6.2.6.1-011"]
def activateSteeringRules (ids : List String) : List (String × Option PccRuleData) :=
  ids.map fun i => pccRulesEntry (.provide (activationEntry i none))

/-- The SMF reports invalid or unknown steering policies, or a failed
enforcement, with "TRAFFIC_STEERING_ERROR". -/
@[req "REQ-29512-4.2.6.2.6.1-012"]
def smfSteeringCheck (known : String → Bool) (enforced : Bool) (p : SteeringPolicy) :
    Option String :=
  if (p.trafficSteeringPolIdDl.toList ++ p.trafficSteeringPolIdUl.toList).all known &&
      enforced then none
  else some "TRAFFIC_STEERING_ERROR"

/-! ## Routing to a local access (4.2.6.2.6.2) -/

/-- A "RouteToLocation" instance. -/
structure RouteToLocation where
  dnai : String
  routeProfId : Option String := none
  routeInfo : Option String := none
  deriving DecidableEq, Repr

/-- Where the notification endpoint of a subscription comes from. -/
structure NotifTarget where
  notificationUri : String
  notifCorreId : String
  deriving DecidableEq, Repr

/-- The "upPathChgEvent" subscription. -/
structure UpPathChgEvent where
  dnaiChgType : String
  target : NotifTarget
  afAckInd : Option Bool := none
  deriving DecidableEq, Repr

/-- Data of an AF request on traffic routing. -/
structure AfRoutingRequest where
  ueAddress : Option String := none
  appRelocationImpossible : Bool := false
  easRediscovery : Bool := false
  preserveUeIp : Bool := false
  commonDnai : Bool := false
  commonEas : Bool := false
  simConnectivity : Bool := false
  simConnTermination : Option Nat := none
  considerN6Delay : Bool := false
  nefNotif : Option NotifTarget := none
  tfcCorrId : Option String := none
  commonEasAddresses : List String := []
  fqdnRange : Option String := none
  deriving DecidableEq, Repr

/-- The attributes of the rule and its traffic control data for local routing. -/
structure LocalRouting where
  routeToLocs : List RouteToLocation := []
  maxAllowedUpLat : Option Nat := none
  easIpReplaceInfos : List (String × String) := []
  upPathChgEvent : Option UpPathChgEvent := none
  outcomeEvent : Option NotifTarget := none
  simConnFailEvent : Option NotifTarget := none
  nscSuppFeats : Option String := none
  appReloc : Bool := false
  easRedisInd : Bool := false
  addrPreserInd : Bool := false
  traffCorreInd : Bool := false
  simConnInd : Bool := false
  simConnTerm : Option Nat := none
  n6DelayInd : Bool := false
  corrType : List String := []
  tfcCorreInfoNotif : Option NotifTarget := none
  tfcCorrId : Option String := none
  comEasAddr : List String := []
  fqdnRange : Option String := none
  deriving DecidableEq, Repr

/-- The session is found by binding on the UE address, and rules are generated
only when the subscription allows local routing. -/
@[req "REQ-29512-4.2.6.2.6.2-001" "REQ-29512-4.2.6.2.6.2-002" "REQ-29512-4.2.6.2.6.2-003"]
def localRoutingTarget (bind : String → Option Nat) (subscriptionAllows : Bool)
    (r : AfRoutingRequest) : Option Nat :=
  if subscriptionAllows then r.ueAddress.bind bind else none

/-- Routes with the latency bound under "AF_latency" and the EAS IP replacement
under "EASIPreplacement". -/
@[req "REQ-29512-4.2.6.2.6.2-004" "REQ-29512-4.2.6.2.6.2-005" "REQ-29512-4.2.6.2.6.2-006"
  "REQ-29512-4.2.6.2.6.2-024"]
def routingData (f : Features) (routes : List RouteToLocation) (latency : Option Nat)
    (eas : List (String × String)) (nsc : Option String) : LocalRouting :=
  { routeToLocs := routes
    maxAllowedUpLat := if f.has "AF_latency" then latency else none
    easIpReplaceInfos := if f.has "EASIPreplacement" then eas else []
    nscSuppFeats := nsc }

/-- A routing profile and explicit routing for a DNAI: one instance with both, or
two instances with the same DNAI. -/
@[req "REQ-29512-4.2.6.2.6.2-007"]
def routesFor (split : Bool) (dnai profile info : String) : List RouteToLocation :=
  if split then [{ dnai := dnai, routeProfId := some profile },
                 { dnai := dnai, routeInfo := some info }]
  else [{ dnai := dnai, routeProfId := some profile, routeInfo := some info }]

theorem routesFor_dnai (s d p i) : ∀ r ∈ routesFor s d p i, r.dnai = d := by
  intro r hr
  unfold routesFor at hr
  split at hr <;> simp at hr
  · rcases hr with rfl | rfl <;> rfl
  · subst hr; rfl

/-- Where the request came from. -/
inductive RoutingSource where
  | udr (notifUri notifCorreId : String)
  | afN5 (sub : NotifTarget)
  | pcscf
  deriving DecidableEq, Repr

/-- The notification target of each subscription: copied from the UDR data or the
AF request, or generated by the PCF for a P-CSCF request with "UeSatUeComm". -/
@[req "REQ-29512-4.2.6.2.6.2-011" "REQ-29512-4.2.6.2.6.2-012" "REQ-29512-4.2.6.2.6.2-013"
  "REQ-29512-4.2.6.2.6.2-014"]
def notifTarget (f : Features) (own : NotifTarget) : RoutingSource → Option NotifTarget
  | .udr u c => some ⟨u, c⟩
  | .afN5 s => some s
  | .pcscf => if f.has "UeSatUeComm" then some own else none

/-- The outcome and simultaneous connectivity failure subscriptions use the same
rule for their targets. -/
@[req "REQ-29512-4.2.6.2.6.2-017" "REQ-29512-4.2.6.2.6.2-018" "REQ-29512-4.2.6.2.6.2-019"
  "REQ-29512-4.2.6.2.6.2-021"]
def eventTarget : RoutingSource → Option NotifTarget
  | .udr u c => some ⟨u, c⟩
  | .afN5 s => some s
  | .pcscf => none

@[req "REQ-29512-4.2.6.2.6.2-022" "REQ-29512-4.2.6.2.6.2-023"]
theorem eventTarget_sources (u c : String) (s : NotifTarget) :
    eventTarget (.udr u c) = some ⟨u, c⟩ ∧ eventTarget (.afN5 s) = some s := ⟨rfl, rfl⟩

/-- The subscriptions requested by the AF, with the acknowledgement indication
under "URLLC" or "UeSatUeComm" and the other events under their features. -/
@[req "REQ-29512-4.2.6.2.6.2-008" "REQ-29512-4.2.6.2.6.2-009" "REQ-29512-4.2.6.2.6.2-010"
  "REQ-29512-4.2.6.2.6.2-016"]
def addSubscriptions (f : Features) (change : Option UpPathChgEvent)
    (outcome failure : Option NotifTarget) (d : LocalRouting) : LocalRouting :=
  { d with
    upPathChgEvent := change.map fun e =>
      { e with afAckInd := if f.has "URLLC" || f.has "UeSatUeComm" then e.afAckInd else none }
    outcomeEvent := if f.has "TraffRouteReqOutcome" then outcome else none
    simConnFailEvent := if f.has "SimConnFailure" then failure else none }

/-- With "SimConnFailure" the failure subscription carries its target. -/
@[req "REQ-29512-4.2.6.2.6.2-020"]
theorem addSubscriptions_failure (f c o n d) (h : f.has "SimConnFailure" = true) :
    (addSubscriptions f c o n d).simConnFailEvent = n := by simp [addSubscriptions, h]

/-- The notification of a UP path change goes from the SMF to the AF via the PCF
when the PCF gave its own address. -/
@[req "REQ-29512-4.2.6.2.6.2-015"]
def upPathNotificationPath : List String := ["SMF", "PCF", "AF"]

/-- The indications taken from the AF request, with their features. -/
@[req "REQ-29512-4.2.6.2.6.2-025" "REQ-29512-4.2.6.2.6.2-027" "REQ-29512-4.2.6.2.6.2-028"
  "REQ-29512-4.2.6.2.6.2-029"]
def addIndications (f : Features) (r : AfRoutingRequest) (d : LocalRouting) : LocalRouting :=
  { d with
    appReloc := r.appRelocationImpossible
    easRedisInd := f.has "EASDiscovery" && r.easRediscovery
    addrPreserInd := f.has "URLLC" && r.preserveUeIp
    traffCorreInd := r.commonDnai }

@[req "REQ-29512-4.2.6.2.6.2-030" "REQ-29512-4.2.6.2.6.2-031" "REQ-29512-4.2.6.2.6.2-032"]
def addEdgeIndications (f : Features) (r : AfRoutingRequest) (d : LocalRouting) :
    LocalRouting :=
  { d with
    simConnInd := f.has "SimultConnectivity" && r.simConnectivity
    simConnTerm := if f.has "SimultConnectivity" then r.simConnTermination else none
    n6DelayInd := f.has "N6DelayMeasurement" && r.considerN6Delay }

/-- Traffic correlation across a set of UEs with "CommonEASDNAI": the correlation
identifier, for a common EAS its addresses and FQDN range, and the notification
target of the NEF when given. -/
@[req "REQ-29512-4.2.6.2.6.2-033" "REQ-29512-4.2.6.2.6.2-034" "REQ-29512-4.2.6.2.6.2-035"
  "REQ-29512-4.2.6.2.6.2-036"]
def addCorrelation (f : Features) (r : AfRoutingRequest) (d : LocalRouting) : LocalRouting :=
  if f.has "CommonEASDNAI" && r.tfcCorrId.isSome && (r.commonDnai || r.commonEas) then
    { d with
      corrType := (if r.commonDnai then ["COMMON_DNAI"] else []) ++
        (if r.commonEas then ["COMMON_EAS"] else [])
      tfcCorrId := r.tfcCorrId
      comEasAddr := if r.commonEas then r.commonEasAddresses else []
      fqdnRange := if r.commonEas then r.fqdnRange else none
      tfcCorreInfoNotif := r.nefNotif }
  else d

/-- The rules follow the procedure of clause 4.2.6.2.1. -/
@[req "REQ-29512-4.2.6.2.6.2-037"]
def routingRules (rules : List PccRuleData) : MapChange PccRuleData :=
  pccRulesAttribute (rules.map .provide)

/-! ### Temporal and spatial validity -/

/-- Installation or removal of the rules according to the temporal validity. -/
@[req "REQ-29512-4.2.6.2.6.2-038"]
def temporalInstall (now start stop : Nat) (ids : List PccRuleData) : List RuleOperation :=
  if start ≤ now ∧ now < stop then ids.map .provide else ids.map fun r => .remove r.pccRuleId

/-- The area of interest subscribed for that is the spatial validity condition or
a part of it around the latest known location. -/
@[req "REQ-29512-4.2.6.2.6.2-039" "REQ-29512-4.2.6.2.6.2-040"]
def areaOfInterest (validity : List String) (near : String → Bool) : List String × List String :=
  (["PRA_CH"], validity.filter near)

theorem areaOfInterest_subset (v near) : (areaOfInterest v near).2 ⊆ v :=
  fun _ h => (List.mem_filter.1 h).1

/-- When the UE leaves the area the PCF may remove or update the rules. -/
@[req "REQ-29512-4.2.6.2.6.2-041"]
def onAreaLeft (remove : Bool) (rules updated : List PccRuleData) : List RuleOperation :=
  if remove then rules.map fun r => .remove r.pccRuleId else updated.map .provide

/-! ### Enforcement at the SMF -/

/-- What the SMF does with the local routing data, according to local policy. -/
@[req "REQ-29512-4.2.6.2.6.2-042" "REQ-29512-4.2.6.2.6.2-043" "REQ-29512-4.2.6.2.6.2-044"]
def keepUeAddress (ipSession : Bool) (d : LocalRouting) : Bool :=
  ipSession && d.addrPreserInd

/-- DNAI change is reported to the AF, with candidate DNAIs with
"CommonEASDNAI"; the target DNAI may imply an I-SMF change. -/
@[req "REQ-29512-4.2.6.2.6.2-045" "REQ-29512-4.2.6.2.6.2-046"]
def dnaiInformation (f : Features) (candDnaiInd : Bool) (selected : String)
    (candidates : List String) : String × List String :=
  (selected, if f.has "CommonEASDNAI" && candDnaiInd then candidates else [])

/-- A common DNAI for the correlated traffic: the only one given, otherwise one
chosen from the list. -/
@[req "REQ-29512-4.2.6.2.6.2-047" "REQ-29512-4.2.6.2.6.2-055" "REQ-29512-4.2.6.2.6.2-056"]
def commonDnaiChoice (select : List String → Option String) (d : LocalRouting) :
    Option String :=
  if d.traffCorreInd || d.corrType.contains "COMMON_DNAI" then
    match d.routeToLocs.map (·.dnai) with
    | [x] => some x
    | l => select l
  else none

/-- Simultaneous connectivity, kept at least for the given inactivity time. -/
@[req "REQ-29512-4.2.6.2.6.2-048" "REQ-29512-4.2.6.2.6.2-049"]
def mayRemoveSourcePsa (d : LocalRouting) (inactivity : Nat) : Bool :=
  !d.simConnInd || d.simConnTerm.all (· ≤ inactivity)

/-- Relocation may be needed to respect the latency bound. -/
@[req "REQ-29512-4.2.6.2.6.2-050"]
def relocationNeeded (d : LocalRouting) (latency : Nat) : Bool :=
  d.maxAllowedUpLat.any (· < latency)

/-- EAS IP replacement at the local PSA UPF: in the uplink the target address is
used towards the data network, in the downlink the source one towards the UE. -/
@[req "REQ-29512-4.2.6.2.6.2-051" "REQ-29512-4.2.6.2.6.2-052"]
def replaceEasAddress (d : LocalRouting) (uplink : Bool) (address : String) : String :=
  match d.easIpReplaceInfos.find? fun p => (if uplink then p.1 else p.2) == address with
  | some p => if uplink then p.2 else p.1
  | none => address

/-- The SMF may make the UE refresh its EAS information, and measure the N6
delay. -/
@[req "REQ-29512-4.2.6.2.6.2-053" "REQ-29512-4.2.6.2.6.2-054"]
def smfEdgeActions (d : LocalRouting) : List String :=
  (if d.easRedisInd then ["refresh EAS information at the UE"] else []) ++
    (if d.n6DelayInd then ["measure N6 delay"] else [])

/-- Common EAS: the FQDN range matches the DNS request, and then the common EAS
addresses may be given to the UE. -/
@[req "REQ-29512-4.2.6.2.6.2-057" "REQ-29512-4.2.6.2.6.2-058"]
def commonEasAnswer (d : LocalRouting) (inRange : String → Bool) (fqdn : String)
    (addresses : List String) : List String :=
  if d.corrType.contains "COMMON_EAS" && inRange fqdn then addresses else []

/-- The SMF notifies the information determined for the set of UEs. -/
@[req "REQ-29512-4.2.6.2.6.2-059"]
def smfCorrelationNotify (d : LocalRouting) (info : String) : Option (NotifTarget × String) :=
  d.tfcCorreInfoNotif.map fun t => (t, info)

/-- Invalid, unknown or unenforceable routes are reported with
"DNAI_STEERING_ERROR". -/
@[req "REQ-29512-4.2.6.2.6.2-060"]
def smfRoutingCheck (valid : RouteToLocation → Bool) (enforced : Bool) (d : LocalRouting) :
    Option String :=
  if d.routeToLocs.all valid && enforced then none else some "DNAI_STEERING_ERROR"

/-- The SMF keeps the DNAI chosen first for an application that cannot be
relocated. -/
@[req "REQ-29512-4.2.6.2.6.2-026"]
def chosenDnai (d : LocalRouting) (current : Option String) (candidate : String) : String :=
  if d.appReloc then current.getD candidate else candidate

end FiveGLean.TS29512
