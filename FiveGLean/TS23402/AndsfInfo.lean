/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Basic

/-!
# TS 23.402 clauses 4.8.0 to 4.8.2, 8.5 and 10.1: the content of ANDSF information

The rules and preferences the ANDSF delivers, the evaluation of WLAN selection
criteria and of traffic filters, and the access network discovery request.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-! ## Validity conditions -/

/-- A condition of validity: a time window and a set of locations; an empty set means
everywhere. -/
structure Validity where
  from_ : Nat
  until_ : Nat
  areas : List String
  deriving DecidableEq, Repr

/-- Whether a rule or a piece of discovery information holds at a time and place. -/
@[req "REQ-23402-4.8.2.1.2-003" "REQ-23402-4.8.2.1.3-002"]
def Validity.holds (v : Validity) (now : Nat) (area : String) : Bool :=
  decide (v.from_ ≤ now) && decide (now < v.until_) && (v.areas.isEmpty || v.areas.contains area)

theorem Validity.expired (v : Validity) (now : Nat) (a : String) (h : v.until_ ≤ now) :
    v.holds now a = false := by
  simp [Validity.holds, Nat.not_lt.2 h]

/-! ## WLAN selection rules (WLANSP) -/

/-- A criterion of a group of selection criteria. -/
inductive Criterion where
  | preferredRoamingPartners (partners : List String)
  | maximumBssLoad (load : Nat)
  | preferredSsids (ssids : List String)
  | minimumBackhaulDownlink (kbps : Nat)
  deriving DecidableEq, Repr

/-- What the UE knows of a WLAN to evaluate criteria. -/
structure WlanFacts where
  ssid : String
  roamingPartners : List String
  bssLoad : Nat
  backhaulDownlink : Nat
  deriving DecidableEq, Repr

/-- Whether a WLAN fulfils one criterion. -/
def Criterion.met (w : WlanFacts) : Criterion → Bool
  | .preferredRoamingPartners p => w.roamingPartners.any p.contains
  | .maximumBssLoad l => decide (w.bssLoad ≤ l)
  | .preferredSsids s => s.contains w.ssid
  | .minimumBackhaulDownlink k => decide (k ≤ w.backhaulDownlink)

/-- A group is met when the WLAN meets every criterion of the group. -/
@[req "REQ-23402-4.8.2.1.6-003" "REQ-23402-4.8.2.1.6-004"]
def groupMet (w : WlanFacts) (group : List Criterion) : Bool := group.all (Criterion.met w)

/-- A rule is a prioritised list of groups; the WLAN ranks at the first group it meets. -/
@[req "REQ-23402-4.8.2.1.10-070"]
def rankOf (w : WlanFacts) (rule : List (List Criterion)) : Option Nat :=
  rule.findIdx? (groupMet w)

theorem rank_meets_group (w : WlanFacts) (r : List (List Criterion)) (i : Nat)
    (h : rankOf w r = some i) : ∃ g, r[i]? = some g ∧ groupMet w g = true := by
  obtain ⟨hi, hg, _⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨r[i], by simp [hi], hg⟩

/-- The example rule of the clause: preferred partners and BSS load, then preferred SSIDs, then
a backhaul threshold. -/
@[req "REQ-23402-4.8.2.1.6-005" "REQ-23402-4.8.2.1.6-006" "REQ-23402-4.8.2.1.6-007"
  "REQ-23402-4.8.2.1.6-008"]
def exampleRule : List (List Criterion) :=
  [[.preferredRoamingPartners ["partner1.com", "partner2.com"], .maximumBssLoad 60],
   [.preferredSsids ["myoperator1", "myoperator2"]],
   [.minimumBackhaulDownlink 2000]]

example : rankOf ⟨"x", ["partner2.com"], 30, 0⟩ exampleRule = some 0 := by decide
example : rankOf ⟨"myoperator2", [], 90, 0⟩ exampleRule = some 1 := by decide

/-! ## Who provisions which rules -/

/-- A UE that is not in SNPN access mode may hold WLANSP rules of several PLMNs; one that is may
hold rules of the subscribed or registered SNPN and of the Credential Holder. -/
@[req "REQ-23402-4.8.2.1.6-001" "REQ-23402-4.8.2.1.6-002"]
def acceptsWlanspFrom (snpnMode : Bool) (provider : String) (snpns : List String) : Bool :=
  !snpnMode || snpns.contains provider

/-- The home operator provides ISMP, ISRP, IARP, WLANSP, preferred VPLMN and Home Network
Preference information over the H-ANDSF, or pre-configures it in the UE. -/
inductive Provisioning where
  | hAndsf | preconfigured
  deriving DecidableEq, Repr

@[req "REQ-23402-4.8.2.1.2-006" "REQ-23402-4.8.2.1.4-015" "REQ-23402-4.8.2.1.5-011"
  "REQ-23402-4.8.2.1.6-009"]
def provisioningOf (viaServer : Bool) : Provisioning := if viaServer then .hAndsf else .preconfigured

@[req "REQ-23402-4.8.2.1.7-001" "REQ-23402-4.8.2.1.9-015" "REQ-23402-4.8.2.1.1-010"
  "REQ-23402-4.8.4-001"]
theorem provisioned_by_server : provisioningOf true = .hAndsf := rfl

/-- The UE may hold several valid rules of each kind, from HPLMN and, when roaming, VPLMN. -/
structure RuleSet where
  ismp : List Nat
  isrp : List Nat
  iarp : List Nat
  wlansp : List Nat
  deriving DecidableEq, Repr

@[req "REQ-23402-4.8.2.1.10-007" "REQ-23402-4.8.2.1.10-011"]
def RuleSet.merge (h v : RuleSet) : RuleSet :=
  ⟨h.ismp ++ v.ismp, h.isrp ++ v.isrp, h.iarp ++ v.iarp, h.wlansp ++ v.wlansp⟩

theorem RuleSet.merge_keeps_home (h v : RuleSet) : ∀ r ∈ h.ismp, r ∈ (h.merge v).ismp :=
  fun _ hr => List.mem_append_left _ hr

/-! ## Network preferences -/

/-- The Home Network Preferences: equivalent home providers, preferred providers, and the two
indications. -/
structure HomeNetworkPreferences where
  /-- Domain names; a name may contain a PLMN identity or not. -/
  ehsp : List String
  /-- Ordered by preference. -/
  pspl : List String
  prefersS2a : Bool
  prefer3gppRplmn : Bool
  deriving DecidableEq, Repr

@[req "REQ-23402-4.8.2.1.9-001" "REQ-23402-4.8.2.1.9-004" "REQ-23402-4.8.2.1.9-005"
  "REQ-23402-4.8.2.1.9-008"]
def HomeNetworkPreferences.empty : HomeNetworkPreferences := ⟨[], [], false, false⟩

/-- The rank of a provider in the PSPL, used for WLAN and PLMN selection. -/
@[req "REQ-23402-4.8.2.1.9-010" "REQ-23402-4.8.2.1.9-007" "REQ-23402-4.8.2.1.9-006"
  "REQ-23402-4.8.2.1.9-009"]
def HomeNetworkPreferences.psplRank (p : HomeNetworkPreferences) (provider : String) :
    Option Nat :=
  p.pspl.findIdx? (· == provider)

/-- The S2a connectivity preference and the preference for the 3GPP RPLMN. -/
@[req "REQ-23402-4.8.2.1.9-011" "REQ-23402-4.8.2.1.9-012" "REQ-23402-4.8.2.1.9-013"
  "REQ-23402-4.8.2.1.9-014"]
def HomeNetworkPreferences.useS2aAndRplmn (p : HomeNetworkPreferences) (roaming : Bool) :
    Bool × Bool :=
  (p.prefersS2a, roaming && p.prefer3gppRplmn)

theorem rplmn_only_when_roaming (p : HomeNetworkPreferences) :
    (p.useS2aAndRplmn false).2 = false := rfl

/-- The preferences come from the HPLMN, an equivalent PLMN or static configuration. -/
@[req "REQ-23402-4.8.2.1.9-002"]
def homePreferenceSources : List String := ["HPLMN", "equivalent HPLMN", "static provisioning"]

/-- The Visited Network Preferences: the providers equivalent to the providing PLMN. -/
structure VisitedNetworkPreferences where
  providedBy : String
  evsp : List String
  deriving DecidableEq, Repr

@[req "REQ-23402-4.8.2.1.10-001" "REQ-23402-4.8.2.1.10-003" "REQ-23402-4.8.2.1.10-004"
  "REQ-23402-4.8.2.1.10-005"]
def VisitedNetworkPreferences.usable (v : VisitedNetworkPreferences) (homes : List String) : Bool :=
  !homes.contains v.providedBy

/-- The EVSP serves PLMN selection over WLAN: a provider counts when listed. -/
@[req "REQ-23402-4.8.2.1.10-006"]
def VisitedNetworkPreferences.equivalent (v : VisitedNetworkPreferences) (p : String) : Bool :=
  v.evsp.contains p

/-- A UE may decide on a WLAN with S2a connectivity to the HPLMN, the RPLMN or both. -/
@[req "REQ-23402-4.8.2.1.10-062"]
def s2aWanted (toHplmn toRplmn : Bool) (hplmn rplmn : String) : List String :=
  (if toHplmn then [hplmn] else []) ++ (if toRplmn then [rplmn] else [])

/-- Attributes of WLANs not yet known are discovered, by ANQP or other procedures. -/
@[req "REQ-23402-4.8.2.1.10-069"]
def needsDiscovery (known : Bool) : Bool := !known

/-- Choosing a WLAN leaves 3GPP access available for circuit switched services. -/
@[req "REQ-23402-4.8.2.1.10-030"]
def accessesAfterSelection (wlanSelected : Bool) : List String :=
  if wlanSelected then ["WLAN", "3GPP for CS services"] else ["3GPP"]

theorem cs_over_3gpp_kept : "3GPP for CS services" ∈ accessesAfterSelection true := by decide

/-! ## Routing rules and traffic filters -/

/-- The fields of an IP flow a traffic filter may look at. -/
structure IpFlow where
  destinationAddress : String
  protocol : Nat
  sourcePort : Nat
  destinationPort : Nat
  trafficClass : Nat
  domainName : String
  application : String
  deriving DecidableEq, Repr

/-- A traffic filter; an absent field matches anything. -/
structure TrafficFilter where
  destinationAddress : Option String := none
  protocol : Option Nat := none
  sourcePort : Option Nat := none
  destinationPort : Option Nat := none
  trafficClass : Option Nat := none
  domainName : Option String := none
  application : Option String := none
  deriving DecidableEq, Repr

/-- Whether an optional field accepts a value. -/
def accepts {α : Type} [BEq α] (field : Option α) (value : α) : Bool := field.all (· == value)

/-- A filter matches a flow when every given field matches. -/
@[req "REQ-23402-4.8.2.1.4-006"]
def TrafficFilter.matches_ (f : TrafficFilter) (x : IpFlow) : Bool :=
  accepts f.destinationAddress x.destinationAddress && accepts f.protocol x.protocol &&
    accepts f.sourcePort x.sourcePort && accepts f.destinationPort x.destinationPort &&
    accepts f.trafficClass x.trafficClass && accepts f.domainName x.domainName &&
    accepts f.application x.application

theorem empty_filter_matches (x : IpFlow) : TrafficFilter.matches_ {} x = true := by
  simp [TrafficFilter.matches_, accepts]

/-- The rules of the Inter-System Routing Policy: IFOM (flows of one or any APN), MAPCON
(connections of APNs) and non-seamless offload. -/
inductive IsrpRule where
  | ifom (apn : Option Apn) (filter : TrafficFilter) (accesses : List String)
  | mapcon (apn : Apn) (accesses : List String)
  | nswo (filter : TrafficFilter) (allowed : Bool)
  deriving DecidableEq, Repr

/-- The access list of an ISRP rule may hold 3GPP access, WLAN and specific 3GPP RATs. -/
@[req "REQ-23402-4.8.2.1.4-001" "REQ-23402-4.8.2.1.4-005" "REQ-23402-4.8.2.1.4-007"
  "REQ-23402-4.8.2.1.4-012"]
def IsrpRule.accesses : IsrpRule → List String
  | .ifom _ _ l => l
  | .mapcon _ l => l
  | .nswo _ _ => []

/-- The rules select the preferred access for matching traffic, whatever the criterion: an APN,
a flow or an application. -/
@[req "REQ-23402-4.8.2.1.4-003"]
def preferredAccess (r : IsrpRule) (available : List String) : Option String :=
  r.accesses.find? available.contains

/-- The rules of the Inter-APN Routing Policy: a filter with a prioritised list of APNs, or an
offload rule. -/
inductive IarpRule where
  | forApn (filter : TrafficFilter) (apns : List Apn)
  | nswo (filter : TrafficFilter) (allowed : Bool)
  deriving DecidableEq, Repr

/-- The IARP decides which traffic goes to which PDN connection and which is offloaded. -/
@[req "REQ-23402-4.8.2.1.5-001" "REQ-23402-4.8.2.1.5-003"]
def IarpRule.apns : IarpRule → List Apn
  | .forApn _ l => l
  | .nswo _ _ => []

/-- A UE may receive ISRP rules whether or not it can use several accesses at once. -/
@[req "REQ-23402-4.8.2.1.4-002"]
def deliversIsrp (andsfHasIsrp _ueSimultaneous : Bool) : Bool := andsfHasIsrp

theorem delivery_ignores_capability (a b c : Bool) : deliversIsrp a b = deliversIsrp a c := rfl

/-! ## ANDSF queries (clauses 4.8 and 8.5) -/

/-- A request of the UE for assistance data: the location when available and the access
technology types wanted. -/
structure DiscoveryRequest where
  location : Option String
  technologies : List String
  deriving DecidableEq, Repr

/-- The request includes the UE location when it has it. -/
@[req "REQ-23402-8.5.1-003" "REQ-23402-4.8.0-006"]
def discoveryRequest (location : Option String) (technologies : List String) : DiscoveryRequest :=
  ⟨location, technologies⟩

/-- Without a location the ANDSF finds the UE by other means. -/
@[req "REQ-23402-8.5.1-004"]
def effectiveLocation (r : DiscoveryRequest) (otherMeans : String) : String :=
  r.location.getD otherMeans

/-- An access network the ANDSF knows. -/
structure AccessNetwork where
  technology : String
  area : String
  deriving DecidableEq, Repr

/-- The answer lists the access networks in the vicinity for the technologies asked (all when
none is named), and may bring new mobility policies. -/
@[req "REQ-23402-4.8.2.1.3-001" "REQ-23402-8.5.1-005"]
def discoveryAnswer (known : List AccessNetwork) (area : String) (r : DiscoveryRequest) :
    List AccessNetwork :=
  known.filter fun n => n.area == area && (r.technologies.isEmpty || r.technologies.contains n.technology)

theorem answer_in_area (k : List AccessNetwork) (a : String) (r : DiscoveryRequest) :
    ∀ n ∈ discoveryAnswer k a r, n.area = a := by
  intro n hn
  have := (List.mem_filter.1 hn).2
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

/-- The UE keeps the discovery information until new information replaces it. -/
@[req "REQ-23402-4.8.2.1.3-003"]
def retained (old new : Option (List AccessNetwork)) : Option (List AccessNetwork) :=
  new.orElse fun _ => old

/-- ANDSF may push: the policy is updated on network triggers or after a UE request. -/
@[req "REQ-23402-4.8.2.1.2-002" "REQ-23402-4.8.2.1.4-004"]
def updateTrigger (networkTrigger ueRequest : Bool) : Bool := networkTrigger || ueRequest

/-- The UE may scan and pick an access with the assistance data about accesses of the home or
equivalent PLMN, which may depend on its subscription. -/
@[req "REQ-23402-4.8.0-001" "REQ-23402-4.8.0-004" "REQ-23402-4.8.1-002"
  "REQ-23402-4.8.2.1.1-006"]
def assistance (andsfSupported : Bool) (subscribed : List AccessNetwork) :
    Option (List AccessNetwork) :=
  if andsfSupported then some subscribed else none

/-- The operator influences which access the UE moves to (connected) or reselects (idle). -/
@[req "REQ-23402-4.8.0-005"]
def operatorTarget (connected : Bool) (preferred : String) : String × String :=
  (if connected then "handover" else "reselection", preferred)

/-- The ANDSF may use the permanent identity, the HSS profile and subscription data to choose
what it sends. -/
@[req "REQ-23402-4.8.2.1.1-003" "REQ-23402-4.8.2.1.1-004" "REQ-23402-4.8.2.1.1-007"]
def selectBySubscription (identity : Option String) (authorised items : List String) : List String :=
  if identity.isSome then items.filter authorised.contains else items

/-- The ANDSF provides policies and discovery information of several kinds. -/
@[req "REQ-23402-4.8.2.1.1-005" "REQ-23402-10.1.1-001" "REQ-23402-10.1.1-002"]
def informationKinds : List String :=
  ["inter-system mobility policy", "access network discovery information"]

/-! ## Mobile WiMAX (clause 10.1.1) -/

/-- Operator rules say when mobility between mobile WiMAX and 3GPP access is allowed and which
is preferred. -/
structure MobilityPreference where
  toWimaxAllowed : Bool
  to3gppAllowed : Bool
  wimaxPreferred : Bool
  deriving DecidableEq, Repr

/-- The UE hands over to a discovered WiMAX access when it is preferred and allowed. -/
@[req "REQ-23402-10.1.1-003" "REQ-23402-10.1.1-004" "REQ-23402-10.1.1-006"
  "REQ-23402-10.1.1-007"]
def handoverToWimax (p : MobilityPreference) (discovered : Bool) : Bool :=
  discovered && p.wimaxPreferred && p.toWimaxAllowed

/-- From WiMAX the UE selects a neighbour 3GPP access and hands over to it when allowed. -/
@[req "REQ-23402-10.1.1-008"]
def handoverFromWimax (p : MobilityPreference) (neighbours : List String) : Option String :=
  if p.to3gppAllowed then neighbours.head? else none

/-- Discovery information about WiMAX networks near the UE is given when the location and the
information are known and the operator allows. -/
@[req "REQ-23402-10.1.1-005"]
def wimaxDiscovery (location : Option String) (allowed : Bool) (known : List AccessNetwork) :
    List AccessNetwork :=
  match location with
  | some a => if allowed then known.filter fun n => n.area == a && n.technology == "WiMAX" else []
  | none => []

theorem nothing_without_location (b : Bool) (k : List AccessNetwork) : wimaxDiscovery none b k = [] :=
  rfl

/-! ## Access network discovery by the UE (clause 8.5.1) -/

/-- Radios not connected to any access network may be powered down, and neighbour discovery with
network assistance starts when the policy allows mobility to another access technology. -/
@[req "REQ-23402-8.5.1-001" "REQ-23402-8.5.1-002" "REQ-23402-8.5.1-006"]
def startsDiscovery (mobilityAllowedTo : List String) : Bool := !mobilityAllowedTo.isEmpty

end FiveGLean.TS23402
