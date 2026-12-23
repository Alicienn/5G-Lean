/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Basic

/-!
# TS 23.402 clauses 4.8.0 to 4.8.2: access network discovery and selection

The ANDSF policies (ISMP, ISRP, IARP and WLANSP), which rule is active, how a
WLAN is selected, which NAI is built and how IP traffic is routed.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-! ## Sources of the information and precedence -/

/-- Where a piece of ANDSF information comes from. -/
inductive InfoSource where
  | andsfServer | uicc | preconfigured
  deriving DecidableEq, Repr

/-- The order of use: from the server first, then the UICC, then the ME. -/
def InfoSource.rank : InfoSource → Nat
  | .andsfServer => 0
  | .uicc => 1
  | .preconfigured => 2

/-- The most authoritative information among those available. -/
@[req "REQ-23402-4.8.2.1.1-011" "REQ-23402-4.8.2.1.1-012"
  "REQ-23402-4.8.2.1.1-013" "REQ-23402-4.8.2.1.1-014"]
def bestInformation {α : Type} (items : List (InfoSource × α)) : Option α :=
  ((items.mergeSort fun a b => decide (a.1.rank ≤ b.1.rank)).head?).map (·.2)

/-- A rule delivered by the H-ANDSF beats the pre-configured rule of the same kind. -/
def serverFirst {α : Type} (fromServer preconfigured : Option α) : Option α :=
  fromServer.orElse fun _ => preconfigured

/-- H-ANDSF provided ISMP, ISRP and IARP rules take precedence over pre-configured ones. -/
@[req "REQ-23402-4.8.2.1.2-007" "REQ-23402-4.8.2.1.4-016" "REQ-23402-4.8.2.1.5-012"]
theorem server_rules_first {α : Type} (a b : α) : serverFirst (some a) (some b) = some a := rfl

/-- So do WLANSP rules, the list of VPLMNs with preferred WLAN selection rules and the Home
Network Preferences. -/
@[req "REQ-23402-4.8.2.1.6-010" "REQ-23402-4.8.2.1.7-002" "REQ-23402-4.8.2.1.9-016"]
def effectiveConfig {α : Type} (fromServer preconfigured : Option α) : Option α :=
  serverFirst fromServer preconfigured

/-! ## Discovery information and policy delivery -/

/-- A policy held by the UE, from the PLMN that provided it. -/
structure Policy where
  fromVplmn : Bool
  priority : Nat
  /-- Where the policy is valid: the PLMN that provided it or an equivalent one. -/
  validIn : List String
  deriving Repr

/-- A policy of the VPLMN is valid only in that PLMN or one equivalent to it. -/
@[req "REQ-23402-4.8.0-008" "REQ-23402-4.8.0-009"]
def validAt (p : Policy) (plmn : String) : Bool := p.validIn.contains plmn

/-- The VPLMN does not provide Inter-APN Routing Policies (the V-ANDSF does not deliver IARP
to a roaming UE), and the UE ignores one that arrives. -/
@[req "REQ-23402-4.8.0-014" "REQ-23402-4.8.2.1.1-008" "REQ-23402-4.8.2.1.5-002"]
def acceptIarp (fromVplmn : Bool) : Bool := !fromVplmn

/-- The Home Network Preferences are accepted only from the HPLMN or an equivalent one. -/
@[req "REQ-23402-4.8.2.1.9-003"]
def acceptHomePreferences (fromHplmnOrEquivalent : Bool) : Bool := fromHplmnOrEquivalent

/-- The Visited Network Preferences are ignored when the HPLMN or an equivalent one provides
them. -/
@[req "REQ-23402-4.8.2.1.10-002"]
def acceptVisitedPreferences (fromHplmnOrEquivalent : Bool) : Bool := !fromHplmnOrEquivalent

theorem preferences_exclusive (b : Bool) : acceptHomePreferences b ≠ acceptVisitedPreferences b := by
  cases b <;> decide

/-- The information the ANDSF may give covers only accesses giving connectivity to the PLMN
that provides it (or an equivalent one). -/
@[req "REQ-23402-4.8.0-007" "REQ-23402-4.8.0-010"]
def discoveryList (accesses : List (String × List String)) (plmns : List String) : List String :=
  (accesses.filter fun a => a.2.any plmns.contains).map (·.1)

theorem discovery_connects (accesses : List (String × List String)) (plmns : List String)
    (n : String) (h : n ∈ discoveryList accesses plmns) :
    ∃ a ∈ accesses, a.1 = n ∧ ∃ p ∈ a.2, p ∈ plmns := by
  simp only [discoveryList, List.mem_map, List.mem_filter] at h
  obtain ⟨a, ⟨ha, hany⟩, rfl⟩ := h
  obtain ⟨p, hp, hc⟩ := List.any_eq_true.1 hany
  exact ⟨a, ha, rfl, p, hp, List.contains_iff_mem.1 hc⟩

/-- The ANDSF answers pull requests and may push; it limits what one answer carries and how
many requests it accepts. -/
@[req "REQ-23402-4.8.2.1.1-001" "REQ-23402-4.8.2.1.1-009" "REQ-23402-4.8.3-001"]
def andsfAnswer (requestsSeen limit : Nat) (items : List String) (maxItems : Nat) :
    Option (List String) :=
  if requestsSeen < limit then some (items.take maxItems) else none

theorem answer_bounded (seen limit maxItems : Nat) (items out : List String)
    (h : andsfAnswer seen limit items maxItems = some out) : out.length ≤ maxItems := by
  unfold andsfAnswer at h
  split at h
  · cases h
    exact List.length_take_le _ _
  · cases h

/-- The UE can retrieve both the H-ANDSF and the V-ANDSF address when roaming. -/
@[req "REQ-23402-4.8.4-002"]
def andsfAddresses (roaming : Bool) (home visited : String) : List String :=
  if roaming then [home, visited] else [home]

/-- The network lets the operator influence the access of an IP flow and of a PDN
connection for UEs able to use several accesses. -/
@[req "REQ-23402-4.8.0-002" "REQ-23402-4.8.0-003"]
def operatorSteers (ifomCapable mapconCapable : Bool) (preference : List String) :
    Option (List String) × Option (List String) :=
  (if ifomCapable then some preference else none,
    if mapconCapable then some preference else none)

/-- The selections a network selection mechanism could act on. -/
inductive SelectionKind where
  | wlanAccess | plmnOverWlan | plmn3gpp | network3gpp2 | iWlan
  deriving DecidableEq, Repr

/-- The discovery and selection procedures cover WLAN access selection and PLMN selection over
WLAN; they do not touch the 3GPP or 3GPP2 selection and are not used with I-WLAN. -/
@[req "REQ-23402-4.8.0-015" "REQ-23402-4.8.0-016"]
def andsfActsOn : SelectionKind → Bool
  | .wlanAccess | .plmnOverWlan => true
  | _ => false

theorem three_gpp_plmn_selection_untouched : andsfActsOn .plmn3gpp = false := rfl

/-- PLMN changes are no more frequent than the periodic selection attempt timer of the
USIM. -/
@[req "REQ-23402-4.8.0-017"]
def plmnChangeAllowed (lastChange now period : Nat) : Bool := decide (lastChange + period ≤ now)

theorem no_early_change (l n p : Nat) (h : n < l + p) : plmnChangeAllowed l n p = false := by
  simp [plmnChangeAllowed]; omega

/-- Privacy: the ANDSF gives location information only as regulation allows. -/
@[req "REQ-23402-4.8.2.1.1-002"]
def releaseLocation (regulationAllows : Bool) (location : String) : Option String :=
  if regulationAllows then some location else none

/-! ## Active rules (clauses 4.8.2.1.10 and 4.8.0) -/

/-- The highest priority valid rule; smaller numbers have higher priority. -/
def best (rules : List Policy) : Option Policy :=
  (rules.mergeSort fun a b => decide (a.priority ≤ b.priority)).head?

/-- The kinds of routing capability of the UE. -/
structure RoutingCapability where
  /-- Can route IP traffic over 3GPP access and WLAN at the same time. -/
  simultaneous : Bool
  deriving DecidableEq, Repr

/-- The kinds of active rules a UE selects: a UE that cannot route simultaneously uses ISMP
and ignores ISRP; a UE that can uses ISRP and ignores ISMP. Both use IARP and WLANSP. -/
@[req "REQ-23402-4.8.2.1.10-008" "REQ-23402-4.8.2.1.10-009"
  "REQ-23402-4.8.2.1.10-028" "REQ-23402-4.8.2.1.10-042"]
def activeKinds (c : RoutingCapability) : List String :=
  if c.simultaneous then ["ISRP", "IARP", "WLANSP"] else ["ISMP", "IARP", "WLANSP"]

theorem isrp_iff_simultaneous (c : RoutingCapability) :
    "ISRP" ∈ activeKinds c ↔ c.simultaneous = true := by
  cases c with | mk s => cases s <;> decide

/-- The inter-system mobility policy is for a UE that routes over one access at a time. -/
@[req "REQ-23402-4.8.2.1.2-001"]
theorem ismp_iff_single (c : RoutingCapability) :
    "ISMP" ∈ activeKinds c ↔ c.simultaneous = false := by
  cases c with | mk s => cases s <;> decide

/-- What a roaming UE knows when it chooses between rules of the HPLMN and the VPLMN. -/
structure RoamingSelection where
  /-- The user setting for preferring the HPLMN rules, when the user made one. -/
  userPrefersHplmn : Option Bool
  /-- The VPLMN is in the H-ANDSF list of VPLMNs with preferred WLAN selection rules. -/
  vplmnListed : Bool
  deriving Repr

/-- Whether the UE prefers the WLAN selection rules of the HPLMN: the user setting comes
first, else the HPLMN is preferred unless the VPLMN is listed. -/
@[req "REQ-23402-4.8.2.1.10-014" "REQ-23402-4.8.2.1.10-015" "REQ-23402-4.8.2.1.10-016"]
def prefersHplmn (r : RoamingSelection) : Bool :=
  r.userPrefersHplmn.getD (!r.vplmnListed)

theorem user_overrides (r : RoamingSelection) (b : Bool) (h : r.userPrefersHplmn = some b) :
    prefersHplmn r = b := by simp [prefersHplmn, h]

/-- Which PLMN's WLANSP and ISMP or ISRP rules are active: the preferred one when its WLANSP
rule matches an available WLAN, else the other one. -/
@[req "REQ-23402-4.8.2.1.10-017" "REQ-23402-4.8.2.1.10-018" "REQ-23402-4.8.2.1.10-019"]
def activeRulesPlmn (preferHplmn hplmnMatches vplmnMatches : Bool) : String :=
  if preferHplmn then (if hplmnMatches then "HPLMN" else "VPLMN")
  else (if vplmnMatches then "VPLMN" else "HPLMN")

/-- The same rule for a UE that prefers the HPLMN rules. -/
@[req "REQ-23402-4.8.2.1.10-021" "REQ-23402-4.8.2.1.10-022" "REQ-23402-4.8.2.1.10-023"]
theorem hplmn_preferred (v : Bool) :
    activeRulesPlmn true true v = "HPLMN" ∧ activeRulesPlmn true false v = "VPLMN" := ⟨rfl, rfl⟩

/-- A WLAN matching the preferred rule that becomes available is selected again with the
preferred rule. -/
@[req "REQ-23402-4.8.2.1.10-020" "REQ-23402-4.8.2.1.10-024"]
theorem reselect_when_available (p : Bool) :
    activeRulesPlmn p true true = if p then "HPLMN" else "VPLMN" := by cases p <;> rfl

/-- The IARP of a roaming UE is the HPLMN one; not roaming, all rules are the HPLMN ones by
priority. -/
@[req "REQ-23402-4.8.2.1.10-010" "REQ-23402-4.8.2.1.10-012" "REQ-23402-4.8.2.1.10-013"]
def activeIarp (rules : List Policy) : Option Policy := best (rules.filter fun p => !p.fromVplmn)

/-- At power-up, before registration, the WLANSP rules of the HPLMN are the valid ones and the
highest priority one is active. -/
@[req "REQ-23402-4.8.2.1.10-025"]
def powerUpRule (rules : List Policy) : Option Policy := best (rules.filter fun p => !p.fromVplmn)

/-- Rules of the two PLMNs: when both are received, the active rule is chosen as above. -/
@[req "REQ-23402-4.8.0-011" "REQ-23402-4.8.0-012" "REQ-23402-4.8.0-013"]
def activeRule (rules : List Policy) (preferHplmn hplmnMatches vplmnMatches : Bool) :
    Option Policy :=
  best <| rules.filter fun p =>
    p.fromVplmn == (activeRulesPlmn preferHplmn hplmnMatches vplmnMatches == "VPLMN")

/-! ## ISMP and the choice between WLAN and 3GPP access -/

/-- A prioritised access list of an ISMP rule: earlier is preferred. -/
abbrev AccessPriorities := List String

/-- The rank of an access in a list; `none` when the rule does not list it. -/
def rankIn (l : AccessPriorities) (a : String) : Option Nat := l.findIdx? (· == a)

/-- Whether `a` has higher priority than `b` in the rule. -/
def higherThan (l : AccessPriorities) (a b : String) : Bool :=
  match rankIn l a, rankIn l b with
  | some i, some j => decide (i < j)
  | some _, none => true
  | none, _ => false

/-- Where the UE connects to the EPC: over the most preferred available WLAN when it ranks
above 3GPP access, else over 3GPP access. -/
@[req "REQ-23402-4.8.2.1.10-038" "REQ-23402-4.8.2.1.10-039"
  "REQ-23402-4.8.2.1.10-040" "REQ-23402-4.8.2.1.10-041"]
def epcAccess (ismp : AccessPriorities) (preferredWlan : Option String) : String :=
  match preferredWlan with
  | some w => if higherThan ismp w "3GPP" then w else "3GPP"
  | none => "3GPP"

theorem lower_wlan_uses_3gpp (l : AccessPriorities) (w : String)
    (h : higherThan l w "3GPP" = false) : epcAccess l (some w) = "3GPP" := by
  simp [epcAccess, h]

example : epcAccess ["WLAN-A", "3GPP", "WLAN-B"] (some "WLAN-A") = "WLAN-A" := by decide
example : epcAccess ["WLAN-A", "3GPP", "WLAN-B"] (some "WLAN-B") = "3GPP" := by decide

/-- EPC connectivity is preferred over WLAN when the first entry of the rule is a WLAN. -/
@[req "REQ-23402-4.8.2.1.10-033" "REQ-23402-4.8.2.1.10-035"]
def wlanPreferred (ismp : AccessPriorities) : Bool := ismp.head? != some "3GPP" && !ismp.isEmpty

/-- With automatic selection the UE does not connect to EPC over an access the active ISMP
rule restricts. -/
@[req "REQ-23402-4.8.2.1.10-029"]
def mayConnect (automatic : Bool) (restricted : List String) (access : String) : Bool :=
  !automatic || !restricted.contains access

theorem restricted_refused (l : List String) (a : String) (h : l.contains a = true) :
    mayConnect true l a = false := by
  unfold mayConnect
  rw [h]
  rfl

/-- What a prioritised access list of ISMP or ISRP could be used for. -/
inductive ListPurpose where
  | ipRouting | pdnEstablishment | wlanSelection | ratSelection3gpp
  deriving DecidableEq, Repr

/-- The access lists serve EPC connectivity and routing only, never WLAN selection, and never
the selection of a 3GPP RAT. -/
@[req "REQ-23402-4.8.2.1.10-034" "REQ-23402-4.8.2.1.10-046" "REQ-23402-4.8.2.1.4-013"
  "REQ-23402-4.8.2.1.4-014"]
def accessListUsable : ListPurpose → Bool
  | .ipRouting | .pdnEstablishment => true
  | .wlanSelection | .ratSelection3gpp => false

theorem no_wlan_or_rat_selection :
    accessListUsable .wlanSelection = false ∧ accessListUsable .ratSelection3gpp = false :=
  ⟨rfl, rfl⟩

/-- The most preferred available access for EPC connectivity follows the active ISMP rule,
the WLANSP rule and the user preferences, the user preferences first. -/
@[req "REQ-23402-4.8.2.1.10-027" "REQ-23402-4.8.2.1.10-043"]
def selectAccess (userChoice : Option String) (ismp : AccessPriorities) (wlanByWlansp : Option String) :
    String :=
  userChoice.getD (epcAccess ismp wlanByWlansp)

/-- A UE connected to EPC over WLAN re-evaluates the WLAN, and moves when it fails the
criteria for an implementation-specific time. -/
@[req "REQ-23402-4.8.2.1.10-036" "REQ-23402-4.8.2.1.10-037"
  "REQ-23402-4.8.2.1.10-044" "REQ-23402-4.8.2.1.10-045"]
def reselectWlan (meetsCriteria : Bool) (failingFor limit : Nat) : Bool :=
  !meetsCriteria && decide (limit ≤ failingFor)

theorem keep_while_meeting (f l : Nat) : reselectWlan true f l = false := rfl

/-- A higher priority access in the vicinity is sought if the user preferences allow. -/
@[req "REQ-23402-4.8.2.1.10-026"]
def seekHigherPriority (higherNearby userAllows : Bool) : Bool := higherNearby && userAllows

/-! ## Routing of PDN connections and IP flows -/

/-- MAPCON: the PDN connection goes over WLAN when the selected WLAN ranks above 3GPP access,
else over 3GPP access. -/
@[req "REQ-23402-4.8.2.1.10-047" "REQ-23402-4.8.2.1.10-048"
  "REQ-23402-4.8.2.1.10-049" "REQ-23402-4.8.2.1.10-050"]
def pdnConnectionAccess (rule : AccessPriorities) (selectedWlan : Option String) : String :=
  epcAccess rule selectedWlan

/-- IFOM: an IP flow goes over the access that ranks first between the selected WLAN and 3GPP
access. -/
@[req "REQ-23402-4.8.2.1.10-053" "REQ-23402-4.8.2.1.10-054"]
def flowAccess (rule : AccessPriorities) (selectedWlan : Option String) : String :=
  epcAccess rule selectedWlan

/-- The routing of an outgoing IP flow. -/
inductive Route where
  /-- Non-seamless offload to the selected WLAN, outside any PDN connection. -/
  | offload
  /-- Inside the PDN connection to the APN. -/
  | pdn (apn : String)
  /-- Left to other rules. -/
  | byPriority
  deriving DecidableEq, Repr

/-- The kind of the rule that applies to the flow. -/
inductive AppliedRule where
  | nswo (allowedOnWlan : Bool)
  | forApn (apns : List String)
  | none_
  deriving Repr

/-- Routing of a flow by the applied rule: an NSWO rule offloads unless it prohibits the flow
on this WLAN, an IARP for APN rule uses the first APN with an existing connection, and a
rule whose APNs have no connection is not applied. -/
@[req "REQ-23402-4.8.2.1.10-055" "REQ-23402-4.8.2.1.10-056"
  "REQ-23402-4.8.2.1.5-009" "REQ-23402-4.1.5-001"]
def routeFlow (rule : AppliedRule) (existingApns : List String) : Route :=
  match rule with
  | .nswo true => .offload
  | .nswo false => .byPriority
  | .forApn apns =>
    match apns.find? existingApns.contains with
    | some a => .pdn a
    | none => .byPriority
  | .none_ => .byPriority

theorem apn_rule_needs_connection (apns ex : List String) (h : ∀ a ∈ apns, a ∉ ex) :
    routeFlow (.forApn apns) ex = .byPriority := by
  have : apns.find? ex.contains = none := by
    rw [List.find?_eq_none]
    exact fun a ha => by simpa using h a ha
  simp [routeFlow, this]

/-- Over 3GPP access the IARP and user preferences decide whether a flow goes into a PDN
connection; over WLAN they may also offload it. -/
@[req "REQ-23402-4.8.2.1.10-031" "REQ-23402-4.8.2.1.10-032"]
def iarpOutcomes (overWlan : Bool) : List String :=
  if overWlan then ["inside a PDN connection", "non-seamless offload"]
  else ["inside a PDN connection"]

theorem offload_only_over_wlan : "non-seamless offload" ∉ iarpOutcomes false := by decide

/-- The IFOM, NSWO and IARP rules are evaluated in priority order to pick the rule that
applies to a flow. -/
@[req "REQ-23402-4.8.2.1.10-051" "REQ-23402-4.8.2.1.10-052"]
def firstMatching {α : Type} (rules : List (Nat × (α → Bool) × AppliedRule)) (flow : α) :
    AppliedRule :=
  match (rules.mergeSort fun a b => decide (a.1 ≤ b.1)).find? (fun r => r.2.1 flow) with
  | some r => r.2.2
  | none => .none_

/-- NSWO rules may restrict or permit traffic in specific WLANs or in all of them. -/
@[req "REQ-23402-4.8.2.1.4-008" "REQ-23402-4.8.2.1.4-009" "REQ-23402-4.8.2.1.4-010"]
def offloadAllowed (onlyIn exceptIn : Option (List String)) (wlan : String) : Bool :=
  (onlyIn.map (·.contains wlan)).getD true && !(exceptIn.map (·.contains wlan)).getD false

/-- The IARP has the same two rules, APN rules and NSWO rules. -/
@[req "REQ-23402-4.8.2.1.5-005" "REQ-23402-4.8.2.1.5-006" "REQ-23402-4.8.2.1.5-007"]
def iarpNswoAllowed (onlyIn exceptIn : Option (List String)) (wlan : String) : Bool :=
  offloadAllowed onlyIn exceptIn wlan

theorem restriction_everywhere (l : List String) (w : String) (h : w ∈ l) :
    offloadAllowed none (some l) w = false := by
  simp [offloadAllowed, h]

/-! ## WLAN selection (clause 4.8.2b via 4.8.2.1.10) -/

/-- What an available WLAN offers. -/
structure Wlan where
  name : String
  /-- Priority of the best matching group of selection criteria; smaller is better. -/
  group : Nat
  s2aPlmns : List String
  emergency : Bool
  deriving Repr, DecidableEq

/-- The HomeNetwork attribute restricts the criteria to the WLANs that directly interwork with
the home operator. -/
@[req "REQ-23402-4.8.2.1.10-067" "REQ-23402-4.8.2.1.10-068"]
def scope (homeNetworkSet : Bool) (homeDirect all : List Wlan) : List Wlan :=
  if homeNetworkSet then homeDirect else all

/-- Selection by the WLANSP criteria: groups in priority order; for an emergency only WLANs
that support emergency services are listed. -/
@[req "REQ-23402-4.8.2.1.10-064" "REQ-23402-4.8.2.1.10-065" "REQ-23402-4.8.2.1.10-066"]
def prioritised (emergency : Bool) (wlans : List Wlan) : List Wlan :=
  (wlans.filter fun w => !emergency || w.emergency).mergeSort fun a b => decide (a.group ≤ b.group)

theorem emergency_only_emergency (ws : List Wlan) : ∀ w ∈ prioritised true ws, w.emergency := by
  intro w hw
  have := (List.mergeSort_perm _ _).mem_iff.1 hw
  simpa using (List.mem_filter.1 this).2

/-- Step 2: a UE that decides for S2a picks the best WLAN with S2a connectivity to the wanted
PLMN, and otherwise the best WLAN regardless of S2a. -/
@[req "REQ-23402-4.8.2.1.10-063" "REQ-23402-4.8.2.1.10-074" "REQ-23402-4.8.2.1.10-075"]
def step2 (wantsS2a : Option String) (list : List Wlan) : Option Wlan :=
  match wantsS2a with
  | some plmn => (list.find? fun w => w.s2aPlmns.contains plmn).orElse fun _ => list.head?
  | none => list.head?

theorem step2_prefers_s2a (plmn : String) (l : List Wlan) (w : Wlan)
    (h : l.find? (fun x => x.s2aPlmns.contains plmn) = some w) : step2 (some plmn) l = some w := by
  unfold step2
  dsimp only
  rw [h]
  rfl

/-- The UE learns the S2a connectivity of a WLAN and its support for emergency services from
the 3GPP Cellular Network and Emergency Services ANQP information. -/
@[req "REQ-23402-4.8.2.1.10-058" "REQ-23402-4.8.2.1.10-059" "REQ-23402-4.8.2.1.10-060"
  "REQ-23402-4.8.2.1.10-061"]
def discoverByAnqp (name : String) (group : Nat) (cellularInfo : List String)
    (emergencyInfo : Bool) : Wlan :=
  ⟨name, group, cellularInfo, emergencyInfo⟩

/-- The kinds of interworking of a WLAN with providers. -/
inductive Interworking where
  | hplmn | ehsp | pspl (rank : Nat) | rplmn | evsp | other
  deriving DecidableEq, Repr

/-- The order between equally ranked WLANs, for a UE that is not roaming or that does not
prefer the 3GPP RPLMN, and for one that does. -/
@[req "REQ-23402-4.8.2.1.10-076" "REQ-23402-4.8.2.1.10-077"
  "REQ-23402-4.8.2.1.10-078" "REQ-23402-4.8.2.1.10-079"]
def tieRank (preferRplmn : Bool) : Interworking → Nat
  | .rplmn => if preferRplmn then 0 else 3
  | .evsp => if preferRplmn then 1 else 3
  | .hplmn => if preferRplmn then 2 else 0
  | .ehsp => if preferRplmn then 2 else 1
  | .pspl _ => if preferRplmn then 2 else 2
  | .other => 3

theorem home_first_when_not_preferring :
    tieRank false .hplmn < tieRank false .ehsp ∧ tieRank false .ehsp < tieRank false (.pspl 0) := by
  decide

theorem rplmn_first_when_preferring : tieRank true .rplmn < tieRank true .evsp := by decide

/-- The NAI of the 3GPP based access authentication: the root NAI for a WLAN of the HPLMN,
else decorated with the realm of the provider. -/
inductive Nai where
  | root
  | decorated (realms : List String)
  deriving DecidableEq, Repr

/-- NAI construction after a WLAN is selected. -/
@[req "REQ-23402-4.8.2.1.10-081" "REQ-23402-4.8.2.1.10-082" "REQ-23402-4.8.2.1.10-083"]
def homeNai (direct : Interworking) (providerRealm : String) : Nai :=
  match direct with
  | .hplmn => .root
  | _ => .decorated [providerRealm]

/-- The NAI through the RPLMN or one of its equivalent providers. -/
@[req "REQ-23402-4.8.2.1.10-084" "REQ-23402-4.8.2.1.10-085" "REQ-23402-4.8.2.1.10-086"]
def roamingNai (direct : Interworking) (providerRealm rplmnRealm : String) : Nai :=
  match direct with
  | .rplmn => .decorated [rplmnRealm]
  | .evsp => .decorated [providerRealm, rplmnRealm]
  | _ => homeNai direct providerRealm

theorem home_wlan_root_nai (r : String) : homeNai .hplmn r = .root := rfl

/-- WLAN selection with a valid USIM and WLANSP policies follows the policies, the user
preferences and these procedures. -/
@[req "REQ-23402-4.8.2.1.10-057"]
def usesPolicies (validUsim hasWlansp : Bool) : Bool := validUsim && hasWlansp

end FiveGLean.TS23402
