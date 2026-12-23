/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Basic

/-!
# TS 23.402 clause 4.5: PDN GW, Serving GW and ePDG selection

The ePDG selection procedure of the UE (clauses 4.5.4.4 and 4.5.4.5) is modelled as a
function from what the UE knows and what DNS answers to the PLMN it tries next.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-! ## PDN GW selection (clauses 4.5.1 to 4.5.3) -/

/-- What the subscription context says about one APN for PDN GW selection. -/
structure PdnSubscription where
  apn : Apn
  vplmnAddressAllowed : Bool
  ueUsageType : Option Nat
  pgwIdentity : Option PgwId
  deriving Repr

/-- The PLMN whose PDN GW may be chosen: the visited one only if the subscription allows it. -/
@[req "REQ-23402-4.5.1-002"]
def pgwPlmn (s : PdnSubscription) (roaming : Bool) : String :=
  if roaming && s.vplmnAddressAllowed then "VPLMN" else "HPLMN"

theorem home_routed_without_permission (s : PdnSubscription) (h : s.vplmnAddressAllowed = false) :
    pgwPlmn s true = "HPLMN" := by simp [pgwPlmn, h]

/-- The HSS includes the UE Usage Type if any, and the ePDG or TWAN then selects the PDN GW
with it (dedicated core network selection of TS 23.401). -/
@[req "REQ-23402-4.5.1-001"]
def candidatePgws (usageType : Option Nat) (gateways : List (Nat × String)) : List String :=
  match usageType with
  | none => gateways.map (·.2)
  | some u => (gateways.filter fun g => g.1 == u).map (·.2)

/-- The protocol variants a PDN GW supports, as configured for the HPLMN or learnt from
DNS. -/
structure ProtocolSupport where
  gtp : Bool
  pmip : Bool
  deriving DecidableEq, Repr

/-- The S2a or S2b protocol chosen from the supported variants. -/
@[req "REQ-23402-4.5.1-003" "REQ-23402-4.5.1-004" "REQ-23402-4.5.1-005" "REQ-23402-4.5.1-006"]
def chooseProtocol (s : ProtocolSupport) (preferGtp : Bool) : Option MobilityProtocol :=
  if s.gtp && (preferGtp || !s.pmip) then some .gtp
  else if s.pmip then some .pmipv6
  else none

theorem chooseProtocol_supported (s : ProtocolSupport) (p : Bool) (m : MobilityProtocol)
    (h : chooseProtocol s p = some m) : (m = .gtp ∧ s.gtp) ∨ (m = .pmipv6 ∧ s.pmip) := by
  rcases s with ⟨g, q⟩
  cases g <;> cases q <;> cases p <;> simp_all [chooseProtocol]

/-- How the UE learns the PDN GW address for S2c. -/
@[req "REQ-23402-4.5.2-001"]
def discoveryMethod (fromIke fromDns homeAgentInAttachedPdn : Bool) : Option String :=
  if fromIke then some "IKEv2" else if fromDns then some "DNS"
  else if homeAgentInAttachedPdn then some "DHCP" else none

/-- What the network knows of an S2c user when deciding on a PDN GW reallocation. -/
structure S2cAttach where
  discoveredPgw : PgwId
  allocatedPgw : PgwId

/-- A reallocation is needed when the PDN GW the UE discovered for S2c differs from the one
allocated at the initial attach over network-based mobility. -/
@[req "REQ-23402-4.5.2-002" "REQ-23402-4.5.2-003" "REQ-23402-4.5.2-004"]
def needsReallocation (s : S2cAttach) : Bool := s.discoveredPgw != s.allocatedPgw

/-- A PDN GW found through DNS at an initial S2c attach may be sub-optimal; operator policy
may then redirect the UE to a better one. -/
@[req "REQ-23402-4.5.2-005" "REQ-23402-4.5.2-006"]
def optionalReallocation (operatorAllows : Bool) (discovered better : PgwId) : Option PgwId :=
  if operatorAllows && discovered != better then some better else none

/-- S8-S2a/b chaining is decided by the AAA proxy per HPLMN, and the chosen Serving GW
address goes to the mobile access gateway. -/
@[req "REQ-23402-4.5.3-001" "REQ-23402-4.5.3-002"]
def chaining (perHplmn : List (String × String)) (hplmn : String) : Option String :=
  (perHplmn.find? fun e => e.1 == hplmn).map (·.2)

/-! ## ePDG identifiers and configuration (clauses 4.5.4.2 and 4.5.4.3) -/

/-- The FQDN formats of an ePDG in a PLMN. -/
inductive EpdgFqdn where
  | operatorIdentifier (plmn : String)
  | areaIdentity (plmn : String) (area : Nat)
  deriving DecidableEq, Repr

/-- The UE builds the FQDN with the PLMN identity, and with the Tracking or Location Area
identity where location-specific selection applies. -/
@[req "REQ-23402-4.5.4.2-001" "REQ-23402-4.5.4.2-002"
  "REQ-23402-4.5.4.2-003" "REQ-23402-4.5.4.2-004"]
def buildFqdn (plmn : String) (area : Option Nat) : EpdgFqdn :=
  match area with
  | some a => .areaIdentity plmn a
  | none => .operatorIdentifier plmn

/-- An entry of the ePDG selection information: a PLMN, or "any PLMN", with its priority and
the FQDN format to use. -/
structure SelectionEntry where
  /-- `none` is the "any PLMN" entry. -/
  plmn : Option String
  priority : Nat
  areaBased : Bool
  deriving DecidableEq, Repr

/-- The ePDG configuration of the UE. -/
structure EpdgConfig where
  /-- The configured ePDG identifier (FQDN or IP address) in the HPLMN. -/
  identifier : Option PgwId
  selection : List SelectionEntry
  hplmn : String
  deriving Repr

/-- The entry that applies to the PLMN the UE is attached to: the specific one takes
precedence over "any PLMN", which never matches the HPLMN. -/
@[req "REQ-23402-4.5.4.3-003" "REQ-23402-4.5.4.3-005" "REQ-23402-4.5.4.3-006"]
def matchingEntry (c : EpdgConfig) (plmn : String) : Option SelectionEntry :=
  match c.selection.find? fun e => e.plmn == some plmn with
  | some e => some e
  | none => if plmn = c.hplmn then none else c.selection.find? fun e => e.plmn == none

theorem any_never_matches_home (c : EpdgConfig)
    (h : (c.selection.find? fun e => e.plmn == some c.hplmn) = none) :
    matchingEntry c c.hplmn = none := by simp [matchingEntry, h]

theorem specific_first (c : EpdgConfig) (p : String) (e : SelectionEntry)
    (h : (c.selection.find? fun x => x.plmn == some p) = some e) :
    matchingEntry c p = some e := by simp [matchingEntry, h]

/-! ## The selection procedure (clauses 4.5.4.4 and 4.5.4.5) -/

/-- The ePDG address the UE resolves in the HPLMN. -/
inductive HomeChoice where
  /-- The FQDN built from the selection information. -/
  | built (fqdn : EpdgFqdn)
  /-- The configured identifier (FQDN or IP address). -/
  | configured (id : PgwId)
  deriving DecidableEq, Repr

/-- In the HPLMN: the FQDN from the selection information if it lists the HPLMN, else the
configured identifier, else the Operator Identifier FQDN. -/
@[req "REQ-23402-4.5.4.4-006" "REQ-23402-4.5.4.4-007"
  "REQ-23402-4.5.4.4-008" "REQ-23402-4.5.4.4-009"]
def homeSelect (c : EpdgConfig) (area : Option Nat) : HomeChoice :=
  match c.selection.find? fun e => e.plmn == some c.hplmn with
  | some e => .built (buildFqdn c.hplmn (if e.areaBased then area else none))
  | none =>
    match c.identifier with
    | some i => .configured i
    | none => .built (.operatorIdentifier c.hplmn)

theorem home_fallback (c : EpdgConfig) (a : Option Nat) (h : c.selection = [])
    (hi : c.identifier = none) : homeSelect c a = .built (.operatorIdentifier c.hplmn) := by
  simp [homeSelect, h, hi]

/-- The situation in which the UE selects. -/
structure SelectionSituation where
  /-- The country of the UE, when it can determine it. -/
  country : Option String
  homeCountry : String
  /-- The PLMN the UE is registered to over 3GPP access. -/
  registeredPlmn : Option String

/-- What the DNS answers to the Visited Country FQDN. -/
inductive DnsAnswer where
  /-- No response: stop. -/
  | noResponse
  /-- Records naming the PLMNs allowed in the visited country; empty means no mandate. -/
  | records (plmns : List String)
  deriving DecidableEq, Repr

/-- The PLMNs of the selection information by decreasing priority (smaller number first). -/
def rankedPlmns (c : EpdgConfig) : List String :=
  ((c.selection.mergeSort fun a b => decide (a.priority ≤ b.priority)).filterMap (·.plmn))

/-- The candidate PLMNs, most preferred first, after the UE has located itself. `inCountry`
lists the PLMNs of the visited country. An empty list means the UE stops. -/
@[req "REQ-23402-4.5.4.4-001" "REQ-23402-4.5.4.4-003" "REQ-23402-4.5.4.4-005"]
def candidates (c : EpdgConfig) (s : SelectionSituation) (dns : DnsAnswer)
    (inCountry : String → Bool) : List String :=
  match s.country with
  | none => []
  | some country =>
    if country = s.homeCountry then [c.hplmn]
    else
      match dns with
      | .noResponse => []
      | .records [] => (rankedPlmns c).filter inCountry ++ [c.hplmn]
      | .records allowed =>
        let registered := match s.registeredPlmn with
          | some p => if allowed.contains p then [p] else []
          | none => []
        let listed := (rankedPlmns c).filter allowed.contains
        (registered ++ listed ++ allowed).eraseDups

/-- A UE that cannot determine its country stops the selection. -/
theorem unknown_country_stops (c : EpdgConfig) (s : SelectionSituation) (d : DnsAnswer)
    (f : String → Bool) (h : s.country = none) : candidates c s d f = [] := by
  simp [candidates, h]

/-- At home only the HPLMN is tried; if that fails the selection stops. -/
@[req "REQ-23402-4.5.4.4-006" "REQ-23402-4.5.4.4-010"]
theorem home_only_hplmn (c : EpdgConfig) (s : SelectionSituation) (d : DnsAnswer)
    (f : String → Bool) (h : s.country = some s.homeCountry) :
    candidates c s d f = [c.hplmn] := by
  simp [candidates, h]

/-- In a visited country the PLMN the UE is registered to over 3GPP access is tried first
when it matches an entry, and the DNS procedure follows when it fails or does not match. -/
@[req "REQ-23402-4.5.4.4-011" "REQ-23402-4.5.4.4-012" "REQ-23402-4.5.4.4-013"]
def visitedOrder (c : EpdgConfig) (registered : Option String) (dnsProcedure : List String) :
    List String :=
  match registered with
  | some p => if (matchingEntry c p).isSome then p :: dnsProcedure else dnsProcedure
  | none => dnsProcedure

theorem registered_match_first (c : EpdgConfig) (p : String) (l : List String)
    (h : (matchingEntry c p).isSome) : (visitedOrder c (some p) l).head? = some p := by
  simp [visitedOrder, h]

/-- A visited country that does not mandate an ePDG: the listed PLMNs of that country by
priority, then the HPLMN. -/
@[req "REQ-23402-4.5.4.5-001" "REQ-23402-4.5.4.5-003"
  "REQ-23402-4.5.4.5-004" "REQ-23402-4.5.4.5-005"]
theorem no_mandate_ends_at_home (c : EpdgConfig) (s : SelectionSituation)
    (f : String → Bool) (x : String) (h : s.country = some x) (hx : x ≠ s.homeCountry) :
    candidates c s (.records []) f = (rankedPlmns c).filter f ++ [c.hplmn] := by
  simp [candidates, h, hx]

/-- With no DNS response the UE stops the selection. -/
@[req "REQ-23402-4.5.4.5-002" "REQ-23402-4.5.4.5-016"]
theorem no_response_stops (c : EpdgConfig) (s : SelectionSituation) (f : String → Bool)
    (x : String) (h : s.country = some x) (hx : x ≠ s.homeCountry) :
    candidates c s .noResponse f = [] := by
  simp [candidates, h, hx]

/-- With a mandate only PLMNs named in the DNS answer are tried, the registered one first. -/
@[req "REQ-23402-4.5.4.5-009" "REQ-23402-4.5.4.5-010" "REQ-23402-4.5.4.5-012"]
theorem mandate_only_allowed (c : EpdgConfig) (s : SelectionSituation) (f : String → Bool)
    (x a : String) (rest : List String) (h : s.country = some x) (hx : x ≠ s.homeCountry) :
    ∀ p ∈ candidates c s (.records (a :: rest)) f, p ∈ a :: rest := by
  intro p hp
  simp only [candidates, h, hx, ite_false] at hp
  rw [List.mem_eraseDups] at hp
  rcases List.mem_append.1 hp with hp | hp
  · rcases List.mem_append.1 hp with hp | hp
    · revert hp
      cases s.registeredPlmn with
      | none => simp
      | some r =>
        intro hp
        dsimp only at hp
        split at hp
        case isTrue hr =>
          rw [List.mem_singleton.1 hp]
          exact List.contains_iff_mem.1 hr
        case isFalse => cases hp
    · exact List.contains_iff_mem.1 (List.mem_filter.1 hp).2
  · exact hp

/-- The listed PLMNs of the DNS answer are preferred by the priority of the selection
information, and the others are left to the implementation. -/
@[req "REQ-23402-4.5.4.5-013" "REQ-23402-4.5.4.5-014"]
def mandatedOrder (c : EpdgConfig) (allowed : List String) : List String :=
  (rankedPlmns c).filter allowed.contains ++ allowed.filter fun p => !(rankedPlmns c).contains p

theorem mandatedOrder_covers (c : EpdgConfig) (allowed : List String) :
    ∀ p ∈ allowed, p ∈ mandatedOrder c allowed := by
  intro p hp
  unfold mandatedOrder
  by_cases h : (rankedPlmns c).contains p = true
  · exact List.mem_append_left _
      (List.mem_filter.2 ⟨List.contains_iff_mem.1 h, List.contains_iff_mem.2 hp⟩)
  · exact List.mem_append_right _ (List.mem_filter.2 ⟨hp, by simpa using h⟩)

/-- Failing every candidate stops the selection. -/
@[req "REQ-23402-4.5.4.5-011" "REQ-23402-4.5.4.5-015"]
def firstReachable (reachable : String → Bool) (order : List String) : Option String :=
  order.find? reachable

theorem stop_iff_unreachable (r : String → Bool) (l : List String) :
    firstReachable r l = none ↔ ∀ p ∈ l, r p = false := by
  simp [firstReachable, List.find?_eq_none]

/-- Once a PLMN is chosen, its ePDG is addressed by the Operator Identifier FQDN. -/
@[req "REQ-23402-4.5.4.5-017"]
def chosenFqdn (plmn : String) : EpdgFqdn := .operatorIdentifier plmn

/-- In the HPLMN without a mandate the configured identifier or address is used, else the
Operator Identifier FQDN. -/
@[req "REQ-23402-4.5.4.5-006" "REQ-23402-4.5.4.5-007" "REQ-23402-4.5.4.5-008"]
def hplmnFallback (identifier : Option PgwId) (hplmn : String) : HomeChoice :=
  match identifier with
  | some i => .configured i
  | none => .built (.operatorIdentifier hplmn)

theorem hplmnFallback_total (i : Option PgwId) (h : String) :
    (∃ x, hplmnFallback i h = .configured x) ∨ hplmnFallback i h = .built (.operatorIdentifier h) := by
  cases i <;> simp [hplmnFallback]

/-! ## Emergency ePDG selection -/

/-- The emergency selection uses its own identifiers: the emergency ePDG identifier and the
Operator Identifier and area Emergency FQDNs, and the Visited Country Emergency FQDN. A UE
without a UICC ignores the ePDG configuration data. -/
@[req "REQ-23402-4.5.4.5-020" "REQ-23402-4.5.4.5-021"
  "REQ-23402-4.5.4.5-022" "REQ-23402-4.5.4.5-023"]
def emergencyConfig (normal : EpdgConfig) (emergencyIdentifier : Option PgwId) : EpdgConfig :=
  { normal with identifier := emergencyIdentifier }

/-- A UE with no UICC performs emergency selection with no configured data. -/
@[req "REQ-23402-4.5.4.5-024"]
def noUiccConfig (hplmn : String) : EpdgConfig := ⟨none, [], hplmn⟩

theorem no_uicc_uses_operator_fqdn (h : String) (a : Option Nat) :
    homeSelect (noUiccConfig h) a = .built (.operatorIdentifier h) := rfl

/-- The UE starts an emergency ePDG selection when WLAN is used for an emergency session, and
otherwise reuses its existing ePDG connection. -/
@[req "REQ-23402-4.5.4.5-018" "REQ-23402-4.5.4.5-019"]
def selectForEmergency (attachedSupportsEmergency sameCountry : Bool) : String :=
  if attachedSupportsEmergency && sameCountry then "reuse" else "select emergency ePDG"

/-- The UE builds the FQDN and resolves it with DNS. -/
@[req "REQ-23402-4.5.4.4-002"]
def resolveEpdg (dns : EpdgFqdn → List String) (plmn : String) (area : Option Nat) :
    List String :=
  dns (buildFqdn plmn area)

/-- The configuration the HPLMN may give: an ePDG identifier and the selection information with
a prioritised PLMN list, which may include the HPLMN. -/
@[req "REQ-23402-4.5.4.3-001" "REQ-23402-4.5.4.3-002" "REQ-23402-4.5.4.3-004"
  "REQ-23402-4.5.4.3-007"]
def configure (identifier : Option PgwId) (selection : List SelectionEntry) (hplmn : String) :
    EpdgConfig :=
  ⟨identifier, selection, hplmn⟩

/-! ## The home link detection (clause 4.5.6) -/

/-- Home link detection for an access interface is run before the first DSMIPv6 Binding Update
on it; otherwise the UE configuration decides when. -/
@[req "REQ-23402-4.5.6-001"]
def mayBindingUpdate (detectionDone : Bool) : Bool := detectionDone

theorem no_update_before_detection : mayBindingUpdate false = false := rfl

/-- The Home Network Prefix may come with the 3GPP attach by PCO or IKEv2. -/
@[req "REQ-23402-4.5.6-002"]
def hnpCarrier (ueSupportsPco : Bool) : String := if ueSupportsPco then "PCO" else "IKEv2"

end FiveGLean.TS23402
