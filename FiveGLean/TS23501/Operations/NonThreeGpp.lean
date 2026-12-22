/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.Discovery

/-!
# TS 23.501: non-3GPP access selection (clauses 6.3.6 and 6.3.12)

The selection procedures are modelled as functions returning the ordered list of
attempts a UE makes: the UE moves to the next entry when an attempt fails and
stops at the end of the list.
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Clause 6.3.6.1: selection information -/

inductive AccessNode where
  | n3iwf
  | epdg
  deriving DecidableEq, Repr

/-- The node type that is not `n`. -/
def AccessNode.other : AccessNode → AccessNode
  | .n3iwf => .epdg
  | .epdg => .n3iwf

structure SelectionEntry where
  plmn : Nat
  preference : AccessNode
  taiFqdn : Bool
  deriving DecidableEq, Repr

/-- The selection information: PLMNs in priority order, including the home PLMN,
and the "any PLMN" entry. -/
@[req "REQ-23501-6.3.6.1-003" "REQ-23501-6.3.6.1-004" "REQ-23501-6.3.6.1-005"]
structure SelectionInfo where
  entries : List SelectionEntry
  anyPlmn : SelectionEntry
  home : SelectionEntry
  homeIn : home ∈ entries

/-- The listed PLMNs in priority order. -/
def SelectionInfo.plmns (i : SelectionInfo) : List Nat := i.entries.map (·.plmn)

/-- The entry that applies to a PLMN: its own, else "any PLMN", which never matches the
home PLMN. -/
def SelectionInfo.entryFor (i : SelectionInfo) (hplmn p : Nat) : Option SelectionEntry :=
  (i.entries.find? (·.plmn == p)).or (if p == hplmn then none else some i.anyPlmn)

/-- UEs with only N3IWF connectivity follow the stand-alone procedure; UEs that also
support ePDG follow the combined one. -/
@[req "REQ-23501-6.3.6.1-001" "REQ-23501-6.3.6.1-002"]
def procedure (epdgCapable : Bool) : String := if epdgCapable then "6.3.6.3" else "6.3.6.2"

/-- In the home PLMN a configured ePDG identifier replaces the FQDN format. -/
@[req "REQ-23501-6.3.6.1-006"]
def epdgHomeAddress (configured : Option Nat) (fqdn : Nat) : Nat := configured.getD fqdn

/-- In the home PLMN the extended N3IWF identifier configuration has precedence over the
basic one, and either replaces the FQDN format. -/
@[req "REQ-23501-6.3.6.1-007"]
def n3iwfHomeAddress (extended basic : Option Nat) (fqdn : Nat) : Nat :=
  (extended.or basic).getD fqdn

/-! ## AMF check of the gateway (clauses 6.3.6.1 and 6.3.12.2) -/

/-- Whether a gateway supports the requested slices that the UE subscribes to. -/
def gatewaySuitable (supported subscribed requested : List Nat) : Bool :=
  (requested.filter subscribed.contains).all supported.contains

structure GatewayReject where
  policyUpdate : Bool
  targetInfo : Option Nat
  deriving DecidableEq, Repr

/-- With an unsuitable N3IWF or TNGF the AMF rejects the registration, updates the UE
policy first if the UE supports slice-based selection, and may name a target. -/
@[req "REQ-23501-6.3.6.1-008" "REQ-23501-6.3.6.1-009" "REQ-23501-6.3.6.1-010"
  "REQ-23501-6.3.6.1-011" "REQ-23501-6.3.6.1-012" "REQ-23501-6.3.12.2-010"
  "REQ-23501-6.3.12.2-011" "REQ-23501-6.3.12.2-012" "REQ-23501-6.3.12.2-013"
  "REQ-23501-6.3.12.2-014" "REQ-23501-6.3.12.2-015" "REQ-23501-6.3.12.2-016"
  "REQ-23501-6.3.6.1-014"]
def rejectFor (suitable sliceSelection : Bool) (target : Option Nat) : Option GatewayReject :=
  if suitable then none else some ⟨sliceSelection, target⟩

theorem suitable_not_rejected (s : Bool) (t : Option Nat) : rejectFor true s t = none := rfl

/-- The target information applies to the one selection just after the reject. -/
@[req "REQ-23501-6.3.6.1-013"]
def useTargetOnce (target : Option Nat) (used : Bool) : Option Nat := if used then none else target

/-! ## Clause 6.3.6.2: stand-alone N3IWF selection -/

/-- How many of the requested slices a configuration tuple supports. -/
def sliceOverlap (requested supported : List Nat) : Nat := (requested.filter supported.contains).length

/-- The configuration tuple (slices, value) that matches all, or else most, of the slices
the UE is going to request: used for the slice-specific prefix and the extended home
N3IWF identifiers. -/
@[req "REQ-23501-6.3.6.2-003"]
def bestSliceMatch (requested : List Nat) (config : List (List Nat × Nat)) :
    Option (List Nat × Nat) :=
  config.find? fun e =>
    config.all fun e' => sliceOverlap requested e'.1 ≤ sliceOverlap requested e.1

theorem bestSliceMatch_max (r : List Nat) (c : List (List Nat × Nat)) (e : List Nat × Nat)
    (h : bestSliceMatch r c = some e) :
    ∀ e' ∈ c, sliceOverlap r e'.1 ≤ sliceOverlap r e.1 := by
  intro e' he'
  have := List.find?_some h
  simp only [List.all_eq_true, decide_eq_true_eq] at this
  exact this e' he'

/-- TAI FQDNs are built from the 5GS TAI when registered to 5GS, else the EPS TAI. -/
@[req "REQ-23501-6.3.6.2-001" "REQ-23501-6.3.6.2-002" "REQ-23501-6.3.6.3-044"
  "REQ-23501-6.3.6.3-045" "REQ-23501-6.3.6.3-046" "REQ-23501-6.3.6.3-047"]
def taiFqdn (registered5Gs : Bool) : String := if registered5Gs then "5gs-tai" else "eps-tai"

/-- What the UE knows when it selects a PLMN. -/
structure PlmnContext where
  /-- The country the UE is in, `none` if it cannot determine it. -/
  country : Option Nat
  homeCountry : Nat
  hplmn : Nat
  /-- The PLMN the UE is registered to over 3GPP access. -/
  registered : Option Nat := none
  /-- PLMNs of the selection information in priority order. -/
  info : List Nat := []
  countryOf : Nat → Nat := fun _ => 0

/-- The registered PLMN, when the selection information includes it. -/
def PlmnContext.registeredListed (c : PlmnContext) : List Nat :=
  c.registered.toList.filter c.info.contains

/-- PLMNs tried in turn for an N3IWF: the HPLMN at home; abroad the registered PLMN if
listed, then the result of the DNS procedure of TS 23.402. -/
@[req "REQ-23501-6.3.6.2-004" "REQ-23501-6.3.6.2-005" "REQ-23501-6.3.6.2-006"
  "REQ-23501-6.3.6.2-007" "REQ-23501-6.3.6.3-002" "REQ-23501-6.3.6.3-003"]
def standaloneOrder (c : PlmnContext) (dns : List Nat) : List Nat :=
  match c.country with
  | none => []
  | some here =>
    if here == c.homeCountry then [c.hplmn]
    else (c.registeredListed ++ dns).eraseDups

theorem standalone_unknown_country (c : PlmnContext) (dns : List Nat) (h : c.country = none) :
    standaloneOrder c dns = [] := by
  simp [standaloneOrder, h]

theorem standalone_at_home (c : PlmnContext) (dns : List Nat) (h : c.country = some c.homeCountry) :
    standaloneOrder c dns = [c.hplmn] := by
  simp [standaloneOrder, h]

/-! ## Clause 6.3.6.2a: SNPN N3IWF selection -/

inductive SnpnN3iwf where
  | stop
  | configured
  | fromDns (candidates : List Nat)
  deriving DecidableEq, Repr

/-- The configured N3IWF is used in its own country, and abroad unless the visited country
mandates a local one. `dns` is `none` when no DNS response is received. -/
@[req "REQ-23501-6.3.6.2-008" "REQ-23501-6.3.6.2-009" "REQ-23501-6.3.6.2-010"
  "REQ-23501-6.3.6.2-011" "REQ-23501-6.3.6.2-012" "REQ-23501-6.3.6.2-013"
  "REQ-23501-6.3.6.2-014"]
def snpnSelect (country : Option Nat) (configuredCountry : Nat) (dns : Option (List Nat)) :
    SnpnN3iwf :=
  match country with
  | none => .stop
  | some here =>
    if here == configuredCountry then .configured
    else match dns with
      | none => .stop
      | some [] => .configured
      | some l => .fromDns l

theorem snpn_unknown_country_stops (cc : Nat) (dns : Option (List Nat)) :
    snpnSelect none cc dns = .stop := rfl

/-- Abroad, the configured N3IWF is used only after an empty DNS answer. -/
theorem snpn_abroad_configured_iff (here cc : Nat) (dns : Option (List Nat)) (h : here ≠ cc) :
    snpnSelect (some here) cc dns = .configured ↔ dns = some [] := by
  unfold snpnSelect
  cases dns with
  | none => simp [h]
  | some l => cases l <;> simp [h]

/-! ## Clause 6.3.6.3: combined N3IWF/ePDG selection -/

/-- The candidate list: the PLMNs of both DNS answers. -/
@[req "REQ-23501-6.3.6.3-016" "REQ-23501-6.3.6.3-017" "REQ-23501-6.3.6.3-018"
  "REQ-23501-6.3.6.3-019" "REQ-23501-6.3.6.3-020" "REQ-23501-6.3.6.3-021"
  "REQ-23501-6.3.6.3-023" "REQ-23501-6.3.6.3-024"]
def candidatePlmns (n3iwfAnswer epdgAnswer : List Nat) : List Nat :=
  (n3iwfAnswer ++ epdgAnswer).eraseDups

/-- The DNS part of the IMS procedure. Without any DNS response the UE stops. With an
empty candidate list it tries the listed PLMNs of the visited country, then the HPLMN.
Otherwise it tries candidates only: the registered one, then by priority, then the rest. -/
@[req "REQ-23501-6.3.6.3-022" "REQ-23501-6.3.6.3-025" "REQ-23501-6.3.6.3-026"
  "REQ-23501-6.3.6.3-027" "REQ-23501-6.3.6.3-028" "REQ-23501-6.3.6.3-029"
  "REQ-23501-6.3.6.3-030" "REQ-23501-6.3.6.3-031" "REQ-23501-6.3.6.3-032"]
def imsDnsOrder (c : PlmnContext) (here : Nat) (n3iwfDns epdgDns : Option (List Nat)) :
    List Nat :=
  match n3iwfDns, epdgDns with
  | none, none => []
  | _, _ =>
    let candidates := candidatePlmns (n3iwfDns.getD []) (epdgDns.getD [])
    if candidates.isEmpty then
      (c.info.filter fun p => c.countryOf p == here && p != c.hplmn) ++ [c.hplmn]
    else
      (c.registered.toList.filter candidates.contains ++ c.info.filter candidates.contains ++
        candidates).eraseDups

/-- PLMN order for an IMS service. -/
@[req "REQ-23501-6.3.6.3-001" "REQ-23501-6.3.6.3-004" "REQ-23501-6.3.6.3-005"
  "REQ-23501-6.3.6.3-006" "REQ-23501-6.3.6.3-007" "REQ-23501-6.3.6.3-008"
  "REQ-23501-6.3.6.3-009" "REQ-23501-6.3.6.3-010" "REQ-23501-6.3.6.3-015"]
def imsPlmnOrder (c : PlmnContext) (n3iwfDns epdgDns : Option (List Nat)) : List Nat :=
  match c.country with
  | none => []
  | some here =>
    if here == c.homeCountry then [c.hplmn]
    else (c.registeredListed ++ imsDnsOrder c here n3iwfDns epdgDns).eraseDups

theorem ims_unknown_country (c : PlmnContext) (a b : Option (List Nat)) (h : c.country = none) :
    imsPlmnOrder c a b = [] := by
  simp [imsPlmnOrder, h]

theorem ims_at_home (c : PlmnContext) (a b : Option (List Nat)) (h : c.country = some c.homeCountry) :
    imsPlmnOrder c a b = [c.hplmn] := by
  simp [imsPlmnOrder, h]

/-- When DNS names candidate PLMNs, nothing outside them is tried, not even the HPLMN. -/
theorem imsDnsOrder_candidates (c : PlmnContext) (here : Nat) (a b : List Nat)
    (hc : candidatePlmns a b ≠ []) :
    ∀ p ∈ imsDnsOrder c here (some a) (some b), p ∈ candidatePlmns a b := by
  intro p hp
  have he : (candidatePlmns a b).isEmpty = false := by
    simpa using hc
  simp only [imsDnsOrder, Option.getD_some, he, Bool.false_eq_true, ↓reduceIte,
    List.mem_eraseDups, List.mem_append, List.mem_filter, List.contains_iff_mem] at hp
  rcases hp with (h | h) | h
  · exact h.2
  · exact h.2
  · exact h

/-- Node types tried in one PLMN for an IMS service: the preferred one then the other,
only ePDG when the 5GS capability is disabled. -/
@[req "REQ-23501-6.3.6.3-033" "REQ-23501-6.3.6.3-034" "REQ-23501-6.3.6.3-035"
  "REQ-23501-6.3.6.3-036" "REQ-23501-6.3.6.3-037" "REQ-23501-6.3.6.3-038"
  "REQ-23501-6.3.6.3-039" "REQ-23501-6.3.6.3-040"]
def imsNodes (preference : AccessNode) (fiveGsDisabled : Bool) : List AccessNode :=
  if fiveGsDisabled then [.epdg] else [preference, preference.other]

/-- All attempts for an IMS service: both node types of a PLMN before the next PLMN. -/
def imsAttempts (preference : Nat → AccessNode) (fiveGsDisabled : Bool) (plmns : List Nat) :
    List (Nat × AccessNode) :=
  plmns.flatMap fun p => (imsNodes (preference p) fiveGsDisabled).map (p, ·)

theorem ims_disabled_only_epdg (pref : Nat → AccessNode) (plmns : List Nat) :
    ∀ x ∈ imsAttempts pref true plmns, x.2 = .epdg := by
  intro x hx
  simp only [imsAttempts, imsNodes, ↓reduceIte, List.mem_flatMap, List.map_cons, List.map_nil,
    List.mem_singleton] at hx
  obtain ⟨p, _, rfl⟩ := hx
  rfl

/-- All attempts for a non-IMS service: an N3IWF in every PLMN before any ePDG,
whatever the "Preference" parameter says. -/
@[req "REQ-23501-6.3.6.3-011" "REQ-23501-6.3.6.3-012" "REQ-23501-6.3.6.3-013"
  "REQ-23501-6.3.6.3-014" "REQ-23501-6.3.6.3-041" "REQ-23501-6.3.6.3-042"
  "REQ-23501-6.3.6.3-043"]
def nonImsAttempts (n3iwfPlmns epdgPlmns : List Nat) : List (Nat × AccessNode) :=
  n3iwfPlmns.map (·, .n3iwf) ++ epdgPlmns.map (·, .epdg)

theorem nonIms_n3iwf_first (n e : List Nat) (l1 l2 : List (Nat × AccessNode)) (x y : Nat × AccessNode)
    (h : nonImsAttempts n e = l1 ++ x :: l2) (hy : y ∈ l2) (hx : x.2 = .epdg) : y.2 = .epdg := by
  unfold nonImsAttempts at h
  rcases List.append_eq_append_iff.mp h with ⟨a, _, hr⟩ | ⟨a, hl, hr⟩
  · have : y ∈ e.map (·, AccessNode.epdg) := by
      rw [hr]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp this
    rfl
  · cases a with
    | nil =>
      have : y ∈ e.map (·, AccessNode.epdg) := by
        rw [List.nil_append] at hr
        rw [← hr]
        exact List.mem_cons_of_mem _ hy
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp this
      rfl
    | cons z a =>
      have hz : x = z := (List.cons.inj hr).1
      have : z ∈ n.map (·, AccessNode.n3iwf) := by
        rw [hl]
        exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp this
      rw [hz] at hx
      cases hx

/-! ## Clause 6.3.6.4: selection for emergency services -/

/-- Emergency selection starts when untrusted non-3GPP access is used for an emergency
session. -/
@[req "REQ-23501-6.3.6.4.1-001" "REQ-23501-6.3.6.4.1-002" "REQ-23501-6.3.6.4.1-003"]
def emergencyProcedure (epdgCapable : Bool) : String :=
  if epdgCapable then "6.3.6.4.3" else "6.3.6.4.2"

/-- An existing connection is reused if it is in the current country and the network
indicated emergency support; otherwise the UE releases it and selects again. -/
def reuseForEmergency (existingCountry : Option Nat) (current : Nat) (supported : Bool) : Bool :=
  existingCountry == some current && supported

/-- PLMNs for emergency services. At home with a UICC: the HPLMN. Abroad, or without a
UICC: the PLMNs that DNS names, by priority when selection information can be used. An
empty result means that the user is told no emergency session can be set up. -/
@[req "REQ-23501-6.3.6.4.2-001" "REQ-23501-6.3.6.4.2-002" "REQ-23501-6.3.6.4.2-003"
  "REQ-23501-6.3.6.4.2-005" "REQ-23501-6.3.6.4.3-002" "REQ-23501-6.3.6.4.3-003"
  "REQ-23501-6.3.6.4.3-004" "REQ-23501-6.3.6.4.3-010"]
def emergencyPlmnOrder (uicc atHome : Bool) (hplmn : Nat) (priority dns : List Nat) : List Nat :=
  if uicc && atHome then [hplmn]
  else ((if uicc then priority.filter dns.contains else []) ++ dns).eraseDups

/-- Without a UICC the selection information is not used. -/
theorem emergency_without_uicc (atHome : Bool) (h : Nat) (p p' dns : List Nat) :
    emergencyPlmnOrder false atHome h p dns = emergencyPlmnOrder false atHome h p' dns := rfl

/-- Abroad only PLMNs that DNS reports as supporting emergency services are tried. -/
theorem emergency_abroad_from_dns (uicc : Bool) (h : Nat) (pr dns : List Nat) :
    ∀ p ∈ emergencyPlmnOrder uicc false h pr dns, p ∈ dns := by
  intro p hp
  cases uicc <;>
    simp only [emergencyPlmnOrder, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      List.mem_eraseDups, List.nil_append, List.mem_append, List.mem_filter,
      List.contains_iff_mem] at hp
  · exact hp
  · rcases hp with h | h
    · exact h.2
    · exact h

/-- Node types in one PLMN. A UE with only N3IWF support tries an N3IWF. A combined UE
follows the preference if it has selection information, else N3IWF first, and tries the
other type before moving to another PLMN. -/
@[req "REQ-23501-6.3.6.4.2-004" "REQ-23501-6.3.6.4.2-006" "REQ-23501-6.3.6.4.3-001"
  "REQ-23501-6.3.6.4.3-005" "REQ-23501-6.3.6.4.3-006" "REQ-23501-6.3.6.4.3-007"
  "REQ-23501-6.3.6.4.3-008" "REQ-23501-6.3.6.4.3-009" "REQ-23501-6.3.6.4.3-011"
  "REQ-23501-6.3.6.4.3-012"]
def emergencyNodes (epdgCapable : Bool) (preference : Option AccessNode) : List AccessNode :=
  if !epdgCapable then [.n3iwf]
  else match preference with
    | none => [.n3iwf, .epdg]
    | some p => [p, p.other]

theorem emergency_combined_tries_both (pref : Option AccessNode) (n : AccessNode) :
    n ∈ emergencyNodes true pref := by
  rcases pref with _ | p
  · cases n <;> simp [emergencyNodes]
  · cases n <;> cases p <;> simp [emergencyNodes, AccessNode.other]

/-! ## Clause 6.3.12: trusted non-3GPP access selection -/

inductive Connectivity where
  | aaa
  | s2a
  | fiveG
  | aaa5gc
  deriving DecidableEq, Repr

/-- What a non-3GPP network advertises for one PLMN or SNPN. -/
structure Advertisement where
  plmn : Nat
  kinds : List Connectivity
  deriving Repr

/-- Why a UE may use trusted non-3GPP access: implementation criteria, configuration,
capability or the advertised lists. -/
@[req "REQ-23501-6.3.12.1-001" "REQ-23501-6.3.12.1-002" "REQ-23501-6.3.12.1-003"
  "REQ-23501-6.3.12.1-004" "REQ-23501-6.3.12.1-005"]
def useTrusted (criteria configured capable advertised : Bool) : Bool :=
  capable && (criteria || configured || advertised)

@[req "REQ-23501-6.3.12.1-006" "REQ-23501-6.3.12.1-007" "REQ-23501-6.3.12.1-008"
  "REQ-23501-6.3.12.1-010" "REQ-23501-6.3.12.1-012" "REQ-23501-6.3.12.1-014"
  "REQ-23501-6.3.12.2-018"]
def advertised (a : Advertisement) (k : Connectivity) : Bool := a.kinds.contains k

@[req "REQ-23501-6.3.12.1-009" "REQ-23501-6.3.12.1-011" "REQ-23501-6.3.12.1-013"]
def plmnList (l : List Advertisement) (k : Connectivity) : List Nat :=
  (l.filter (advertised · k)).map (·.plmn)

/-- The PLMNs reachable over trusted access: lists 2 and 3 only. -/
def trustedAvailable (l : List Advertisement) : List Nat :=
  (plmnList l .s2a ++ plmnList l .fiveG).eraseDups

inductive TrustedPlmn where
  /-- Use trusted access with this PLMN. -/
  | trusted (plmn : Nat)
  /-- Use the combined N3IWF/ePDG selection with the registered PLMN. -/
  | untrusted (plmn : Nat)
  /-- Stop; the UE may try untrusted access. -/
  | stop
  deriving DecidableEq, Repr

structure TrustedContext where
  atHome : Bool
  hplmn : Nat
  equivalentHome : List Nat := []
  registered : Option Nat := none
  /-- PLMNs of the untrusted access selection information. -/
  info : List Nat := []
  /-- Whether the visited country mandates a local PLMN: from DNS, a cached answer or
  local configuration. -/
  mustSelectVisited : Bool := false
  /-- User controlled then operator controlled PLMN selector lists. -/
  selector : List Nat := []

/-- The HPLMN if available, else an available equivalent HPLMN. -/
def TrustedContext.homeChoice (c : TrustedContext) (available : List Nat) : Option Nat :=
  (c.hplmn :: c.equivalentHome).find? available.contains

/-- Step 2 of the procedure: the PLMN. -/
@[req "REQ-23501-6.3.12.2-001" "REQ-23501-6.3.12.2-002" "REQ-23501-6.3.12.2-003"
  "REQ-23501-6.3.12.2-004" "REQ-23501-6.3.12.2-005"]
def trustedPlmn (c : TrustedContext) (available : List Nat) : TrustedPlmn :=
  match c.registered.filter available.contains with
  | some p => .trusted p
  | none =>
    match c.registered.filter c.info.contains with
    | some p => .untrusted p
    | none =>
      match (if c.atHome || !c.mustSelectVisited then c.homeChoice available else none) with
      | some p => .trusted p
      | none =>
        if c.atHome then .stop
        else match c.selector.find? available.contains with
          | some p => .trusted p
          | none => .stop

/-- A selected trusted PLMN is always one that some access network advertises. -/
theorem trustedPlmn_available (c : TrustedContext) (av : List Nat) (p : Nat)
    (h : trustedPlmn c av = .trusted p) : p ∈ av := by
  unfold trustedPlmn at h
  split at h
  · rename_i q hq
    cases h
    simpa using (Option.filter_eq_some_iff.mp hq).2
  · split at h
    · cases h
    · split at h
      · rename_i q hq
        cases h
        split at hq
        · exact List.contains_iff_mem.mp (List.find?_some (p := av.contains) hq)
        · cases hq
      · split at h
        · cases h
        · split at h
          · rename_i q hq
            cases h
            exact List.contains_iff_mem.mp (List.find?_some (p := av.contains) hq)
          · cases h

/-- Step 3 of the procedure: "5G connectivity" is preferred over "S2a connectivity". -/
@[req "REQ-23501-6.3.12.2-006" "REQ-23501-6.3.12.2-007" "REQ-23501-6.3.12.2-008"]
def preferredConnectivity (kinds : List Connectivity) : Option Connectivity :=
  if kinds.contains .fiveG then some .fiveG else if kinds.contains .s2a then some .s2a else none

theorem fiveG_preferred (k : List Connectivity) (h : .fiveG ∈ k) :
    preferredConnectivity k = some .fiveG := by
  simp [preferredConnectivity, h]

/-- Step 4: the highest priority access network that offers the connectivity to the PLMN. -/
@[req "REQ-23501-6.3.12.2-009"]
def trustedNetwork (prioritized : List (Nat × List Advertisement)) (plmn : Nat)
    (k : Connectivity) : Option Nat :=
  (prioritized.find? fun n => n.2.any fun a => a.plmn == plmn && advertised a k).map (·.1)

/-! ### Devices without 5GC NAS over WLAN (clause 6.3.12a) -/

/-- PLMN selection of a N5CW device over the advertised PLMN List-4. `selector` holds the
USIM selector lists, or the pre-configured list without a USIM. -/
@[req "REQ-23501-6.3.12.2-017" "REQ-23501-6.3.12.2-019" "REQ-23501-6.3.12.2-020"]
def n5cwPlmn (c : TrustedContext) (available : List Nat) : Option Nat :=
  match c.registered.filter available.contains with
  | some p => some p
  | none =>
    match (if c.atHome || !c.mustSelectVisited then c.homeChoice available else none) with
    | some p => some p
    | none => if c.atHome then none else c.selector.find? available.contains

/-- At home a N5CW device never selects a PLMN other than the HPLMN, an equivalent HPLMN
or the registered one. -/
theorem n5cw_at_home (c : TrustedContext) (av : List Nat) (p : Nat) (hh : c.atHome = true)
    (hr : c.registered = none) (h : n5cwPlmn c av = some p) :
    p ∈ c.hplmn :: c.equivalentHome := by
  simp only [n5cwPlmn, hr, Option.filter_none, hh, Bool.true_or, ↓reduceIte] at h
  split at h
  · rename_i q hq
    cases h
    exact List.mem_of_find?_eq_some hq
  · cases h

/-! ### 5G NSWO (clause 6.3.12b) -/

/-- The candidate networks of PLMN or SNPN List-5. -/
@[req "REQ-23501-6.3.12.2-021" "REQ-23501-6.3.12.2-022" "REQ-23501-6.3.12.2-023"
  "REQ-23501-6.3.12.2-024" "REQ-23501-6.3.12.2-026" "REQ-23501-6.3.12.2-027"]
def nswoList (l : List Advertisement) : List Nat := plmnList l .aaa5gc

/-- A decorated NAI is used towards a PLMN that is neither home nor equivalent home. -/
@[req "REQ-23501-6.3.12.2-025"]
def nswoNai (home selected : Nat) (equivalentHome : List Nat) : Bool :=
  selected != home && !equivalentHome.contains selected

@[req "REQ-23501-6.3.12.2-028" "REQ-23501-6.3.12.2-029" "REQ-23501-6.3.12.2-030"
  "REQ-23501-6.3.12.2-031" "REQ-23501-6.3.12.2-032" "REQ-23501-6.3.12.2-034"
  "REQ-23501-6.3.12.2-035"]
def nswoPick (l : List Advertisement) (homeOrCh : Nat) : Option Advertisement :=
  l.find? fun a => a.plmn == homeOrCh && advertised a .aaa5gc

/-- A UE configured for NSWO selects only networks that support it. -/
@[req "REQ-23501-6.3.12.2-033"]
def nswoOnly (configured : Bool) (l : List Advertisement) : List Nat :=
  if configured then nswoList l else l.map (·.plmn)

end FiveGLean.TS23501.Operations
