/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Common

/-!
# TS 24.302 clauses 7.2.1 and 7.2.1A: selection of the ePDG

The whole selection procedure as a total function of the UE configuration, the country it is
in, its 3GPP attachment and the answer to the NAPTR query on the visited country, followed by
the DNS resolution of the chosen name. The FQDN strings are those of TS 23.003; here a name is
described by the format and the PLMN that build it.
-/

namespace FiveGLean.TS24302.EpdgSelection

open FiveGLean.Spec FiveGLean.TS24302
open FiveGLean.TS23003 (PlmnId)

/-! ## The configuration -/

/-- One entry of the ePDG selection information: a PLMN (`none` for "Any_PLMN") and the FQDN
format configured for it. The entries are in decreasing PLMN priority. -/
structure Entry where
  plmn : Option PlmnId
  format : Nat
  deriving DecidableEq, Repr

/-- The Home ePDG identifier (or Emergency ePDG identifier): an IP address, an FQDN or both. -/
structure HomeId where
  address : Option String
  fqdn : Option String
  deriving DecidableEq, Repr

structure Config where
  selection : Option (List Entry)
  home : Option HomeId
  emergencyHome : Option HomeId
  deriving DecidableEq, Repr

/-- Where the configuration comes from, in order of precedence. -/
inductive Source where
  | andsf | uicc | me
  deriving DecidableEq, Repr

/-- The information used: the ANDSF server's, else the UICC's, else the ME's. An ME without
UICC has no configuration for an emergency session (clause 7.2.1A). -/
@[req "REQ-24302-7.2.1.1-001" "REQ-24302-7.2.1.1-003" "REQ-24302-7.2.1.1-004"
  "REQ-24302-7.2.1.1-005"]
def chooseConfig (andsf uicc me : Option Config) : Option (Source × Config) :=
  (andsf.map (Source.andsf, ·)).or ((uicc.map (Source.uicc, ·)).or (me.map (Source.me, ·)))

theorem chooseConfig_precedence (a : Config) (u m : Option Config) :
    chooseConfig (some a) u m = some (.andsf, a) := rfl

/-- ANDSF information may also be pre-configured on the ME or the UICC, and is then used
without an ANDSF server. -/
@[req "REQ-24302-7.2.1.1-002" "REQ-24302-7.2.1.1-006"]
theorem chooseConfig_offline (u : Config) (m : Option Config) :
    chooseConfig none (some u) m = some (.uicc, u) := rfl

/-! ## The procedure -/

/-- The location of the UE. -/
inductive Location where
  | home | visited | unknown
  deriving DecidableEq, Repr

/-- A name or address to try. -/
inductive Target where
  /-- Operator Identifier FQDN format of a PLMN. -/
  | operatorId (p : PlmnId)
  /-- The format configured in the selection information for a PLMN. -/
  | configured (format : Nat) (p : PlmnId)
  | address (a : String)
  | fqdn (f : String)
  deriving DecidableEq, Repr

/-- A target with the flag that emergency formats are used to build it (clause 7.2.1A). -/
structure Choice where
  target : Target
  emergencyFormat : Bool
  deriving DecidableEq, Repr

/-- The visited country records of the NAPTR query on the Visited Country FQDN. -/
inductive Naptr where
  | noResponse
  | records (plmns : List PlmnId)
  deriving DecidableEq, Repr

/-- A set of records mandates an ePDG in the visited country, an empty one does not. -/
@[req "REQ-24302-7.2.1.4-001" "REQ-24302-7.2.1.4-002" "REQ-24302-7.2.1.4-003"]
def mandates : Naptr → Option Bool
  | .noResponse => none
  | .records l => some (!l.isEmpty)

structure Ue where
  location : Location
  hplmn : PlmnId
  /-- The PLMN the UE is attached to via 3GPP access. -/
  attached : Option PlmnId
  usesWlan : Bool
  emergency : Bool
  hasUicc : Bool
  /-- A PLMN identity obtained by implementation specific means. -/
  implementationPlmn : Option PlmnId
  inVisitedCountry : PlmnId → Bool

/-- The result of the procedure. -/
inductive Result where
  | select (c : Choice)
  /-- The country cannot be determined: the selection stops. -/
  | stop
  /-- No DNS response: the selection procedure is terminated. -/
  | terminate
  /-- Clause 7.2.1.3 gives no rule (see AMB-2430201). -/
  | unspecified
  deriving DecidableEq, Repr

/-- The entry of the selection information for a PLMN. -/
def entryFor (es : List Entry) (p : PlmnId) : Option Entry := es.find? (·.plmn == some p)

/-- The configuration with the emergency identifier in place of the home identifier. -/
def homeId (u : Ue) (c : Config) : Option HomeId :=
  if u.emergency then c.emergencyHome else c.home

/-- The target of a Home ePDG identifier: the address, else the FQDN. -/
def ofHomeId (h : HomeId) : Option Target := (h.address.map Target.address).or (h.fqdn.map .fqdn)

/-- Selection in the HPLMN when no entry is used: the Home ePDG identifier, else the Operator
Identifier FQDN of the HPLMN (of an implementation PLMN identity for an emergency of a UE
without UICC). -/
def homeFallback (u : Ue) (c : Option Config) : Target :=
  match c.bind (homeId u) |>.bind ofHomeId with
  | some t => t
  | none =>
    if u.emergency && !u.hasUicc then .operatorId (u.implementationPlmn.getD u.hplmn)
    else .operatorId u.hplmn

/-- The procedure in the home country (step 1). -/
def inHome (u : Ue) (c : Option Config) : Target :=
  match (c.bind (·.selection)).bind (entryFor · u.hplmn) with
  | some e => .configured e.format u.hplmn
  | none => homeFallback u c

/-- The highest priority PLMN of the selection information among some candidates. -/
def bestOf (es : List Entry) (candidates : List PlmnId) : Option (Entry × PlmnId) :=
  es.findSome? fun e => e.plmn.bind fun p => if candidates.contains p then some (e, p) else none

/-- A mandated selection among the PLMNs of the DNS response (step 2 b i). -/
def mandated (u : Ue) (c : Option Config) (records : List PlmnId) : Option Target :=
  match u.attached.filter (records.contains ·) with
  | some v => some (.operatorId v)
  | none =>
    match (c.bind (·.selection)).bind (bestOf · records) with
    | some (e, p) => some (.configured e.format p)
    | none => records.head?.map .operatorId

/-- A selection that is not mandatory (step 2 b ii): the highest priority PLMN of the visited
country in the selection information, else the HPLMN. -/
def notMandated (u : Ue) (c : Option Config) : Target :=
  let visited := (c.bind (·.selection)).bind fun es =>
    es.findSome? fun e => e.plmn.bind fun p =>
      if u.inVisitedCountry p then some (e, p) else none
  match visited with
  | some (e, p) => .configured e.format p
  | none => homeFallback u c

/-- Step 2 b: whether the NAPTR query is needed. -/
def needsQuery (u : Ue) (c : Option Config) : Bool :=
  (u.attached.isNone && u.usesWlan) || c.isNone || (c.bind (·.selection)).isNone ||
    (u.attached.any fun v => (c.bind (·.selection)).all fun es =>
      (entryFor es v).isNone && !es.any (·.plmn.isNone))

/-- Step 2 a: the entry of the VPLMN, else "Any_PLMN". -/
def vplmnEntry (u : Ue) (c : Option Config) : Option Target :=
  match u.attached, c.bind (·.selection) with
  | some v, some es =>
    match entryFor es v with
    | some e => some (.configured e.format v)
    | none => (es.find? (·.plmn.isNone)).map fun e => .configured e.format v
  | _, _ => none

/-- The configuration the procedure sees: none for an emergency session of an ME without
UICC. -/
def effective (u : Ue) (config : Option Config) : Option Config :=
  if u.emergency && !u.hasUicc then none else config

/-- The procedure of clause 7.2.1.3, with clause 7.2.1A applied to the configuration. -/
def select (u : Ue) (config : Option Config) (naptr : Naptr) : Result :=
  let c := effective u config
  let mk (t : Target) : Result := .select ⟨t, u.emergency⟩
  match u.location with
  | .unknown => .stop
  | .home => mk (inHome u c)
  | .visited =>
    match vplmnEntry u c with
    | some t => mk t
    | none =>
      if needsQuery u c then
        match naptr with
        | .noResponse => .terminate
        | .records [] => mk (notMandated u c)
        | .records (p :: ps) => match mandated u c (p :: ps) with
          | some t => mk t
          | none => .unspecified
      else .unspecified

/-! ## Properties -/

/-- A UE that cannot tell which country it is in stops the selection. -/
@[req "REQ-24302-7.2.1.2-001"]
theorem unknown_country_stops (u : Ue) (c : Option Config) (n : Naptr)
    (h : u.location = .unknown) : select u c n = .stop := by simp [select, h]

/-- In the home country, a selection information entry of the HPLMN is preferred, and without
any configuration the Operator Identifier FQDN of the HPLMN is built. -/
@[req "REQ-24302-7.2.1.3-002" "REQ-24302-7.2.1.3-003" "REQ-24302-7.2.1.3-004"]
theorem home_without_config (u : Ue) (n : Naptr) (hl : u.location = .home)
    (he : u.emergency = false) :
    select u none n = .select ⟨.operatorId u.hplmn, false⟩ := by
  simp [select, effective, hl, he, inHome, homeFallback]

theorem home_entry_preferred (u : Ue) (c : Config) (n : Naptr) (es : List Entry) (e : Entry)
    (hl : u.location = .home) (he : u.emergency = false) (hs : c.selection = some es)
    (hf : entryFor es u.hplmn = some e) :
    select u (some c) n = .select ⟨.configured e.format u.hplmn, false⟩ := by
  simp [select, effective, hl, he, inHome, hs, hf]

/-- An emergency session of a UE without UICC ignores the configuration and builds the
Operator Identifier FQDN from an implementation specific PLMN identity. -/
@[req "REQ-24302-7.2.1.3-005" "REQ-24302-7.2.1A-001" "REQ-24302-7.2.1A-004"]
theorem emergency_without_uicc (u : Ue) (c : Option Config) (n : Naptr) (p : PlmnId)
    (hl : u.location = .home) (he : u.emergency = true) (hu : u.hasUicc = false)
    (hp : u.implementationPlmn = some p) :
    select u c n = .select ⟨.operatorId p, true⟩ := by
  simp [select, effective, hl, he, hu, inHome, homeFallback, hp]

/-- An emergency session uses the Emergency ePDG identifier, not the Home ePDG identifier,
and emergency formats. -/
@[req "REQ-24302-7.2.1A-002" "REQ-24302-7.2.1A-003"]
theorem emergency_identifier (u : Ue) (c : Config) (h : u.emergency = true) :
    homeId u c = c.emergencyHome := by simp [homeId, h]

theorem choice_format (u : Ue) (c : Option Config) (n : Naptr) (ch : Choice)
    (h : select u c n = .select ch) : ch.emergencyFormat = u.emergency := by
  unfold select at h
  dsimp only at h
  repeat' split at h
  all_goals first | (injection h with h; subst h; rfl) | cases h

/-- In the visited country the entry of the attached VPLMN, or "Any_PLMN", is used without a
DNS query. -/
@[req "REQ-24302-7.2.1.3-008" "REQ-24302-7.2.1.3-009"]
theorem visited_vplmn_entry (u : Ue) (c : Config) (n : Naptr) (es : List Entry) (v : PlmnId)
    (e : Entry) (hl : u.location = .visited) (he : u.emergency = false) (ha : u.attached = some v)
    (hs : c.selection = some es) (hf : entryFor es v = some e) :
    select u (some c) n = .select ⟨.configured e.format v, false⟩ := by
  simp [select, effective, hl, he, vplmnEntry, ha, hs, hf]

/-- A country that mandates its ePDG: the VPLMN is selected when it is among the records. -/
@[req "REQ-24302-7.2.1.3-012" "REQ-24302-7.2.1.3-013"]
theorem mandated_vplmn (u : Ue) (c : Option Config) (records : List PlmnId) (v : PlmnId)
    (ha : u.attached = some v) (hm : v ∈ records) :
    mandated u c records = some (.operatorId v) := by
  simp [mandated, ha, Option.filter, hm]

/-- A mandated selection always names an ePDG of a PLMN of the DNS response. -/
@[req "REQ-24302-7.2.1.3-014" "REQ-24302-7.2.1.3-015"]
theorem mandated_in_records (u : Ue) (c : Option Config) (records : List PlmnId) (t : Target)
    (h : mandated u c records = some t) :
    ∃ p ∈ records, t = .operatorId p ∨ ∃ f, t = .configured f p := by
  unfold mandated at h
  split at h
  next v hv =>
    injection h with h; subst h
    obtain ⟨_, hc⟩ := Option.filter_eq_some_iff.1 hv
    exact ⟨v, by simpa using hc, .inl rfl⟩
  next =>
    split at h
    next e p hb =>
      injection h with h; subst h
      obtain ⟨es, _, hb⟩ := Option.bind_eq_some_iff.1 hb
      obtain ⟨x, _, hx⟩ := List.exists_of_findSome?_eq_some hb
      obtain ⟨q, _, hq⟩ := Option.bind_eq_some_iff.1 hx
      split at hq
      next hc =>
        injection hq with hq; cases hq
        exact ⟨p, by simpa using hc, .inr ⟨e.format, rfl⟩⟩
      · cases hq
    next =>
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨p, List.mem_of_mem_head? hp, .inl rfl⟩

/-- A non-mandated selection takes the highest priority visited country PLMN of the selection
information, else falls back to the HPLMN (Home ePDG identifier, else Operator Identifier). -/
@[req "REQ-24302-7.2.1.3-018" "REQ-24302-7.2.1.3-019" "REQ-24302-7.2.1.3-020"
  "REQ-24302-7.2.1.3-021"]
theorem notMandated_fallback (u : Ue) (c : Config) (hs : c.selection = none) :
    notMandated u (some c) = homeFallback u (some c) := by
  simp [notMandated, hs]

/-- The same for an emergency session of a UE without UICC. -/
@[req "REQ-24302-7.2.1.3-022"]
theorem fallback_emergency (u : Ue) (he : u.emergency = true) (hu : u.hasUicc = false)
    (p : PlmnId) (hp : u.implementationPlmn = some p) :
    homeFallback u none = .operatorId p := by
  simp [homeFallback, he, hu, hp]

/-- No DNS response: terminate. -/
@[req "REQ-24302-7.2.1.3-025"]
theorem no_response_terminates (u : Ue) (c : Option Config) (hl : u.location = .visited)
    (hv : vplmnEntry u (effective u c) = none) (hq : needsQuery u (effective u c) = true) :
    select u c .noResponse = .terminate := by
  simp [select, hl, hv, hq]

/-- A UE that is attached via no 3GPP access and does not use WLAN, with selection information,
in a visited country: clause 7.2.1.3 gives no rule. -/
theorem gap_without_wlan (u : Ue) (c : Config) (es : List Entry) (n : Naptr)
    (hl : u.location = .visited) (he : u.emergency = false) (ha : u.attached = none)
    (hw : u.usesWlan = false) (hs : c.selection = some es) :
    select u (some c) n = .unspecified := by
  simp [select, effective, hl, he, vplmnEntry, ha, needsQuery, hw, hs]

/-! ## Resolution and retries -/

/-- An ePDG address with its IP version. -/
structure Address where
  value : String
  v6 : Bool
  deriving DecidableEq, Repr

/-- The address chosen from a DNS answer: of the version of the UE's local address. -/
@[req "REQ-24302-7.2.1.3-006" "REQ-24302-7.2.1.3-007" "REQ-24302-7.2.1.3-027"]
def pickAddress (localV6 : Bool) (answer : List Address) : Option Address :=
  answer.find? (·.v6 == localV6)

theorem pickAddress_version (l : Bool) (ans : List Address) (a : Address)
    (h : pickAddress l ans = some a) : a ∈ ans ∧ a.v6 = l :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- A DNS resolver: the addresses of a name. -/
abbrev Resolver := Target → List Address

/-- The DNS function resolves a name, an address is used as is. -/
@[req "REQ-24302-7.2.1.3-010" "REQ-24302-7.2.1.3-016" "REQ-24302-7.2.1.3-023"]
def resolveTarget (dns : Resolver) (t : Target) : List Address := dns t

@[req "REQ-24302-7.2.1.3-011" "REQ-24302-7.2.1.3-017" "REQ-24302-7.2.1.3-024"]
def addressFor (localV6 : Bool) (dns : Resolver) (t : Target) : Option Address :=
  pickAddress localV6 (resolveTarget dns t)

/-- After an IKE_SA_INIT without response the UE repeats the selection, excluding the ePDGs
that did not answer. -/
@[req "REQ-24302-7.2.1.3-028"]
def nextEpdg (localV6 : Bool) (answer : List Address) (unresponsive : List String) :
    Option Address :=
  pickAddress localV6 (answer.filter fun a => !unresponsive.contains a.value)

theorem nextEpdg_excludes (l : Bool) (ans : List Address) (u : List String) (a : Address)
    (h : nextEpdg l ans u = some a) : a.value ∉ u := by
  have := (pickAddress_version _ _ _ h).1
  simp [List.mem_filter] at this
  exact this.2

/-- A failed HPLMN selection with the Home ePDG identifier tries the next pre-configured
ePDG. -/
@[req "REQ-24302-7.2.1.3-026"]
def nextHome (preconfigured tried : List String) : Option String :=
  preconfigured.find? (!tried.contains ·)

theorem nextHome_new (p t : List String) (e : String) (h : nextHome p t = some e) :
    e ∈ p ∧ e ∉ t :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- One ePDG serves all PDN connections: a further connection reuses the selected one. -/
@[req "REQ-24302-7.2.1.3-029"]
def epdgForNewPdn (current : Option String) (selected : String) : String := current.getD selected

theorem one_epdg (e s : String) : epdgForNewPdn (some e) s = e := rfl

/-- The ePDG configuration information consists of the Home ePDG identifier, the selection
information or both; DNS mechanisms retrieve its addresses. -/
@[req "REQ-24302-7.2.1.1-007"]
def Config.isEmpty (c : Config) : Bool := c.selection.isNone && c.home.isNone

end FiveGLean.TS24302.EpdgSelection
