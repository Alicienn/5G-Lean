/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24502.N3anConfig

/-!
# TS 24.502 clauses 7.2.4.3 and 7.2.4.4: N3AN node selection

One executable procedure for the three variants (`Mode`): N3IWF only, N3IWF and ePDG for an
IMS service, and for a non-IMS service. It has a home country part, a visited country part
(direct choice from the configuration, otherwise the NAPTR query), DNS resolution with its
fallbacks, and the reaction to IKE failures. The `…_rule` theorems state one rule of the
clause each.
-/

namespace FiveGLean.TS24502.N3an

open FiveGLean.Spec FiveGLean.TS24502
open FiveGLean.TS23003 (PlmnId)
open FiveGLean.TS23003.Slicing (Snssai)

/-- What the UE knows when it selects a node. -/
structure Ue where
  hplmn : PlmnId
  /-- The effective N3AN node configuration information, `none` if not provisioned. -/
  config : Option Config
  requested : List Snssai
  localIsV4 : Bool
  /-- The VPLMN the UE is registered to over 3GPP access. -/
  registeredVplmn : Option PlmnId
  forbidden : List PlmnId
  usesWlan : Bool := true
  /-- Whether a PLMN belongs to the country the UE is located in. -/
  inCountry : PlmnId → Bool

inductive NodeKind where
  | n3iwf | epdg
  deriving DecidableEq, Repr

/-- Which configuration produced a choice (drives the fallbacks). -/
inductive Source where
  | extended | prefixed | homeIdentifier | constructed | naptr
  deriving DecidableEq, Repr

inductive Target where
  | address (a : IpAddr)
  | name (f : Fqdn)
  deriving DecidableEq, Repr

/-- A selected node, before DNS resolution. -/
structure Choice where
  kind : NodeKind
  target : Target
  /-- The PLMN the UE considers selected. -/
  selected : Option PlmnId
  source : Source
  deriving DecidableEq, Repr

def targetOf : NodeId → Target
  | .ip a => .address a
  | .fqdn n => .name (.configured n)

/-- The FQDN format of a PLMN's selection information entry. -/
def formatOf (c : Config) (p : PlmnId) : FqdnFormat :=
  (entryFor c p).map (·.format) |>.getD .operatorId

def prefersEpdg (mode : Mode) (c : Config) (p : PlmnId) : Bool :=
  mode == .ims && (entryFor c p).any (·.preferEpdg)

def prefixesFor (c : Config) (p : PlmnId) : List PrefixEntry := c.prefixes.filter (·.plmn == p)

def prefixedChoice (c : Config) (ue : Ue) (p : PlmnId) (es : List PrefixEntry) : Option Choice :=
  (bestMatch (·.snssais) ue.requested es).map fun e =>
    ⟨.n3iwf, .name (.n3iwfPrefixed e.pfx (formatOf c p) p), some p, .prefixed⟩

/-! ## Home country -/

/-- The home country choice with the home N3IWF identifier, or an FQDN built from the
format of the HPLMN entry. -/
def homeIdentifierChoice (c : Config) (ue : Ue) : Choice :=
  match c.homeN3iwf with
  | some id => ⟨.n3iwf, targetOf id, some ue.hplmn, .homeIdentifier⟩
  | none =>
    ⟨.n3iwf, .name (n3iwfName (formatOf c ue.hplmn) ue.hplmn), some ue.hplmn, .constructed⟩

/-- The home ePDG identifier, or an FQDN built from the HPLMN entry format. -/
def homeEpdgChoice (c : Config) (ue : Ue) : Choice :=
  match c.homeEpdg with
  | some id => ⟨.epdg, targetOf id, some ue.hplmn, .homeIdentifier⟩
  | none => ⟨.epdg, .name (.epdg (formatOf c ue.hplmn) ue.hplmn), some ue.hplmn, .constructed⟩

/-- The home country choice. `skipExtended` and `skipPrefix` act as if that configuration
was not provisioned (DNS fallbacks). -/
def homeChoice (mode : Mode) (ue : Ue) (skipExtended skipPrefix : Bool) : Choice :=
  match ue.config with
  | none => ⟨.n3iwf, .name (.n3iwfOperator ue.hplmn), some ue.hplmn, .constructed⟩
  | some c =>
    if prefersEpdg mode c ue.hplmn then homeEpdgChoice c ue
    else
      match (if skipExtended then none else bestMatch (·.snssais) ue.requested c.extendedHome) with
      | some e => ⟨.n3iwf, targetOf e.node, some ue.hplmn, .extended⟩
      | none =>
        match (if skipPrefix then none else prefixedChoice c ue ue.hplmn (prefixesFor c ue.hplmn)) with
        | some ch => ch
        | none => homeIdentifierChoice c ue

/-! ## Visited country -/

/-- The choice made from the configuration when the UE is registered to a VPLMN that is not
forbidden; `none` when the NAPTR query is needed. -/
def visitedDirect (mode : Mode) (ue : Ue) : Option Choice :=
  match ue.registeredVplmn, ue.config with
  | some v, some c =>
    if ue.forbidden.contains v then none
    else
      match prefixedChoice c ue v (prefixesFor c v) with
      | some ch => some ch
      | none =>
        (entryFor c v).map fun e =>
          if mode == .ims && e.preferEpdg then
            ⟨.epdg, .name (.epdg e.format v), some v, .constructed⟩
          else ⟨.n3iwf, .name (n3iwfName e.format v), some v, .constructed⟩
  | _, _ => none

/-- A choice, the ePDG procedure of TS 24.302, or termination. -/
inductive Step where
  | choose (c : Choice)
  | epdgProcedure
  | terminate
  deriving DecidableEq, Repr

/-- Mandatory selection in the visited country (the NAPTR query returned records).
`pick` is the UE implementation's choice of a PLMN. -/
def mandatedStep (ue : Ue) (records : List PlmnId)
    (pick : List PlmnId → Option PlmnId) : Step :=
  let allowed := records.filter fun p => !ue.forbidden.contains p
  let opChoice (p : PlmnId) : Step :=
    .choose ⟨.n3iwf, .name (.n3iwfOperator p), some p, .naptr⟩
  match ue.registeredVplmn.filter (allowed.contains ·) with
  | some v => opChoice v
  | none =>
    let fallback : Step :=
      match pick allowed with
      | some p => opChoice p
      | none => .terminate
    match ue.config with
    | none => fallback
    | some c =>
      match allowed.findSome? fun p => prefixedChoice c ue p (prefixesFor c p) with
      | some ch => .choose ch
      | none =>
        match highestPriority c ue.forbidden records with
        | some p => .choose ⟨.n3iwf, .name (n3iwfName (formatOf c p) p), some p, .naptr⟩
        | none => fallback

/-- Selection not mandatory (no records and the country does not mandate ePDG either):
prefix configuration, then the best PLMN of the visited country, then the home
configuration. -/
def notMandatedStep (ue : Ue) : Step :=
  match ue.config with
  | none => .choose ⟨.n3iwf, .name (.n3iwfOperator ue.hplmn), some ue.hplmn, .constructed⟩
  | some c =>
    let inCountry := c.prefixes.filter fun e => ue.inCountry e.plmn && !ue.forbidden.contains e.plmn
    match bestMatch (·.snssais) ue.requested inCountry with
    | some e =>
      .choose ⟨.n3iwf, .name (.n3iwfPrefixed e.pfx (formatOf c e.plmn) e.plmn), some e.plmn,
        .prefixed⟩
    | none =>
      let plmns := (c.selection.filterMap (·.plmn)).filter ue.inCountry
      match highestPriority c ue.forbidden plmns with
      | some p => .choose ⟨.n3iwf, .name (n3iwfName (formatOf c p) p), some p, .constructed⟩
      | none =>
        match bestMatch (·.snssais) ue.requested c.extendedHome with
        | some e => .choose ⟨.n3iwf, targetOf e.node, some ue.hplmn, .extended⟩
        | none =>
          .choose <| match c.homeN3iwf with
            | some id => ⟨.n3iwf, targetOf id, some ue.hplmn, .homeIdentifier⟩
            | none => ⟨.n3iwf, .name (.n3iwfOperator ue.hplmn), some ue.hplmn, .constructed⟩

/-- The visited country procedure. `naptr` is `none` when no DNS response arrives;
`epdgMandated` is the result of the procedure of clause 7.2.1.4 of TS 24.302. -/
def visitedStep (mode : Mode) (ue : Ue) (naptr : Option (List PlmnId)) (epdgMandated : Bool)
    (pick : List PlmnId → Option PlmnId) : Step :=
  match visitedDirect mode ue with
  | some ch => .choose ch
  | none =>
    match naptr with
    | none => .terminate
    | some records =>
      if countryMandatesN3iwf records then mandatedStep ue records pick
      else if epdgMandated then
        (if mode = .n3iwfOnly then .terminate else .epdgProcedure)
      else notMandatedStep ue

/-! ## DNS resolution -/

/-- The result of a selection. -/
inductive Outcome where
  | connect (kind : NodeKind) (address : IpAddr) (selected : Option PlmnId)
  | epdgProcedure
  | terminate
  deriving DecidableEq, Repr

/-- Resolves a choice: an address is used as is; a name is resolved and the address of the
local IP version chosen. A prefixed name without records is queried again without its
prefix label; `none` when the name has no records at all. -/
def resolveChoice (ue : Ue) (dns : Fqdn → DnsAnswer) (ch : Choice) : Option Outcome :=
  match ch.target with
  | .address a => some (.connect ch.kind a ch.selected)
  | .name f =>
    match resolve dns f with
    | .noResponse => some .terminate
    | .records [] =>
      if f.isPrefixed then
        match resolve dns f.withoutPrefix with
        | .records (a :: l) =>
          (sameVersion ue.localIsV4 (a :: l)).map (.connect ch.kind · ch.selected)
        | _ => none
      else none
    | .records l => (sameVersion ue.localIsV4 l).map (.connect ch.kind · ch.selected)

/-- Home country selection with the fallbacks on a name without records: extended
configuration, then prefix configuration, then home identifier or constructed FQDN. -/
def selectHome (mode : Mode) (ue : Ue) (dns : Fqdn → DnsAnswer) : Outcome :=
  let first := homeChoice mode ue false false
  match resolveChoice ue dns first with
  | some o => o
  | none =>
    let second := homeChoice mode ue true (first.source == .prefixed)
    match resolveChoice ue dns second with
    | some o => o
    | none => (resolveChoice ue dns (homeChoice mode ue true true)).getD .terminate

/-- Visited country selection. -/
def selectVisited (mode : Mode) (ue : Ue) (dns : Fqdn → DnsAnswer)
    (naptr : Option (List PlmnId)) (epdgMandated : Bool) (pick : List PlmnId → Option PlmnId) :
    Outcome :=
  match visitedStep mode ue naptr epdgMandated pick with
  | .choose ch => (resolveChoice ue dns ch).getD .terminate
  | .epdgProcedure => .epdgProcedure
  | .terminate => .terminate

/-- The whole procedure: the country decides the branch; with a selected address the UE
starts the IKEv2 SA establishment (N3IWF) or the tunnel establishment of TS 24.302
(ePDG). -/
def select (mode : Mode) (country : Country) (ue : Ue) (dns : Fqdn → DnsAnswer)
    (naptr : Option (List PlmnId)) (epdgMandated : Bool) (pick : List PlmnId → Option PlmnId) :
    Outcome :=
  match country with
  | .home => selectHome mode ue dns
  | .visited => selectVisited mode ue dns naptr epdgMandated pick

/-- What follows a selected address. -/
inductive Establish where
  | ikeV2 | ts24302Tunnel | none
  deriving DecidableEq, Repr

@[req "REQ-24502-7.2.4.3-048" "REQ-24502-7.2.4.4.2-049" "REQ-24502-7.2.4.4.2-050" "REQ-24502-7.2.4.4.2-053"]
def establishAfter : Outcome → Establish
  | .connect .n3iwf .. => .ikeV2
  | .connect .epdg .. => .ts24302Tunnel
  | _ => .none

@[req "REQ-24502-7.2.4.4.2-054" "REQ-24502-7.2.4.4.3-046" "REQ-24502-7.2.4.4.3-047" "REQ-24502-7.2.4.4.3-049"]
theorem establish_by_kind (a : IpAddr) (p : Option PlmnId) :
    establishAfter (.connect .n3iwf a p) = .ikeV2 ∧
      establishAfter (.connect .epdg a p) = .ts24302Tunnel := ⟨rfl, rfl⟩

@[req "REQ-24502-7.2.4.4.3-050"]
theorem terminated_establishes_nothing : establishAfter .terminate = .none := rfl

/-! ## Rules of the home country -/

/-- Without ePDG support the ePDG configuration and the preference parameter are ignored:
the outcome is the same when they are removed. -/
@[req "REQ-24502-7.2.4.3-001" "REQ-24502-7.2.4.3-002" "REQ-24502-7.2.4.3-003" "REQ-24502-7.2.4.4.3-001"]
theorem epdg_config_ignored_rule (mode : Mode) (h : mode ≠ .ims) (ue : Ue) (c : Config)
    (s1 s2 : Bool) (hc : ue.config = some c) :
    homeChoice mode { ue with config := some { c with homeEpdg := none } } s1 s2 =
      homeChoice mode ue s1 s2 := by
  have hm : (mode == Mode.ims) = false := by cases mode <;> simp_all <;> rfl
  simp [homeChoice, hc, prefersEpdg, hm, homeIdentifierChoice, prefixedChoice, formatOf,
    entryFor, prefixesFor]

/-- Extended home configuration first: the entry with the best S-NSSAI match. -/
@[req "REQ-24502-7.2.4.3-004" "REQ-24502-7.2.4.3-005" "REQ-24502-7.2.4.4.2-002" "REQ-24502-7.2.4.4.2-003"]
theorem extended_rule (mode : Mode) (ue : Ue) (c : Config) (e : ExtendedEntry)
    (hc : ue.config = some c) (hp : prefersEpdg mode c ue.hplmn = false)
    (he : bestMatch (·.snssais) ue.requested c.extendedHome = some e) :
    homeChoice mode ue false false = ⟨.n3iwf, targetOf e.node, some ue.hplmn, .extended⟩ := by
  simp [homeChoice, hc, hp, he]

@[req "REQ-24502-7.2.4.4.3-002" "REQ-24502-7.2.4.4.3-003"]
theorem extended_rule_nonIms (ue : Ue) (c : Config) (e : ExtendedEntry)
    (hc : ue.config = some c) (he : bestMatch (·.snssais) ue.requested c.extendedHome = some e) :
    (homeChoice .nonIms ue false false).source = .extended := by
  rw [extended_rule .nonIms ue c e hc (by rfl) he]

/-- Without an extended configuration, the slice prefix of the HPLMN entry with the best
match, in the FQDN format of the HPLMN entry. -/
@[req "REQ-24502-7.2.4.3-006" "REQ-24502-7.2.4.3-007" "REQ-24502-7.2.4.4.2-004" "REQ-24502-7.2.4.4.3-004"]
theorem prefix_rule (mode : Mode) (ue : Ue) (c : Config) (e : PrefixEntry)
    (hc : ue.config = some c) (hp : prefersEpdg mode c ue.hplmn = false)
    (hx : c.extendedHome = [])
    (he : bestMatch (·.snssais) ue.requested (prefixesFor c ue.hplmn) = some e) :
    homeChoice mode ue false false =
      ⟨.n3iwf, .name (.n3iwfPrefixed e.pfx (formatOf c ue.hplmn) ue.hplmn), some ue.hplmn,
        .prefixed⟩ := by
  simp [homeChoice, hc, hp, hx, bestMatch, prefixedChoice, he]

/-- The home N3IWF identifier (IP address or FQDN) is used next; the HPLMN is selected. -/
@[req "REQ-24502-7.2.4.3-008" "REQ-24502-7.2.4.3-009" "REQ-24502-7.2.4.3-010" "REQ-24502-7.2.4.3-011"]
theorem home_identifier_rule (mode : Mode) (ue : Ue) (c : Config) (id : NodeId)
    (hc : ue.config = some c) (hp : prefersEpdg mode c ue.hplmn = false)
    (hx : c.extendedHome = []) (hq : prefixesFor c ue.hplmn = [])
    (hn : c.homeN3iwf = some id) :
    homeChoice mode ue false false = ⟨.n3iwf, targetOf id, some ue.hplmn, .homeIdentifier⟩ := by
  simp [homeChoice, hc, hp, hx, bestMatch, prefixedChoice, hq, homeIdentifierChoice, hn]

@[req "REQ-24502-7.2.4.4.2-005" "REQ-24502-7.2.4.4.2-006" "REQ-24502-7.2.4.4.2-007" "REQ-24502-7.2.4.4.2-008"]
theorem home_identifier_rule_ims (ue : Ue) (c : Config) (id : NodeId)
    (hc : ue.config = some c) (hp : (entryFor c ue.hplmn).any (·.preferEpdg) = false)
    (hx : c.extendedHome = []) (hq : prefixesFor c ue.hplmn = [])
    (hn : c.homeN3iwf = some id) :
    (homeChoice .ims ue false false).selected = some ue.hplmn ∧
      (homeChoice .ims ue false false).target = targetOf id := by
  rw [home_identifier_rule .ims ue c id hc (by simp [prefersEpdg, hp]) hx hq hn]
  exact ⟨rfl, rfl⟩

@[req "REQ-24502-7.2.4.4.3-006" "REQ-24502-7.2.4.4.3-007" "REQ-24502-7.2.4.4.3-008" "REQ-24502-7.2.4.4.3-009"]
theorem home_identifier_rule_nonIms (ue : Ue) (c : Config) (id : NodeId)
    (hc : ue.config = some c) (hx : c.extendedHome = []) (hq : prefixesFor c ue.hplmn = [])
    (hn : c.homeN3iwf = some id) :
    (homeChoice .nonIms ue false false).selected = some ue.hplmn ∧
      (homeChoice .nonIms ue false false).target = targetOf id := by
  rw [home_identifier_rule .nonIms ue c id hc (by rfl) hx hq hn]
  exact ⟨rfl, rfl⟩

/-- Without a home identifier an FQDN is built in the format of the HPLMN entry. -/
@[req "REQ-24502-7.2.4.3-012" "REQ-24502-7.2.4.3-013" "REQ-24502-7.2.4.4.2-009" "REQ-24502-7.2.4.4.2-010"]
theorem constructed_rule (mode : Mode) (ue : Ue) (c : Config)
    (hc : ue.config = some c) (hp : prefersEpdg mode c ue.hplmn = false)
    (hx : c.extendedHome = []) (hq : prefixesFor c ue.hplmn = []) (hn : c.homeN3iwf = none) :
    homeChoice mode ue false false =
      ⟨.n3iwf, .name (n3iwfName (formatOf c ue.hplmn) ue.hplmn), some ue.hplmn, .constructed⟩ := by
  simp [homeChoice, hc, hp, hx, bestMatch, prefixedChoice, hq, homeIdentifierChoice, hn]

@[req "REQ-24502-7.2.4.4.3-005" "REQ-24502-7.2.4.4.3-010" "REQ-24502-7.2.4.4.3-011"]
theorem constructed_rule_nonIms (ue : Ue) (c : Config) (hc : ue.config = some c)
    (hx : c.extendedHome = []) (hq : prefixesFor c ue.hplmn = []) (hn : c.homeN3iwf = none) :
    (homeChoice .nonIms ue false false).target =
      .name (n3iwfName (formatOf c ue.hplmn) ue.hplmn) := by
  rw [constructed_rule .nonIms ue c hc (by rfl) hx hq hn]

/-- With no configuration at all: the Operator Identifier FQDN of the HPLMN. -/
@[req "REQ-24502-7.2.4.3-014" "REQ-24502-7.2.4.3-015" "REQ-24502-7.2.4.4.2-014" "REQ-24502-7.2.4.4.2-015"]
theorem unprovisioned_rule (mode : Mode) (ue : Ue) (s1 s2 : Bool) (h : ue.config = none) :
    homeChoice mode ue s1 s2 =
      ⟨.n3iwf, .name (.n3iwfOperator ue.hplmn), some ue.hplmn, .constructed⟩ := by
  simp [homeChoice, h]

@[req "REQ-24502-7.2.4.4.3-012" "REQ-24502-7.2.4.4.3-013"]
theorem unprovisioned_rule_nonIms (ue : Ue) (h : ue.config = none) :
    (homeChoice .nonIms ue false false).selected = some ue.hplmn := by
  rw [unprovisioned_rule .nonIms ue false false h]

/-- IMS service with ePDG preferred: the home ePDG identifier, or an ePDG FQDN. -/
@[req "REQ-24502-7.2.4.4.2-001" "REQ-24502-7.2.4.4.2-011" "REQ-24502-7.2.4.4.2-012" "REQ-24502-7.2.4.4.2-013"]
theorem ims_epdg_rule (ue : Ue) (c : Config) (hc : ue.config = some c)
    (hp : (entryFor c ue.hplmn).any (·.preferEpdg) = true) :
    homeChoice .ims ue false false = homeEpdgChoice c ue ∧ (homeEpdgChoice c ue).kind = .epdg := by
  refine ⟨by simp [homeChoice, hc, prefersEpdg, hp], ?_⟩
  unfold homeEpdgChoice; split <;> rfl

/-! ## Rules of DNS resolution -/

/-- A connection made to a resolved name uses an address of the local IP version from the
answer. -/
@[req "REQ-24502-7.2.4.3-016" "REQ-24502-7.2.4.3-017" "REQ-24502-7.2.4.4.2-016" "REQ-24502-7.2.4.4.2-017"]
theorem resolved_version_rule (ue : Ue) (dns : Fqdn → DnsAnswer) (ch : Choice) (f : Fqdn)
    (k : NodeKind) (a : IpAddr) (p : Option PlmnId) (hf : ch.target = .name f)
    (h : resolveChoice ue dns ch = some (.connect k a p)) : a.isV4 = ue.localIsV4 := by
  unfold resolveChoice at h
  rw [hf] at h
  simp only at h
  split at h
  · simp at h
  · split at h
    · split at h
      · simp only [Option.map_eq_some_iff, Outcome.connect.injEq] at h
        obtain ⟨b, hb, _, rfl, _⟩ := h
        exact (sameVersion_version hb).1
      · simp at h
    · simp at h
  · simp only [Option.map_eq_some_iff, Outcome.connect.injEq] at h
    obtain ⟨b, hb, _, rfl, _⟩ := h
    exact (sameVersion_version hb).1

@[req "REQ-24502-7.2.4.4.3-014" "REQ-24502-7.2.4.4.3-015" "REQ-24502-7.2.4.4.3-043" "REQ-24502-7.2.4.4.3-044"]
theorem resolved_version_rule_nonIms (ue : Ue) (dns : Fqdn → DnsAnswer) (f : Fqdn)
    (ch : Choice) (hf : ch.target = .name f) (a : IpAddr) (l : List IpAddr)
    (h : resolve dns f = .records (a :: l)) :
    resolveChoice ue dns ch =
      (sameVersion ue.localIsV4 (a :: l)).map (.connect ch.kind · ch.selected) := by
  simp [resolveChoice, hf, h]

/-- A name from the extended configuration without records: fall back as if the extended
configuration was not provisioned. -/
@[req "REQ-24502-7.2.4.3-018" "REQ-24502-7.2.4.4.2-018" "REQ-24502-7.2.4.4.3-016"]
theorem extended_no_records_rule (mode : Mode) (ue : Ue) (dns : Fqdn → DnsAnswer) (o : Outcome)
    (h1 : resolveChoice ue dns (homeChoice mode ue false false) = none)
    (hs : (homeChoice mode ue false false).source = .extended)
    (h2 : resolveChoice ue dns (homeChoice mode ue true false) = some o) :
    selectHome mode ue dns = o := by
  have : ((homeChoice mode ue false false).source == Source.prefixed) = false := by
    rw [hs]; rfl
  simp [selectHome, h1, this, h2]

/-- A prefixed name without records (after the retry without prefix): fall back as if
neither extended nor prefix configuration was provisioned. -/
@[req "REQ-24502-7.2.4.3-019" "REQ-24502-7.2.4.4.2-019" "REQ-24502-7.2.4.4.3-017"]
theorem prefix_no_records_rule (mode : Mode) (ue : Ue) (dns : Fqdn → DnsAnswer) (o : Outcome)
    (h1 : resolveChoice ue dns (homeChoice mode ue false false) = none)
    (hs : (homeChoice mode ue false false).source = .prefixed)
    (h2 : resolveChoice ue dns (homeChoice mode ue true true) = some o) :
    selectHome mode ue dns = o := by
  have : ((homeChoice mode ue false false).source == Source.prefixed) = true := by
    rw [hs]; rfl
  simp [selectHome, h1, this, h2]

/-- A prefixed name without records is queried again without the prefix label. -/
@[req "REQ-24502-7.2.4.3-032" "REQ-24502-7.2.4.4.2-034" "REQ-24502-7.2.4.4.3-031"]
theorem prefix_retry_rule (ue : Ue) (dns : Fqdn → DnsAnswer) (ch : Choice) (f : Fqdn)
    (a : IpAddr) (l : List IpAddr) (hf : ch.target = .name f) (hp : f.isPrefixed = true)
    (h1 : resolve dns f = .records []) (h2 : resolve dns f.withoutPrefix = .records (a :: l)) :
    resolveChoice ue dns ch =
      (sameVersion ue.localIsV4 (a :: l)).map (.connect ch.kind · ch.selected) := by
  simp [resolveChoice, hf, h1, h2, hp]

/-- No DNS response terminates the procedure. -/
@[req "REQ-24502-7.2.4.3-047" "REQ-24502-7.2.4.4.2-048" "REQ-24502-7.2.4.4.3-045"]
theorem no_response_rule (ue : Ue) (dns : Fqdn → DnsAnswer) (ch : Choice) (f : Fqdn)
    (hf : ch.target = .name f) (h : resolve dns f = .noResponse) :
    resolveChoice ue dns ch = some .terminate := by
  simp [resolveChoice, hf, h]

/-! ## Rules of the visited country -/

/-- Registered to a non forbidden VPLMN with a prefix entry: the prefixed FQDN with the
best match, in the format of the VPLMN entry. -/
@[req "REQ-24502-7.2.4.3-020" "REQ-24502-7.2.4.4.2-020" "REQ-24502-7.2.4.4.3-018"]
theorem visited_prefix_rule (mode : Mode) (ue : Ue) (c : Config) (v : PlmnId) (e : PrefixEntry)
    (hv : ue.registeredVplmn = some v) (hc : ue.config = some c)
    (hf : ue.forbidden.contains v = false)
    (he : bestMatch (·.snssais) ue.requested (prefixesFor c v) = some e) :
    visitedDirect mode ue =
      some ⟨.n3iwf, .name (.n3iwfPrefixed e.pfx (formatOf c v) v), some v, .prefixed⟩ := by
  simp only [visitedDirect, hv, hc, hf, prefixedChoice, he]; rfl

/-- Without prefix entry but with a selection entry for the VPLMN: an FQDN of the VPLMN in
its format; the VPLMN is selected. -/
@[req "REQ-24502-7.2.4.3-021" "REQ-24502-7.2.4.4.3-019" "REQ-24502-7.2.4.4.3-020"]
theorem visited_entry_rule (mode : Mode) (ue : Ue) (c : Config) (v : PlmnId) (e : SelEntry)
    (hv : ue.registeredVplmn = some v) (hc : ue.config = some c)
    (hf : ue.forbidden.contains v = false) (hx : prefixesFor c v = [])
    (he : entryFor c v = some e) (hp : (mode == .ims && e.preferEpdg) = false) :
    visitedDirect mode ue =
      some ⟨.n3iwf, .name (n3iwfName e.format v), some v, .constructed⟩ := by
  simp only [visitedDirect, hv, hc, hf, prefixedChoice, hx, bestMatch, Option.map_none, he,
    Option.map_some, hp]; rfl

/-- For IMS the preference of the VPLMN entry chooses between an N3IWF and an ePDG FQDN. -/
@[req "REQ-24502-7.2.4.4.2-021" "REQ-24502-7.2.4.4.2-022" "REQ-24502-7.2.4.4.2-023" "REQ-24502-7.2.4.4.2-024"]
theorem visited_ims_preference_rule (ue : Ue) (c : Config) (v : PlmnId) (e : SelEntry)
    (hv : ue.registeredVplmn = some v) (hc : ue.config = some c)
    (hf : ue.forbidden.contains v = false) (hx : prefixesFor c v = [])
    (he : entryFor c v = some e) :
    visitedDirect .ims ue = some
      (if e.preferEpdg then ⟨.epdg, .name (.epdg e.format v), some v, .constructed⟩
       else ⟨.n3iwf, .name (n3iwfName e.format v), some v, .constructed⟩) := by
  have hm : (Mode.ims == Mode.ims) = true := rfl
  simp only [visitedDirect, hv, hc, hf, prefixedChoice, hx, bestMatch, Option.map_none, he,
    Option.map_some, hm, Bool.true_and]; rfl

/-- The choice made directly is then resolved like any other name. -/
@[req "REQ-24502-7.2.4.3-022" "REQ-24502-7.2.4.3-023" "REQ-24502-7.2.4.4.2-025" "REQ-24502-7.2.4.4.2-026"]
theorem visited_direct_resolved (mode : Mode) (ue : Ue) (dns : Fqdn → DnsAnswer)
    (naptr : Option (List PlmnId)) (b : Bool) (pick) (ch : Choice)
    (h : visitedDirect mode ue = some ch) :
    selectVisited mode ue dns naptr b pick = (resolveChoice ue dns ch).getD .terminate := by
  simp [selectVisited, visitedStep, h]

@[req "REQ-24502-7.2.4.4.3-021" "REQ-24502-7.2.4.4.3-022"]
theorem visited_direct_nonIms_is_n3iwf (ue : Ue) (ch : Choice)
    (h : visitedDirect .nonIms ue = some ch) : ch.kind = .n3iwf := by
  unfold visitedDirect at h
  split at h
  · split at h
    · cases h
    · split at h
      · rename_i ch' h'
        cases h
        simp only [prefixedChoice, Option.map_eq_some_iff] at h'
        obtain ⟨_, _, rfl⟩ := h'
        rfl
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨e, _, rfl⟩ := h
        have : (Mode.nonIms == Mode.ims) = false := rfl
        simp [this]
  · cases h

/-- Otherwise the UE performs the NAPTR query; records mean mandatory selection. -/
@[req "REQ-24502-7.2.4.3-024" "REQ-24502-7.2.4.4.2-027" "REQ-24502-7.2.4.4.3-023"]
theorem naptr_rule (mode : Mode) (ue : Ue) (records : List PlmnId) (b : Bool) (pick)
    (hd : visitedDirect mode ue = none) (h : records ≠ []) :
    visitedStep mode ue (some records) b pick = mandatedStep ue records pick := by
  simp [visitedStep, hd, (mandates_iff records).mpr h]

/-- Mandatory and the registered VPLMN is in the records and not forbidden: its Operator
Identifier FQDN; the VPLMN is selected. -/
@[req "REQ-24502-7.2.4.3-025" "REQ-24502-7.2.4.4.2-028" "REQ-24502-7.2.4.4.3-024" "REQ-24502-7.2.4.4.3-025"]
theorem mandated_vplmn_rule (ue : Ue) (records : List PlmnId) (v : PlmnId) (pick)
    (hv : ue.registeredVplmn = some v) (hr : v ∈ records) (hf : v ∉ ue.forbidden) :
    mandatedStep ue records pick =
      .choose ⟨.n3iwf, .name (.n3iwfOperator v), some v, .naptr⟩ := by
  have : (records.filter fun p => !ue.forbidden.contains p).contains v = true := by
    simp [List.mem_filter, hr, hf]
  simp [mandatedStep, hv, Option.filter, hr, hf]

/-- Mandatory, not through the registered VPLMN: the slice prefix of a PLMN in the answer
that is not forbidden. -/
@[req "REQ-24502-7.2.4.3-026" "REQ-24502-7.2.4.4.2-029" "REQ-24502-7.2.4.4.3-026"]
theorem mandated_prefix_rule (ue : Ue) (c : Config) (records : List PlmnId) (pick) (ch : Choice)
    (hv : ue.registeredVplmn = none) (hc : ue.config = some c)
    (h : (records.filter fun p => !ue.forbidden.contains p).findSome?
      (fun p => prefixedChoice c ue p (prefixesFor c p)) = some ch) :
    mandatedStep ue records pick = .choose ch := by
  simp only [mandatedStep, hv, hc, Option.filter]
  rw [h]

/-- Without prefix configuration: the PLMN of the answer with the highest priority, not
forbidden, and its FQDN format. -/
@[req "REQ-24502-7.2.4.3-027" "REQ-24502-7.2.4.4.2-030" "REQ-24502-7.2.4.4.3-027"]
theorem mandated_priority_rule (ue : Ue) (c : Config) (records : List PlmnId) (pick) (p : PlmnId)
    (hv : ue.registeredVplmn = none) (hc : ue.config = some c) (hx : c.prefixes = [])
    (h : highestPriority c ue.forbidden records = some p) :
    mandatedStep ue records pick =
      .choose ⟨.n3iwf, .name (n3iwfName (formatOf c p) p), some p, .naptr⟩ ∧
      p ∈ records ∧ p ∉ ue.forbidden := by
  refine ⟨?_, highestPriority_allowed _ _ _ _ h⟩
  have hn : (records.filter fun q => !ue.forbidden.contains q).findSome?
      (fun q => prefixedChoice c ue q (prefixesFor c q)) = none := by
    simp [List.findSome?_eq_none_iff, prefixedChoice, prefixesFor, hx, bestMatch]
  simp only [mandatedStep, hv, hc, Option.filter]
  rw [hn]
  simp only [h]

/-- With nothing configured the PLMN is chosen by the implementation; if it chooses none
the procedure ends, otherwise the Operator Identifier FQDN of that PLMN is built. -/
@[req "REQ-24502-7.2.4.3-028" "REQ-24502-7.2.4.3-029" "REQ-24502-7.2.4.4.2-031" "REQ-24502-7.2.4.4.3-028"]
theorem mandated_implementation_rule (ue : Ue) (records : List PlmnId) (pick)
    (hv : ue.registeredVplmn = none) (hc : ue.config = none) :
    mandatedStep ue records pick =
      match pick (records.filter fun p => !ue.forbidden.contains p) with
      | some p => .choose ⟨.n3iwf, .name (.n3iwfOperator p), some p, .naptr⟩
      | none => .terminate := by
  simp [mandatedStep, hv, hc, Option.filter]

/-- The names chosen after the NAPTR query are resolved with the local IP version. -/
@[req "REQ-24502-7.2.4.3-030" "REQ-24502-7.2.4.3-031" "REQ-24502-7.2.4.4.2-032" "REQ-24502-7.2.4.4.2-033"]
theorem visited_naptr_resolved (mode : Mode) (ue : Ue) (dns : Fqdn → DnsAnswer)
    (naptr : Option (List PlmnId)) (b : Bool) (pick) (ch : Choice)
    (h : visitedStep mode ue naptr b pick = .choose ch) :
    selectVisited mode ue dns naptr b pick = (resolveChoice ue dns ch).getD .terminate := by
  simp [selectVisited, h]

@[req "REQ-24502-7.2.4.4.3-029" "REQ-24502-7.2.4.4.3-030"]
theorem mandated_is_n3iwf_operator (ue : Ue) (records : List PlmnId) (pick)
    (hc : ue.config = none) (ch : Choice) (h : mandatedStep ue records pick = .choose ch) :
    ch.kind = .n3iwf := by
  unfold mandatedStep at h
  simp only [hc] at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h

/-- No records: the ePDG mandate is checked. -/
@[req "REQ-24502-7.2.4.3-033" "REQ-24502-7.2.4.4.2-035" "REQ-24502-7.2.4.4.3-032"]
theorem no_records_checks_epdg (mode : Mode) (ue : Ue) (b : Bool) (pick)
    (hd : visitedDirect mode ue = none) :
    visitedStep mode ue (some []) b pick =
      if b then (if mode = .n3iwfOnly then .terminate else .epdgProcedure)
      else notMandatedStep ue := by
  simp [visitedStep, hd, countryMandatesN3iwf, mandatingPlmns]

/-- ePDG mandated: N3IWF selection is mandatory too; without ePDG support the procedure
ends, otherwise the ePDG selection of TS 24.302 continues. -/
@[req "REQ-24502-7.2.4.3-034" "REQ-24502-7.2.4.4.2-036" "REQ-24502-7.2.4.4.3-033"]
theorem epdg_mandated_rule (ue : Ue) (pick) (mode : Mode) (hd : visitedDirect mode ue = none) :
    visitedStep mode ue (some []) true pick =
      (if mode = .n3iwfOnly then .terminate else .epdgProcedure) := by
  rw [no_records_checks_epdg mode ue true pick hd]; rfl

@[req "REQ-24502-7.2.4.3-035" "REQ-24502-7.2.4.4.2-037" "REQ-24502-7.2.4.4.3-034"]
theorem epdg_not_mandated_rule (mode : Mode) (ue : Ue) (pick)
    (hd : visitedDirect mode ue = none) :
    visitedStep mode ue (some []) false pick = notMandatedStep ue := by
  rw [no_records_checks_epdg mode ue false pick hd]; rfl

/-- Not mandated, with prefix configuration for a PLMN of the country. -/
@[req "REQ-24502-7.2.4.3-036" "REQ-24502-7.2.4.4.2-038" "REQ-24502-7.2.4.4.3-035"]
theorem not_mandated_prefix_rule (ue : Ue) (c : Config) (e : PrefixEntry)
    (hc : ue.config = some c)
    (he : bestMatch (·.snssais) ue.requested
      (c.prefixes.filter fun e => ue.inCountry e.plmn && !ue.forbidden.contains e.plmn) = some e) :
    notMandatedStep ue =
      .choose ⟨.n3iwf, .name (.n3iwfPrefixed e.pfx (formatOf c e.plmn) e.plmn), some e.plmn,
        .prefixed⟩ := by
  simp only [notMandatedStep, hc, he]

/-- Otherwise the best PLMN of the visited country in the selection information. -/
@[req "REQ-24502-7.2.4.3-037" "REQ-24502-7.2.4.4.2-039" "REQ-24502-7.2.4.4.3-036"]
theorem not_mandated_priority_rule (ue : Ue) (c : Config) (p : PlmnId) (hc : ue.config = some c)
    (hx : c.prefixes = [])
    (h : highestPriority c ue.forbidden ((c.selection.filterMap (·.plmn)).filter ue.inCountry) =
      some p) :
    notMandatedStep ue =
      .choose ⟨.n3iwf, .name (n3iwfName (formatOf c p) p), some p, .constructed⟩ ∧
      p ∉ ue.forbidden := by
  refine ⟨?_, (highestPriority_allowed _ _ _ _ h).2⟩
  simp only [notMandatedStep, hc, hx, List.filter_nil, bestMatch, h]

/-- With no usable PLMN of the visited country: the extended home configuration. -/
@[req "REQ-24502-7.2.4.3-038" "REQ-24502-7.2.4.4.2-040" "REQ-24502-7.2.4.4.3-037"]
theorem not_mandated_extended_rule (ue : Ue) (c : Config) (e : ExtendedEntry)
    (hc : ue.config = some c) (hx : c.prefixes = [])
    (h : highestPriority c ue.forbidden ((c.selection.filterMap (·.plmn)).filter ue.inCountry) =
      none)
    (he : bestMatch (·.snssais) ue.requested c.extendedHome = some e) :
    notMandatedStep ue = .choose ⟨.n3iwf, targetOf e.node, some ue.hplmn, .extended⟩ := by
  simp only [notMandatedStep, hc, hx, List.filter_nil, bestMatch, h, he]

/-- Then the home N3IWF identifier, or the Operator Identifier FQDN of the HPLMN. -/
theorem not_mandated_home (ue : Ue) (c : Config) (hc : ue.config = some c) (hx : c.prefixes = [])
    (h : highestPriority c ue.forbidden ((c.selection.filterMap (·.plmn)).filter ue.inCountry) =
      none) (he : c.extendedHome = []) :
    notMandatedStep ue = .choose
      (match c.homeN3iwf with
       | some id => ⟨.n3iwf, targetOf id, some ue.hplmn, .homeIdentifier⟩
       | none => ⟨.n3iwf, .name (.n3iwfOperator ue.hplmn), some ue.hplmn, .constructed⟩) := by
  simp only [notMandatedStep, hc, hx, List.filter_nil, bestMatch, h, he]

@[req "REQ-24502-7.2.4.3-039" "REQ-24502-7.2.4.3-040" "REQ-24502-7.2.4.3-041" "REQ-24502-7.2.4.3-042"]
theorem not_mandated_home_identifier (ue : Ue) (c : Config) (id : NodeId)
    (hc : ue.config = some c) (hx : c.prefixes = [])
    (h : highestPriority c ue.forbidden ((c.selection.filterMap (·.plmn)).filter ue.inCountry) =
      none) (he : c.extendedHome = []) (hn : c.homeN3iwf = some id) :
    notMandatedStep ue = .choose ⟨.n3iwf, targetOf id, some ue.hplmn, .homeIdentifier⟩ := by
  rw [not_mandated_home ue c hc hx h he, hn]

@[req "REQ-24502-7.2.4.3-043" "REQ-24502-7.2.4.3-044" "REQ-24502-7.2.4.4.2-044" "REQ-24502-7.2.4.4.2-045"]
theorem not_mandated_home_constructed (ue : Ue) (c : Config)
    (hc : ue.config = some c) (hx : c.prefixes = [])
    (h : highestPriority c ue.forbidden ((c.selection.filterMap (·.plmn)).filter ue.inCountry) =
      none) (he : c.extendedHome = []) (hn : c.homeN3iwf = none) :
    notMandatedStep ue =
      .choose ⟨.n3iwf, .name (.n3iwfOperator ue.hplmn), some ue.hplmn, .constructed⟩ := by
  rw [not_mandated_home ue c hc hx h he, hn]

@[req "REQ-24502-7.2.4.4.2-041" "REQ-24502-7.2.4.4.2-042" "REQ-24502-7.2.4.4.2-043"]
theorem not_mandated_home_identifier_ims (ue : Ue) (c : Config) (id : NodeId)
    (hc : ue.config = some c) (hx : c.prefixes = [])
    (h : highestPriority c ue.forbidden ((c.selection.filterMap (·.plmn)).filter ue.inCountry) =
      none) (he : c.extendedHome = []) (hn : c.homeN3iwf = some id) :
    ∃ ch, notMandatedStep ue = .choose ch ∧ ch.selected = some ue.hplmn ∧
      ch.target = targetOf id :=
  ⟨_, not_mandated_home_identifier ue c id hc hx h he hn, rfl, rfl⟩

@[req "REQ-24502-7.2.4.4.3-038" "REQ-24502-7.2.4.4.3-039" "REQ-24502-7.2.4.4.3-040" "REQ-24502-7.2.4.4.3-041"]
theorem not_mandated_home_selects_hplmn (ue : Ue) (c : Config)
    (hc : ue.config = some c) (hx : c.prefixes = [])
    (h : highestPriority c ue.forbidden ((c.selection.filterMap (·.plmn)).filter ue.inCountry) =
      none) (he : c.extendedHome = []) :
    ∃ ch, notMandatedStep ue = .choose ch ∧ ch.selected = some ue.hplmn := by
  refine ⟨_, not_mandated_home ue c hc hx h he, ?_⟩
  cases c.homeN3iwf <;> rfl

@[req "REQ-24502-7.2.4.3-045" "REQ-24502-7.2.4.3-046" "REQ-24502-7.2.4.4.2-046" "REQ-24502-7.2.4.4.2-047"]
theorem not_mandated_resolved (mode : Mode) (ue : Ue) (dns : Fqdn → DnsAnswer) (pick)
    (ch : Choice) (hd : visitedDirect mode ue = none) (h : notMandatedStep ue = .choose ch) :
    selectVisited mode ue dns (some []) false pick =
      (resolveChoice ue dns ch).getD .terminate := by
  apply visited_naptr_resolved
  rw [epdg_not_mandated_rule mode ue pick hd, h]

@[req "REQ-24502-7.2.4.4.3-042"]
theorem nonIms_unresponsive_naptr_terminates (ue : Ue) (dns) (b : Bool) (pick)
    (hd : visitedDirect .nonIms ue = none) :
    selectVisited .nonIms ue dns none b pick = .terminate := by
  simp [selectVisited, visitedStep, hd]

/-! ## IKE failures -/

/-- What the UE does when a node does not answer IKE_SA_INIT (or, for IMS, when IMS voice
over PS is reported not supported over non-3GPP access). -/
inductive Recovery where
  /-- Next configured FQDN or IP address of the same kind of node in the HPLMN. -/
  | nextPreconfigured
  /-- Select again, excluding the node that did not answer. -/
  | reselectExcluding (address : IpAddr)
  /-- Select again, with the VPLMN's prefix and selection entries treated as absent. -/
  | reselectWithoutVplmn (v : PlmnId)
  | otherKindSamePlmn (kind : NodeKind)
  deriving DecidableEq, Repr

structure FailureContext where
  /-- The node was found with the extended or home identifier configuration of the HPLMN. -/
  fromHomeConfiguration : Bool
  morePreconfigured : Bool
  /-- All received addresses of the node failed. -/
  allAddressesFailed : Bool
  /-- The node was in the registered VPLMN, built from its selection entry. -/
  vplmn : Option PlmnId
  failedAddress : IpAddr
  deriving Repr

/-- N3IWF only: next preconfigured HPLMN N3IWF, else reselect excluding the failed one, and
without the VPLMN entries if all its addresses failed. -/
@[req "REQ-24502-7.2.4.3-049" "REQ-24502-7.2.4.3-050" "REQ-24502-7.2.4.3-051"]
def recoverN3iwfOnly (f : FailureContext) : Recovery :=
  if f.fromHomeConfiguration && f.morePreconfigured then .nextPreconfigured
  else
    match f.vplmn with
    | some v =>
      if f.allAddressesFailed then .reselectWithoutVplmn v else .reselectExcluding f.failedAddress
    | none => .reselectExcluding f.failedAddress

/-- With ePDG support: next preconfigured node of the same kind, then the other kind in the
same PLMN, then the VPLMN entries are ignored. -/
@[req "REQ-24502-7.2.4.4.2-051" "REQ-24502-7.2.4.4.2-052" "REQ-24502-7.2.4.4.2-055" "REQ-24502-7.2.4.4.2-056"]
def recoverWithEpdg (kind : NodeKind) (otherKindTried : Bool) (f : FailureContext) : Recovery :=
  if f.fromHomeConfiguration && f.morePreconfigured then .nextPreconfigured
  else if !otherKindTried then
    .otherKindSamePlmn (match kind with | .n3iwf => .epdg | .epdg => .n3iwf)
  else
    match f.vplmn with
    | some v => .reselectWithoutVplmn v
    | none => .reselectExcluding f.failedAddress

@[req "REQ-24502-7.2.4.4.3-048" "REQ-24502-7.2.4.4.3-051" "REQ-24502-7.2.4.4.3-052"]
def recoverNonIms := recoverWithEpdg

/-- The configuration with the VPLMN's entries treated as absent. -/
def dropPlmn (c : Config) (v : PlmnId) : Config :=
  { c with selection := c.selection.filter (·.plmn != some v),
           prefixes := c.prefixes.filter (·.plmn != v) }

/-- After dropping the entries the VPLMN is no longer chosen directly: the NAPTR query
decides. -/
theorem dropPlmn_no_direct (mode : Mode) (ue : Ue) (c : Config) (v : PlmnId)
    (hv : ue.registeredVplmn = some v) :
    visitedDirect mode { ue with config := some (dropPlmn c v) } = none := by
  have h1 : prefixesFor (dropPlmn c v) v = [] := by
    simp [prefixesFor, dropPlmn, List.filter_filter]
  have h2 : entryFor (dropPlmn c v) v = none := by
    simp [entryFor, dropPlmn, List.find?_eq_none, List.mem_filter]
  simp [visitedDirect, hv, prefixedChoice, h1, h2, bestMatch]

end FiveGLean.TS24502.N3an
