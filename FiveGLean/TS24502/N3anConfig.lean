/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24502.Codec
import FiveGLean.TS23003.Slicing

/-!
# TS 24.502 clauses 7.2.2 to 7.2.4.2: N3AN node configuration information

The configuration a UE uses to select an N3IWF or an ePDG, the FQDNs it builds (formats of
TS 23.003), the best S-NSSAI match and the NAPTR test for a mandated visited country.
-/

namespace FiveGLean.TS24502.N3an

open FiveGLean.Spec FiveGLean.TS24502
open FiveGLean.TS23003 (PlmnId)
open FiveGLean.TS23003.Slicing (Snssai)

/-! ## Configuration (7.2.2) -/

/-- Format of the FQDN to build, from an N3AN node selection information entry. -/
inductive FqdnFormat where
  | operatorId | tai
  deriving DecidableEq, Repr

/-- One N3AN node selection information entry: a PLMN (`none` is `any_PLMN`), the preference
parameter, the FQDN format and the PLMN priority (a smaller number is higher priority). -/
structure SelEntry where
  plmn : Option PlmnId
  preferEpdg : Bool := false
  format : FqdnFormat := .operatorId
  priority : Nat := 0
  deriving DecidableEq, Repr

/-- A home N3IWF or ePDG identifier: an IP address or an FQDN. -/
inductive NodeId where
  | ip (a : IpAddr)
  | fqdn (name : List Char)
  deriving DecidableEq, Repr

/-- An entry of the extended home N3IWF identifier configuration. -/
structure ExtendedEntry where
  node : NodeId
  snssais : List Snssai
  deriving DecidableEq, Repr

/-- A slice-specific N3IWF prefix entry, valid in the PLMN that provisioned it. -/
structure PrefixEntry where
  plmn : PlmnId
  pfx : List Char
  snssais : List Snssai
  deriving DecidableEq, Repr

/-- The N3AN node configuration information. -/
structure Config where
  selection : List SelEntry
  homeN3iwf : Option NodeId := none
  homeEpdg : Option NodeId := none
  extendedHome : List ExtendedEntry := []
  prefixes : List PrefixEntry := []
  deriving Repr

/-- The selection information contains at least an entry for the HPLMN and one for
`any_PLMN`. -/
@[req "REQ-24502-7.2.2-002" "REQ-24502-7.2.2-003"]
def Config.wellFormed (c : Config) (hplmn : PlmnId) : Bool :=
  c.selection.any (·.plmn == some hplmn) && c.selection.any (·.plmn.isNone)

/-- The optional parts are exactly home N3IWF, home ePDG, extended home N3IWF and slice
prefix configurations; a configuration with only the selection information is valid. -/
@[req "REQ-24502-7.2.2-004" "REQ-24502-7.2.2-005" "REQ-24502-7.2.2-006" "REQ-24502-7.2.2-007"]
def Config.minimal (selection : List SelEntry) : Config := { selection }

theorem minimal_has_no_options (s : List SelEntry) :
    (Config.minimal s).homeN3iwf = none ∧ (Config.minimal s).homeEpdg = none ∧
      (Config.minimal s).extendedHome = [] ∧ (Config.minimal s).prefixes = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Configuration provisioned by implementation specific means is used only when the H-PCF
provided none. -/
@[req "REQ-24502-7.2.2-001"]
def effectiveConfig (fromHPcf implementationSpecific : Option Config) : Option Config :=
  fromHPcf.or implementationSpecific

theorem hpcf_takes_precedence (c : Config) (i : Option Config) :
    effectiveConfig (some c) i = some c := rfl

/-- The V-PCF only contributes the slice-specific prefix entries of the visited PLMN; the
UE ignores anything else it sends. -/
@[req "REQ-24502-6.4.1-001"]
def mergeVPcf (home : Config) (visited : PlmnId) (fromVPcf : Config) : Config :=
  { home with prefixes := home.prefixes ++ fromVPcf.prefixes.filter (·.plmn == visited) }

theorem vpcf_does_not_change_the_rest (h v : Config) (p : PlmnId) :
    (mergeVPcf h p v).selection = h.selection ∧ (mergeVPcf h p v).homeN3iwf = h.homeN3iwf ∧
      (mergeVPcf h p v).extendedHome = h.extendedHome := ⟨rfl, rfl, rfl⟩

/-! ## DNS (7.2.2, 7.2.3, 7.2.4.2) -/

/-- The FQDN a UE queries: an ePDG one is that of TS 23.003 clause 19, here abstract in the
PLMN and format. -/
inductive Fqdn where
  | n3iwfOperator (p : PlmnId)
  | n3iwfTai (p : PlmnId)
  | n3iwfPrefixed (pfx : List Char) (format : FqdnFormat) (p : PlmnId)
  | epdg (format : FqdnFormat) (p : PlmnId)
  | configured (name : List Char)
  deriving DecidableEq, Repr

/-- Whether the name carries a slice prefix label. -/
def Fqdn.isPrefixed : Fqdn → Bool
  | .n3iwfPrefixed .. => true
  | _ => false

/-- The same name without the prefix label. -/
def Fqdn.withoutPrefix : Fqdn → Fqdn
  | .n3iwfPrefixed _ .operatorId p => .n3iwfOperator p
  | .n3iwfPrefixed _ .tai p => .n3iwfTai p
  | f => f

/-- The N3IWF FQDN of a PLMN in a given format, with no prefix. -/
def n3iwfName : FqdnFormat → PlmnId → Fqdn
  | .operatorId, p => .n3iwfOperator p
  | .tai, p => .n3iwfTai p

theorem withoutPrefix_prefixed (pfx : List Char) (f : FqdnFormat) (p : PlmnId) :
    (Fqdn.n3iwfPrefixed pfx f p).withoutPrefix = n3iwfName f p := by
  cases f <;> rfl

/-- What a DNS resolution returns. -/
inductive DnsAnswer where
  | noResponse
  | records (addresses : List IpAddr)
  deriving DecidableEq, Repr

/-- The address of the same IP version as the local address, if any. -/
def sameVersion (localIsV4 : Bool) (addresses : List IpAddr) : Option IpAddr :=
  addresses.find? (·.isV4 == localIsV4)

theorem sameVersion_version {v : Bool} {l : List IpAddr} {a : IpAddr}
    (h : sameVersion v l = some a) : a.isV4 = v ∧ a ∈ l := by
  refine ⟨?_, List.mem_of_find?_eq_some h⟩
  have := List.find?_some h
  simpa using this

/-- The NAPTR answer for the Visited Country FQDN: the PLMNs whose service instance names
are of the form `n3iwf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
def mandatingPlmns (records : List PlmnId) : List PlmnId := records

/-- One or more records mean the visited country mandates N3IWF selection, none that it
does not. -/
@[req "REQ-24502-7.2.4.2-001" "REQ-24502-7.2.4.2-002" "REQ-24502-7.2.4.2-003"]
def countryMandatesN3iwf (records : List PlmnId) : Bool := !(mandatingPlmns records).isEmpty

theorem mandates_iff (r : List PlmnId) : countryMandatesN3iwf r = true ↔ r ≠ [] := by
  cases r <;> simp [countryMandatesN3iwf, mandatingPlmns]

/-- The UE resolves N3IWF and ePDG FQDNs with standard DNS. -/
@[req "REQ-24502-7.2.2-008"]
def resolve (dns : Fqdn → DnsAnswer) (name : Fqdn) : DnsAnswer := dns name

/-! ## Country (7.2.3) and variant of the procedure (7.2.4.1) -/

inductive Country where
  | home | visited
  deriving DecidableEq, Repr

/-- Which procedure an unknown or known country leads to. -/
inductive Start where
  | stop
  | nonEmergency (c : Country)
  | emergency (c : Country)
  deriving DecidableEq, Repr

/-- Without knowing its country the UE stops; otherwise it follows clause 7.2.4, or 7.2.6
for emergency services. -/
@[req "REQ-24502-7.2.3-001" "REQ-24502-7.2.3-002"]
def start (country : Option Country) (emergency : Bool) : Start :=
  match country with
  | none => .stop
  | some c => if emergency then .emergency c else .nonEmergency c

/-- The procedure variant: N3IWF only (7.2.4.3), or with ePDG, for an IMS service or not
(7.2.4.4). -/
inductive Mode where
  | n3iwfOnly | ims | nonIms
  deriving DecidableEq, Repr

@[req "REQ-24502-7.2.4.1-001" "REQ-24502-7.2.4.1-002" "REQ-24502-7.2.4.4.1-001"]
def modeFor (supportsEpdg forIms : Bool) : Mode :=
  if supportsEpdg then (if forIms then .ims else .nonIms) else .n3iwfOnly

/-! ## Best S-NSSAI match -/

/-- How many of the requested S-NSSAIs an entry's list covers. -/
def matchCount (requested supported : List Snssai) : Nat :=
  (requested.filter fun s => supported.contains s).length

/-- The first entry with the largest number of matching S-NSSAIs. -/
def bestMatch {α : Type} (key : α → List Snssai) (requested : List Snssai) : List α → Option α
  | [] => none
  | a :: l =>
    match bestMatch key requested l with
    | none => some a
    | some b =>
      if matchCount requested (key b) ≤ matchCount requested (key a) then some a else some b

theorem bestMatch_spec {α : Type} (key : α → List Snssai) (req' : List Snssai) (l : List α)
    (a : α) (h : bestMatch key req' l = some a) :
    a ∈ l ∧ ∀ b ∈ l, matchCount req' (key b) ≤ matchCount req' (key a) := by
  induction l generalizing a with
  | nil => simp [bestMatch] at h
  | cons x l ih =>
    cases hl : bestMatch key req' l with
    | none =>
      have : l = [] := by
        cases l with
        | nil => rfl
        | cons y l =>
          simp only [bestMatch] at hl
          split at hl
          · simp at hl
          · split at hl <;> simp at hl
      subst this
      simp [bestMatch] at h
      subst h
      simp
    | some b =>
      have ⟨hm, hle⟩ := ih b hl
      simp only [bestMatch, hl] at h
      split at h
      · rename_i hc
        cases h
        refine ⟨by simp, ?_⟩
        intro c hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact Nat.le_refl _
        · exact Nat.le_trans (hle c hc') hc
      · rename_i hc
        cases h
        refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
        intro c hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · omega
        · exact hle c hc'

theorem bestMatch_isSome {α : Type} (key : α → List Snssai) (req' : List Snssai) (l : List α)
    (h : l ≠ []) : (bestMatch key req' l).isSome := by
  cases l with
  | nil => exact absurd rfl h
  | cons x l =>
    simp only [bestMatch]
    split
    · rfl
    · split <;> rfl

/-! ## PLMN priority -/

/-- The entry of a PLMN in the selection information. -/
def entryFor (c : Config) (p : PlmnId) : Option SelEntry := c.selection.find? (·.plmn == some p)

/-- The allowed PLMN of `candidates` with the highest priority in the selection
information. -/
def highestPriority (c : Config) (forbidden candidates : List PlmnId) : Option PlmnId :=
  let ranked := c.selection.filterMap fun e =>
    e.plmn.bind fun p =>
      if candidates.contains p && !forbidden.contains p then some (p, e.priority) else none
  (ranked.foldl (fun best x =>
    match best with
    | none => some x
    | some b => if x.2 < b.2 then some x else some b) none).map (·.1)

theorem foldl_min_mem (l : List (PlmnId × Nat)) (init : Option (PlmnId × Nat)) (r : PlmnId × Nat)
    (h : l.foldl (fun best x =>
      match best with
      | none => some x
      | some b => if x.2 < b.2 then some x else some b) init = some r) :
    r ∈ l ∨ init = some r := by
  induction l generalizing init with
  | nil => exact Or.inr h
  | cons x l ih =>
    rcases ih _ h with h' | h'
    · exact Or.inl (List.mem_cons_of_mem _ h')
    · cases init with
      | none => cases h'; exact Or.inl (by simp)
      | some b =>
        simp only at h'
        split at h'
        · cases h'; exact Or.inl (by simp)
        · exact Or.inr h'

/-- The chosen PLMN is a candidate and is never forbidden. -/
theorem highestPriority_allowed (c : Config) (f cand : List PlmnId) (p : PlmnId)
    (h : highestPriority c f cand = some p) : p ∈ cand ∧ p ∉ f := by
  simp only [highestPriority, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  rcases foldl_min_mem _ _ _ hr with hm | hm
  · obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hm
    cases hp : e.plmn with
    | none => simp [hp] at he
    | some q =>
      simp only [hp, Option.bind_some] at he
      split at he
      · rename_i hc
        cases he
        simpa using hc
      · cases he
  · cases hm

end FiveGLean.TS24502.N3an
