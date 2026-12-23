/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24502.Selection
import FiveGLean.TS24502.N3anSelect
import FiveGLean.TS24502.Establishment

/-!
# TS 24.502: list items of WLAN, network and gateway selection

The items that clauses 5.3 and 7 spell out one by one: the conditions that put a
WLAN in the home network list, the order of that list, solicitation of every
WLAN, the PLMN and SNPN candidates over a WLAN, onboarding, the FQDN format taken
from a selection information entry, the certificate of the N3IWF and the EAP
identity response of a device behind a wireline or trusted WLAN gateway.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS24502.Selection

open FiveGLean.Spec
open FiveGLean.TS23003 (PlmnId)

/-! ## The home network list (5.3.2.3) -/

/-- A WLAN is in the list only if the other criteria of the rule are met. -/
@[req "REQ-24502-5.3.2.3-020" "REQ-24502-5.3.2.3-021"]
theorem inHomeList_criteria (h : HomeNetwork) (c : Bool) (w : Wlan)
    (hl : inHomeList h c w = true) : c = true := by
  cases c with
  | true => rfl
  | false => simp [other_criteria_required] at hl

/-- Outside SNPN access mode: the PLMN list includes the HPLMN or an equivalent
PLMN. -/
@[req "REQ-24502-5.3.2.3-022" "REQ-24502-5.3.2.3-023"]
theorem inHomeList_plmn (h : HomeNetwork) (w : Wlan) (hn : h.nswo = false)
    (hs : h.snpnMode = false) (p : PlmnId) (hp : p = h.hplmn ∨ p ∈ h.equivalentPlmns)
    (hw : p ∈ w.plmns) : inHomeList h true w = true := by
  rcases hp with rfl | hp
  · simp [inHomeList, hn, hs, hw]
  · have : h.equivalentPlmns.any w.plmns.contains = true :=
      List.any_eq_true.mpr ⟨p, hp, by simpa using hw⟩
    simp [inHomeList, hn, hs, this]

/-- Outside SNPN access mode: the domain name list includes the home domain or the
domain of an equivalent PLMN. -/
@[req "REQ-24502-5.3.2.3-024" "REQ-24502-5.3.2.3-025"]
theorem inHomeList_domain (h : HomeNetwork) (w : Wlan) (hn : h.nswo = false)
    (hs : h.snpnMode = false) (hd : w.domainOfHome = true ∨ h.equivalentDomain = true) :
    inHomeList h true w = true := by
  rcases hd with hd | hd <;> simp [inHomeList, hn, hs, hd]

/-- 5G NSWO in SNPN access mode: the AAA connectivity list includes the registered
or the subscribed SNPN. -/
@[req "REQ-24502-5.3.2.3-026" "REQ-24502-5.3.2.3-027"]
theorem inHomeList_nswo (h : HomeNetwork) (w : Wlan) (hn : h.nswo = true) (s : Nat)
    (hs : h.registeredSnpn3gpp = some s ∨ h.subscribedSnpn = some s) (hw : s ∈ w.snpns) :
    inHomeList h true w = true := by
  rcases hs with hs | hs <;> simp [inHomeList, hn, hs, hw]

/-- With credentials holder support: an SNPN of the preferred lists. -/
@[req "REQ-24502-5.3.2.3-028"]
theorem inHomeList_preferred (h : HomeNetwork) (w : Wlan) (hn : h.nswo = true) (s : Nat)
    (hs : s ∈ h.preferredSnpns) (hw : s ∈ w.snpns) : inHomeList h true w = true := by
  have : h.preferredSnpns.any w.snpns.contains = true :=
    List.any_eq_true.mpr ⟨s, hs, by simpa using hw⟩
  simp [inHomeList, hn, this]

/-- With credentials holder support: an SNPN of a preferred GIN. -/
@[req "REQ-24502-5.3.2.3-029"]
theorem inHomeList_gin (h : HomeNetwork) (w : Wlan) (hn : h.nswo = true) (g : Nat)
    (hg : g ∈ h.preferredGins) (hw : g ∈ w.gins) : inHomeList h true w = true := by
  have : h.preferredGins.any w.gins.contains = true :=
    List.any_eq_true.mpr ⟨g, hg, by simpa using hw⟩
  simp [inHomeList, hn, this]

/-- The home network list ordered by the WLAN priority that the preferred SSID
list of the matching group gives (position in the list, best first). -/
@[req "REQ-24502-5.3.2.3-030"]
def orderBySsidPriority (preferred : List Nat) (ws : List Wlan) : List Wlan :=
  ws.mergeSort fun a b => decide (preferred.idxOf a.ssid ≤ preferred.idxOf b.ssid)

theorem orderBySsidPriority_perm (preferred : List Nat) (ws : List Wlan) :
    (orderBySsidPriority preferred ws).Perm ws := List.mergeSort_perm _ _

/-! ## Soliciting every WLAN (5.3A.2, 5.3D.2) -/

/-- The solicitation is repeated for all the WLANs of the available list. -/
@[req "REQ-24502-5.3A.2-007" "REQ-24502-5.3D.2-007"]
def solicitAll {α : Type} (one : Wlan → α) (available : List Wlan) : List (Wlan × α) :=
  available.map fun w => (w, one w)

theorem solicitAll_every {α : Type} (one : Wlan → α) (available : List Wlan) :
    (solicitAll one available).map (·.1) = available := by
  simp [solicitAll, Function.comp_def]

/-! ## PLMN candidates where selection is mandatory (5.3A.4.1) -/

/-- The first listed PLMN of the user controlled list wins over the operator
controlled list. -/
@[req "REQ-24502-5.3A.4.1-012"]
theorem selectMandatory_user (c : PlmnContext) (realms : List PlmnId) (p : PlmnId)
    (hp : c.userList.find? realms.contains = some p) :
    selectMandatory c realms = .plmn p := by
  simp [selectMandatory, List.find?_append, hp]

/-- Without a listed PLMN in the user list, the operator controlled list decides. -/
@[req "REQ-24502-5.3A.4.1-013"]
theorem selectMandatory_operator (c : PlmnContext) (realms : List PlmnId) (p : PlmnId)
    (hu : c.userList.find? realms.contains = none)
    (hp : c.operatorList.find? realms.contains = some p) :
    selectMandatory c realms = .plmn p := by
  simp [selectMandatory, List.find?_append, hu, hp]

/-! ## SNPN candidates with credentials holder credentials (5.3D.4.1) -/

/-- An SNPN of the user controlled list that supports access with credentials
holder credentials is a candidate. -/
@[req "REQ-24502-5.3D.4.1-010"]
theorem chCandidates_user (c : SnpnContext) (found : List FoundSnpn) (f : FoundSnpn)
    (hf : f ∈ found) (hch : f.chSupported = true) (hu : f.id ∈ c.userPreferred) :
    f.id ∈ chCandidates c found := by
  simp only [chCandidates, List.mem_append, List.mem_filter, List.any_eq_true]
  exact .inl (.inl (.inl ⟨hu, f, ⟨hf, hch⟩, by simp⟩))

/-- The same for the credentials holder controlled list of SNPNs. -/
@[req "REQ-24502-5.3D.4.1-011"]
theorem chCandidates_holder (c : SnpnContext) (found : List FoundSnpn) (f : FoundSnpn)
    (hf : f ∈ found) (hch : f.chSupported = true) (hu : f.id ∈ c.chPreferred) :
    f.id ∈ chCandidates c found := by
  simp only [chCandidates, List.mem_append, List.mem_filter, List.any_eq_true]
  exact .inl (.inl (.inr ⟨hu, f, ⟨hf, hch⟩, by simp⟩))

/-- An SNPN indicating a GIN of the credentials holder controlled list of GINs. -/
@[req "REQ-24502-5.3D.4.1-012"]
theorem chCandidates_gin (c : SnpnContext) (found : List FoundSnpn) (f : FoundSnpn)
    (hf : f ∈ found) (hch : f.chSupported = true) (g : Nat) (hg : g ∈ c.chGins)
    (hfg : g ∈ f.gins) : f.id ∈ chCandidates c found := by
  simp only [chCandidates, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
  exact .inl (.inr ⟨g, hg, f, ⟨⟨hf, hch⟩, by simpa using hfg⟩, rfl⟩)

/-- An SNPN named by no selection parameters, with no preferred GIN, that allows
unconfigured UEs. -/
@[req "REQ-24502-5.3D.4.1-013"]
theorem chCandidates_open (c : SnpnContext) (found : List FoundSnpn) (f : FoundSnpn)
    (hf : f ∈ found) (hn : f.id ∉ c.configured) (hg : f.gins.any c.chGins.contains = false)
    (ha : f.allowsUnconfigured = true) : f.id ∈ chCandidates c found := by
  simp only [chCandidates, List.mem_append, List.mem_map, List.mem_filter]
  exact .inr ⟨f, ⟨hf, by simp [hn, hg, ha]⟩, rfl⟩

/-! ## Onboarding (5.3D.5) -/

/-- The SNPN chosen allows onboarding and matches the pre-configured selection
information, whose contents are the implementation's (any predicate). -/
@[req "REQ-24502-5.3D.5-004" "REQ-24502-5.3D.5-005"]
theorem onboardingSnpn_matches (m : FoundSnpn → Bool) (failed : List Nat)
    (found : List FoundSnpn) (s : FoundSnpn) (h : onboardingSnpn m failed found = some s) :
    s.onboardingAllowed = true ∧ m s = true := by
  have := List.find?_some h
  simp at this
  exact this.1

/-- What the UE does in the selected SNPN. -/
inductive OnboardingAction where
  | initialRegistrationForOnboarding (snpn : Nat)
  deriving DecidableEq, Repr

/-- Initial registration for onboarding services in the selected SNPN. -/
@[req "REQ-24502-5.3D.5-006"]
def onboardingAction (m : FoundSnpn → Bool) (failed : List Nat) (found : List FoundSnpn) :
    Option OnboardingAction :=
  (onboardingSnpn m failed found).map fun s => .initialRegistrationForOnboarding s.id

end FiveGLean.TS24502.Selection

namespace FiveGLean.TS24502.N3an

open FiveGLean.Spec FiveGLean.TS24502
open FiveGLean.TS23003 (PlmnId)

/-! ## FQDN formats (7.2.4) -/

/-- The format of the FQDN of a PLMN is that of its selection information entry:
the visited PLMN, N3IWF only and IMS service. -/
@[req "REQ-24502-7.2.4.3-052" "REQ-24502-7.2.4.3-053" "REQ-24502-7.2.4.4.2-058"
  "REQ-24502-7.2.4.4.2-059"]
theorem formatOf_entry (c : Config) (p : PlmnId) (e : SelEntry) (h : entryFor c p = some e) :
    formatOf c p = e.format := by
  simp [formatOf, h]

/-- The same for non-IMS service. -/
@[req "REQ-24502-7.2.4.4.3-053" "REQ-24502-7.2.4.4.3-054"]
theorem formatOf_entry_nonIms (c : Config) (p : PlmnId) (e : SelEntry)
    (h : entryFor c p = some e) : n3iwfName (formatOf c p) p = n3iwfName e.format p := by
  rw [formatOf_entry c p e h]

/-- At home without a home N3IWF identifier: the FQDN has the format of the HPLMN
entry. -/
@[req "REQ-24502-7.2.4.4.2-057"]
theorem homeIdentifierChoice_format (c : Config) (ue : Ue) (e : SelEntry)
    (hn : c.homeN3iwf = none) (h : entryFor c ue.hplmn = some e) :
    (homeIdentifierChoice c ue).target = .name (n3iwfName e.format ue.hplmn) := by
  simp [homeIdentifierChoice, hn, formatOf_entry c ue.hplmn e h]

end FiveGLean.TS24502.N3an

namespace FiveGLean.TS24502.Establishment

open FiveGLean.Spec

/-! ## The N3IWF certificate (7.3.2.1) -/

/-- The CERT payload of the IKE_AUTH response: the N3IWF's certificate, present
when the request carried CERTREQ. -/
@[req "REQ-24502-7.3.2.1-012"]
def ikeAuthCert {α : Type} (certreqInRequest : Bool) (certificate : α) : Option α :=
  if certreqInRequest then some certificate else none

theorem ikeAuthCert_iff {α : Type} (r : Bool) (cert : α) :
    (ikeAuthCert r cert).isSome = r := by cases r <;> rfl

/-! ## The EAP identity response of a device behind a gateway (6.3.2, 7.3A.4.2) -/

/-- The gateway the link layer packets go to. -/
inductive LinkGateway where
  | wAgf | twap
  deriving DecidableEq, Repr

/-- A link layer protocol packet carrying an EAP message. -/
structure LinkPacket (α : Type) where
  towards : LinkGateway
  eapResponseIdentity : α

/-- The EAP-Response of identity type, encapsulated in link layer packets. -/
def identityPacket {α : Type} (g : LinkGateway) (response : α) : LinkPacket α := ⟨g, response⟩

/-- An N5GC device behind a CRG sends it towards the W-AGF. -/
@[req "REQ-24502-6.3.2-024"]
theorem identityPacket_wAgf {α : Type} (r : α) :
    (identityPacket .wAgf r).towards = .wAgf ∧
      (identityPacket .wAgf r).eapResponseIdentity = r := ⟨rfl, rfl⟩

/-- An N5CW device sends it towards the TWAP. -/
@[req "REQ-24502-7.3A.4.2-006"]
theorem identityPacket_twap {α : Type} (r : α) :
    (identityPacket .twap r).towards = .twap ∧
      (identityPacket .twap r).eapResponseIdentity = r := ⟨rfl, rfl⟩

end FiveGLean.TS24502.Establishment
