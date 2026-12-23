/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Forking

/-!
# TS 23.228 clauses 4.3.1 to 4.3.4: addresses, identities and network nodes

Private and Public User Identities, their storage, registration and grouping in the HSS, and the
relationship between them. GRUUs are modelled in `Gruu`.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## 4.3.1: the IP address -/

/-- The IMS view of a UE's IP address and its dialogs. -/
structure UeAddressState where
  address : String
  registered : Bool
  dialogs : List String
  deriving DecidableEq, Repr

/-- A change of the IP address used for IMS drops the active SIP dialogs and triggers automatic
registration. -/
@[req "REQ-23228-4.3.1-001"]
def changeAddress (s : UeAddressState) (a : String) : UeAddressState × Bool :=
  if a == s.address then (s, false)
  else ({ address := a, registered := false, dialogs := [] }, true)

theorem changed_address_reregisters (s : UeAddressState) (a : String) (h : a ≠ s.address) :
    (changeAddress s a).1.dialogs = [] ∧ (changeAddress s a).2 = true := by
  simp [changeAddress, h]

/-- To spare ongoing services the UE does not choose to change its address while it is engaged
in dialogs (INVITE or SUBSCRIBE-NOTIFY). -/
@[req "REQ-23228-4.3.1-002"]
def mayChangeAddress (s : UeAddressState) : Bool := s.dialogs.isEmpty

theorem no_change_in_dialog (s : UeAddressState) (h : s.dialogs ≠ []) :
    mayChangeAddress s = false := by
  simpa [mayChangeAddress] using h

/-! ## 4.3.3: user identities -/

/-- The URI schemes a Public User Identity can have; E.164 numbers come as TEL URIs. -/
inductive UriScheme where
  | sip | tel
  deriving DecidableEq, Repr

/-- A Public User Identity, possibly wildcarded (its `value` is then a pattern such as
`sip:chatlist!.*!@example.com`). -/
structure PublicId where
  scheme : UriScheme
  value : String
  wildcard : Bool := false
  barred : Bool := false
  deriving DecidableEq, Repr

/-- A Private User Identity in Network Access Identifier form: `user@realm`. -/
structure PrivateId where
  user : String
  realm : String
  deriving DecidableEq, Repr

/-- The kind of module of a UE that stores identities. -/
inductive Store where
  | isim | imc
  deriving DecidableEq, Repr

/-- The identity data an ISIM or IMC holds: one Private User Identity, at least one Public User
Identity and the home domain name. It is read-only for the UE; additional Public User
Identities need not be stored. -/
@[req "REQ-23228-4.3.3.1-004" "REQ-23228-4.3.3.2-003" "REQ-23228-4.3.3.4-008"]
structure IdentityModule where
  kind : Store
  privateId : PrivateId
  publicId : PublicId
  morePublicIds : List PublicId := []
  homeDomain : String

/-- A UE may only read the stored data: no operation writes the Private User Identity, the
Public User Identity or the home domain name. -/
@[req "REQ-23228-4.3.3.1-006" "REQ-23228-4.3.3.2-005" "REQ-23228-4.3.3.4-010"]
def IdentityModule.ueWrite (m : IdentityModule) (_field _value : String) : IdentityModule := m

theorem ue_write_no_effect (m : IdentityModule) (f v : String) : m.ueWrite f v = m := rfl

/-- UEs supporting only non-3GPP accesses, or using an SNPN, that have neither ISIM nor USIM but
an IMC read identities and home domain name from the IMC. -/
@[req "REQ-23228-4.3.3.1-005" "REQ-23228-4.3.3.2-004" "REQ-23228-4.3.3.4-009"]
def identitySource (non3gppOnlyOrSnpn hasIsim hasUsim hasImc : Bool) : Option Store :=
  if hasIsim then some .isim
  else if non3gppOnlyOrSnpn && !hasUsim && hasImc then some .imc
  else none

theorem imc_case (h : Bool) : identitySource true false false h = if h then some .imc else none := by
  cases h <;> rfl

/-- The IMS subscription data of the HSS. -/
structure Profile where
  name : String
  deriving DecidableEq, Repr

/-- A Public User Identity with the data the HSS holds for it: its service profile, its
implicit registration set, the Private User Identities allowed to use it and its alias
group. -/
structure PublicEntry where
  id : PublicId
  profile : Profile
  implicitSet : Nat
  privateIds : List PrivateId
  aliasGroup : Option Nat := none
  deriving DecidableEq, Repr

/-- An IMS subscription. It can serve several users and several identities; all its service
profiles and data live in one HSS. -/
@[req "REQ-23228-4.3.3.4-013" "REQ-23228-4.3.3.4-014" "REQ-23228-4.3.3.4-007"]
structure Subscriber where
  hss : String
  privateIds : List PrivateId
  entries : List PublicEntry
  deriving Repr

/-- Every user has at least one Private User Identity and at least one Public User Identity, one
of which is a SIP URI; every implicit registration set also contains a SIP URI. -/
@[req "REQ-23228-4.3.3.1-001" "REQ-23228-4.3.3.2-001" "REQ-23228-4.3.3.2-008"]
def Subscriber.valid (s : Subscriber) : Bool :=
  !s.privateIds.isEmpty &&
  s.entries.any (·.id.scheme == .sip) &&
  s.entries.all (fun e => s.entries.any fun f => f.implicitSet == e.implicitSet &&
    f.id.scheme == .sip)

theorem valid_has_sip (s : Subscriber) (h : s.valid = true) :
    ∃ e ∈ s.entries, e.id.scheme = .sip := by
  simp only [Subscriber.valid, Bool.and_eq_true] at h
  obtain ⟨⟨_, h2⟩, _⟩ := h
  obtain ⟨e, he, hs⟩ := List.any_eq_true.1 h2
  exact ⟨e, he, by simpa using hs⟩

/-- The Private User Identity is assigned by the home operator, is permanent for the life of the
subscription, and identifies it in the home network; it is a globally unique NAI. -/
@[req "REQ-23228-4.3.3.1-002" "REQ-23228-4.3.3.1-007" "REQ-23228-4.3.3.1-008"
  "REQ-23228-4.3.3.4-001"]
def PrivateId.nai (p : PrivateId) : String := p.user ++ "@" ++ p.realm

/-- Every registration request (initial, re-registration, de-registration) from the UE carries
the Private User Identity. -/
@[req "REQ-23228-4.3.3.1-003"]
inductive RegisterRequest where
  | initial (privateId : PrivateId) (publicId : PublicId)
  | refresh (privateId : PrivateId) (publicId : PublicId)
  | dereg (privateId : PrivateId) (publicId : PublicId)
  deriving DecidableEq, Repr

def RegisterRequest.privateId : RegisterRequest → PrivateId
  | .initial p _ | .refresh p _ | .dereg p _ => p

/-- Charging records may carry the Private User Identity according to operator policy. -/
@[req "REQ-23228-4.3.3.1-009"]
def chargingIdentity (operatorPolicy : Bool) (p : PrivateId) : Option String :=
  if operatorPolicy then some p.nai else none

/-- When mobile terminated SMS without MSISDN is needed the Private User Identity is derived from
the IMSI, in the form of TS 23.003 clause 13.3 (the realm is built from MNC and MCC). -/
@[req "REQ-23228-4.3.3.1-010"]
def privateIdFromImsi (imsi mnc mcc : String) : PrivateId :=
  { user := imsi, realm := "ims.mnc" ++ mnc ++ ".mcc" ++ mcc ++ ".3gppnetwork.org" }

theorem privateId_from_imsi_user (i n c : String) : (privateIdFromImsi i n c).user = i := rfl

/-- Identities take the forms of TS 23.003: a SIP URI, a TEL URI, and for routing only non
`tel:` forms are used. -/
@[req "REQ-23228-4.3.3.2-002" "REQ-23228-4.3.3.3-001"]
def PublicId.uri (i : PublicId) : String :=
  (match i.scheme with | .sip => "sip:" | .tel => "tel:") ++ i.value

/-- Routing inside IMS uses SIP URIs or other absolute URIs; a non-SIP absolute URI is only used
towards external networks. -/
@[req "REQ-23228-4.3.3.3-002"]
def usableForRouting (sipUri externalDestination : Bool) : Bool := sipUri || externalDestination

theorem non_sip_needs_external : usableForRouting false false = false := rfl

/-- An E.164 identity is never used to route: a session request based on it is converted to a
SIP URI for internal use. -/
@[req "REQ-23228-4.3.3.3-003"]
def internalUri (enum : String → Option PublicId) (i : PublicId) : Option PublicId :=
  match i.scheme with
  | .sip => some i
  | .tel => (enum i.value).filter (·.scheme == .sip)

theorem internal_is_sip (enum : String → Option PublicId) (i j : PublicId)
    (h : internalUri enum i = some j) : j.scheme = .sip := by
  unfold internalUri at h
  split at h
  · rename_i hs
    obtain rfl := Option.some.inj h
    exact hs
  · obtain ⟨_, hj⟩ := Option.filter_eq_some_iff.1 h
    simpa using hj

/-- For terminating sessions with a TEL URI the HSS, and the SLF when several HSS exist, know the
TEL URI identity. -/
@[req "REQ-23228-4.3.3.3-004"]
def locateSubscriber (slf : List Subscriber) (tel : String) : Option Subscriber :=
  slf.find? fun s => s.entries.any fun e => e.id.scheme == .tel && e.id.value == tel

theorem located_has_identity (slf : List Subscriber) (tel : String) (s : Subscriber)
    (h : locateSubscriber slf tel = some s) :
    s ∈ slf ∧ s.entries.any (fun e => e.id.scheme == .tel && e.id.value == tel) = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some (p := fun s : Subscriber =>
    s.entries.any fun e => e.id.scheme == .tel && e.id.value == tel) h⟩

/-! ## 4.3.3.2: registration of Public User Identities -/

/-- The registration state of the S-CSCF: which identities are registered, at which S-CSCF. -/
structure Registrations where
  scscf : String := ""
  registered : List PublicId := []
  deriving DecidableEq, Repr

/-- The implicit registration set of an identity. -/
def Subscriber.setOf (s : Subscriber) (i : PublicId) : List PublicId :=
  match s.entries.find? (·.id == i) with
  | some e => (s.entries.filter (·.implicitSet == e.implicitSet)).map (·.id)
  | none => []

/-- Explicit registration of an identity also registers implicitly its whole set, so that a user
with several identities registers them with one request, while identities outside that set can
still be registered one by one. Only distinct identities are registered explicitly. -/
@[req "REQ-23228-4.3.3.2-017" "REQ-23228-4.3.3.2-018" "REQ-23228-4.3.3.2-049"]
def register (s : Subscriber) (r : Registrations) (i : PublicId) : Registrations :=
  if i.wildcard then r
  else { r with registered := r.registered ++ (s.setOf i) }

theorem wildcard_not_explicit (s : Subscriber) (r : Registrations) (i : PublicId)
    (h : i.wildcard = true) : register s r i = r := by
  simp [register, h]

theorem register_registers_set (s : Subscriber) (r : Registrations) (i j : PublicId)
    (hw : i.wildcard = false) (hj : j ∈ s.setOf i) : j ∈ (register s r i).registered := by
  simp only [register, hw, Bool.false_eq_true, ite_false]
  exact List.mem_append_right _ hj

theorem register_keeps (s : Subscriber) (r : Registrations) (i j : PublicId)
    (h : j ∈ r.registered) : j ∈ (register s r i).registered := by
  unfold register
  split
  · exact h
  · exact List.mem_append_left _ h

/-- Sessions and session-unrelated procedures may be originated with, and delivered to, an
identity only once it is registered; services for unregistered users are the exception. -/
@[req "REQ-23228-4.3.3.2-006" "REQ-23228-4.3.3.2-015"]
def mayUseSession (r : Registrations) (i : PublicId) : Bool := r.registered.contains i

theorem usable_after_register (s : Subscriber) (r : Registrations) (i j : PublicId)
    (hw : i.wildcard = false) (hj : j ∈ s.setOf i) : mayUseSession (register s r i) j = true :=
  List.contains_iff_mem.2 (register_registers_set s r i j hw hj)

/-- Unregistered users still get their subscriber-specific services (clauses 5.6.5 and 5.12). -/
@[req "REQ-23228-4.3.3.2-007" "REQ-23228-4.3.3.2-016"]
def servicesFor (r : Registrations) (i : PublicId) (unregisteredServices : Bool) : Bool :=
  mayUseSession r i || unregisteredServices

theorem unregistered_services (r : Registrations) (i : PublicId) :
    servicesFor r i true = true := by
  simp [servicesFor]

/-- Alias identities share a group in the HSS: a change to service profile, service data or event
subscription applies to every member. -/
@[req "REQ-23228-4.3.3.2-009" "REQ-23228-4.3.3.2-010" "REQ-23228-4.3.3.2-011"
  "REQ-23228-4.3.3.4-003"]
def aliases (s : Subscriber) (i : PublicId) : List PublicId :=
  match s.entries.find? (·.id == i) with
  | some e =>
    match e.aliasGroup with
    | some g => (s.entries.filter (·.aliasGroup == some g)).map (·.id)
    | none => [i]
  | none => []

/-- A change of service profile reaches all aliases of the identity. -/
def Subscriber.setProfile (s : Subscriber) (i : PublicId) (p : Profile) : Subscriber :=
  { s with entries := s.entries.map fun e =>
    if (aliases s i).contains e.id then { e with profile := p } else e }

theorem setProfile_applies_to_aliases (s : Subscriber) (i : PublicId) (p : Profile)
    (e : PublicEntry) (he : e ∈ (s.setProfile i p).entries) (ha : e.id ∈ aliases s i) :
    e.profile = p := by
  simp only [Subscriber.setProfile, List.mem_map] at he
  obtain ⟨f, _, rfl⟩ := he
  split
  · rfl
  · rename_i h
    rw [ite_eq_right h] at ha
    exact absurd (List.contains_iff_mem.2 ha) h

/-- The interfaces on which the alias grouping is offered: to the AS (Sh, where operations apply
to the whole group), to the S-CSCF (Cx) and to the UE (Gm). -/
@[req "REQ-23228-4.3.3.2-012" "REQ-23228-4.3.3.2-013" "REQ-23228-4.3.3.2-014"]
inductive GroupInfoInterface where
  | sh | cx | gm
  deriving DecidableEq, Repr

def aliasInfo (s : Subscriber) (i : PublicId) (_via : GroupInfoInterface) : List PublicId :=
  aliases s i

theorem alias_same_on_all_interfaces (s : Subscriber) (i : PublicId) (a b : GroupInfoInterface) :
    aliasInfo s i a = aliasInfo s i b := rfl

/-- Public User Identities identify the user's data in the HSS, for example during a mobile
terminated session set-up. -/
@[req "REQ-23228-4.3.3.2-019"]
def userData (s : Subscriber) (i : PublicId) : Option PublicEntry :=
  s.entries.find? (·.id == i)

/-! ## Wildcarded identities -/

/-- The identity of the implicit registration set that serves a request: a distinct identity
wins over any wildcarded one matching it; `covers` says whether a wildcard matches. -/
@[req "REQ-23228-4.3.3.2-047" "REQ-23228-4.3.3.2-048" "REQ-23228-4.3.3.2-051"
  "REQ-23228-4.3.3.2-053"]
def matchIdentity (covers : String → String → Bool) (entries : List PublicEntry) (v : String) :
    Option PublicEntry :=
  match entries.find? (fun e => !e.id.wildcard && e.id.value == v) with
  | some e => some e
  | none => entries.find? (fun e => e.id.wildcard && covers e.id.value v)

theorem distinct_takes_precedence (covers : String → String → Bool) (es : List PublicEntry)
    (v : String) (e : PublicEntry) (he : e ∈ es) (hd : e.id.wildcard = false)
    (hv : e.id.value = v) :
    ∃ f, matchIdentity covers es v = some f ∧ f.id.wildcard = false := by
  unfold matchIdentity
  cases h : es.find? (fun e => !e.id.wildcard && e.id.value == v) with
  | some f =>
    refine ⟨f, rfl, ?_⟩
    have := List.find?_some (p := fun e : PublicEntry => !e.id.wildcard && e.id.value == v) h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1
  | none =>
    exact absurd (by simp [hd, hv] : (!e.id.wildcard && e.id.value == v) = true)
      (by simpa using List.find?_eq_none.1 h e he)

/-- A wildcarded identity has a single service profile, like a distinct identity registered
implicitly; a distinct identity matching it may have a different profile. -/
@[req "REQ-23228-4.3.3.2-050" "REQ-23228-4.3.3.2-052"]
def profileOf (covers : String → String → Bool) (entries : List PublicEntry) (v : String) :
    Option Profile :=
  (matchIdentity covers entries v).map (·.profile)

/-! ## 4.3.3.4: relationship of the identities -/

/-- All identities of a subscription register at the same S-CSCF, and one identity at one
S-CSCF only. -/
@[req "REQ-23228-4.3.3.4-004" "REQ-23228-4.3.3.4-005"]
def consistentAssignment (assigned : List (PublicId × String)) : Bool :=
  assigned.all fun a => assigned.all fun b => a.2 == b.2

theorem consistent_single_scscf (l : List (PublicId × String)) (h : consistentAssignment l = true)
    (a b : PublicId × String) (ha : a ∈ l) (hb : b ∈ l) : a.2 = b.2 := by
  have h1 := List.all_eq_true.1 h a ha
  simpa using List.all_eq_true.1 h1 b hb

/-- Only one service profile is active for an identity at the S-CSCF. -/
@[req "REQ-23228-4.3.3.4-006"]
def activeProfile (s : Subscriber) (i : PublicId) : Option Profile :=
  (userData s i).map (·.profile)

/-- The implicit registration set is independent of the service profile: identities of one set
may have different profiles. -/
@[req "REQ-23228-4.3.3.4-002"]
def profilesInSet (s : Subscriber) (set : Nat) : List Profile :=
  (s.entries.filter (·.implicitSet == set)).map (·.profile)

/-- A Public User Identity can be shared by several Private User Identities of the subscription
and so be registered from several UEs at different contacts. -/
@[req "REQ-23228-4.3.3.4-011" "REQ-23228-4.3.3.4-012"]
def sharedBy (s : Subscriber) (i : PublicId) : List PrivateId :=
  (userData s i).elim [] (·.privateIds)

structure Binding where
  publicId : PublicId
  privateId : PrivateId
  contact : String
  deriving DecidableEq, Repr

def bind (l : List Binding) (b : Binding) : List Binding :=
  l.filter (fun x => !(x.publicId == b.publicId && x.privateId == b.privateId &&
    x.contact == b.contact)) ++ [b]

theorem bind_keeps_other_contacts (l : List Binding) (b c : Binding) (h : c ∈ l)
    (hne : c.contact ≠ b.contact) : c ∈ bind l b := by
  refine List.mem_append_left _ (List.mem_filter.2 ⟨h, ?_⟩)
  simp [hne]

/-! ## 4.3.4 and 4.3.6: nodes and Public Service Identities -/

/-- CSCF, BGCF and MGCF nodes are identified on the SIP interfaces by a SIP URI built from a
host domain name or a network address. -/
@[req "REQ-23228-4.3.4-001"]
def nodeUri (hostOrAddress : String) : String := "sip:" ++ hostOrAddress

/-- A Public Service Identity names a service or a resource (a chat list, a local service) rather
than a user; it takes the forms of TS 23.003. -/
@[req "REQ-23228-4.3.6-001" "REQ-23228-4.3.6-002" "REQ-23228-4.3.6-003"]
structure Psi where
  uri : String
  /-- The Application Server that controls it. -/
  asName : String
  globallyRoutable : Bool := true
  deriving DecidableEq, Repr

/-- Public Service Identities are created statically or dynamically, managed and used under the
control of an AS, and IMS messages are routed by them. -/
@[req "REQ-23228-4.3.6-004" "REQ-23228-4.3.6-005" "REQ-23228-4.3.6-006"]
def createPsi (table : List Psi) (p : Psi) (requestedBy : String) : List Psi :=
  if requestedBy == p.asName && !table.any (·.uri == p.uri) then table ++ [p] else table

def routePsi (table : List Psi) (uri : String) : Option String :=
  (table.find? (·.uri == uri)).map (·.asName)

theorem created_psi_routes (t : List Psi) (p : Psi) (h : t.any (·.uri == p.uri) = false) :
    routePsi (createPsi t p p.asName) p.uri = some p.asName := by
  have h' : ∀ x ∈ t, ¬ (x.uri == p.uri) = true := by
    simpa using h
  have hn : t.find? (·.uri == p.uri) = none := List.find?_eq_none.2 h'
  simp [createPsi, routePsi, h, List.find?_append, hn]

theorem createPsi_only_by_as (t : List Psi) (p : Psi) (who : String) (h : who ≠ p.asName) :
    createPsi t p who = t := by
  simp [createPsi, h]

end FiveGLean.TS23228
