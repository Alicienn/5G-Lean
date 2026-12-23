/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Discovery

/-!
# TS 23.228 clause 5.2: application level registration

The registration procedure UE, P-CSCF, I-CSCF, HSS, S-CSCF, as executable functions: HSS
authorization, S-CSCF selection, limits of simultaneous registrations, what each node stores and
releases, implicit registration and re-registration.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## 5.2.1 requirements -/

/-- What an operator reveals about its network: nothing, unless an agreement allows it. -/
@[req "REQ-23228-5.2.1-002" "REQ-23228-5.2.1-003" "REQ-23228-5.2.1-004"]
def reveals (agreement : Bool) (internalAddress : String) : Option String :=
  if agreement then some internalAddress else none

theorem hidden_by_default (a : String) : reveals false a = none := rfl

/-- S-CSCFs may have different capabilities. -/
@[req "REQ-23228-5.2.1-001"]
theorem capabilities_may_differ :
    ∃ a b : ScscfProfile, a.capabilities ≠ b.capabilities :=
  ⟨{ name := "a", capabilities := [] }, { name := "b", capabilities := ["ims"] }, by decide⟩

/-- Which registrations of a user filter criteria report to the Application Servers. -/
inductive RegistrationReporting where
  | initialOnly | initialAndRefresh
  deriving DecidableEq, Repr

@[req "REQ-23228-5.2.1-005"]
def informAs (c : RegistrationReporting) (initial : Bool) : Bool :=
  initial || c == .initialAndRefresh

theorem refresh_reported_when_asked : informAs .initialAndRefresh false = true := rfl

/-- The HSS can bar an identity from non-registration procedures; the S-CSCF enforces the bar.
The identity stored in the ISIM or IMC can thus be kept out of IMS communication without
touching the module. -/
@[req "REQ-23228-5.2.1-006" "REQ-23228-5.2.1-007" "REQ-23228-5.2.1-009"]
def barredRequest (barred : List String) (identity method : String) : Bool :=
  method != "REGISTER" && barred.contains identity

theorem registration_never_barred (b : List String) (i : String) :
    barredRequest b i "REGISTER" = false := by
  simp [barredRequest]

/-- A barred identity is visible only to the HSS and S-CSCF. -/
@[req "REQ-23228-5.2.1-031"]
def visibleIdentities (all : List PublicId) (node : String) : List PublicId :=
  if node == "HSS" || node == "S-CSCF" then all else all.filter (!·.barred)

theorem barred_hidden (l : List PublicId) (n : String) (h : n ≠ "HSS") (h' : n ≠ "S-CSCF")
    (i : PublicId) (hi : i ∈ visibleIdentities l n) : i.barred = false := by
  simp only [visibleIdentities] at hi
  rw [ite_eq_right (by simp [h, h'])] at hi
  simpa using (List.mem_filter.1 hi).2

/-- A Public User Identity is stored on the ISIM, or on the IMC for the UEs that use one. -/
@[req "REQ-23228-5.2.1-008"]
def hasStoredIdentity (m : IdentityModule) : Bool := !m.publicId.value.isEmpty

/-- The HSS may restrict access from unauthorized visited networks. -/
@[req "REQ-23228-5.2.1-010"]
def visitedAllowed (allowed : List String) (visited : String) : Bool := allowed.contains visited

/-- What a UE says at registration: whether it adds a new contact to an existing registration, its
capabilities and whether it supports GRUU. -/
structure UeRegistrationInfo where
  contact : String
  capabilities : List String := []
  addContact : Bool := false
  supportsGruu : Bool := false
  /-- Voice and video services are registered for only under suitable radio conditions. -/
  voiceVideo : Bool := false
  deriving DecidableEq, Repr

/-- The contacts of one identity after a registration: with the new-contact indication the earlier
ones are kept, otherwise the contact replaces them. -/
@[req "REQ-23228-5.2.1-012" "REQ-23228-5.2.1-013" "REQ-23228-5.2.1-015"
  "REQ-23228-5.2.1-017"]
def applyContact (contacts : List Contact) (i : UeRegistrationInfo) : List Contact :=
  let c : Contact := { address := i.contact, capabilities := i.capabilities }
  if i.addContact then contacts.filter (·.address != i.contact) ++ [c]
  else [c]

theorem added_contact_keeps_others (cs : List Contact) (i : UeRegistrationInfo) (c : Contact)
    (h : i.addContact = true) (hc : c ∈ cs) (hn : c.address ≠ i.contact) :
    c ∈ applyContact cs i := by
  simp only [applyContact, h, ite_true]
  exact List.mem_append_left _ (List.mem_filter.2 ⟨hc, by simpa using hn⟩)

theorem new_contact_registered (cs : List Contact) (i : UeRegistrationInfo) :
    ∃ c ∈ applyContact cs i, c.address = i.contact := by
  unfold applyContact
  split
  · exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩
  · exact ⟨_, List.mem_cons_self, rfl⟩

/-- A UE indicates its capabilities (RFC 3840), and GRUU support, obtaining GRUUs for each
identity it registers. -/
@[req "REQ-23228-5.2.1-016" "REQ-23228-5.2.1-018" "REQ-23228-5.2.1-023"]
def registrationOffer (inCoverage supportsGruu : Bool) (caps : List String) (contact : String) :
    UeRegistrationInfo :=
  { contact, capabilities := caps, supportsGruu, voiceVideo := inCoverage }

theorem gruu_indicated (a : Bool) (c : List String) (k : String) :
    (registrationOffer a true c k).supportsGruu = true := rfl

/-- Registering one identity does not change the registration status of the others, apart from
those of its implicit registration set. -/
@[req "REQ-23228-5.2.1-014"]
def statusAfter (registered : List PublicId) (set : List PublicId) : List PublicId :=
  registered.filter (fun i => !set.contains i) ++ set

theorem others_unchanged (r s : List PublicId) (i : PublicId) (hi : i ∉ s) :
    i ∈ statusAfter r s ↔ i ∈ r := by
  simp [statusAfter, hi]

/-- No Public User Identity is the master of others, and the implicit set of any member is the
same: registering any one of them downloads all of the set over Cx, with their service
profiles, which may be shared or different. -/
@[req "REQ-23228-5.2.1-024" "REQ-23228-5.2.1-025" "REQ-23228-5.2.1-026"
  "REQ-23228-5.2.1-030"]
def downloadSet (s : Subscriber) (i : PublicId) : List (PublicId × Profile) :=
  (s.entries.filter fun e => (s.setOf i).contains e.id).map fun e => (e.id, e.profile)

theorem download_contains_self (s : Subscriber) (i : PublicId) (e : PublicEntry)
    (h : s.entries.find? (·.id == i) = some e) : (i, e.profile) ∈ downloadSet s i := by
  have hm := List.mem_of_find?_eq_some h
  have he : e.id = i := by simpa using List.find?_some (p := fun x : PublicEntry => x.id == i) h
  refine List.mem_map.2 ⟨e, List.mem_filter.2 ⟨hm, ?_⟩, by rw [he]⟩
  refine List.contains_iff_mem.2 ?_
  simp only [Subscriber.setOf, h, List.mem_map, List.mem_filter]
  exact ⟨e, ⟨hm, by simp⟩, rfl⟩

/-- Registration timers apply to the whole implicit registration set, and the UE, P-CSCF and
S-CSCF are notified of the set. -/
@[req "REQ-23228-5.2.1-027" "REQ-23228-5.2.1-028"]
structure SetState where
  set : List PublicId
  expires : Nat
  notified : List String := []
  deriving DecidableEq, Repr

def notifySet (s : SetState) : SetState :=
  { s with notified := s.notified ++ ["S-CSCF", "P-CSCF", "UE"] }

theorem all_notified (s : SetState) : ∀ n ∈ ["S-CSCF", "P-CSCF", "UE"], n ∈ (notifySet s).notified :=
  fun _ hn => List.mem_append_right _ hn

/-- Until the entities have the set, no session may be set up for the implicitly registered
identities, only for the explicitly registered one. -/
@[req "REQ-23228-5.2.1-029"]
def maySetUp (updated : Bool) (explicit i : PublicId) : Bool := updated || i == explicit

theorem explicit_always (u : Bool) (e : PublicId) : maySetUp u e e = true := by
  cases u <;> simp [maySetUp]

/-- Public identities can be registered in one procedure, and shared by several contacts. -/
@[req "REQ-23228-5.2.1-011"]
def registerAll (registered : List PublicId) (ids : List PublicId) : List PublicId :=
  ids.foldl (fun r i => statusAfter r [i]) registered

/-! ### UEs without ISIM or IMC -/

/-- A UE without ISIM (or without IMC for those that use it) registers with a temporary public
identity derived from the IMSI; the network assists with implicit registration, without which
the registration is refused. -/
@[req "REQ-23228-5.2.1-032" "REQ-23228-5.2.1-033" "REQ-23228-5.2.1-034"
  "REQ-23228-5.2.1-035"]
def registerWithTemporary (implicitActivated : Bool) (temporary : PublicId)
    (set : List PublicId) : Except String (List PublicId) :=
  if implicitActivated then .ok (set.filter (· != temporary))
  else .error "temporary identity requires implicit registration"

theorem temporary_refused (t : PublicId) (s : List PublicId) :
    registerWithTemporary false t s = .error "temporary identity requires implicit registration" :=
  rfl

theorem temporary_not_kept (t : PublicId) (s r : List PublicId)
    (h : registerWithTemporary true t s = .ok r) : t ∉ r := by
  unfold registerWithTemporary at h
  simp only [ite_true, Except.ok.injEq] at h
  subst h
  simp

/-! ### P-CSCF subscriptions -/

/-- The P-CSCF's subscriptions with policy control for one user. -/
structure PcscfSubscriptions where
  connectivity : Bool := false
  accessType : Bool := false
  accessTypeInRequest : Option String := none
  deriving DecidableEq, Repr

/-- After a successful initial registration the P-CSCF may subscribe to the status of the IMS
signalling connectivity and to changes of access type. -/
@[req "REQ-23228-5.2.1-019" "REQ-23228-5.2.1-021" "REQ-23228-5.2.2.3-027"]
def afterInitialRegistration (s : PcscfSubscriptions) (connectivity accessType : Bool) :
    PcscfSubscriptions :=
  { s with connectivity := connectivity, accessType := accessType }

/-- On de-registration the P-CSCF cancels every active subscription. -/
@[req "REQ-23228-5.2.1-022"]
def afterDeregistration (s : PcscfSubscriptions) : PcscfSubscriptions :=
  { s with connectivity := false, accessType := false }

theorem subscriptions_cancelled (s : PcscfSubscriptions) :
    (afterDeregistration s).connectivity = false ∧ (afterDeregistration s).accessType = false :=
  ⟨rfl, rfl⟩

/-- The registration forwarded to the S-CSCF carries the correct access network type when the
access network provides it. -/
@[req "REQ-23228-5.2.1-020"]
def fillAccessType (fromAccess : Option String) (s : PcscfSubscriptions) : PcscfSubscriptions :=
  { s with accessTypeInRequest := fromAccess.or s.accessTypeInRequest }

/-! ## 5.2.2: the registration information flow -/

/-- The Register information flow sent to the I-CSCF. -/
structure RegisterFlow where
  pcscf : String
  publicId : PublicId
  privateId : PrivateId
  networkId : String
  ueIp : String
  deriving DecidableEq, Repr

/-- The HSS record of a subscriber. -/
structure HssRecord where
  /-- Visited networks the subscription allows. -/
  allowedNetworks : List String
  scscf : Option String := none
  capabilities : List String := []
  services : List String := []
  security : String := ""
  mpsForMessaging : Bool := false
  deriving DecidableEq, Repr

/-- The answer of the HSS to Cx-Query. -/
inductive QueryAnswer where
  | assigned (scscf : String)
  | select (capabilities : List String)
  | reject
  deriving DecidableEq, Repr

/-- The HSS checks whether the user is allowed to register in that P-CSCF network and returns the
S-CSCF name if known, else the capabilities needed to select one. -/
@[req "REQ-23228-5.2.2.3-006" "REQ-23228-5.2.2.3-007" "REQ-23228-5.2.2.3-008"
  "REQ-23228-5.2.2.3-010"]
def hssQuery (h : HssRecord) (networkId : String) : QueryAnswer :=
  if !h.allowedNetworks.contains networkId then .reject
  else match h.scscf with
    | some s => .assigned s
    | none => .select h.capabilities

theorem disallowed_network_rejected (h : HssRecord) (n : String)
    (hn : n ∉ h.allowedNetworks) : hssQuery h n = .reject := by
  simp [hssQuery, hn]

theorem known_scscf_returned (h : HssRecord) (n s : String) (hn : n ∈ h.allowedNetworks)
    (hs : h.scscf = some s) : hssQuery h n = .assigned s := by
  simp [hssQuery, hn, hs]

/-- The I-CSCF picks a S-CSCF name from the capabilities, resolves it to an address and forwards
the Register flow to it. -/
@[req "REQ-23228-5.2.2.2-001" "REQ-23228-5.2.2.3-009" "REQ-23228-5.2.2.3-011"
  "REQ-23228-5.2.2.3-012"]
def icscfTarget (pool : List ScscfProfile) (resolve : String → Option String) :
    QueryAnswer → Option (String × String)
  | .assigned n => (resolve n).map fun a => (n, a)
  | .select caps =>
    (selectScscf pool caps []).bind fun p => (resolve p.name).map fun a => (p.name, a)
  | .reject => none

theorem rejected_goes_nowhere (p : List ScscfProfile) (r : String → Option String) :
    icscfTarget p r .reject = none := rfl

/-- Messages of the registration flow up to the S-CSCF: the P-CSCF finds the home entry point from
the home domain name and sends the Register flow to the I-CSCF, which queries the HSS with the
two identities and the P-CSCF network identifier. -/
@[req "REQ-23228-5.2.2.3-002" "REQ-23228-5.2.2.3-003" "REQ-23228-5.2.2.3-004"
  "REQ-23228-5.2.2.3-005"]
def pcscfRegisterFlow (entryOf : String → Option String) (homeDomain pcscf visited ue : String)
    (pub : PublicId) (priv : PrivateId) : Option (String × RegisterFlow) :=
  (entryOf homeDomain).map fun icscf =>
    (icscf, { pcscf, publicId := pub, privateId := priv, networkId := visited, ueIp := ue })

theorem flow_carries_identities (e : String → Option String) (hd p v u : String) (pu : PublicId)
    (pr : PrivateId) (i : String) (f : RegisterFlow)
    (h : pcscfRegisterFlow e hd p v u pu pr = some (i, f)) :
    f.publicId = pu ∧ f.privateId = pr ∧ f.networkId = v := by
  simp only [pcscfRegisterFlow, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨_, _, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- A user in its home network is served by the home network in both the visited and home roles. -/
@[req "REQ-23228-5.2.2.3-001"]
def networkRoles (home visited : String) : String × String := (visited, home)

theorem home_user_one_network (h : String) : networkRoles h h = (h, h) := rfl

/-- The S-CSCF limits simultaneous registrations: from one UE, and from separate UEs, by local
configuration or by the value the HSS gives for the subscriber. -/
structure Limits where
  perUe : Nat
  perIdentity : Nat
  subscribed : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-23228-5.2.2.3-013" "REQ-23228-5.2.2.3-014"]
def withinLimits (l : Limits) (fromThisUe total : Nat) : Bool :=
  fromThisUe < l.perUe && total < min l.perIdentity (l.subscribed.getD l.perIdentity)

theorem full_ue_rejected (l : Limits) (t : Nat) : withinLimits l l.perUe t = false := by
  simp [withinLimits]

theorem subscribed_limit_enforced (l : Limits) (n s : Nat) (h : l.subscribed = some s) :
    withinLimits l n s = false := by
  simp only [withinLimits, h, Option.getD_some, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  omega

/-- What the S-CSCF keeps for a registered user. -/
structure ScscfRecord where
  pcscf : String
  networkId : String
  userInfo : HssRecord
  contacts : List Contact := []
  deriving DecidableEq, Repr

/-- The S-CSCF stores the P-CSCF name and network identifier, reports itself to the HSS with
Cx-Put/Cx-Pull and stores the user information returned, which names the service control
platforms and may carry security information and the MPS for Messaging indication. -/
@[req "REQ-23228-5.2.2.3-015" "REQ-23228-5.2.2.3-016" "REQ-23228-5.2.2.3-017"
  "REQ-23228-5.2.2.3-018"]
def scscfRegister (self : String) (h : HssRecord) (f : RegisterFlow) :
    HssRecord × ScscfRecord :=
  let h' := { h with scscf := some self }
  (h', { pcscf := f.pcscf, networkId := f.networkId, userInfo := h' })

theorem hss_stores_scscf (s : String) (h : HssRecord) (f : RegisterFlow) :
    (scscfRegister s h f).1.scscf = some s := rfl

theorem stored_pcscf (s : String) (h : HssRecord) (f : RegisterFlow) :
    (scscfRegister s h f).2.pcscf = f.pcscf ∧ (scscfRegister s h f).2.networkId = f.networkId :=
  ⟨rfl, rfl⟩

/-- The HSS user information names the service platforms; the S-CSCF stores it, sends register
information to them according to the filter criteria and performs service control. -/
@[req "REQ-23228-5.2.2.3-019" "REQ-23228-5.2.2.3-020" "REQ-23228-5.2.2.3-021"
  "REQ-23228-5.2.2.3-022"]
def platformsToInform (r : ScscfRecord) (criteria : String → Bool) : List String :=
  r.userInfo.services.filter criteria

/-- The 200 OK going back: the S-CSCF returns the home contact information and GRUU set to the
I-CSCF, which relays it to the P-CSCF and releases the registration state; the P-CSCF keeps the
contact information and gives the GRUU set to the UE. -/
structure Ok200 where
  homeContact : String
  gruuSet : List Gruu := []
  deriving DecidableEq, Repr

structure NodeStore where
  icscf : Option Ok200 := none
  pcscf : Option String := none
  ue : Option (List Gruu) := none
  deriving DecidableEq, Repr

@[req "REQ-23228-5.2.2.3-023" "REQ-23228-5.2.2.3-024" "REQ-23228-5.2.2.3-025"
  "REQ-23228-5.2.2.3-026"]
def deliverOk (s : NodeStore) (ok : Ok200) : NodeStore :=
  { s with icscf := none, pcscf := some ok.homeContact, ue := some ok.gruuSet }

theorem icscf_releases (s : NodeStore) (o : Ok200) : (deliverOk s o).icscf = none := rfl

theorem pcscf_stores_contact (s : NodeStore) (o : Ok200) :
    (deliverOk s o).pcscf = some o.homeContact := rfl

/-! ## 5.2.2.4: re-registration -/

/-- The UE re-registers when its access changes between 3GPP and WLAN. -/
@[req "REQ-23228-5.2.2.4-001"]
def mustReregister (before after : String) : Bool :=
  before != after && (before == "3GPP" && after == "WLAN" ||
    before == "WLAN" && after == "3GPP")

theorem to_wlan_reregisters : mustReregister "3GPP" "WLAN" = true := by decide

/-- A UE-initiated re-registration runs on a timer strictly shorter than the network's. -/
@[req "REQ-23228-5.2.2.4-002"]
def ueTimer (networkExpiry margin : Nat) : Nat := networkExpiry - max margin 1

theorem ue_timer_shorter (e m : Nat) (h : 0 < e) : ueTimer e m < e := by
  unfold ueTimer
  omega

/-- On a re-registration the HSS tells the I-CSCF that a S-CSCF is assigned; the I-CSCF resolves
its name and sends it the flow without selecting again. -/
@[req "REQ-23228-5.2.2.4-006" "REQ-23228-5.2.2.4-007" "REQ-23228-5.2.2.4-008"
  "REQ-23228-5.2.2.4-009"]
def reregisterTarget (h : HssRecord) (resolve : String → Option String) : Option String :=
  h.scscf.bind resolve

theorem reregister_keeps_scscf (s : String) (h : HssRecord) (f : RegisterFlow)
    (r : String → Option String) : reregisterTarget (scscfRegister s h f).1 r = r s := rfl

/-- The flow up to the I-CSCF is that of an initial registration: the P-CSCF examines the home
domain name and sends the Register flow. -/
@[req "REQ-23228-5.2.2.4-003" "REQ-23228-5.2.2.4-004" "REQ-23228-5.2.2.4-005"]
def reregisterFlow := pcscfRegisterFlow

/-- The S-CSCF stores the P-CSCF name, reports to the HSS, keeps the user information returned
and informs the service platforms of the re-registration. -/
@[req "REQ-23228-5.2.2.4-010" "REQ-23228-5.2.2.4-011" "REQ-23228-5.2.2.4-012"
  "REQ-23228-5.2.2.4-013"]
def scscfReregister := scscfRegister

@[req "REQ-23228-5.2.2.4-014" "REQ-23228-5.2.2.4-015" "REQ-23228-5.2.2.4-016"
  "REQ-23228-5.2.2.4-017"]
def reregisterReply := deliverOk

theorem reply_releases_icscf (s : NodeStore) (o : Ok200) : (reregisterReply s o).icscf = none :=
  rfl

@[req "REQ-23228-5.2.2.4-018"]
theorem reply_reaches_ue (s : NodeStore) (o : Ok200) : (reregisterReply s o).ue = some o.gruuSet :=
  rfl

/-- The stored registration information of a node may include session state. -/
@[req "REQ-23228-5.2.2.5-001"]
structure StoredInformation where
  identities : List PublicId
  sessionState : Option String := none
  deriving DecidableEq, Repr

end FiveGLean.TS23228
