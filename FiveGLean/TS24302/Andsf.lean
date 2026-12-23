/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Common

/-!
# TS 24.302 clauses 5 and 6.8: the ANDSF, its policies and how they are delivered

Which information a UE keeps (never inter-APN routing from a visited ANDSF), which policies
route an IP flow and in which order, when a notification SMS is accepted, how the ANDSF
provisions over a secure connection, and how a UE learns the service providers of the WLANs.
-/

namespace FiveGLean.TS24302.Andsf

open FiveGLean.Spec

/-! ## Delivery (6.8.2.2.1, 6.8.2.2.1A) -/

inductive Lookup where
  | dns | dhcp
  deriving DecidableEq, Repr

/-- DNS or DHCP in the home or an equivalent PLMN, DNS only when visiting. -/
@[req "REQ-24302-6.8.2.2.1-001" "REQ-24302-6.8.2.2.1-002"]
def discovery (home : Bool) : List Lookup := if home then [.dns, .dhcp] else [.dns]

/-- A visited UE never uses DHCP to find an ANDSF. -/
theorem visiting_uses_dns (home : Bool) (h : home = false) : Lookup.dhcp ∉ discovery home := by
  simp [discovery, h]

/-- The DNS query names the ANDSF-SN FQDN; the H-ANDSF answers in the home network and the
V-ANDSF in a visited one. -/
structure Query where
  qname : String
  visited : Bool
  deriving DecidableEq, Repr

@[req "REQ-24302-6.8.2.2.1-003" "REQ-24302-6.8.2.2.1-004" "REQ-24302-6.8.2.2.1-005"]
def query (andsfSnFqdn : String) (visited : Bool) : Query := ⟨andsfSnFqdn, visited⟩

/-- How the two ends authenticate. -/
inductive Security where
  | pskTlsGba | pskTlsGbaPush
  deriving DecidableEq, Repr

inductive Model where
  | pull | push
  deriving DecidableEq, Repr

/-- PSK TLS with GBA for pull, with GBA push for push. -/
@[req "REQ-24302-6.8.2.2.1A-001" "REQ-24302-6.8.2.2.1A-002"]
def securityFor : Model → Security
  | .pull => .pskTlsGba
  | .push => .pskTlsGbaPush

/-- The ANDSF-SN FQDN is the server name in the access control list of the managed object. -/
@[req "REQ-24302-6.8.2.2.1A-004" "REQ-24302-6.8.2.2.1A-005"]
def aclServerName (andsfSnFqdn : String) : List String := [andsfSnFqdn]

/-! ## Push: the notification SMS (6.8.2.2.2) -/

/-- What the UE can check in a notification SMS. -/
structure Sms where
  validGpi : Bool
  /-- The X-WAP-Application-ID header indicates ANDSF. -/
  andsfAppId : Bool
  /-- The WSP payload is the header part and the GPI, nothing else. -/
  onlyGpi : Bool
  nafIsAndsfSn : Bool
  omaDmPackage0 : Bool
  deriving DecidableEq, Repr

inductive Bootstrap where
  | gbaPush | omaDm
  deriving DecidableEq, Repr

/-- Whether the UE accepts the SMS as a valid ANDSF notification. -/
@[req "REQ-24302-6.8.2.2.2-002" "REQ-24302-6.8.2.2.2-003" "REQ-24302-6.8.2.2.2-004"
  "REQ-24302-6.8.2.2.2-005"]
def acceptsSms : Bootstrap → Sms → Bool
  | .gbaPush, s => s.validGpi && s.andsfAppId && s.onlyGpi && s.nafIsAndsfSn
  | .omaDm, s => s.omaDmPackage0

/-- The UE opens a secure connection only for a valid notification; any other SMS is
ignored. -/
@[req "REQ-24302-6.8.2.2.2-006" "REQ-24302-6.8.2.2.2-007" "REQ-24302-6.8.2.2.2-008"
  "REQ-24302-6.8.2.2.2-009"]
def onSms (b : Bootstrap) (s : Sms) : Option Security :=
  if acceptsSms b s then some .pskTlsGbaPush else none

theorem invalid_sms_ignored (b : Bootstrap) (s : Sms) (h : acceptsSms b s = false) :
    onSms b s = none := by simp [onSms, h]

/-- A GBA push notification for another application, or with extra identifiers, is refused. -/
theorem foreign_sms_ignored (s : Sms) (h : s.andsfAppId = false ∨ s.onlyGpi = false) :
    onSms .gbaPush s = none := by
  rcases h with h | h <;> simp [onSms, acceptsSms, h]

/-! ## Push: the ANDSF (6.8.2.3.2) -/

inductive Action where
  /-- Provision over the existing secure connection. -/
  | provision
  /-- A notification SMS, no data connection. -/
  | notifySms
  /-- A GBA Push Information message by SMS. -/
  | gpiSms
  deriving DecidableEq, Repr

@[req "REQ-24302-6.8.2.3.2-001" "REQ-24302-6.8.2.3.2-002" "REQ-24302-6.8.2.3.2-003"
  "REQ-24302-6.8.2.3.2-004"]
def andsfAction (secureConnection gbaPush : Bool) : Action :=
  if secureConnection then .provision else if gbaPush then .gpiSms else .notifySms

/-- The ANDSF sends information only over a secure connection. -/
theorem provision_is_secure (c g : Bool) (h : andsfAction c g = .provision) : c = true := by
  cases c <;> cases g <;> simp [andsfAction] at h ⊢

/-- The message a GBA push ANDSF sends without a connection is accepted by a UE, which then
opens a secure connection, over which the ANDSF provisions. -/
theorem push_end_to_end :
    let sms : Sms := ⟨true, true, true, true, false⟩
    andsfAction false true = .gpiSms ∧ onSms .gbaPush sms = some .pskTlsGbaPush ∧
      andsfAction true true = .provision := by decide

/-! ## Which information a UE keeps (5.4.1, 6.8.1, 6.8.2.2.4.1, 6.8.2.3.1) -/

inductive Source where
  | home | visited
  deriving DecidableEq, Repr

inductive Kind where
  | ismp | discovery | isrp | iarp | wlansp | ruleSelection | homePreference
  | visitedPreference | epdgConfiguration
  deriving DecidableEq, Repr

/-- IARP, rule selection, home network preference and ePDG configuration come from the home
ANDSF only; visited network preference from a visited one. -/
@[req "REQ-24302-6.8.2.2.4.1-006" "REQ-24302-6.8.2.2.4.1-007" "REQ-24302-6.8.2.2.4.1-009"
  "REQ-24302-6.8.2.2.4.1-011"]
def mayProvide : Source → Kind → Bool
  | .visited, .iarp => false
  | .visited, .ruleSelection => false
  | .visited, .homePreference => false
  | .visited, .epdgConfiguration => false
  | .home, .visitedPreference => false
  | _, _ => true

/-- A V-ANDSF does not send IARP or rule selection information to a roaming UE. -/
@[req "REQ-24302-6.8.1-001" "REQ-24302-6.8.2.3.1-002"]
theorem visited_sends_no_iarp :
    mayProvide .visited .iarp = false ∧ mayProvide .visited .ruleSelection = false :=
  ⟨rfl, rfl⟩

structure Item where
  source : Source
  kind : Kind
  /-- The ANDSF instance it came from. -/
  andsf : Nat
  deriving DecidableEq, Repr

/-- What the UE takes in from a message: what that source may not send is ignored. -/
@[req "REQ-24302-6.8.1-002" "REQ-24302-6.8.2.2.4.1-008" "REQ-24302-6.8.2.2.4.1-010"
  "REQ-24302-5.4.1-001"]
def accept (items : List Item) : List Item := items.filter fun i => mayProvide i.source i.kind

theorem accept_no_visited_iarp (items : List Item) (i : Item) (h : i ∈ accept items)
    (hk : i.kind = .iarp) : i.source = .home := by
  have := (List.mem_filter.1 h).2
  cases hs : i.source
  · rfl
  · rw [hs, hk] at this
    cases this

/-- The stored information is deleted when the USIM changes; switching off may delete it. -/
@[req "REQ-24302-6.8.2.2.4.1-028" "REQ-24302-6.8.2.2.4.1-029"]
def afterEvent (stored : List Item) (usimChanged switchedOff deleteAtSwitchOff : Bool) :
    List Item :=
  if usimChanged || (switchedOff && deleteAtSwitchOff) then [] else stored

theorem usim_change_clears (stored : List Item) (o d : Bool) :
    afterEvent stored true o d = [] := rfl

/-- New information is added to the old one, which is kept until replaced, and the rules are
re-evaluated. -/
structure Ingest where
  stored : List Item
  reevaluate : Bool
  deriving Repr

@[req "REQ-24302-6.8.2.2.4.1-002" "REQ-24302-6.8.2.2.4.1-031"]
def ingest (stored new : List Item) : Ingest :=
  ⟨stored.filter (fun o => (accept new).all fun n => n.kind != o.kind || n.source != o.source)
      ++ accept new, true⟩

/-- A UE keeps at least one ISMP set and one discovery set of the same ANDSF, one ISRP rule of
it when it can offload or move flows, and an IARP of the H-ANDSF. -/
@[req "REQ-24302-6.8.2.2.4.1-013" "REQ-24302-6.8.2.2.4.1-014" "REQ-24302-6.8.2.2.4.1-015"]
def RetainsEnough (offload : Bool) (kept : List Item) : Prop :=
  (∃ a, (∃ i ∈ kept, i.kind = .ismp ∧ i.andsf = a) ∧
      (∃ i ∈ kept, i.kind = .discovery ∧ i.andsf = a) ∧
      (offload = true → ∃ i ∈ kept, i.kind = .isrp ∧ i.andsf = a)) ∧
    ∃ i ∈ kept, i.kind = .iarp ∧ i.source = .home

/-! ## Which policies route an IP flow (6.8.2.2.4.1, 6.10.4) -/

/-- What the IARP selects for a flow. -/
inductive IarpChoice where
  | offload
  /-- An APN, which may be refused by the rule for this flow. -/
  | apn (name : String)
  | nothing
  deriving DecidableEq, Repr

/-- Where the flow goes. -/
inductive Route where
  | nswo
  | apnByIsrpRule (apn : String) (access : Nat)
  | apnOnly (apn : String)
  | byIsrp
  | byIsmp
  deriving DecidableEq, Repr

/-- IFOM, MAPCON or non-seamless offload enabled: IARP first, then ISRP. -/
@[req "REQ-24302-6.8.2.2.4.1-017" "REQ-24302-6.8.2.2.4.1-018" "REQ-24302-6.8.2.2.4.1-019"
  "REQ-24302-6.8.2.2.4.1-020"]
def routeCapable (iarp : IarpChoice) (flowRule : Option Nat) : Route :=
  match iarp with
  | .offload => .nswo
  | .apn a =>
    match flowRule with
    | some x => .apnByIsrpRule a x
    | none => .apnOnly a
  | .nothing => .byIsrp

@[req "REQ-24302-6.8.2.2.4.1-016" "REQ-24302-6.8.2.2.4.1-021" "REQ-24302-6.10.4-012"]
theorem iarp_and_isrp (a : String) (x : Nat) :
    routeCapable .nothing none = .byIsrp ∧
      routeCapable (.apn a) (some x) = .apnByIsrpRule a x := ⟨rfl, rfl⟩

/-- Offload chosen by the IARP does not consult the ISRP. -/
theorem offload_ignores_isrp (r : Option Nat) : routeCapable .offload r = .nswo := rfl

/-- The access the ISMP selects. -/
inductive IsmpAccess where
  | threeGpp | wlan
  deriving DecidableEq, Repr

/-- Without IFOM, MAPCON or offload: the ISMP, then the IARP for the APN. Over 3GPP access
the offload part of the IARP is not used. -/
@[req "REQ-24302-6.8.2.2.4.1-023" "REQ-24302-6.8.2.2.4.1-024" "REQ-24302-6.8.2.2.4.1-025"
  "REQ-24302-6.8.2.2.4.1-026"]
def routeSimple (access : IsmpAccess) (iarp : IarpChoice) : Route :=
  match access, iarp with
  | _, .apn a => .apnOnly a
  | .wlan, .offload => .nswo
  | _, _ => .byIsmp

@[req "REQ-24302-6.8.2.2.4.1-027"]
theorem offload_over_wlan_only (iarp : IarpChoice) (h : routeSimple .threeGpp iarp = .nswo) :
    False := by
  cases iarp <;> simp [routeSimple] at h

/-- With only ISMP and ISRP available, a UE without the capabilities uses the ISMP, one with
them uses the ISRP. -/
@[req "REQ-24302-6.8.2.2.4.1-022" "REQ-24302-6.8.2.2.4.4-001"]
def policyKind (capable : Bool) : Kind := if capable then .isrp else .ismp

/-! ## Which set is in use (6.8.2.2.4.2 to 6.8.2.2.4.6) -/

/-- The WLANs matching the selection criteria of each network's WLANSP rule. -/
structure Matching where
  home : Bool
  visited : Bool
  deriving DecidableEq, Repr

/-- One source at a time: the visited network's policies when a WLAN matches them, else the
home network's when one matches those, else what was in use. -/
@[req "REQ-24302-6.8.2.2.4.2-001" "REQ-24302-6.8.2.2.4.2-002" "REQ-24302-6.8.2.2.4.2-003"
  "REQ-24302-6.8.2.2.4.4-004"]
def reuse (m : Matching) (current : Source) : Source :=
  if m.visited then .visited else if m.home then .home else current

@[req "REQ-24302-6.8.2.2.4.4-003" "REQ-24302-6.8.2.2.4.4-005"]
theorem reuse_matches (m : Matching) (cur : Source) (h : reuse m cur ≠ cur) :
    (reuse m cur = .visited ∧ m.visited = true) ∨ (reuse m cur = .home ∧ m.home = true) := by
  unfold reuse at *
  cases hv : m.visited
  · cases hh : m.home
    · simp [hv, hh] at h
    · simp
  · simp

/-- Before registering anywhere the UE uses the home network's WLANSP. -/
@[req "REQ-24302-6.8.2.2.4.6-001" "REQ-24302-6.8.2.2.4.6-002"]
def wlanspSource (registered : Bool) (m : Matching) (current : Source) : Source :=
  if registered then reuse m current else if m.visited then .visited else .home

/-- Matching WLAN means connecting over WLAN, else over 3GPP access; the ISMP's own WLAN list
plays no part. -/
@[req "REQ-24302-6.8.2.2.4.2-004" "REQ-24302-6.8.2.2.4.2-005" "REQ-24302-6.8.2.2.4.2-006"]
def epcAccess (m : Matching) : IsmpAccess := if m.home || m.visited then .wlan else .threeGpp

/-- The IARP in use is the home ANDSF's, for APN and for offload. -/
@[req "REQ-24302-6.8.2.2.4.5-001" "REQ-24302-6.8.2.2.4.5-002" "REQ-24302-6.8.2.2.4.5-003"]
def iarpSource : Source := .home

theorem iarp_from_home : mayProvide iarpSource .iarp = true := rfl

/-! ## LWA co-existence (6.8.2.2.4.8) -/

/-- The situation the co-existence information is applied to. -/
inductive Selected where
  /-- No WLAN by WLANSP or preference. -/
  | none_
  | byWlansp (inRanSet : Bool)
  | byPreference
  deriving DecidableEq, Repr

/-- Whether the RAN's WLAN mobility set wins over WLANSP, ISRP and IARP offload rules. -/
@[req "REQ-24302-6.8.2.2.4.8-001" "REQ-24302-6.8.2.2.4.8-002" "REQ-24302-6.8.2.2.4.8-003"]
def useMobilitySet : Selected → Bool
  | .none_ => true
  | .byWlansp inSet => inSet
  | .byPreference => false

/-- A WLAN chosen by the user is never taken away by the RAN. -/
theorem preference_wins : useMobilitySet .byPreference = false := rfl

/-! ## Inter-system mobility policies (6.8.2.3.1) -/

structure Ismp where
  priority : Nat
  /-- Time, location and RAN validity conditions hold. -/
  valid : Bool
  preferred : IsmpAccess
  restricted : Bool
  deriving DecidableEq, Repr

/-- The valid rule of highest priority (smallest number). -/
@[req "REQ-24302-6.8.2.3.1-003" "REQ-24302-6.8.2.3.1-004" "REQ-24302-6.8.2.3.1-005"
  "REQ-24302-6.8.2.3.1-006"]
def active (l : List Ismp) : Option Ismp :=
  (l.filter (·.valid)).foldl
    (fun best r =>
      match best with
      | none => some r
      | some b => if r.priority < b.priority then some r else some b) none

private def pick (best : Option Ismp) (r : Ismp) : Option Ismp :=
  match best with
  | none => some r
  | some b => if r.priority < b.priority then some r else some b

private theorem fold_spec (l : List Ismp) (b : Ismp) :
    ∃ r, l.foldl pick (some b) = some r ∧ (r = b ∨ r ∈ l) ∧ r.priority ≤ b.priority ∧
      ∀ x ∈ l, r.priority ≤ x.priority := by
  induction l generalizing b with
  | nil => exact ⟨b, rfl, Or.inl rfl, Nat.le_refl _, by simp⟩
  | cons a t ih =>
    have key : ∃ c, pick (some b) a = some c ∧ (c = a ∨ c = b) ∧ c.priority ≤ a.priority ∧
        c.priority ≤ b.priority := by
      by_cases h : a.priority < b.priority
      · exact ⟨a, by simp [pick, h], Or.inl rfl, Nat.le_refl _, Nat.le_of_lt h⟩
      · exact ⟨b, by simp [pick, h], Or.inr rfl, Nat.le_of_not_lt h, Nat.le_refl _⟩
    obtain ⟨c, hc, hcab, hca, hcb⟩ := key
    obtain ⟨r, hr, hm, hrc, hall⟩ := ih c
    refine ⟨r, by rw [List.foldl_cons, hc, hr], ?_, Nat.le_trans hrc hcb, ?_⟩
    · rcases hm with rfl | hm
      · rcases hcab with rfl | rfl
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hm)
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.le_trans hrc hca
      · exact hall x hx

/-- The active rule is a valid one of the list, and no valid rule has a higher priority. -/
theorem active_best (l : List Ismp) (r : Ismp) (h : active l = some r) :
    r ∈ l ∧ r.valid = true ∧ ∀ x ∈ l, x.valid = true → r.priority ≤ x.priority := by
  have e : active l = (l.filter (·.valid)).foldl pick none := rfl
  rw [e] at h
  cases hf : l.filter (·.valid) with
  | nil => rw [hf] at h; cases h
  | cons a t =>
    rw [hf] at h
    obtain ⟨r', hr, hm, hle, hall⟩ := fold_spec t a
    have : List.foldl pick none (a :: t) = some r' := hr
    rw [this] at h
    cases h
    have hmem : r ∈ l.filter (·.valid) := by
      rw [hf]
      rcases hm with rfl | hm
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ hm
    refine ⟨(List.mem_filter.1 hmem).1, (List.mem_filter.1 hmem).2, fun x hx hv => ?_⟩
    have : x ∈ a :: t := by
      rw [← hf]
      exact List.mem_filter.2 ⟨hx, hv⟩
    rcases List.mem_cons.1 this with rfl | hx'
    · exact hle
    · exact hall x hx'

/-! ## Service providers of the WLANs (5.2.3.2) -/

/-- What one WLAN of the selected list tells about its service providers. -/
structure WlanInfo where
  id : Nat
  anqp : Bool
  /-- Realms learnt by ANQP, `none` when none came. -/
  anqpRealms : Option (List String)
  /-- Realms in an EAP-Request/Identity, as sent: realms or PLMN identities. -/
  eapRealms : List String
  plmnIds : List String
  deriving Repr, DecidableEq

/-- ANQP realms and PLMN identities when there are any, else those of the EAP-Request; PLMN
identities become PLMN realms. -/
@[req "REQ-24302-5.2.3.2.1A-003" "REQ-24302-5.2.3.2.1A-004" "REQ-24302-5.2.3.2.1A-005"]
def providers (toRealm : String → String) (w : WlanInfo) : List String :=
  match w.anqp, w.anqpRealms with
  | true, some r => r ++ w.plmnIds.map toRealm
  | _, _ => w.eapRealms ++ w.plmnIds.map toRealm

/-- The procedure repeats over every WLAN of the list. -/
@[req "REQ-24302-5.2.3.2.1A-001" "REQ-24302-5.2.3.2.1A-002" "REQ-24302-5.2.3.2.1A-006"
  "REQ-24302-5.1.3.2.3.1-002"]
def available (toRealm : String → String) (selected : List WlanInfo) : List (Nat × String) :=
  selected.flatMap fun w => (providers toRealm w).map fun p => (w.id, p)

theorem available_from_list (toRealm : String → String) (l : List WlanInfo) (i : Nat)
    (p : String) (h : (i, p) ∈ available toRealm l) : ∃ w ∈ l, w.id = i := by
  obtain ⟨w, hw, hp⟩ := List.mem_flatMap.1 h
  obtain ⟨q, _, he⟩ := List.mem_map.1 hp
  exact ⟨w, hw, (Prod.mk.inj he).1⟩

/-- The WLAN of the highest priority provider: the first provider, by priority, that some
selected WLAN offers, and the first WLAN, by priority, offering it. -/
@[req "REQ-24302-5.2.3.2.3-001" "REQ-24302-5.2.3.2.3-008" "REQ-24302-5.2.3.2.3-012"
  "REQ-24302-5.1.3.2.3.1-001"]
def chooseWlan (ranked : List String) (av : List (Nat × String)) : Option (Nat × String) :=
  ranked.findSome? fun p => av.find? (·.2 == p)

theorem chooseWlan_offers (ranked : List String) (av : List (Nat × String)) (r : Nat × String)
    (h : chooseWlan ranked av = some r) : r ∈ av ∧ r.2 ∈ ranked := by
  unfold chooseWlan at h
  obtain ⟨p, hp, hf⟩ := List.exists_of_findSome?_eq_some h
  have hb : (r.2 == p) = true := List.find?_some (p := fun q : Nat × String => q.2 == p) hf
  rw [beq_iff_eq] at hb
  exact ⟨List.mem_of_find?_eq_some hf, hb ▸ hp⟩

/-- A configured WLANSP UE selects WLANs and PLMNs by this document, not by TS 23.122. -/
inductive Procedure where
  | ts23122 | ts24302
  deriving DecidableEq, Repr

@[req "REQ-24302-5.3.2-002" "REQ-24302-5.3.2-003"]
def selectionProcedure (wlan wlanspConfigured : Bool) : Procedure :=
  if wlan && wlanspConfigured then .ts24302 else .ts23122

end FiveGLean.TS24302.Andsf
