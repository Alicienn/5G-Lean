/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Basic

/-!
# TS 23.402: bearers on S2a and S2b, IPsec SAs and WLCP bearers

Uplink and downlink packet mapping, the one to one mapping of bearers to IPsec
SAs or WLCP bearers, the IKEv2 procedures of the ePDG and the bearer release.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-! ## Uplink and downlink mapping (clauses 4.10.5 and 16.1.6) -/

/-- A bearer of one PDN connection, with its uplink packet filters. The default bearer may
have none. -/
structure FilteredBearer (α : Type) where
  id : Nat
  qci : Nat
  arp : Nat
  uplinkFilters : Option (List (α → Bool))

/-- The bearer an uplink packet goes to: the first whose filters match, else the bearer without
any uplink filter; with every bearer filtered and no match the packet is discarded. -/
def classifyUplink {α : Type} (bearers : List (FilteredBearer α)) (p : α) : Option Nat :=
  match bearers.find? fun b => (b.uplinkFilters.map fun fs => fs.any fun f => f p).getD false with
  | some b => some b.id
  | none => (bearers.find? fun b => b.uplinkFilters.isNone).map (·.id)

/-- On S2a, with the WLCP bearers. -/
@[req "REQ-23402-16.1.6.2-005" "REQ-23402-16.1.6.2-006"]
def classifyWlcp {α : Type} (bearers : List (FilteredBearer α)) (p : α) : Option Nat :=
  classifyUplink bearers p

/-- On S2b, with the IPsec SAs. -/
@[req "REQ-23402-4.10.5.2-005" "REQ-23402-4.10.5.2-006"
  "REQ-23402-4.10.5.1-002" "REQ-23402-4.10.5.1-003"]
def classifySa {α : Type} (bearers : List (FilteredBearer α)) (p : α) : Option Nat :=
  classifyUplink bearers p

theorem discard_when_all_filtered {α : Type} (bs : List (FilteredBearer α)) (p : α)
    (hall : ∀ b ∈ bs, b.uplinkFilters.isSome)
    (hno : ∀ b ∈ bs, ((b.uplinkFilters.map fun fs => fs.any fun f => f p).getD false) = false) :
    classifyUplink bs p = none := by
  have h1 : bs.find? (fun b => (b.uplinkFilters.map fun fs => fs.any fun f => f p).getD false)
      = none := by
    rw [List.find?_eq_none]
    intro b hb
    simp [hno b hb]
  have h2 : bs.find? (fun b => b.uplinkFilters.isNone) = none := by
    rw [List.find?_eq_none]
    intro b hb
    have := hall b hb
    cases hf : b.uplinkFilters <;> simp_all
  simp [classifyUplink, h1, h2]

/-- A bearer selected by matching is one of the connection's. -/
theorem classify_member {α : Type} (bs : List (FilteredBearer α)) (p : α) (n : Nat)
    (h : classifyUplink bs p = some n) : ∃ b ∈ bs, b.id = n := by
  unfold classifyUplink at h
  split at h
  case h_1 b hb =>
    cases h
    exact ⟨b, List.mem_of_find?_eq_some hb, rfl⟩
  case h_2 =>
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨b, List.mem_of_find?_eq_some hb, rfl⟩

/-- The DSCP of a downlink packet is derived from the QCI, and optionally the ARP, of the S2b
bearer that delivered it (S2a: of the WLCP bearer). -/
@[req "REQ-23402-4.10.5.2-007" "REQ-23402-4.10.5.2-008" "REQ-23402-16.1.6.2-007"]
def downlinkDscp {α : Type} (table : Nat → Nat → Nat) (b : FilteredBearer α) (useArp : Bool) : Nat :=
  table b.qci (if useArp then b.arp else 0)

/-- For uplink packets the UE uses the DSCP it received, or the QCI of the dedicated bearer. -/
@[req "REQ-23402-4.10.5.2-009" "REQ-23402-16.1.6.2-008"]
def uplinkDscp (received : Option Nat) (fromQci : Nat) : Nat := received.getD fromQci

theorem received_dscp_wins (r q : Nat) : uplinkDscp (some r) q = r := rfl

/-- The TWAG may mark uplink packets by the MPS notification or the QCI, and the ARP. -/
@[req "REQ-23402-16.1.6.2-004"]
def twagUplinkDscp (mps : Option Nat) (fromQci : Nat) : Nat := mps.getD fromQci

/-! ## One bearer, one SA or WLCP bearer -/

/-- The binding of EPS bearers to the access side carriers (IPsec SAs or WLCP bearers). -/
abbrev Binding := List (Nat × Nat)

/-- A binding is one to one when neither a bearer nor a carrier appears twice. -/
def OneToOne (b : Binding) : Prop := (b.map (·.1)).Nodup ∧ (b.map (·.2)).Nodup

/-- A new binding is added only for an unbound bearer and an unused carrier. -/
@[req "REQ-23402-4.10.5.2-002" "REQ-23402-4.10.5.2-003"
  "REQ-23402-16.1.6.2-002" "REQ-23402-16.1.6.2-003"]
def bind (b : Binding) (bearer carrier : Nat) : Option Binding :=
  if bearer ∈ b.map (·.1) ∨ carrier ∈ b.map (·.2) then none else some ((bearer, carrier) :: b)

theorem bind_one_to_one {b b' : Binding} {x y : Nat} (h : OneToOne b) (hb : bind b x y = some b') :
    OneToOne b' := by
  unfold bind at hb
  split at hb
  case isTrue => cases hb
  case isFalse hn =>
    cases hb
    rw [not_or] at hn
    exact ⟨List.nodup_cons.2 ⟨hn.1, h.1⟩, List.nodup_cons.2 ⟨hn.2, h.2⟩⟩

/-- The default bearer is the only one for a connection when no PCC is deployed. -/
@[req "REQ-23402-5.10.1-001"]
def defaultOnly (pccDeployed : Bool) (dedicated : List Nat) : List Nat :=
  if pccDeployed then dedicated else []

/-- The traffic selectors TSi and TSr of IKEv2 play no part in choosing the SA of a packet. -/
@[req "REQ-23402-4.10.5.2-004"]
def saFor {α : Type} (bearers : List (FilteredBearer α)) (_trafficSelectors : List String) (p : α) :
    Option Nat :=
  classifySa bearers p

theorem selectors_irrelevant {α : Type} (bs : List (FilteredBearer α)) (s t : List String) (p : α) :
    saFor bs s p = saFor bs t p := rfl

/-- The user plane connection identity assigned by the TWAG is unique among the WLCP bearers
of the UE. -/
@[req "REQ-23402-16.5-003"]
def freshUserPlaneId (used : List Nat) : Nat := used.foldl max 0 + 1

theorem freshUserPlaneId_unused (l : List Nat) : freshUserPlaneId l ∉ l := by
  have key : ∀ (acc : Nat), ∀ x ∈ l, x ≤ l.foldl max acc := by
    induction l with
    | nil => simp
    | cons a t ih =>
      intro acc x hx
      have mono : ∀ (s : List Nat) (a : Nat), a ≤ s.foldl max a := by
        intro s
        induction s with
        | nil => simp
        | cons y ys ih2 => intro a; exact Nat.le_trans (Nat.le_max_left a y) (ih2 _)
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.le_trans (Nat.le_max_right acc x) (mono t _)
      · exact ih _ x hx
  intro h
  have := key 0 _ h
  simp [freshUserPlaneId] at this
  omega

/-! ## The IKEv2 procedures of the ePDG (clauses 7.10 and 7.11) -/

/-- An IKEv2 message of the ePDG with its notify payloads. -/
structure IkeMessage where
  exchange : String
  notifies : List String
  deriving DecidableEq, Repr

/-- A dedicated bearer is created with a CREATE_CHILD_SA exchange carrying a copy of the TFTs
of S2b and the bearer QoS. -/
@[req "REQ-23402-7.10-003" "REQ-23402-7.10-004" "REQ-23402-7.10-005"]
def createChildSa (tft qos : String) : IkeMessage :=
  ⟨"CREATE_CHILD_SA", ["TFT " ++ tft, "Bearer QoS information " ++ qos]⟩

theorem child_sa_carries_both (t q : String) : (createChildSa t q).notifies.length = 2 := rfl

/-- What the UE keeps and the ePDG keeps for a dedicated bearer. -/
structure SaBinding where
  sa : Nat
  tft : String
  qos : String
  bearerId : Nat
  deriving Repr

/-- The UE answers and keeps the SA bound to the TFT and QoS; the ePDG keeps the SA bound to
the EPS bearer identity. -/
@[req "REQ-23402-7.10-006" "REQ-23402-7.10-007"]
def bindSa (sa : Nat) (tft qos : String) (bearerId : Nat) : SaBinding := ⟨sa, tft, qos, bearerId⟩

/-- An update of the TFT or QoS is sent in an INFORMATIONAL request, which the UE answers with
an empty response. -/
@[req "REQ-23402-7.11.1-004" "REQ-23402-7.11.1-005"]
def updateExchange (tft qos : Option String) : Option (IkeMessage × IkeMessage) :=
  if tft.isSome || qos.isSome then
    some (⟨"INFORMATIONAL", (tft.map ("TFT " ++ ·)).toList ++
      (qos.map ("Bearer QoS information " ++ ·)).toList⟩, ⟨"INFORMATIONAL", []⟩)
  else none

theorem response_empty (t q : Option String) (r : IkeMessage × IkeMessage)
    (h : updateExchange t q = some r) : r.2.notifies = [] := by
  unfold updateExchange at h
  split at h
  · cases h; rfl
  · cases h

/-- The PDN GW uses the QoS policy to decide whether a flow joins or leaves a bearer or the
authorised QoS changed. -/
@[req "REQ-23402-7.11.1-003" "REQ-23402-16.6.1-003"]
def bearerBinding (flows : List (String × Nat)) (flow : String) (bearer : Option Nat) :
    List (String × Nat) :=
  let rest := flows.filter fun f => f.1 != flow
  match bearer with
  | some b => (flow, b) :: rest
  | none => rest

/-- A change of the subscribed ARP is applied to every dedicated bearer that had it, unless a
PCRF decision supersedes it. -/
@[req "REQ-23402-7.11.2-002" "REQ-23402-16.6.2-002"]
def reapplyArp (old new : Nat) (pcrfDecided : List Nat) (bearers : List (Nat × Nat)) :
    List (Nat × Nat) :=
  bearers.map fun b => if b.2 = old ∧ b.1 ∉ pcrfDecided then (b.1, new) else b

theorem reapplyArp_updates (old new : Nat) (pc : List Nat) (bs : List (Nat × Nat))
    (b : Nat × Nat) (h : b ∈ bs) (ha : b.2 = old) (hn : b.1 ∉ pc) :
    (b.1, new) ∈ reapplyArp old new pc bs :=
  List.mem_map.2 ⟨b, h, by simp [ha, hn]⟩

/-! ## Release of bearers (clause 7.9.2) -/

/-- The bearer identities of a release request: the Linked EPS Bearer Identity for the whole
PDN connection, else the dedicated bearer identities. -/
structure ReleaseIe where
  linkedBearer : Option Nat
  bearers : List Nat
  deriving DecidableEq, Repr

@[req "REQ-23402-7.9.2-004" "REQ-23402-7.9.2-005" "REQ-23402-16.4.1-004"]
def releaseRequest (all : Bool) (defaultBearer : Nat) (dedicated : List Nat) : ReleaseIe :=
  if all then ⟨some defaultBearer, []⟩ else ⟨none, dedicated⟩

theorem release_ie_exclusive (a : Bool) (d : Nat) (l : List Nat) :
    (releaseRequest a d l).linkedBearer.isSome = a := by cases a <;> rfl

/-- When the connection keeps several S2b bearers, the SA of the released bearer is deleted
with an INFORMATIONAL exchange with Delete payloads. -/
@[req "REQ-23402-7.9.2-006"]
def deleteSas (bindings : Binding) (released : List Nat) : List Nat × Binding :=
  ((bindings.filter fun p => released.contains p.1).map (·.2),
    bindings.filter fun p => !released.contains p.1)

theorem released_bearer_gone (b : Binding) (r : List Nat) (x : Nat) (h : x ∈ r) :
    x ∉ (deleteSas b r).2.map (·.1) := by
  intro hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  have := (List.mem_filter.1 hp).2
  simp [h] at this

/-! ## The handover of dedicated bearers (clauses 8.6.1 and 8.6.2) -/

/-- With one SA per bearer, the handover from untrusted access recreates every active bearer
over the 3GPP access. -/
@[req "REQ-23402-8.6.1.1-006" "REQ-23402-8.6.1.2-002"]
def recreateOn3gpp (multipleSaSupported : Bool) (active : List Nat) : List Nat :=
  if multipleSaSupported then active else active.take 1

/-- From E-UTRAN to untrusted access every active bearer is recreated through dedicated
bearers and IPsec SAs. -/
@[req "REQ-23402-8.6.2.1-012"]
def recreateOnNon3gpp (multipleSaSupported : Bool) (active : List Nat) : Binding :=
  (recreateOn3gpp multipleSaSupported active).zipIdx

theorem recreated_all (l : List Nat) : recreateOn3gpp true l = l := rfl

/-- The IKEv2 tunnel is released after the handover, which removes the IPsec SAs with it. -/
@[req "REQ-23402-8.6.1.1-007" "REQ-23402-8.6.1.2-003"]
def releaseIkeTunnel (_bindings : Binding) : Binding := []

theorem no_sa_left (b : Binding) : releaseIkeTunnel b = [] := rfl

end FiveGLean.TS23402
