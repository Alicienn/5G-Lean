/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.LinkEstablishment
import FiveGLean.TS24587.Qos

/-!
# TS 24.587 clauses 6.1.2.9, 6.1.3 and 6.1.4: user data over PC5

Tagging of unicast data, and V2X communication in broadcast and groupcast mode: contexts per
destination layer-2 ID, QoS flows, transmission, privacy and reception. The SHA-256 function
of the group destination ID is uninterpreted.
-/

namespace FiveGLean.TS24587.Link

/-! ## Unicast transmission (clause 6.1.2.9.1) -/

inductive PduType where
  | ip
  | nonIp
  deriving Repr, DecidableEq

@[req "REQ-24587-6.1.2.9.1-002" "REQ-24587-6.1.2.9.1-003"]
def pduTypeOf (ipData : Bool) : PduType := if ipData then .ip else .nonIp

structure UnicastPdu where
  pduType : PduType
  linkId : Nat
  srcL2 : L2Id
  dstL2 : L2Id
  pqfi : Nat
  deriving Repr, DecidableEq

/-- The link context of the peer's application layer ID gives the link identifier and layer-2
IDs; the PQFI comes from the mapping of the service to the flows. -/
@[req "REQ-24587-6.1.2.9.1-001" "REQ-24587-6.1.2.9.1-004" "REQ-24587-6.1.2.9.1-005"
  "REQ-24587-6.1.2.9.1-006"]
def tagUnicast (links : List LinkCtx) (peerApp : AppId) (ipData : Bool) (pqfi : Nat) :
    Option UnicastPdu :=
  (links.find? (·.peerApp == some peerApp)).map fun l =>
    ⟨pduTypeOf ipData, l.linkId, l.ownL2, l.peerL2, pqfi⟩

@[req "REQ-24587-6.1.2.9.1-007"]
theorem tagUnicast_from_context (links : List LinkCtx) (a : AppId) (i : Bool) (q : Nat)
    (p : UnicastPdu) (h : tagUnicast links a i q = some p) :
    ∃ l ∈ links, l.peerApp = some a ∧ p.linkId = l.linkId ∧ p.dstL2 = l.peerL2 ∧ p.pqfi = q := by
  unfold tagUnicast at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨l, List.mem_of_find?_eq_some hl, by simpa using List.find?_some hl, rfl, rfl, rfl⟩

/-! ## Broadcast mode: authorisation and contexts (clause 6.1.3.2.1) -/

structure BroadcastConfig where
  authorisedServices : List ServiceId
  /-- Service identifier to destination layer-2 ID, for broadcast. -/
  dstMapping : List (ServiceId × L2Id)
  defaultDstL2 : Option L2Id := none
  authorisation : Authorisation := { servingPlmn := true }
  qosRules : List QosMapping := []
  /-- NR Tx profiles by service. -/
  txProfiles : List (ServiceId × Nat) := []
  etxProfiles : List (ServiceId × Nat) := []
  deriving Repr, DecidableEq

/-- Either the served conditions or the not-served ones, and the service is authorised or a
default destination is configured; else nothing is transmitted. -/
@[req "REQ-24587-6.1.3.2.1.1-001"]
def mayTransmit (c : BroadcastConfig) (serving : Serving) (inNonOperatorArea : Bool)
    (service : ServiceId) : Bool :=
  authorised c.authorisation serving inNonOperatorArea &&
    (c.authorisedServices.contains service || c.defaultDstL2.isSome)

/-- The destination layer-2 ID of a service, else the default one. -/
@[req "REQ-24587-6.1.3.2.1.2-003"]
def dstL2Of (c : BroadcastConfig) (service : ServiceId) : Option L2Id :=
  if c.authorisedServices.contains service then
    (c.dstMapping.find? (·.1 == service)).map (·.2)
  else c.defaultDstL2

/-- The destination comes from the service's mapping when it is authorised, else from the
default one. -/
@[req "REQ-24587-6.1.3.2.2-005" "REQ-24587-6.1.3.2.2-006"]
theorem dstL2Of_mapped (c : BroadcastConfig) (s : ServiceId) :
    (c.authorisedServices.contains s = true →
      dstL2Of c s = (c.dstMapping.find? (·.1 == s)).map (·.2)) ∧
    (c.authorisedServices.contains s = false → dstL2Of c s = c.defaultDstL2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> unfold dstL2Of
  · exact ite_eq_left h
  · exact ite_eq_right (Bool.ne_true_of_eq_false h)

structure DstCtx where
  dstL2 : L2Id
  srcL2 : L2Id
  /-- The application layer group identifier, for groupcast. -/
  group : Option (List UInt8) := none
  services : List ServiceId := []
  qos : QosState := {}
  deriving Repr, DecidableEq

structure BroadcastState where
  contexts : List DstCtx := []
  /-- Source layer-2 IDs are self-assigned from this counter. -/
  nextSrcL2 : L2Id := 1
  deriving Repr, DecidableEq

/-- What the lower layers learn for a new context. -/
structure NewContext where
  srcL2 : L2Id
  dstL2 : L2Id
  groupSize : Option Nat := none
  members : List (List UInt8) := []
  deriving Repr, DecidableEq

/-- The context of the destination, built with a new source layer-2 ID if there is none. -/
@[req "REQ-24587-6.1.3.2.1.2-004" "REQ-24587-6.1.3.2.1.2-005" "REQ-24587-6.1.3.2.1.2-006"]
def contextFor (s : BroadcastState) (dst : L2Id) (group : Option (List UInt8) := none) :
    BroadcastState × DstCtx × Option NewContext :=
  match s.contexts.find? (fun x => x.dstL2 == dst && x.group == group) with
  | some c => (s, c, none)
  | none =>
    let c : DstCtx := { dstL2 := dst, srcL2 := s.nextSrcL2, group := group }
    ({ contexts := c :: s.contexts, nextSrcL2 := s.nextSrcL2 + 1 }, c,
      some { srcL2 := c.srcL2, dstL2 := dst })

theorem contextFor_dst (s : BroadcastState) (d : L2Id) (g : Option (List UInt8)) :
    (contextFor s d g).2.1.dstL2 = d ∧ (contextFor s d g).2.1.group = g := by
  unfold contextFor
  cases h : s.contexts.find? (fun x => x.dstL2 == d && x.group == g) with
  | some c =>
    have := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this
  | none => exact ⟨rfl, rfl⟩

/-- A second request for the same destination uses the same context and self-assigns no new
source layer-2 ID. -/
theorem contextFor_again (s : BroadcastState) (d : L2Id) (g : Option (List UInt8)) :
    (contextFor (contextFor s d g).1 d g).2.2 = none := by
  unfold contextFor
  cases h : s.contexts.find? (fun x => x.dstL2 == d && x.group == g) with
  | some c => simp [h]
  | none => simp

/-! ## Flows of a destination (clause 6.1.3.2.1.2) -/

/-- The lower layers get the NR Tx profile only if every service of the destination has one. -/
@[req "REQ-24587-6.1.3.2.1.2-028"]
def txProfileFor (c : BroadcastConfig) (services : List ServiceId) (service : ServiceId) :
    Option Nat :=
  if services.all (fun s => c.txProfiles.any (·.1 == s)) then
    (c.txProfiles.find? (·.1 == service)).map (·.2)
  else none

@[req "REQ-24587-6.1.3.2.1.2-029"]
def etxProfileFor (c : BroadcastConfig) (service : ServiceId) : Option Nat :=
  (c.etxProfiles.find? (·.1 == service)).map (·.2)

/-- The flow of a destination for a message: the existing rule, else a flow fulfilling the
derived parameters with a new filter, else a new flow. -/
@[req "REQ-24587-6.1.3.2.1.2-001" "REQ-24587-6.1.3.2.1.2-007" "REQ-24587-6.1.3.2.1.2-008"
  "REQ-24587-6.1.3.2.1.2-010"]
def serveDst (c : BroadcastConfig) (x : DstCtx) (d : Sdu) : Option (DstCtx × Served) :=
  (serve c.qosRules x.qos d 0).map fun r =>
    ({ x with qos := r.1, services := (d.service :: x.services).eraseDups }, r.2)

/-- The chosen flow, new, updated or existing, is one of the destination's flows. -/
@[req "REQ-24587-6.1.3.2.1.2-011" "REQ-24587-6.1.3.2.1.2-012"]
theorem serveDst_uses_a_flow (c : BroadcastConfig) (x x' : DstCtx) (d : Sdu) (v : Served)
    (hw : ∀ r ∈ x.qos.rules, ∃ f ∈ x.qos.flows, f.pqfi = r.pqfi)
    (h : serveDst c x d = some (x', v)) : ∃ f ∈ x'.qos.flows, f.pqfi = v.pqfi := by
  unfold serveDst at h
  obtain ⟨⟨q, w⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact serve_uses_a_flow _ _ _ _ _ _ hw hr

/-- A flow created for a destination has the parameters derived for the service, a PQFI that
was free, and a new rule with filters for the request. -/
@[req "REQ-24587-6.1.3.2.1.2-002" "REQ-24587-6.1.3.2.1.2-009" "REQ-24587-6.1.3.2.1.2-017"
  "REQ-24587-6.1.3.2.1.2-018"]
theorem serveDst_created (c : BroadcastConfig) (x x' : DstCtx) (d : Sdu) (p : Nat)
    (h : serveDst c x d = some (x', .created p)) :
    ∃ q, deriveQos c.qosRules d.service d.requirements = some q ∧
      (⟨p, [d.service], q⟩ : QosFlow) ∈ x'.qos.flows ∧ (∀ f ∈ x.qos.flows, f.pqfi ≠ p) := by
  unfold serveDst at h
  obtain ⟨⟨q', w⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  unfold serve at hr
  split at hr
  · simp at hr
  split at hr
  · simp at hr
  rename_i q hq
  split at hr
  · simp at hr
  obtain ⟨⟨s₁, out⟩, hc, he⟩ := Option.map_eq_some_iff.1 hr
  simp only [Prod.mk.injEq, Served.created.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨q, hq, createFlow_context _ _ _ _ _ _ _ _ _ _ hc, ?_⟩
  simp only [createFlow, Option.map_eq_some_iff] at hc
  obtain ⟨a, ha, he⟩ := hc
  injection he with _ h₂
  subst h₂
  exact (freshPqfi_fresh _ _ ha).1

/-- The new flow has a rule with an identifier, the PQFI, a filter set and a precedence. -/
@[req "REQ-24587-6.1.3.2.1.2-019" "REQ-24587-6.1.3.2.1.2-020" "REQ-24587-6.1.3.2.1.2-021"
  "REQ-24587-6.1.3.2.1.2-022"]
theorem createFlow_parts (s s' : QosState) (sv : List ServiceId) (q : QosParams) (fs : FilterSet)
    (l : Nat) (a b : Option L2Id) (tx : Option Nat) (out : FlowToLowerLayers)
    (h : createFlow s sv q fs l a b tx = some (s', out)) :
    (⟨out.pqfi, sv, q⟩ : QosFlow) ∈ s'.flows ∧
      (⟨s.nextRule, out.pqfi, fs, s.nextRule⟩ : QosRule) ∈ s'.rules :=
  ⟨createFlow_context _ _ _ _ _ _ _ _ _ _ h, createFlow_rule _ _ _ _ _ _ _ _ _ _ h⟩

/-- The filters support any combination of service identifier, layer-2 IDs and application
layer ID. -/
@[req "REQ-24587-6.1.3.2.1.2-013" "REQ-24587-6.1.3.2.1.2-014" "REQ-24587-6.1.3.2.1.2-015"
  "REQ-24587-6.1.3.2.1.2-016"]
theorem filter_combination (f : V2xFilter) (d : Sdu) :
    f.matches d = true ↔ (∀ s, f.service = some s → d.service = s) ∧
      (∀ a, f.srcL2 = some a → d.srcL2 = a) ∧ (∀ b, f.dstL2 = some b → d.dstL2 = b) ∧
      (∀ i, f.appId = some i → d.appId = i) := by
  have key : ∀ (o : Option Nat) (x : Nat),
      o.all (· == x) = true ↔ ∀ s, o = some s → x = s := by
    intro o x
    cases o with
    | none => simp
    | some a =>
      simp only [Option.all_some, beq_iff_eq, Option.some.injEq]
      exact ⟨fun h s hs => by omega, fun h => (h a rfl).symm⟩
  simp only [V2xFilter.matches, Bool.and_eq_true, key, and_assoc]

structure FlowParameters where
  pqfi : Nat
  params : QosParams
  srcL2 : L2Id
  dstL2 : L2Id
  frequencies : List Nat
  txProfile : Option Nat
  etxProfile : Option Nat
  deriving Repr, DecidableEq

/-- What the lower layers get for a new flow of a destination. -/
@[req "REQ-24587-6.1.3.2.1.2-023" "REQ-24587-6.1.3.2.1.2-024" "REQ-24587-6.1.3.2.1.2-025"
  "REQ-24587-6.1.3.2.1.2-026"]
def flowParameters (c : BroadcastConfig) (x : DstCtx) (d : Sdu) (pqfi : Nat) (q : QosParams)
    (frequencies : List Nat) : FlowParameters :=
  ⟨pqfi, q, x.srcL2, x.dstL2, frequencies, txProfileFor c x.services d.service,
    etxProfileFor c d.service⟩

/-- The frequencies passed come from the mapping rules of the service in the current area. -/
@[req "REQ-24587-6.1.3.2.1.2-027"]
def flowFrequencies (mappingRules : List (ServiceId × Area × Nat)) (service : ServiceId)
    (here : Area) : List Nat :=
  frequenciesToPass mappingRules service here

/-! ## Communication mode (clauses 6.1.1 and 6.1.4.2.1.1) -/

inductive CommMode where
  | unicast
  | broadcast
  | groupcast
  deriving Repr, DecidableEq

/-- The mode asked for by the upper layers, else the default one of the service. -/
@[req "REQ-24587-6.1.1-002" "REQ-24587-6.1.1-003" "REQ-24587-6.1.4.2.1.1-005"]
def modeFor (requested : Option CommMode) (defaults : List (ServiceId × CommMode))
    (service : ServiceId) : Option CommMode :=
  requested <|> (defaults.find? (·.1 == service)).map (·.2)

/-! ## Transmission (clause 6.1.3.2.2) -/

structure BroadcastPdu where
  pduType : PduType
  srcL2 : L2Id
  dstL2 : L2Id
  pqfi : Nat
  /-- The message family, for non-IP data. -/
  family : Option FiveGLean.TS24587.IE.Family
  /-- The self-assigned source IP address, for IP data. -/
  sourceIp : Option Nat
  deriving Repr, DecidableEq

/-- The protocol data unit of a V2X message: self-assigned source, the destination of the
context, the PQFI of the flow. -/
@[req "REQ-24587-6.1.3.2.2-001" "REQ-24587-6.1.3.2.2-002" "REQ-24587-6.1.3.2.2-003"
  "REQ-24587-6.1.3.2.2-004"]
def buildPdu (x : DstCtx) (ipData : Bool) (pqfi : Nat) (family : FiveGLean.TS24587.IE.Family)
    (ip : Nat) : BroadcastPdu :=
  { pduType := pduTypeOf ipData, srcL2 := x.srcL2, dstL2 := x.dstL2, pqfi := pqfi,
    family := if ipData then none else some family,
    sourceIp := if ipData then some ip else none }

@[req "REQ-24587-6.1.3.2.2-007"]
theorem buildPdu_uses_flow (x : DstCtx) (i : Bool) (q : Nat) (f : FiveGLean.TS24587.IE.Family)
    (a : Nat) : (buildPdu x i q f a).pqfi = q ∧ (buildPdu x i q f a).dstL2 = x.dstL2 :=
  ⟨rfl, rfl⟩

/-- What the radio resources need. -/
structure ResourceView where
  /-- Camped on a cell that says V2X over PC5 is supported. -/
  cellSupports : Bool := false
  cellBroadcastsResources : Bool := false
  emergencyPdn : Bool := false
  deriving Repr, DecidableEq

inductive ResourceRequest where
  /-- Ask the lower layers as in TS 38.300. -/
  | lowerLayers
  /-- Ask the network as in TS 24.501. -/
  | nas
  deriving Repr, DecidableEq

@[req "REQ-24587-6.1.3.2.2-008" "REQ-24587-6.1.3.2.2-009"]
def resourceRequest (v : ResourceView) : ResourceRequest :=
  if v.cellSupports && !v.cellBroadcastsResources then .nas else .lowerLayers

/-- An emergency PDN connection has priority over PC5 transmission. -/
@[req "REQ-24587-6.1.3.2.2-010"]
def prioritiseEmergency (v : ResourceView) : Bool := v.emergencyPdn

/-! ## Privacy (clauses 6.1.3.2.4 and 6.1.4.2.4) -/

/-- The service needs privacy here: it is listed, and the UE is in one of its areas or none is
provisioned for it. -/
def privacyApplies (privacyServices : List ServiceId) (areas : List (ServiceId × Area))
    (service : ServiceId) (location : Area) : Bool :=
  privacyServices.contains service &&
    (areas.contains (service, location) || !areas.any (·.1 == service))

structure PrivacyState where
  /-- T5020 (broadcast) or T5030 (groupcast). -/
  timerRunning : Bool := false
  srcL2 : L2Id
  srcIp : Option Nat
  deriving Repr, DecidableEq

/-- Starting to transmit starts the privacy timer if it is not running. -/
@[req "REQ-24587-6.1.3.2.4-001"]
def startPrivacy (s : PrivacyState) (applies : Bool) : PrivacyState :=
  { s with timerRunning := s.timerRunning || applies }

structure PrivacyChange where
  srcL2 : L2Id
  srcIp : Option Nat
  /-- The upper layers are told, and the lower layers get the new source and the PQFI. -/
  upperIndication : Bool := true
  deriving Repr, DecidableEq

/-- A new application layer ID or the expiry of the timer changes the source layer-2 ID, and
for IP data the source address, and restarts the timer. -/
@[req "REQ-24587-6.1.3.2.4-002" "REQ-24587-6.1.3.2.4-003"]
def onPrivacyTrigger (s : PrivacyState) (newL2 newIp : Nat) : PrivacyState × PrivacyChange :=
  let ip := s.srcIp.map (fun _ => newIp)
  ({ timerRunning := true, srcL2 := newL2, srcIp := ip }, { srcL2 := newL2, srcIp := ip })

def stopTransmitting (s : PrivacyState) : PrivacyState := { s with timerRunning := false }

theorem privacy_changes_source (s : PrivacyState) (l i : Nat) (h : l ≠ s.srcL2) :
    (onPrivacyTrigger s l i).1.srcL2 ≠ s.srcL2 := h

/-! ## Groupcast mode (clause 6.1.4) -/

@[req "REQ-24587-6.1.4.2.1.1-001" "REQ-24587-6.1.4.2.1.1-002" "REQ-24587-6.1.4.2.1.1-003"
  "REQ-24587-6.1.4.2.1.1-004"]
structure GroupRequest where
  service : ServiceId
  groupId : Option (List UInt8) := none
  groupSize : Option Nat := none
  members : List (List UInt8) := []
  /-- The range requirement, in metres. -/
  range : Option Nat := none
  deriving Repr, DecidableEq

/-- The destination of a group identifier: the 24 least significant bits of its SHA-256. -/
def groupDstL2 (sha256 : List UInt8 → BitVec 256) (groupId : List UInt8) : BitVec 24 :=
  BitVec.setWidth 24 (sha256 groupId)

/-- Without a group identifier the service mapping is used; with one, the destination of its
context, or the hash of the identifier. -/
@[req "REQ-24587-6.1.4.2.1.2-001" "REQ-24587-6.1.4.2.1.2-002" "REQ-24587-6.1.4.2.1.2-003"
  "REQ-24587-6.1.4.2.1.2-004"]
def groupcastDst (sha256 : List UInt8 → BitVec 256) (c : BroadcastConfig) (s : BroadcastState)
    (r : GroupRequest) : Option L2Id :=
  match r.groupId with
  | none => dstL2Of c r.service
  | some g =>
    match s.contexts.find? (·.group == some g) with
    | some x => some x.dstL2
    | none => some (groupDstL2 sha256 g).toNat

@[req "REQ-24587-6.1.4.2.1.2-005" "REQ-24587-6.1.4.2.1.2-006"]
theorem groupcast_new_group_hashed (sha256 : List UInt8 → BitVec 256) (c : BroadcastConfig)
    (s : BroadcastState) (r : GroupRequest) (g : List UInt8) (hg : r.groupId = some g)
    (h : ∀ x ∈ s.contexts, x.group ≠ some g) :
    groupcastDst sha256 c s r = some ((sha256 g).toNat % 2 ^ 24) := by
  have : s.contexts.find? (·.group == some g) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simpa using h x hx
  simp [groupcastDst, hg, this, groupDstL2, BitVec.toNat_setWidth]

/-- The context for the destination and group, new if needed, with the group size and members
passed to the lower layers. -/
@[req "REQ-24587-6.1.4.2.1.2-007" "REQ-24587-6.1.4.2.1.2-008" "REQ-24587-6.1.4.2.1.2-009"
  "REQ-24587-6.1.4.2.1.2-010"]
def groupContextFor (s : BroadcastState) (dst : L2Id) (r : GroupRequest) :
    BroadcastState × DstCtx × Option NewContext :=
  let (s', x, n) := contextFor s dst r.groupId
  (s', x, n.map fun n => { n with groupSize := r.groupSize, members := r.members })

/-- With a group identifier the destination is that of its context. -/
@[req "REQ-24587-6.1.4.2.2-001"]
theorem group_message_to_context (sha256 : List UInt8 → BitVec 256) (c : BroadcastConfig)
    (s : BroadcastState) (r : GroupRequest) (g : List UInt8) (hg : r.groupId = some g)
    (x : DstCtx) (hx : s.contexts.find? (·.group == some g) = some x) :
    groupcastDst sha256 c s r = some x.dstL2 := by
  simp [groupcastDst, hg, hx]

/-! ## Reception (clauses 6.1.3.3 and 6.1.4.3) -/

/-- The destinations the receiver listens to: those configured by the upper layers, and those
of the groups it was given. -/
@[req "REQ-24587-6.1.3.3-001" "REQ-24587-6.1.4.3-001"]
def receptionDsts (sha256 : List UInt8 → BitVec 256) (configured : List L2Id)
    (groups : List (List UInt8)) : List L2Id :=
  configured ++ groups.map fun g => (groupDstL2 sha256 g).toNat

structure ReceptionSetup where
  dsts : List L2Id
  params : List QosParams
  txProfile : Option Nat
  etxProfile : Option Nat
  frequencies : List Nat
  deriving Repr, DecidableEq

/-- What the lower layers get for reception: QoS parameters determined as for transmission,
profiles, destinations and frequencies. -/
@[req "REQ-24587-6.1.3.3-002" "REQ-24587-6.1.3.3-003" "REQ-24587-6.1.3.3-004"
  "REQ-24587-6.1.3.3-005"]
def receptionSetup (c : BroadcastConfig) (dsts : List L2Id) (service : ServiceId)
    (frequencies : List Nat) : ReceptionSetup :=
  { dsts := dsts,
    params := (deriveQos c.qosRules service none).toList,
    txProfile := txProfileFor c [service] service,
    etxProfile := etxProfileFor c service,
    frequencies := frequencies }

@[req "REQ-24587-6.1.3.3-006" "REQ-24587-6.1.3.3-007"]
theorem receptionSetup_carries (c : BroadcastConfig) (d : List L2Id) (s : ServiceId)
    (f : List Nat) : (receptionSetup c d s f).frequencies = f ∧
      (receptionSetup c d s f).etxProfile = etxProfileFor c s := ⟨rfl, rfl⟩

/-- New QoS parameters for a destination already given to the lower layers are given again. -/
@[req "REQ-24587-6.1.3.3-008"]
def refreshParams (s : ReceptionSetup) (params : List QosParams) : ReceptionSetup × Bool :=
  if params == s.params then (s, false) else ({ s with params := params }, true)

/-- A received unit is passed to the upper layer of its type only if its destination is one
listened to. -/
@[req "REQ-24587-6.1.3.3-009" "REQ-24587-6.1.3.3-010"]
def receive (s : ReceptionSetup) (p : BroadcastPdu) : Option PduType :=
  if s.dsts.contains p.dstL2 then some p.pduType else none

/-- A message built for a destination is delivered by a receiver listening to it. -/
theorem transmitted_is_received (s : ReceptionSetup) (x : DstCtx) (i : Bool) (q : Nat)
    (f : FiveGLean.TS24587.IE.Family) (a : Nat) (h : x.dstL2 ∈ s.dsts) :
    receive s (buildPdu x i q f a) = some (pduTypeOf i) := by
  simp [receive, buildPdu, h]

end FiveGLean.TS24587.Link
