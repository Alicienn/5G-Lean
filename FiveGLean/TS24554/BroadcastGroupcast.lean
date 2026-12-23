/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Crypto.Sha256
import FiveGLean.TS24554.LinkQos

/-!
# TS 24.554 clauses 7.3 and 7.4: broadcast and groupcast communication over PC5
-/

namespace FiveGLean.TS24554.Broadcast

open Link (FlowTable QosParams PacketFilter Packet Payload)

/-! ## Broadcast (7.3) -/

/-- The services of interest, per destination layer-2 ID. -/
@[req "REQ-24554-7.3.2.1.1-001"]
abbrev Interest := List (Nat × List Nat)

def servicesFor (i : Interest) (dest : Nat) : List Nat :=
  i.flatMap fun e => if e.1 = dest then e.2 else []

/-- Transmission happens only when upper layers ask and the UE is authorised. -/
@[req "REQ-24554-7.3.2.1.1-002"]
def mayBroadcast (requested authorised : Bool) : Bool := requested && authorised

structure Context where
  destinationL2 : Nat
  sourceL2 : Nat
  table : FlowTable := {}
  deriving Repr, DecidableEq

/-- The destination ID comes from the ProSe identifier mapping and the source ID is
self-assigned. -/
@[req "REQ-24554-7.3.2.1.2-003" "REQ-24554-7.3.2.1.2-004" "REQ-24554-7.3.2.1.2-005"]
def newContext (destinationMap : Nat → Nat) (proseId ownL2 : Nat) : Context :=
  { destinationL2 := destinationMap proseId, sourceL2 := ownL2 }

@[req "REQ-24554-7.3.2.1.2-001" "REQ-24554-7.3.2.1.2-002" "REQ-24554-7.3.2.1.2-006"
  "REQ-24554-7.3.2.1.2-007"]
def selectFlow (c : Context) (p : Packet) (params : QosParams) (f : PacketFilter)
    (precedence : Nat) : Context × Nat :=
  let r := Link.selectFlow c.table 0 p params f precedence
  ({ c with table := r.1 }, r.2)

/-- A matching rule's flow is used as it is. -/
@[req "REQ-24554-7.3.2.1.2-011"]
theorem selectFlow_matching_rule (c : Context) (p : Packet) (q : QosParams) (f : PacketFilter)
    (n : Nat) (r : Link.QosRule) (h : Link.matchingRule c.table p = some r) :
    selectFlow c p q f n = (c, r.pqfi) := by simp [selectFlow, Link.selectFlow, h]

/-- Without a matching rule, a flow that fulfils the parameters is updated and used. -/
@[req "REQ-24554-7.3.2.1.2-009" "REQ-24554-7.3.2.1.2-010"]
theorem selectFlow_reuses (c : Context) (p : Packet) (q : QosParams) (f : PacketFilter)
    (n : Nat) (g : Link.QosFlow) (h : Link.matchingRule c.table p = none)
    (hg : c.table.flows.find? (fun f => f.params == q && f.linkId == 0) = some g) :
    (selectFlow c p q f n).2 = g.pqfi ∧
    (selectFlow c p q f n).1.table.flows = c.table.flows := by
  simp [selectFlow, Link.selectFlow, h, hg]

/-- Otherwise a new flow gets a PQFI that no other flow of the context has. -/
@[req "REQ-24554-7.3.2.1.2-008"]
theorem selectFlow_new_pqfi (c : Context) (p : Packet) (q : QosParams) (f : PacketFilter)
    (n : Nat) (h : Link.matchingRule c.table p = none)
    (hg : c.table.flows.find? (fun f => f.params == q && f.linkId == 0) = none) :
    ∀ g ∈ c.table.flows, g.pqfi ≠ (selectFlow c p q f n).2 := by
  have e : (selectFlow c p q f n).2 = Link.freePqfi c.table := by
    simp [selectFlow, Link.selectFlow, h, hg]
  rw [e]
  exact Link.freePqfi_fresh c.table

inductive BroadcastPayload where
  | ip | ethernet | arp | unstructured
  deriving Repr, DecidableEq

structure Pdu where
  payload : BroadcastPayload
  sourceL2 : Nat
  destinationL2 : Nat
  data : List UInt8
  pqfi : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-7.3.2.2-001" "REQ-24554-7.3.2.2-002" "REQ-24554-7.3.2.2-003"
  "REQ-24554-7.3.2.2-004"]
def buildPdu (c : Context) (k : BroadcastPayload) (data : List UInt8) (pqfi : Nat) : Pdu :=
  { payload := k, sourceL2 := c.sourceL2, destinationL2 := c.destinationL2, data, pqfi }

@[req "REQ-24554-7.3.2.2-005" "REQ-24554-7.3.2.2-006" "REQ-24554-7.3.2.2-007"]
theorem buildPdu_ids (c : Context) (k : BroadcastPayload) (d : List UInt8) (q : Nat) :
    (buildPdu c k d q).sourceL2 = c.sourceL2 ∧
    (buildPdu c k d q).destinationL2 = c.destinationL2 := ⟨rfl, rfl⟩

/-- A change of the services of interest sends every NR Tx profile to the lower layers;
radio resources are then requested. -/
@[req "REQ-24554-7.3.2.2-008" "REQ-24554-7.3.2.2-009"]
def txProfiles (profileOf : Nat → Nat) (i : Interest) (dest : Nat) : List Nat :=
  (servicesFor i dest).map profileOf

/-- A cell that supports PC5 but broadcasts no resources leads to a NAS request. -/
@[req "REQ-24554-7.3.2.2-010"]
def needsNasResourceRequest (supported broadcasting : Bool) : Bool := supported && !broadcasting

structure RadioCtx where
  served : Bool := false
  authorised : Bool := true
  geoKnown : Bool := true
  provisionedForArea : Bool := true
  operatorManaged : Bool := false
  noInterference : Bool := true
  registered : Bool := false
  deriving Repr, DecidableEq

/-- Out of coverage the UE uses provisioned parameters of its geographical area; operator
managed ones only if the lower layers report no interference, else it may first try to
register. -/
@[req "REQ-24554-7.3.2.3-001" "REQ-24554-7.3.2.3-002" "REQ-24554-7.3.2.3-003"
  "REQ-24554-7.3.2.3-004"]
def mayUseProvisioned (c : RadioCtx) : Bool :=
  c.authorised && c.geoKnown && c.provisionedForArea &&
  (!c.operatorManaged || c.noInterference || c.registered)

@[req "REQ-24554-7.3.2.3-005"]
theorem non_operator_needs_no_check (c : RadioCtx) (h : c.operatorManaged = false)
    (a : c.authorised = true) (g : c.geoKnown = true) (p : c.provisionedForArea = true) :
    mayUseProvisioned c = true := by simp [mayUseProvisioned, h, a, g, p]

/-- Operator managed parameters are used when the lower layers report no interference. -/
@[req "REQ-24554-7.3.2.3-006" "REQ-24554-7.3.2.3-007"]
theorem operator_without_interference (c : RadioCtx) (i : c.noInterference = true)
    (a : c.authorised = true) (g : c.geoKnown = true) (p : c.provisionedForArea = true) :
    mayUseProvisioned c = true := by simp [mayUseProvisioned, i, a, g, p]

@[req "REQ-24554-7.3.2.3-010"]
theorem registered_proceeds (c : RadioCtx) (r : c.registered = true) (a : c.authorised = true)
    (g : c.geoKnown = true) (p : c.provisionedForArea = true) :
    mayUseProvisioned c = true := by simp [mayUseProvisioned, r, a, g, p]

@[req "REQ-24554-7.3.2.3-009"]
theorem interference_blocks (c : RadioCtx) (h : c.operatorManaged = true)
    (i : c.noInterference = false) (r : c.registered = false) : mayUseProvisioned c = false := by
  simp [mayUseProvisioned, h, i, r]

inductive AfterMove where
  | selectForNewArea
  | useServingCell
  deriving Repr, DecidableEq

/-- Leaving the area stops the communication; the next step depends on coverage. -/
@[req "REQ-24554-7.3.2.3-011" "REQ-24554-7.3.2.3-012" "REQ-24554-7.3.2.3-013"]
def onLeaveArea (served useServingResources : Bool) : AfterMove :=
  if served && useServingResources then .useServingCell else .selectForNewArea

/-- Where privacy is required, the source ID changes on a new application layer ID or on
expiry of T5100. -/
@[req "REQ-24554-7.3.2.4-001" "REQ-24554-7.3.2.4-002" "REQ-24554-7.3.2.4-003"]
def onPrivacyEvent (c : Context) (fresh : Nat)
    (privacyRequired appIdChanged t5100Expired : Bool) : Context :=
  if privacyRequired && (appIdChanged || t5100Expired) then { c with sourceL2 := fresh } else c

/-! ## Reception (7.3.3) -/

/-- A receiver provides the QoS parameters, profiles and destination IDs of the services it
listens to. -/
@[req "REQ-24554-7.3.3-001" "REQ-24554-7.3.3-002" "REQ-24554-7.3.3-003" "REQ-24554-7.3.3-004"]
def receiverInfo (i : Interest) (profileOf : Nat → Nat) : List (Nat × List Nat) :=
  i.map fun e => (e.1, e.2.map profileOf)

@[req "REQ-24554-7.3.3-005" "REQ-24554-7.3.3-006"]
def receive (configured : List Nat) (p : Pdu) : Option (BroadcastPayload × List UInt8) :=
  if configured.contains p.destinationL2 then some (p.payload, p.data) else none

theorem receive_sent (l : List Nat) (c : Context) (k : BroadcastPayload) (d : List UInt8)
    (q : Nat) (h : l.contains c.destinationL2 = true) :
    receive l (buildPdu c k d q) = some (k, d) := by
  unfold receive; rw [ite_eq_left (show l.contains (buildPdu c k d q).destinationL2 = true from h)]; rfl

/-! ## IP addresses (7.3.4) -/

inductive Ipv4Source where
  | preconfigured | dynamicLinkLocal
  deriving Repr, DecidableEq

@[req "REQ-24554-7.3.4-001" "REQ-24554-7.3.4-002"]
def ipv4Source (preconfigured : Bool) : Ipv4Source :=
  if preconfigured then .preconfigured else .dynamicLinkLocal

/-- IPv6 link-local addresses are auto-configured and used without duplicate address
detection. -/
@[req "REQ-24554-7.3.4-003" "REQ-24554-7.3.4-004"]
def needsDuplicateDetection (_ipv6LinkLocal : Bool) : Bool := false

/-! ## Groupcast (7.4) -/

/-- Before sending to a group, members sharing the application layer group ID may run group
member discovery, exchanging the group size and member IDs. -/
structure GroupFormation where
  groupSize : Nat
  memberId : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-7.4.2.1.1-001" "REQ-24554-7.4.2.1.1-002" "REQ-24554-7.4.2.1.1-003"
  "REQ-24554-7.4.2.1.1-004"]
def formGroup (memberDiscoveryDone : Bool) (size member : Nat) : Option GroupFormation :=
  if memberDiscoveryDone then some ⟨size, member⟩ else none

/-- The 24 least significant bits of the SHA-256 hash of the application layer group ID. -/
def groupL2Id (groupId : List UInt8) : Nat :=
  ((Crypto.sha256 groupId).drop 29).foldl (fun a b => a * 256 + b.toNat) 0

@[req "REQ-24554-7.4.2.1.3-004" "REQ-24554-7.4.2.1.3-005" "REQ-24554-7.4.2.1.3-006"]
def destinationL2 (byService : Nat) (groupId : Option (List UInt8))
    (context : List UInt8 → Option Nat) : Nat :=
  match groupId with
  | none => byService
  | some g => (context g).getD (groupL2Id g)

@[req "REQ-24554-7.4.2.1.3-001" "REQ-24554-7.4.2.1.3-002"]
theorem destination_without_group (s : Nat) (c : List UInt8 → Option Nat) :
    destinationL2 s none c = s := rfl

@[req "REQ-24554-7.4.2.1.3-003" "REQ-24554-7.4.2.2-001"]
theorem destination_with_context (s d : Nat) (g : List UInt8) (c : List UInt8 → Option Nat)
    (h : c g = some d) : destinationL2 s (some g) c = d := by simp [destinationL2, h]

structure GroupContext where
  destination : Nat
  source : Nat
  groupId : Option (List UInt8)
  size : Option Nat
  memberIds : List Nat
  deriving Repr, DecidableEq

/-- A missing context is created with a self-assigned source ID; IDs, size and members go to
the lower layers. -/
@[req "REQ-24554-7.4.2.1.3-007" "REQ-24554-7.4.2.1.3-008" "REQ-24554-7.4.2.1.3-009"
  "REQ-24554-7.4.2.1.3-010"]
def ensureContext (l : List GroupContext) (dest own : Nat) (g : Option (List UInt8))
    (size : Option Nat) (members : List Nat) : List GroupContext :=
  if l.any (fun c => c.destination == dest && c.groupId == g) then l
  else ⟨dest, own, g, size, members⟩ :: l

theorem ensureContext_has (l : List GroupContext) (d o : Nat) (g : Option (List UInt8))
    (s : Option Nat) (m : List Nat) :
    (ensureContext l d o g s m).any (fun c => c.destination == d && c.groupId == g) = true := by
  unfold ensureContext; split
  · assumption
  · simp

@[req "REQ-24554-7.4.3-001"]
def receptionIds (configured : List Nat) (groups : List (List UInt8)) : List Nat :=
  configured ++ groups.map groupL2Id

end FiveGLean.TS24554.Broadcast
