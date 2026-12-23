/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.554 clauses 7.2.7 to 7.2.9: PC5 QoS flows over a direct link

Creating a flow, matching service data to a rule, and tagging outgoing data units.
-/

namespace FiveGLean.TS24554.Link

/-- PC5 QoS parameters, kept abstract as the PQI they are derived from. -/
abbrev QosParams := Nat

structure PacketFilter where
  proseId : Option Nat := none
  l2Ids : Option (Nat × Nat) := none
  appLayerId : Option (List UInt8) := none
  deriving Repr, DecidableEq

structure QosRule where
  id : Nat
  pqfi : Nat
  filters : List PacketFilter
  precedence : Nat
  deriving Repr, DecidableEq

structure QosFlow where
  pqfi : Nat
  proseIds : List Nat
  params : QosParams
  linkId : Nat
  l2Ids : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

structure FlowTable where
  flows : List QosFlow := []
  rules : List QosRule := []
  deriving Repr, DecidableEq

/-- The PQFI is self-assigned: one above every PQFI in use. -/
def freePqfi (t : FlowTable) : Nat := t.flows.foldl (fun m f => max m f.pqfi) 0 + 1

theorem foldl_max_ge (l : List QosFlow) (m : Nat) :
    m ≤ l.foldl (fun m f => max m f.pqfi) m ∧
    ∀ f ∈ l, f.pqfi ≤ l.foldl (fun m f => max m f.pqfi) m := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    have h := ih (max m a.pqfi)
    refine ⟨Nat.le_trans (Nat.le_max_left ..) h.1, ?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact Nat.le_trans (Nat.le_max_right ..) h.1
    · exact h.2 f hf

theorem freePqfi_fresh (t : FlowTable) : ∀ f ∈ t.flows, f.pqfi ≠ freePqfi t := by
  intro f hf
  have := (foldl_max_ge t.flows 0).2 f hf
  unfold freePqfi
  omega

/-- Creating a flow: derive the parameters, self-assign a PQFI, store the flow context and
a QoS rule with its packet filters and precedence. -/
@[req "REQ-24554-7.2.7-001" "REQ-24554-7.2.7-002" "REQ-24554-7.2.7-003"
  "REQ-24554-7.2.7-004"]
def createFlow (t : FlowTable) (linkId : Nat) (proseIds : List Nat) (params : QosParams)
    (filters : List PacketFilter) (precedence : Nat) (l2 : Option (Nat × Nat)) : FlowTable :=
  let q := freePqfi t
  { flows := ⟨q, proseIds, params, linkId, l2⟩ :: t.flows,
    rules := ⟨q, q, filters, precedence⟩ :: t.rules }

@[req "REQ-24554-7.2.7-005" "REQ-24554-7.2.7-006" "REQ-24554-7.2.7-007"]
theorem createFlow_context (t : FlowTable) (l : Nat) (p : List Nat) (q : QosParams)
    (f : List PacketFilter) (n : Nat) (a : Option (Nat × Nat)) :
    ⟨freePqfi t, p, q, l, a⟩ ∈ (createFlow t l p q f n a).flows := by simp [createFlow]

@[req "REQ-24554-7.2.7-008" "REQ-24554-7.2.7-009" "REQ-24554-7.2.7-010"
  "REQ-24554-7.2.7-011"]
theorem createFlow_rule (t : FlowTable) (l : Nat) (p : List Nat) (q : QosParams)
    (f : List PacketFilter) (n : Nat) (a : Option (Nat × Nat)) :
    ⟨freePqfi t, freePqfi t, f, n⟩ ∈ (createFlow t l p q f n a).rules := by simp [createFlow]

/-- The lower layers get the PQFI, the parameters, the link and optionally the layer-2
IDs. -/
@[req "REQ-24554-7.2.7-012" "REQ-24554-7.2.7-013" "REQ-24554-7.2.7-014"
  "REQ-24554-7.2.7-015"]
def flowForLowerLayers (f : QosFlow) : Nat × QosParams × Nat × Option (Nat × Nat) :=
  (f.pqfi, f.params, f.linkId, f.l2Ids)

/-- A packet as seen by the filters. -/
structure Packet where
  proseId : Nat
  l2Ids : Nat × Nat
  appLayerId : List UInt8
  deriving Repr, DecidableEq

/-- A filter may combine the ProSe identifier, the layer-2 ID pair and the application
layer ID; an absent component matches anything. -/
@[req "REQ-24554-7.2.7-016" "REQ-24554-7.2.7-017" "REQ-24554-7.2.7-018"
  "REQ-24554-7.2.7-019"]
def PacketFilter.matchesPacket (f : PacketFilter) (p : Packet) : Bool :=
  f.proseId.all (· == p.proseId) && f.l2Ids.all (· == p.l2Ids) &&
  f.appLayerId.all (· == p.appLayerId)

/-- The lower layers get the NR frequencies of the ProSe identifier and the unicast mode. -/
@[req "REQ-24554-7.2.7-020"]
def lowerLayerQosInfo (frequencyMap : Nat → List Nat) (proseId : Nat) : List Nat × String :=
  (frequencyMap proseId, "unicast")

def matchingRule (t : FlowTable) (p : Packet) : Option QosRule :=
  t.rules.find? fun r => r.filters.any (·.matchesPacket p)

/-- Matching (7.2.8): use a matching rule's flow; otherwise reuse a flow of the link that
fulfils the derived parameters by adding a filter, or create a new flow. -/
@[req "REQ-24554-7.2.8-001" "REQ-24554-7.2.8-002" "REQ-24554-7.2.8-003"
  "REQ-24554-7.2.8-004"]
def selectFlow (t : FlowTable) (linkId : Nat) (p : Packet) (params : QosParams)
    (filter : PacketFilter) (precedence : Nat) : FlowTable × Nat :=
  match matchingRule t p with
  | some r => (t, r.pqfi)
  | none =>
    match t.flows.find? (fun f => f.params == params && f.linkId == linkId) with
    | some f =>
      ({ t with rules := t.rules.map fun r =>
          if r.pqfi = f.pqfi then { r with filters := filter :: r.filters } else r }, f.pqfi)
    | none => (createFlow t linkId [p.proseId] params [filter] precedence none, freePqfi t)

@[req "REQ-24554-7.2.8-005"]
theorem selectFlow_existing_rule (t : FlowTable) (l : Nat) (p : Packet) (q : QosParams)
    (f : PacketFilter) (n : Nat) (r : QosRule) (h : matchingRule t p = some r) :
    selectFlow t l p q f n = (t, r.pqfi) := by simp [selectFlow, h]

inductive Payload where
  | ip | ethernet | unstructured
  deriving Repr, DecidableEq

structure Tag where
  payload : Payload
  linkId : Nat
  l2Ids : Option (Nat × Nat)
  pqfi : Nat
  deriving Repr, DecidableEq

/-- A flow is only reused on its own link. -/
theorem selectFlow_reuses_own_link (t : FlowTable) (l : Nat) (p : Packet) (q : QosParams)
    (f : PacketFilter) (n : Nat) (g : QosFlow) (h : matchingRule t p = none)
    (hg : t.flows.find? (fun f => f.params == q && f.linkId == l) = some g) :
    (selectFlow t l p q f n).2 = g.pqfi ∧ g.linkId = l := by
  have := List.find?_some hg
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨by simp [selectFlow, h, hg], this.2⟩

/-- Transmission (7.2.9): find the link of the application layer ID and tag the data unit
with the payload type, link identifier, layer-2 IDs and PQFI. -/
@[req "REQ-24554-7.2.9.1-001" "REQ-24554-7.2.9.1-002" "REQ-24554-7.2.9.1-003"
  "REQ-24554-7.2.9.1-004"]
def tagUnit (linkOf : List UInt8 → Option Nat) (appLayerId : List UInt8) (payload : Payload)
    (l2 : Option (Nat × Nat)) (pqfi : Nat) : Option Tag :=
  (linkOf appLayerId).map fun l => ⟨payload, l, l2, pqfi⟩

@[req "REQ-24554-7.2.9.1-005" "REQ-24554-7.2.9.1-006" "REQ-24554-7.2.9.1-007"
  "REQ-24554-7.2.9.1-008"]
theorem tagUnit_fields (f : List UInt8 → Option Nat) (a : List UInt8) (p : Payload)
    (l2 : Option (Nat × Nat)) (q : Nat) (t : Tag) (h : tagUnit f a p l2 q = some t) :
    t.payload = p ∧ some t.linkId = f a ∧ t.l2Ids = l2 ∧ t.pqfi = q := by
  unfold tagUnit at h
  cases hf : f a with
  | none => simp [hf] at h
  | some l => simp [hf] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩

end FiveGLean.TS24554.Link
