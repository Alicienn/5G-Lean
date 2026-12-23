/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38473.Base

/-!
# F1AP Reset and Error Indication (TS 38.473 clauses 8.2.1 and 8.2.2)

The receiver of a RESET releases the UE associations named in it, aborts the other procedures
running for them and answers with the received items in the same order. The gNB-DU and the
gNB-CU behave alike, so one machine serves both; the requirements of the two directions are
linked to the declarations of their side.
-/

namespace FiveGLean.TS38473.Reset

/-- A UE-associated logical F1 connection item: one or both UE F1AP IDs. -/
structure Item where
  cu : Option Nat := none
  du : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- An item without any ID. -/
def Item.isEmpty (i : Item) : Bool := i.cu.isNone && i.du.isNone

/-- The Reset Type IE. -/
inductive ResetType where
  | all
  | part (items : List Item)
  deriving DecidableEq, Repr, Inhabited

/-- A UE context, identified by both IDs. -/
structure Ctx where
  cu : Nat
  du : Nat
  deriving DecidableEq, Repr, Inhabited

/-- An ongoing UE-associated procedure, or a Reset procedure. -/
structure Running where
  ue : Ctx
  isReset : Bool := false
  name : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- The state of the node that receives a RESET. -/
structure Node where
  contexts : List Ctx := []
  running : List Running := []
  deriving DecidableEq, Repr, Inhabited

/-- An item designates a context by each of the IDs it carries. -/
def Item.designates (i : Item) (c : Ctx) : Bool :=
  !i.isEmpty && (i.cu.map (· == c.cu)).getD true && (i.du.map (· == c.du)).getD true

/-- The reset designates this context. -/
def ResetType.covers : ResetType → Ctx → Bool
  | .all, _ => true
  | .part items, c => items.any (·.designates c)

/-- The gNB-DU releases the designated UE contexts and their F1AP IDs and aborts the other
procedures running for them. -/
@[req "REQ-38473-8.2.1.2.1-002" "REQ-38473-8.2.1.2.1-004" "REQ-38473-8.2.1.2.1-010"]
def receiveDu (n : Node) (r : ResetType) : Node :=
  { contexts := n.contexts.filter fun c => !r.covers c,
    running := n.running.filter fun p => p.isReset || !r.covers p.ue }

/-- The gNB-CU does the same, releasing the F1 resources of the designated associations. -/
@[req "REQ-38473-8.2.1.2.2-002" "REQ-38473-8.2.1.2.2-004" "REQ-38473-8.2.1.2.2-010"]
def receiveCu (n : Node) (r : ResetType) : Node := receiveDu n r

/-- The items of the RESET ACKNOWLEDGE: those received, in the same order, unknown UE
connections included, each with the IDs it carried. Empty items may be left out. -/
@[req "REQ-38473-8.2.1.2.1-005" "REQ-38473-8.2.1.2.1-006" "REQ-38473-8.2.1.2.1-007"]
def ackItems (omitEmpty : Bool) : ResetType → List Item
  | .all => []
  | .part items => if omitEmpty then items.filter (!·.isEmpty) else items

/-- The acknowledgement sent by the gNB-CU is built the same way. -/
@[req "REQ-38473-8.2.1.2.2-005" "REQ-38473-8.2.1.2.2-006" "REQ-38473-8.2.1.2.2-007"]
def ackItemsCu (omitEmpty : Bool) (r : ResetType) : List Item := ackItems omitEmpty r

/-- Both IDs of an item are repeated in the acknowledgement, so the originator recognises
them. -/
@[req "REQ-38473-8.2.1.2.1-008" "REQ-38473-8.2.1.2.1-009"]
theorem ack_keeps_ids (items : List Item) (i : Item) (h : i ∈ items) (ne : i.isEmpty = false)
    (omitEmpty : Bool) : i ∈ ackItems omitEmpty (.part items) := by
  cases omitEmpty
  · simpa [ackItems] using h
  · simp [ackItems, h, ne]

@[req "REQ-38473-8.2.1.2.2-008" "REQ-38473-8.2.1.2.2-009"]
theorem ackCu_keeps_ids (items : List Item) (i : Item) (h : i ∈ items) (ne : i.isEmpty = false)
    (omitEmpty : Bool) : i ∈ ackItemsCu omitEmpty (.part items) :=
  ack_keeps_ids items i h ne omitEmpty

/-- The acknowledged items come in the order of the request. -/
theorem ack_order (omitEmpty : Bool) (items : List Item) :
    (ackItems omitEmpty (.part items)).Sublist items := by
  cases omitEmpty
  · exact List.Sublist.refl _
  · exact List.filter_sublist

/-- The receiver answers only once every designated context has been released: after the
processing, none is left. -/
@[req "REQ-38473-8.2.1.2.1-003"]
def answerDu (n : Node) (r : ResetType) : Node × List Item := (receiveDu n r, ackItems true r)

@[req "REQ-38473-8.2.1.2.2-003"]
def answerCu (n : Node) (r : ResetType) : Node × List Item := (receiveCu n r, ackItemsCu true r)

theorem answerDu_released (n : Node) (r : ResetType) :
    ∀ c ∈ (answerDu n r).1.contexts, r.covers c = false := by
  intro c hc
  have := (List.mem_filter.mp hc).2
  simpa using this

/-- Contexts that the RESET does not designate are kept. -/
theorem receiveDu_keeps (n : Node) (r : ResetType) (c : Ctx) (h : c ∈ n.contexts)
    (hc : r.covers c = false) : c ∈ (receiveDu n r).contexts :=
  List.mem_filter.mpr ⟨h, by simp [hc]⟩

/-- A Reset of the whole interface releases every context. -/
theorem receiveDu_all (n : Node) : (receiveDu n .all).contexts = [] := by
  simp [receiveDu, ResetType.covers]

/-- Only Reset procedures survive for a designated UE. -/
theorem receiveDu_aborts (n : Node) (r : ResetType) :
    ∀ p ∈ (receiveDu n r).running, p.isReset = true ∨ r.covers p.ue = false := by
  intro p hp
  have := (List.mem_filter.mp hp).2
  simpa using this

/-! ## Failure of a node -/

/-- A node that lost some or all transaction reference information in a failure sends a
RESET. -/
@[req "REQ-38473-8.2.1.2.1-001"]
def afterFailureCu (lostReferences : Bool) (designated : List Item) : Option ResetType :=
  if lostReferences then some (if designated.isEmpty then .all else .part designated) else none

@[req "REQ-38473-8.2.1.2.2-001"]
def afterFailureDu (lostReferences : Bool) (designated : List Item) : Option ResetType :=
  afterFailureCu lostReferences designated

theorem afterFailure_sends (designated : List Item) :
    (afterFailureCu true designated).isSome = true := rfl

/-! ## Error Indication (8.2.2) -/

/-- The content of an ERROR INDICATION. -/
structure ErrorInd where
  cause : Option String := none
  critDiagnostics : Bool := false
  cuUe : Option Nat := none
  duUe : Option Nat := none
  cuMbs : Option Nat := none
  duMbs : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- How the Error Indication was triggered. -/
inductive Signalling where
  | ue
  | mbs
  | nonUe
  deriving DecidableEq, Repr, Inhabited

/-- A well formed ERROR INDICATION: it carries a cause or diagnostics, both UE IDs when
UE-associated, both MBS IDs when MBS-associated. -/
@[req "REQ-38473-8.2.2.2-001" "REQ-38473-8.2.2.2-002" "REQ-38473-8.2.2.2-004"]
def wellFormed (s : Signalling) (m : ErrorInd) : Bool :=
  (m.cause.isSome || m.critDiagnostics) &&
  (s != .ue || (m.cuUe.isSome && m.duUe.isSome)) &&
  (s != .mbs || (m.cuMbs.isSome && m.duMbs.isSome))

/-- The cause for wrong IDs: unknown or already allocated CU ID, unknown or already
allocated DU ID, or an unknown or inconsistent pair. -/
def idCause (kind : String) (pairs : List (Nat × Nat)) (cu du : Nat) : Option String :=
  if pairs.contains (cu, du) then none
  else if !(pairs.any (·.1 == cu)) then
    some s!"Unknown or already allocated gNB-CU {kind} F1AP ID"
  else if !(pairs.any (·.2 == du)) then
    some s!"Unknown or already allocated gNB-DU {kind} F1AP ID"
  else some s!"Unknown or inconsistent pair of {kind} F1AP ID"

@[req "REQ-38473-8.2.2.2-003"]
def ueIdCause (pairs : List (Nat × Nat)) (cu du : Nat) : Option String := idCause "UE" pairs cu du

@[req "REQ-38473-8.2.2.2-005"]
def mbsIdCause (pairs : List (Nat × Nat)) (cu du : Nat) : Option String :=
  idCause "MBS" pairs cu du

/-- A cause is set exactly when the received IDs are not those of an existing context. -/
theorem idCause_none_iff (kind : String) (pairs : List (Nat × Nat)) (cu du : Nat) :
    idCause kind pairs cu du = none ↔ (cu, du) ∈ pairs := by
  unfold idCause
  by_cases h : pairs.contains (cu, du) = true
  · simp only [h, ite_true, true_iff]
    simpa using h
  · have hm : (cu, du) ∉ pairs := by simpa using h
    have h' : pairs.contains (cu, du) = false := by simpa using h
    simp only [h', Bool.false_eq_true, ite_false]
    refine ⟨fun hc => ?_, fun hc => absurd hc hm⟩
    split at hc
    · cases hc
    · split at hc <;> cases hc

end FiveGLean.TS38473.Reset
