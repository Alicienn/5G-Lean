/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Conformance
import FiveGLean.TS38340.Entity

/-!
# TS 38.340 clause 4.2: BAP entities of an IAB node and implementation freedom

In plain words: an IAB-node has one BAP entity at its MT function and a separate collocated
one at its DU function. A mobile IAB-node may have two logical DU functions; both are
supported by the one common BAP entity at the MT and it has no BAP entity at the DU function.
The figures of the BAP sublayer are examples and do not restrict implementations: any
implementation with the same outputs conforms.
-/

namespace FiveGLean.TS38340

open FiveGLean.Core

/-- The kind of IAB-node. `mobile n` is a mobile IAB-node with `n` logical DU functions
(at most two, TS 38.401). -/
inductive NodeKind where
  | stationary
  | mobile (logicalDus : Nat)
  deriving Repr, DecidableEq

/-- Where a BAP entity sits. -/
inductive BapSite where
  | mt
  | du
  deriving Repr, DecidableEq

/-- The BAP entities of an IAB-node (4.2.2): an entity at the MT and, for a stationary
IAB-node, a separate one at the DU; a mobile IAB-node has none at the DU. -/
def entities : NodeKind → List BapSite
  | .stationary => [.mt, .du]
  | .mobile _ => [.mt]

/-- The BAP entity supporting logical DU function `k` (`k = 0` for a stationary node): the
common one at the MT for a mobile IAB-node whatever the number of logical DU functions, the
collocated one at the DU otherwise. -/
@[req "REQ-38340-4.2.2-001"]
def supportingEntity : NodeKind → Nat → BapSite
  | .stationary, _ => .du
  | .mobile _, _ => .mt

/-- A mobile IAB-node with two logical DU functions: they are supported by one common BAP
entity at the MT, and there is no BAP entity at the DU function. -/
theorem mobile_two_dus_one_entity :
    supportingEntity (.mobile 2) 0 = supportingEntity (.mobile 2) 1 ∧
    supportingEntity (.mobile 2) 0 = .mt ∧ BapSite.du ∉ entities (.mobile 2) := by decide

#guard entities .stationary == [.mt, .du]
#guard entities (.mobile 2) == [.mt]
#guard supportingEntity .stationary 0 == .du

/-- The BAP sublayer figures (4.2.1-1, 4.2.2-1) do not restrict implementation: an
implementation with private additional state, or any other decomposition with the same
outputs, conforms to the entity of the specification. -/
@[req "REQ-38340-4.2.1-001" "REQ-38340-4.2.2-002"]
theorem implementation_free (ch : Choice) (src : FcSource) (init : Config) {α : Type} (a₀ : α)
    (upd : α → Input → α) :
    ((machine ch src init).withAux a₀ upd).ObsEq (machine ch src init) :=
  Machine.withAux_obsEq _ a₀ upd

end FiveGLean.TS38340
