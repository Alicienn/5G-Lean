/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.300: overload control at the radio node (clauses 4.6.2, 4.7.4 and 19.2.2.12)

A HeNB, a relay node and an eNB apply the rejection ordered by the MME in an `OVERLOAD START`
until an `OVERLOAD STOP` applies to the same traffic, or a further `OVERLOAD START` for the same
traffic replaces it. The traffic is identified by the MME and the traffic class.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-- Traffic an overload action applies to: the MME (by identity) and a class of accesses. -/
structure OverloadKey where
  mme : Nat
  traffic : Nat
  deriving DecidableEq, Repr

/-- The active overload actions, at most one per traffic key. -/
abbrev OverloadState := List (OverloadKey × Nat)

/-- The action currently applied to some traffic. -/
def OverloadState.action (s : OverloadState) (k : OverloadKey) : Option Nat :=
  (s.find? (·.1 = k)).map Prod.snd

/-- Messages an MME sends, relayed by a HeNB GW or DeNB towards the node. -/
inductive OverloadMsg where
  | start (key : OverloadKey) (action : Nat)
  | stop (key : OverloadKey)
  deriving DecidableEq, Repr

/-- A start replaces the ongoing action for the same traffic, a stop removes it. -/
@[req "REQ-36300-4.6.2-014" "REQ-36300-4.7.4-005"]
def OverloadState.apply (s : OverloadState) : OverloadMsg → OverloadState
  | .start k a => (k, a) :: s.filter (·.1 ≠ k)
  | .stop k => s.filter (·.1 ≠ k)

/-- The node uses the information of the message to identify the traffic to be rejected. -/
@[req "REQ-36300-4.6.2-013" "REQ-36300-4.7.4-004"]
def OverloadState.rejects (s : OverloadState) (mme traffic : Nat) : Bool :=
  (s.action ⟨mme, traffic⟩).isSome

theorem action_start (s : OverloadState) (k : OverloadKey) (a : Nat) :
    (s.apply (.start k a)).action k = some a := by
  simp [OverloadState.apply, OverloadState.action]

theorem action_stop (s : OverloadState) (k : OverloadKey) :
    (s.apply (.stop k)).action k = none := by
  simp [OverloadState.apply, OverloadState.action]

theorem action_other (s : OverloadState) (k k' : OverloadKey) (a : Nat) (h : k' ≠ k) :
    (s.apply (.start k a)).action k' = s.action k' := by
  have hp : (fun x : OverloadKey × Nat => decide (decide (x.1 ≠ k) = true ∧
      decide (x.1 = k') = true)) = fun x => decide (x.1 = k') := by
    funext x
    by_cases hx : x.1 = k'
    · simp [hx, h]
    · simp [hx]
  have hk : decide (k = k') = false := by simp [Ne.symm h]
  simp only [OverloadState.apply, OverloadState.action, List.find?_cons, hk,
    List.find?_filter, hp]

/-- A HeNB GW forwards an overload message to its HeNBs with the affected MME identities. -/
@[req "REQ-36300-4.6.2-012"]
def gwForwardOverload (henbs : List Nat) (mmes : List Nat) (traffic action : Nat) (start : Bool) :
    List (Nat × List OverloadMsg) :=
  henbs.map fun h =>
    (h, mmes.map fun m => if start then .start ⟨m, traffic⟩ action else .stop ⟨m, traffic⟩)

theorem gwForward_every_henb (henbs mmes : List Nat) (t a : Nat) (b : Bool) :
    (gwForwardOverload henbs mmes t a b).map Prod.fst = henbs := by
  simp [gwForwardOverload, Function.comp_def]

/-- With a GUMMEI list in an overload message, only the accesses to those GUMMEIs are selected
for rejection (stop) or for restored admission. -/
@[req "REQ-36300-19.2.2.12.1-001" "REQ-36300-19.2.2.12.2-001"]
def overloadSelects (gummeiList : List Nat) (gummei : Nat) : Bool :=
  gummeiList.isEmpty || gummeiList.contains gummei

/-- The eNB may also trigger extended access barring on start and stop it on stop. -/
@[req "REQ-36300-19.2.2.12.1-002" "REQ-36300-19.2.2.12.2-002"]
def eabAfter (eab : Bool) (start operatorPolicy : Bool) : Bool :=
  if start then eab || operatorPolicy else false

theorem eab_stopped (eab p : Bool) : eabAfter eab false p = false := rfl

end FiveGLean.TS36300
