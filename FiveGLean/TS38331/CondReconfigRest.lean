/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.3.5.13.4 and 5.3.5.13.8: the measurement configuration a
condition refers to, and the execution of a subsequent conditional PSCell
addition or change
-/

namespace FiveGLean.TS38331.CondReconfigRest

open FiveGLean.Spec

inductive Group where
  | mcg
  | scg
  deriving Repr, DecidableEq

inductive Condition where
  | scg
  | pscell
  /-- `condExecutionCond`, configured on the SCG side or not. -/
  | plain (viaScgSide : Bool)
  deriving Repr, DecidableEq

/-- The measurement configuration a condition's `measId` belongs to. -/
@[req "REQ-38331-5.3.5.13.4-011" "REQ-38331-5.3.5.13.4-012" "REQ-38331-5.3.5.13.4-013"
  "REQ-38331-5.3.5.13.4-014"]
def measConfig : Condition → Group
  | .scg => .scg
  | .pscell => .mcg
  | .plain viaScgSide => if viaScgSide then .scg else .mcg

/-- The condition events the criterion distinguishes. -/
inductive Event where
  | t1
  | distance
  | measurement
  deriving Repr, DecidableEq

/-- Without `nesEvent`, T1 needs its entry condition and the distance and
measurement events need it during the time to trigger. With `nesEvent`, the NES
mode indication of lower layers and the entry condition during the time to
trigger are both needed. -/
@[req "REQ-38331-5.3.5.13.4-016"]
def fulfilled (e : Event) (nesConfigured nesIndicated entryConditionMet metForTimeToTrigger : Bool) :
    Bool :=
  if nesConfigured then nesIndicated && metForTimeToTrigger
  else
    match e with
    | .t1 => entryConditionMet
    | .distance | .measurement => metForTimeToTrigger

#guard !fulfilled .measurement true false true true
#guard fulfilled .measurement true true false true

structure Execution where
  applied : Nat
  releasedBearers : List Nat
  releasedChannels : List Nat
  deriving Repr, DecidableEq

/-- Apply the stored reconfiguration, then release each current bearer, with
its logical channels, that is not part of the candidate configuration, or of
the reference configuration when the candidate is not complete. `current`
gives each radio bearer with the identity of an associated logical channel. -/
@[req "REQ-38331-5.3.5.13.8-097"]
def execute (stored : Nat) (complete : Bool) (current : List (Nat × Nat))
    (candidate reference : List Nat) : Execution :=
  let kept := if complete then candidate else candidate ++ reference
  let gone := current.filter (fun b => !kept.contains b.1)
  { applied := stored, releasedBearers := (gone.map (·.1)).eraseDups,
    releasedChannels := gone.map (·.2) }

theorem kept_bearers_keep_channels (s : Nat) (c : Bool) (cur : List (Nat × Nat))
    (cand ref : List Nat) :
    ∀ n ∈ (execute s c cur cand ref).releasedChannels, ∃ b ∈ cur, b.2 = n ∧ b.1 ∉ cand := by
  intro n hn
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
  obtain ⟨hc, hk⟩ := List.mem_filter.mp hb
  refine ⟨b, hc, rfl, fun h => ?_⟩
  cases c <;> simp [h] at hk

/-! ## Examples -/

#guard (execute 7 true [(1, 4), (2, 5)] [2] [1]).releasedBearers = [1]
#guard (execute 7 true [(1, 4), (2, 5)] [2] [1]).releasedChannels = [4]
#guard (execute 7 false [(1, 4), (2, 5)] [2] [1]).releasedBearers = []

end FiveGLean.TS38331.CondReconfigRest
