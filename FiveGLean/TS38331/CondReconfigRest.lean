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

/-- T1 needs its entry condition; the distance and measurement events need it
during the time to trigger. -/
@[req "REQ-38331-5.3.5.13.4-016"]
def fulfilled (e : Event) (entryConditionMet metForTimeToTrigger : Bool) : Bool :=
  match e with
  | .t1 => entryConditionMet
  | .distance | .measurement => metForTimeToTrigger

structure Execution where
  applied : Nat
  releasedBearers : List Nat
  deriving Repr, DecidableEq

/-- Bearers absent from the subsequent candidate configuration are
released. -/
@[req "REQ-38331-5.3.5.13.8-096" "REQ-38331-5.3.5.13.8-097"]
def execute (stored : Nat) (complete : Bool) (current candidate reference : List Nat) :
    Execution :=
  let kept := if complete then candidate else candidate ++ reference
  { applied := stored, releasedBearers := current.filter (!kept.contains ·) }

theorem kept_bearers_not_released (s : Nat) (c : Bool) (cur cand ref : List Nat) :
    ∀ b ∈ cand, b ∉ (execute s c cur cand ref).releasedBearers := by
  intro b hb h
  cases c <;> simp [execute, List.mem_filter, hb] at h

/-! ## Examples -/

#guard (execute 7 true [1, 2] [2] [1]).releasedBearers = [1]
#guard (execute 7 false [1, 2] [2] [1]).releasedBearers = []

end FiveGLean.TS38331.CondReconfigRest
