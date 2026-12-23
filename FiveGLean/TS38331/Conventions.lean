/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.1.2: general rules of the procedural text
-/

namespace FiveGLean.TS38331.Conventions

open FiveGLean.Spec

/-- Steps run one after the other in the written order. -/
@[req "REQ-38331-5.1.2-003"]
def execute {σ : Type} (steps : List (σ → σ)) (s : σ) : σ := steps.foldl (fun s f => f s) s

theorem execute_append {σ : Type} (a b : List (σ → σ)) (s : σ) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp [execute, List.foldl_append]

inductive Bearer where
  | srb
  | drb
  | mrb
  deriving Repr, DecidableEq

/-- "Radio bearer" covers the three kinds. -/
@[req "REQ-38331-5.1.2-004"]
def radioBearers : List Bearer := [.srb, .drb, .mrb]

theorem every_bearer_is_radio_bearer (b : Bearer) : b ∈ radioBearers := by
  cases b <;> simp [radioBearers]

/-- The response repeats the transaction identifier of the request. -/
@[req "REQ-38331-5.1.2-005"]
def responseTransaction (request : Fin 4) : Fin 4 := request

inductive SetupRelease (α : Type) where
  | setup (value : α)
  | release
  deriving Repr, DecidableEq

/-- `setup` applies the configuration, `release` clears it. -/
@[req "REQ-38331-5.1.2-006" "REQ-38331-5.1.2-007"]
def apply {α : Type} : SetupRelease α → Option α
  | .setup v => some v
  | .release => none

/-- An extended list is the original followed by the additional entries. -/
@[req "REQ-38331-5.1.2-008"]
def combined {α : Type} (original extension : List α) : List α := original ++ extension

theorem combined_length {α : Type} (a b : List α) : (combined a b).length = a.length + b.length :=
  List.length_append

/-! ## Examples -/

#guard execute [(· + 1), (· * 2)] 3 = 8
#guard combined [1, 2] [3] = [1, 2, 3]

end FiveGLean.TS38331.Conventions
