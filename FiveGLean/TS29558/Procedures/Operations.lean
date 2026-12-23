/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29558.Procedures.Core

/-!
# TS 29.558: custom operations without a resource

Most services of clauses 5.7 to 5.16 and 6.5 to 6.6 are custom operations: a `POST` that the
server answers with a success status, with an application result or without content, after the
usual screening. The server keeps what the operation hands to it, so that a later operation can
use it.
-/

namespace FiveGLean.TS29558.Procs

open FiveGLean.TS29558
open FiveGLean.TS29122.Procs (Store)

/-- A custom operation that stores `value` under `key` and answers `reply`. -/
def record {α : Type} (i : Incoming) (s : Store α) (key : String) (value : α) (reply : Reply) :
    Store α × Reply :=
  serve i s fun s => (s.put key value, reply)

/-- A screened-out operation records nothing. -/
theorem record_screened {α : Type} (i : Incoming) (s : Store α) (k : String) (v : α)
    (ok a : Reply) (h : i.screen = some a) : record i s k v ok = (s, a) :=
  serve_screened i s _ a h

/-- An accepted operation records the value and answers the success reply. -/
theorem record_accepted {α : Type} (s : Store α) (k : String) (v : α) (ok : Reply) :
    (record {} s k v ok).1.get k = some v ∧ (record {} s k v ok).2 = ok := by
  have h : record {} s k v ok = (s.put k v, ok) := rfl
  rw [h]
  exact ⟨Store.get_put s k v, rfl⟩

end FiveGLean.TS29558.Procs
