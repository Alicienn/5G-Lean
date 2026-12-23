/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.8.9.10.4: a PC5 radio link failure reported by a
UE-to-UE relay
-/

namespace FiveGLean.TS38331.RelaySelection

open FiveGLean.Spec

structure Connection where
  /-- The peer Remote UE of the end-to-end connection. -/
  peer : Nat
  relay : Nat
  deriving Repr, DecidableEq

structure FailureOutcome where
  indicatedToUpperLayers : Nat
  failed : List Connection
  deriving Repr, DecidableEq

/-- A U2U Remote UE told by the relay of a PC5 radio link failure on the other
hop loses the end-to-end connections to that peer over that relay. -/
@[req "REQ-38331-5.8.9.10.4-009" "REQ-38331-5.8.9.10.4-010" "REQ-38331-5.8.9.10.4-011"]
def relayedFailure (pc5RlfIndicated : Bool) (relay peer : Nat) (connections : List Connection) :
    Option FailureOutcome :=
  if pc5RlfIndicated then
    some { indicatedToUpperLayers := peer,
           failed := connections.filter fun c => c.relay == relay && c.peer == peer }
  else none

theorem other_relays_unaffected (relay peer : Nat) (cs : List Connection) (o : FailureOutcome)
    (h : relayedFailure true relay peer cs = some o) : ∀ c ∈ o.failed, c.relay = relay := by
  simp only [relayedFailure, ite_true, Option.some.injEq] at h
  subst h
  intro c hc
  simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hc
  exact hc.2.1

/-! ## Examples -/

#guard (relayedFailure true 1 7 [⟨7, 1⟩, ⟨7, 2⟩]).map (·.failed) = some [⟨7, 1⟩]

end FiveGLean.TS38331.RelaySelection
