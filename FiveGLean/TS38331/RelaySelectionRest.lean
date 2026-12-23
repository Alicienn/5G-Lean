/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.8.15.3, 5.8.9.10.4 and 5.8.9.2.3: relay (re)selection,
a relayed PC5 radio link failure and the sidelink capability enquiry
-/

namespace FiveGLean.TS38331.RelaySelection

open FiveGLean.Spec

structure Candidate where
  id : Nat
  /-- Filtered SD-RSRP. -/
  level : Int
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.15.3-003"]
def meetsAsCriteria (threshold hysteresis : Int) (c : Candidate) : Bool :=
  threshold + hysteresis < c.level

/-- The relays that may be selected; the choice among them is left to the
implementation, and an empty list means none is selected. -/
@[req "REQ-38331-5.8.15.3-004" "REQ-38331-5.8.15.3-005"]
def selectable (threshold hysteresis : Int) (suitable : Candidate → Bool)
    (candidates : List Candidate) : List Candidate :=
  candidates.filter fun c => meetsAsCriteria threshold hysteresis c && suitable c

theorem weak_relay_not_selectable (t h : Int) (s : Candidate → Bool) (cs : List Candidate)
    (c : Candidate) (w : c.level ≤ t + h) : c ∉ selectable t h s cs := by
  intro m
  have := (List.mem_filter.mp m).2
  simp only [meetsAsCriteria, Bool.and_eq_true, decide_eq_true_eq] at this
  omega

structure Connection where
  /-- The peer Remote UE of the end-to-end connection. -/
  peer : Nat
  relay : Nat
  deriving Repr, DecidableEq

structure FailureOutcome where
  indicatedToUpperLayers : Nat
  failed : List Connection
  deriving Repr, DecidableEq

/-- A failure reported by a UE-to-UE relay ends the end-to-end connections over
that hop. -/
@[req "REQ-38331-5.8.9.10.4-009" "REQ-38331-5.8.9.10.4-010" "REQ-38331-5.8.9.10.4-011"]
def relayedFailure (relay peer : Nat) (connections : List Connection) : FailureOutcome :=
  { indicatedToUpperLayers := peer,
    failed := connections.filter fun c => c.relay == relay && c.peer == peer }

structure Enquiry where
  bands : List Nat
  deriving Repr, DecidableEq

/-- The band filter is part of the enquiry, which is then submitted. -/
@[req "REQ-38331-5.8.9.2.3-003" "REQ-38331-5.8.9.2.3-004"]
def enquiry (bands : List Nat) : Enquiry := { bands }

/-! ## Examples -/

#guard (selectable 0 3 (fun _ => true) [⟨1, 2⟩, ⟨2, 9⟩]).map (·.id) = [2]

end FiveGLean.TS38331.RelaySelection
