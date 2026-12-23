/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# Signalling transport over SCTP (TS 36.300 clauses 15.8.1, 15.9.1, 19.2.0 and 20.2.0)

S1-MME, X2-C, M2 and M3 use the same arrangement: one SCTP association per interface instance,
one stream pair for the common procedures, few pairs for the dedicated ones and context
identifiers that tell apart the signalling bearers that share them.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-- One SCTP association of an interface instance, with its stream pairs. -/
structure SignallingLink where
  interfaceInstance : Nat
  commonPair : Nat := 0
  dedicatedPairs : Nat
  deriving DecidableEq, Repr

/-- A single association per interface instance with one stream pair for the common procedures
and, for the dedicated or service associated ones, only a few pairs. -/
@[req "REQ-36300-19.2.0-001" "REQ-36300-20.2.0-001" "REQ-36300-15.8.1-001"
  "REQ-36300-15.9.1-001"]
def signallingLink (instanceId : Nat) (dedicatedWanted : Nat) : SignallingLink :=
  { interfaceInstance := instanceId, dedicatedPairs := min dedicatedWanted 8 }

@[req "REQ-36300-19.2.0-002" "REQ-36300-20.2.0-002" "REQ-36300-15.8.1-002"
  "REQ-36300-15.9.1-002"]
def streamOf (l : SignallingLink) (contextId : Nat) : Nat :=
  if l.dedicatedPairs = 0 then l.commonPair else 1 + contextId % l.dedicatedPairs

theorem few_streams (i w c : Nat) : streamOf (signallingLink i w) c ≤ 8 := by
  unfold streamOf signallingLink
  split
  · exact Nat.zero_le 8
  · rename_i h
    dsimp at h ⊢
    have := Nat.mod_lt c (Nat.pos_of_ne_zero h)
    omega

/-- A UE or service specific signalling transport bearer is named by the pair of context
identifiers each node assigned. -/
structure ContextPair where
  initiatorId : Nat
  responderId : Nat
  deriving DecidableEq, Repr

/-- The pair of identifiers assigned by both nodes distinguishes the bearers. -/
@[req "REQ-36300-19.2.0-003" "REQ-36300-20.2.0-003" "REQ-36300-15.9.1-003"]
def findContext (table : List ContextPair) (initiatorId responderId : Nat) : Option ContextPair :=
  table.find? fun p => p.initiatorId = initiatorId && p.responderId = responderId

theorem found_context_matches (t : List ContextPair) (a b : Nat) (p : ContextPair)
    (h : findContext t a b = some p) : p = ⟨a, b⟩ := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  cases p
  simp_all

end FiveGLean.TS36300
