/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# MBS interest and system information, remaining rules

TS 38.331 clauses 5.9.4.2, 5.9.4.3, 5.9.4.5 and the change-of-node rule of
clause 11.2.3.
-/

namespace FiveGLean.TS38331.MbsAndSi

open FiveGLean.Spec

/-- A frequency of interest needs a supported band combination containing
it. -/
@[req "REQ-38331-5.9.4.3-003"]
def capableOf (combinations : List (List Nat)) (band : Nat) : Bool :=
  combinations.any (·.contains band)

structure Interest where
  services : List Nat
  frequency : Nat
  cfr : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

/-- Services sorted by decreasing interest, the frequency, and the common
frequency resource with its subcarrier spacing when acquired from a non-serving
cell. -/
@[req "REQ-38331-5.9.4.5-004" "REQ-38331-5.9.4.5-005" "REQ-38331-5.9.4.5-006"]
def interest (servicesByInterest : List Nat) (frequency : Nat) (cfr : Option (Nat × Nat)) :
    Interest :=
  { services := servicesByInterest, frequency, cfr }

@[req "REQ-38331-5.9.4.2-006"]
def indication (i : Interest) : String × Interest := ("MBSInterestIndication", i)

/-- Candidate cell lists may be left out when no node changes. -/
@[req "REQ-38331-11.2.3-006"]
def mayOmitCandidateCells (changeOfNode : Bool) : Bool := !changeOfNode

/-! ## Examples -/

#guard capableOf [[1, 3], [78]] 3

end FiveGLean.TS38331.MbsAndSi
