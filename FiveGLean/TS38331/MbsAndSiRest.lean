/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# MBS interest and system information, remaining rules

TS 38.331 clauses 5.9.4.2, 5.9.4.3, 5.9.4.5, 5.2.2.2.2, 5.2.2.3.2, and the
change-of-node rule of clause 11.2.3.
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

inductive Boundary where
  | nextModificationPeriod
  | nextEdrxAcquisitionPeriod
  deriving Repr, DecidableEq

/-- From which boundary a system information change is acquired. -/
@[req "REQ-38331-5.2.2.2.2-016" "REQ-38331-5.2.2.2.2-017"]
def acquireFrom (longEdrx modification modificationEdrx : Bool) : Option Boundary :=
  if !longEdrx && modification then some .nextModificationPeriod
  else if longEdrx && modificationEdrx then some .nextEdrxAcquisitionPeriod
  else none

/-- The actions follow the acquisition of the SI message. -/
@[req "REQ-38331-5.2.2.3.2-014"]
def onSiMessage {σ : Type} (actions : σ → σ) (acquired : Bool) (s : σ) : σ :=
  if acquired then actions s else s

/-- Candidate cell lists may be left out when no node changes. -/
@[req "REQ-38331-11.2.3-006"]
def mayOmitCandidateCells (changeOfNode : Bool) : Bool := !changeOfNode

theorem long_edrx_ignores_short_bit (m : Bool) : acquireFrom true m false = none := rfl

/-! ## Examples -/

#guard capableOf [[1, 3], [78]] 3
#guard acquireFrom false true false = some .nextModificationPeriod

end FiveGLean.TS38331.MbsAndSi
