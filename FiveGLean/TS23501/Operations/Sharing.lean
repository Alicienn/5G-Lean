/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Interworking.Epc

/-!
# TS 23.501: network sharing (clause 5.18)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-- A core network operator: a PLMN, or an SNPN with its NID. -/
structure Operator where
  plmn : Nat
  nid : Option Nat := none
  deriving DecidableEq, Repr

/-- A shared RAN serves several participating operators, possibly through the
indirect network sharing of a hosting operator; each may use several PLMN
IDs or PLMN-NID pairs. -/
@[req "REQ-23501-5.18.1-001" "REQ-23501-5.18.1-002" "REQ-23501-5.18.1-003"
  "REQ-23501-5.18.1-004"]
structure SharedRan where
  indirect : Bool
  operators : List (Nat × List Operator)
  deriving Repr

def SharedRan.broadcast (r : SharedRan) : List Operator := r.operators.flatMap (·.2)

/-- Each cell broadcasts the available operators, the same in all cells of a
Tracking Area. -/
@[req "REQ-23501-5.18.2-001" "REQ-23501-5.18.2-002" "REQ-23501-5.18.3-002"]
def sameInTrackingArea (cells : List (List Operator)) : Bool :=
  match cells with
  | [] => true
  | c :: cs => cs.all (· == c)

theorem sameInTrackingArea_eq (c cs d) (h : sameInTrackingArea (c :: cs) = true) (hd : d ∈ cs) :
    d = c := by
  simp only [sameInTrackingArea, List.all_eq_true, beq_iff_eq] at h
  exact h d hd

/-- What the AMF may consider to order equivalent networks. -/
structure Priority where
  home : Option Operator
  serving : Operator
  preferredTarget : Option Operator
  deriving DecidableEq, Repr

/-- Equivalent lists keep PLMNs and SNPNs apart: an SNPN registration gets no
PLMN list and the converse. -/
@[req "REQ-23501-5.18.2-003" "REQ-23501-5.18.2-004" "REQ-23501-5.18.2-005"
  "REQ-23501-5.18.2-006"]
def equivalentList (serving : Operator) (candidates : List Operator) : List Operator :=
  candidates.filter fun c => c.nid.isSome == serving.nid.isSome

theorem equivalentList_same_kind (s cs c) (h : c ∈ equivalentList s cs) :
    c.nid.isSome = s.nid.isSome := by
  simp only [equivalentList, List.mem_filter, beq_iff_eq] at h
  exact h.2

/-- Initial registration selects a broadcast operator for which the UE has a
subscription; NG-RAN is told and tells the core; network selection may later
reselect. -/
@[req "REQ-23501-5.18.3-001" "REQ-23501-5.18.3-003" "REQ-23501-5.18.3-004"
  "REQ-23501-5.18.3-005"]
def selectOperator (broadcast subscribed : List Operator) : Option Operator :=
  broadcast.find? subscribed.contains

theorem selectOperator_sound (b s o) (h : selectOperator b s = some o) : o ∈ b ∧ o ∈ s :=
  ⟨List.mem_of_find?_eq_some h, List.contains_iff_mem.mp (List.find?_some h)⟩

@[req "REQ-23501-5.18.3-006"]
def reselect (current : Operator) (other : Option Operator) : Operator := other.getD current

/-- The network keeps the UE on its operator while available; else NG-RAN picks
from the prioritised list, and the selected ID goes to the target AMF. -/
@[req "REQ-23501-5.18.4-001" "REQ-23501-5.18.4-002" "REQ-23501-5.18.4-003"
  "REQ-23501-5.18.4-004"]
def targetOperator (selected : Operator) (broadcast prioritised : List Operator) :
    Option Operator :=
  if broadcast.contains selected then some selected
  else prioritised.find? broadcast.contains

theorem targetOperator_keeps (s b p) (h : s ∈ b) : targetOperator s b p = some s := by
  simp [targetOperator, h]

@[req "REQ-23501-5.18.4-005"]
def forwardToTarget (selected : Operator) : Operator := selected

/-- Slicing in indirect sharing: the UE's HPLMN chosen means home handling, any
other participating operator means the roaming case. -/
@[req "REQ-23501-5.18.5-001" "REQ-23501-5.18.5-002" "REQ-23501-5.18.5-003"]
def slicingMode (selected hplmn : Nat) (ehplmns : List Nat) : String :=
  if selected == hplmn || ehplmns.contains selected then "home" else "roaming"

end FiveGLean.TS23501.Operations
