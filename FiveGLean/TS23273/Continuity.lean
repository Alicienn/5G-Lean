/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.273 clause 6.19: continuity of location services between 5GS and EPS

The transfer of MT-LR and deferred MT-LR requests between the 5GC and EPC GMLCs, the mapping
of the location QoS and the event reports in the other system.

Main property: `mapped_at_least_as_strict` (the QoS mapped for EPS, the most stringent of
the 5GS values, is at least as strict as each of them).
-/

namespace FiveGLean.TS23273.Continuity

open FiveGLean.Spec

/-! ## Location QoS mapping (6.19.2.1) -/

/-- A location QoS: accuracy in metres and response time in seconds, smaller is stricter. -/
structure Qos where
  accuracy : Nat
  responseTime : Nat
  deriving DecidableEq, Repr

/-- The mapped location QoS of EPS: the most stringent values of the 5GS ones, with the best
effort class since EPS has no multiple QoS class. -/
structure EpsQos where
  qos : Qos
  bestEffort : Bool := true
  deriving DecidableEq, Repr

/-- Choose the most stringent value of each parameter. -/
def mostStringent (a b : Qos) : Qos :=
  { accuracy := min a.accuracy b.accuracy, responseTime := min a.responseTime b.responseTime }

/-- Map the location QoS set of 5GS (a primary value and the others) to EPS. -/
@[req "REQ-23273-6.19.2.1-001"]
def mapToEps (primary : Qos) (others : List Qos) : EpsQos :=
  { qos := others.foldl mostStringent primary }

private theorem foldl_le (l : List Qos) (a : Qos) :
    (l.foldl mostStringent a).accuracy ≤ a.accuracy ∧
      (l.foldl mostStringent a).responseTime ≤ a.responseTime ∧
      ∀ b ∈ l, (l.foldl mostStringent a).accuracy ≤ b.accuracy ∧
        (l.foldl mostStringent a).responseTime ≤ b.responseTime := by
  induction l generalizing a with
  | nil => simp
  | cons x rest ih =>
    have h := ih (mostStringent a x)
    simp only [List.foldl_cons]
    refine ⟨Nat.le_trans h.1 (Nat.min_le_left ..),
      Nat.le_trans h.2.1 (Nat.min_le_left ..), fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨Nat.le_trans h.1 (Nat.min_le_right ..),
        Nat.le_trans h.2.1 (Nat.min_le_right ..)⟩
    · exact h.2.2 b hb

/-- The mapped QoS is at least as strict as every value of the 5GS set, and is best effort. -/
@[req "REQ-23273-6.19.2.1-001"]
theorem mapped_at_least_as_strict (p : Qos) (l : List Qos) (b : Qos) (hb : b ∈ p :: l) :
    (mapToEps p l).qos.accuracy ≤ b.accuracy ∧
      (mapToEps p l).qos.responseTime ≤ b.responseTime ∧ (mapToEps p l).bestEffort = true := by
  have h := foldl_le l p
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨h.1, h.2.1, rfl⟩
  · exact ⟨(h.2.2 b hb).1, (h.2.2 b hb).2, rfl⟩

/-! ## Transfer of an MT-LR (6.19.1) -/

/-- The result candidates of the EPC GMLC when the request moved: those of the LMF and of the
EPS side. -/
@[req "REQ-23273-6.19.1.1-001" "REQ-23273-6.19.1.1-002" "REQ-23273-6.19.1.1-003"]
def candidates (current : Option (Int × Int)) (fromLmf : Option (Int × Int))
    (eps : Option (Int × Int)) : List (Int × Int) :=
  current.toList ++ fromLmf.toList ++ eps.toList

/-- A result of the LMF, even below the requested QoS, is one of the candidates. -/
@[req "REQ-23273-6.19.1.1-001"]
theorem lmf_result_kept (c f e : Option (Int × Int)) (x : Int × Int) (h : f = some x) :
    x ∈ candidates c f e := by
  simp [candidates, h]

/-- The GMLC of the target system reconstructs the request, for instance converting the area
of an area event, and forwards it to the target MME or AMF. -/
@[req "REQ-23273-6.19.1.1-004" "REQ-23273-6.19.1.2-001"]
def reconstruct (areaEvent : Bool) (convert : List Nat → List Nat) (area : List Nat)
    (targetNode : String) : String × List Nat :=
  (targetNode, if areaEvent then convert area else area)

/-! ## Deferred MT-LR continuity (6.19.2) -/

/-- Where the UE reports an event. -/
inductive System where
  | fiveGs | eps
  deriving DecidableEq, Repr

/-- The deferred context a UE keeps across the move, with the EPS reference number, the
HGMLC address and, if the QoS was multiple, the mapped value. -/
@[req "REQ-23273-6.19.2.1-002"]
structure DeferredContext where
  epsLdr : Nat
  hgmlc : String
  multipleQos : Bool
  mappedQos : Option Qos := none
  deriving Repr

/-- What the UE sends for an event detected in the system it is now in. In EPS an MO-LR invoke
to the MME, with the reference and address, and the mapped QoS if the 5GS one was multiple;
in 5GS an event report to the LMF through the AMF. -/
structure Report where
  to : String
  epsLdr : Nat
  hgmlc : String
  qos : Option Qos := none
  deriving Repr

/-- The report of an event, by system. -/
@[req "REQ-23273-6.19.2.1-003" "REQ-23273-6.19.2.1-004" "REQ-23273-6.19.2.2-001"]
def reportEvent (s : System) (c : DeferredContext) : Report :=
  match s with
  | .eps =>
    { to := "MME", epsLdr := c.epsLdr, hgmlc := c.hgmlc,
      qos := if c.multipleQos then c.mappedQos else none }
  | .fiveGs => { to := "LMF", epsLdr := c.epsLdr, hgmlc := c.hgmlc }

/-- Every report, in either system, carries the reference and the HGMLC address. -/
theorem report_identified (s : System) (c : DeferredContext) :
    (reportEvent s c).epsLdr = c.epsLdr ∧ (reportEvent s c).hgmlc = c.hgmlc := by
  cases s <;> exact ⟨rfl, rfl⟩

end FiveGLean.TS23273.Continuity
