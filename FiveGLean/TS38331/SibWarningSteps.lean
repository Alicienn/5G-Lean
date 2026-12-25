/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.SibReception

/-!
# TS 38.331 clauses 5.2.2.4.8 and 5.2.2.4.9: warning message segments

What the reception of one segment of SIB7 or SIB8 does, stated under the
condition of each step: whether every segment has been received and, for SIB8,
whether the identifiers are already being assembled.
-/

namespace FiveGLean.TS38331.SibRx

open FiveGLean.Spec

/-! ## SIB7 -/

/-- The buffered segments once the received one is added. -/
def sib7Buffer (s : Sib7) (seg : Segment) (now : Nat) : List Segment :=
  (sib7Adopt s seg.warning now).buffer ++ [seg]

/-- With all segments received, the message and the coordinates are assembled
and forwarded with the identifiers and the coding scheme. -/
@[req "REQ-38331-5.2.2.4.8-005" "REQ-38331-5.2.2.4.8-006" "REQ-38331-5.2.2.4.8-007"
  "REQ-38331-5.2.2.4.8-013"]
theorem sib7_complete_forwards (s : Sib7) (seg : Segment) (now : Nat)
    (h : complete (sib7Buffer s seg now) = true) :
    (receiveSib7 s seg now).2 =
      some ⟨seg.warning, assemblePart (·.message) (sib7Buffer s seg now),
        assemblePart (·.coordinates) (sib7Buffer s seg now),
        (sib7Buffer s seg now).findSome? (·.dataCodingScheme)⟩ := by
  unfold sib7Buffer at h ⊢
  simp only [receiveSib7, h, ite_true]
  rfl

/-- With all segments received, reception stops and the current identifiers are
discarded. -/
@[req "REQ-38331-5.2.2.4.8-008" "REQ-38331-5.2.2.4.8-009" "REQ-38331-5.2.2.4.8-016"
  "REQ-38331-5.2.2.4.8-017"]
theorem sib7_complete_stops (s : Sib7) (seg : Segment) (now : Nat)
    (h : complete (sib7Buffer s seg now) = true) :
    (receiveSib7 s seg now).1.receiving = false ∧
      (receiveSib7 s seg now).1.current = none := by
  unfold sib7Buffer at h
  simp only [receiveSib7, h, ite_true]
  exact ⟨rfl, rfl⟩

/-- Otherwise the received segment is stored and reception goes on. -/
@[req "REQ-38331-5.2.2.4.8-010" "REQ-38331-5.2.2.4.8-011" "REQ-38331-5.2.2.4.8-012"]
theorem sib7_incomplete_stores (s : Sib7) (seg : Segment) (now : Nat)
    (h : complete (sib7Buffer s seg now) = false) :
    (receiveSib7 s seg now).1.buffer = sib7Buffer s seg now ∧
      (receiveSib7 s seg now).1.receiving = true := by
  unfold sib7Buffer at h ⊢
  simp only [receiveSib7, h, Bool.false_eq_true, ite_false]
  exact ⟨rfl, rfl⟩

/-! ## SIB8 -/

/-- A segment of a pair that is being assembled is stored: it stays in the
assembly, or is part of the message forwarded when it completes it. -/
@[req "REQ-38331-5.2.2.4.9-004" "REQ-38331-5.2.2.4.9-005"]
theorem sib8_known_pair_stores (s : Sib8) (seg : Segment) (old : List Segment)
    (hw : sib8Whole seg = false) (hs : s.stored seg.warning = some old) :
    (receiveSib8 s seg).1.stored seg.warning = some (old ++ [seg]) ∨
      (receiveSib8 s seg).2 = some (sib7Deliver seg.warning (old ++ [seg])) := by
  simp only [receiveSib8, hw, Bool.false_eq_true, ite_false, hs]
  split
  · exact Or.inr rfl
  · left
    simp [sib8Store, Sib8.stored]

/-- When that segment completes the set, the message and the coordinates are
assembled and forwarded, and everything stored for the pair is deleted. -/
@[req "REQ-38331-5.2.2.4.9-006" "REQ-38331-5.2.2.4.9-007" "REQ-38331-5.2.2.4.9-008"
  "REQ-38331-5.2.2.4.9-009"]
theorem sib8_complete_forwards (s : Sib8) (seg : Segment) (old : List Segment)
    (hw : sib8Whole seg = false) (hs : s.stored seg.warning = some old)
    (hc : complete (old ++ [seg]) = true) :
    (receiveSib8 s seg).2 =
      some ⟨seg.warning, assemblePart (·.message) (old ++ [seg]),
        assemblePart (·.coordinates) (old ++ [seg]),
        (old ++ [seg]).findSome? (·.dataCodingScheme)⟩ ∧
      (receiveSib8 s seg).1.stored seg.warning = none := by
  have hd : (receiveSib8 s seg).2 = some (sib7Deliver seg.warning (old ++ [seg])) := by
    simp [receiveSib8, hw, hs, hc, sib8Finish]
  exact ⟨hd, sib8_delivery_forgets s seg hw _ hd⟩

/-- A segment of another pair starts an assembly that holds it. -/
@[req "REQ-38331-5.2.2.4.9-011" "REQ-38331-5.2.2.4.9-012" "REQ-38331-5.2.2.4.9-013"
  "REQ-38331-5.2.2.4.9-014"]
theorem sib8_new_pair_starts (s : Sib8) (seg : Segment) (hw : sib8Whole seg = false)
    (hs : s.stored seg.warning = none) :
    (receiveSib8 s seg).1.stored seg.warning = some [seg] ∧ (receiveSib8 s seg).2 = none := by
  simp only [receiveSib8, hw, Bool.false_eq_true, ite_false, hs]
  simp [sib8Start, sib8Store, Sib8.stored]

end FiveGLean.TS38331.SibRx
