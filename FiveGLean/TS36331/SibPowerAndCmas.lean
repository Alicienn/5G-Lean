/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.2.2.10 and 5.2.2.19: SIB3 power limits and SIB12 warnings

The power limit applied from SIB3 and the assembly of a CMAS warning from its
segments.
-/

namespace FiveGLean.TS36331.SibPowerAndCmas

structure Band where
  /-- The additional spectrum emission values with their `additionalPmax`. -/
  emissions : List (Nat × Option Int)
  pmax : Int
  deriving Repr, DecidableEq

/-- The first emission value the UE supports, and the limit that goes with
it. -/
@[req "REQ-36331-5.2.2.10-003" "REQ-36331-5.2.2.10-004" "REQ-36331-5.2.2.10-005"
  "REQ-36331-5.2.2.10-006"]
def limit (supported : Nat → Bool) (b : Band) : Option Nat × Int :=
  match b.emissions.find? (fun e => supported e.1) with
  | some (v, extra) => (some v, extra.getD b.pmax)
  | none => (none, b.pmax)

@[req "REQ-36331-5.2.2.10-007" "REQ-36331-5.2.2.10-009" "REQ-36331-5.2.2.10-010"
  "REQ-36331-5.2.2.10-011"]
theorem limit_fallback (supported : Nat → Bool) (b : Band)
    (h : ∀ e ∈ b.emissions, supported e.1 = false) : limit supported b = (none, b.pmax) := by
  have : b.emissions.find? (fun e => supported e.1) = none := by
    rw [List.find?_eq_none]
    intro e he
    simp [h e he]
  simp [limit, this]

/-- The SIB applies the band information, and redistribution in idle. -/
@[req "REQ-36331-5.2.2.10-001" "REQ-36331-5.2.2.10-002" "REQ-36331-5.2.2.10-008"
  "REQ-36331-5.2.2.10-012"]
def redistribution (idle servingInfo capable : Bool) : Bool := idle && servingInfo && capable

/-! ## CMAS segments -/

structure Key where
  messageId : Nat
  serial : Nat
  deriving Repr, DecidableEq

structure Assembly where
  key : Key
  segments : List (Nat × List UInt8)
  area : List (Nat × List UInt8)
  deriving Repr, DecidableEq

/-- A segment of a key being assembled is added, another key starts an
assembly. -/
@[req "REQ-36331-5.2.2.19-011" "REQ-36331-5.2.2.19-012" "REQ-36331-5.2.2.19-013"
  "REQ-36331-5.2.2.19-014"]
def receive (l : List Assembly) (k : Key) (seg : Nat × List UInt8) (area : List UInt8) :
    List Assembly :=
  if l.any (·.key = k) then
    l.map fun a => if a.key = k then
      { a with segments := a.segments ++ [seg], area := a.area ++ [(seg.1, area)] } else a
  else l ++ [⟨k, [seg], [(seg.1, area)]⟩]

@[req "REQ-36331-5.2.2.19-005" "REQ-36331-5.2.2.19-015" "REQ-36331-5.2.2.19-016"]
theorem receive_keeps_keys (l : List Assembly) (k : Key) (s : Nat × List UInt8)
    (ar : List UInt8) : k ∈ (receive l k s ar).map (·.key) := by
  unfold receive
  split
  · next h =>
    obtain ⟨a, ha, hk⟩ := List.any_eq_true.mp h
    have hk' : a.key = k := by simpa using hk
    refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
    simp [hk']
  · simp

/-- A complete message is assembled in segment order. -/
@[req "REQ-36331-5.2.2.19-001" "REQ-36331-5.2.2.19-003" "REQ-36331-5.2.2.19-006"
  "REQ-36331-5.2.2.19-007"]
def assemble (segments : List (Nat × List UInt8)) : List UInt8 :=
  (segments.mergeSort fun a b => a.1 ≤ b.1).flatMap (·.2)

/-- Reception continues while segments are missing. -/
@[req "REQ-36331-5.2.2.19-010"]
def continues (complete : Bool) : Bool := !complete

end FiveGLean.TS36331.SibPowerAndCmas
