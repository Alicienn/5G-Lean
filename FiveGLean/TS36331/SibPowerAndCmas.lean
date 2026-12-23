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
  aerialEmissions : List (Nat × Option Int) := []
  deriving Repr, DecidableEq

/-- The power limit of SIB3 in `RRC_IDLE` or with T311 running (`applies`): with
the band information present and a UE capable of `multiNS-Pmax`, the first
supported emission value and its own limit, else `p-Max`. -/
@[req "REQ-36331-5.2.2.10-003" "REQ-36331-5.2.2.10-004" "REQ-36331-5.2.2.10-005"
  "REQ-36331-5.2.2.10-006"]
def limit (applies aerial multiNsPmax : Bool) (supported : Nat → Bool) (b : Band) :
    Option (Option Nat × Int) :=
  if !applies then none
  else
    match (if multiNsPmax then
        (if aerial then b.aerialEmissions else b.emissions).find? (fun e => supported e.1)
      else none) with
    | some (v, extra) => some (some v, extra.getD b.pmax)
    | none => some (none, b.pmax)

/-- The SIB applies the band information, and redistribution in idle. -/
@[req "REQ-36331-5.2.2.10-002"]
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

/-- A complete message is assembled in segment order. -/
@[req "REQ-36331-5.2.2.19-006" "REQ-36331-5.2.2.19-007"]
def assemble (segments : List (Nat × List UInt8)) : List UInt8 :=
  (segments.mergeSort fun a b => a.1 ≤ b.1).flatMap (·.2)

end FiveGLean.TS36331.SibPowerAndCmas
