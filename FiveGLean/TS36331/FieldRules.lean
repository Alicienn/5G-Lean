/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 6.3.2: rules stated in field descriptions

Two rules recur in the field descriptions of the radio resource configuration:
a field signalled with a version suffix replaces the field without suffix, and
a dependent field is released with the configuration it belongs to. A field
value is an abstract number. Also the DRX cycle constraint.

Not modelled: the other field descriptions of chapter 6.
-/

namespace FiveGLean.TS36331.FieldRules

/-- The value in use when a field exists with and without version suffix: the
suffixed one is used whenever it is signalled. -/
def effective {α : Type} (base : α) (ext : Option α) : α := ext.getD base

/-- The DRX fields: retransmission timer, long cycle start offset, on duration
timer and short cycle. -/
@[req "REQ-36331-6.3.2-053" "REQ-36331-6.3.2-060" "REQ-36331-6.3.2-063"
  "REQ-36331-6.3.2-065"]
def drxField (base : Nat) (ext : Option Nat) : Nat := effective base ext

/-- The paging parameter `nB` and the RLC polling thresholds. -/
@[req "REQ-36331-6.3.2-140" "REQ-36331-6.3.2-173" "REQ-36331-6.3.2-174"]
def pagingOrPollField (base : Nat) (ext : Option Nat) : Nat := effective base ext

/-- The DRB add and release lists. -/
@[req "REQ-36331-6.3.2-153" "REQ-36331-6.3.2-154" "REQ-36331-6.3.2-155"]
def drbList (base : List Nat) (ext : Option (List Nat)) : List Nat := effective base ext

/-- The logical channel and signalling radio bearer identities. -/
@[req "REQ-36331-6.3.2-157" "REQ-36331-6.3.2-158" "REQ-36331-6.3.2-165"]
def identity (base : Nat) (ext : Option Nat) : Nat := effective base ext

theorem effective_ext {α : Type} (b e : α) : effective b (some e) = e := rfl

theorem effective_base {α : Type} (b : α) : effective b none = b := rfl

/-- A dependent configuration goes away with its parent. -/
def releaseWith {α β : Type} (parent : Option α) (child : Option β) : Option β :=
  if parent.isNone then none else child

/-- `extendedPHR` and `extendedPHR2` are released with `phr-Config`. -/
@[req "REQ-36331-6.3.2-056" "REQ-36331-6.3.2-058"]
def extendedPhr (phrConfig : Option Nat) (extended : Option Bool) : Option Bool :=
  releaseWith phrConfig extended

/-- `csi-ConfigIndex` is released with `csi-SubframePatternConfig`, and
`srs-AntennaPort` with `SoundingRS-UL-ConfigDedicated`. -/
@[req "REQ-36331-6.3.2-020" "REQ-36331-6.3.2-185"]
def dependentIndex (parent : Option Nat) (index : Option Nat) : Option Nat :=
  releaseWith parent index

theorem releaseWith_none {α β : Type} (c : Option β) :
    releaseWith (none : Option α) c = none := rfl

/-- The long DRX cycle is a multiple of the short one, when there is one. -/
@[req "REQ-36331-6.3.2-059"]
def drxCyclesValid (long : Nat) (short : Option Nat) : Bool :=
  match short with
  | some s => long % s == 0
  | none => true

example : drxCyclesValid 320 (some 80) = true := by decide
example : drxCyclesValid 320 (some 64) = true := by decide
example : drxCyclesValid 100 (some 64) = false := by decide

end FiveGLean.TS36331.FieldRules
