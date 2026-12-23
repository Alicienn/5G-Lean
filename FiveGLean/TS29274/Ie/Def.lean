/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Ie.Layout
import FiveGLean.TS29274.Ie.Tlv

/-!
# Value layouts of TS 29.274 information elements

Clause 8 IE values are octet fields, some present only when a flag says so.
The layout engine and its round-trip proof are shared with the TS 29.244
model; this module binds a layout to a GTPv2-C IE type.
-/

namespace FiveGLean.TS29274

open FiveGLean.Core FiveGLean.Spec
export FiveGLean.TS29244.Ie (Val Env Field Slot Layout wfFrom encodeVals decodeFrom numAt bitAt
  flags uint octets sized counted tailOctets Slot.when Slot.ifBit)

/-- A clause 8 IE: its type, value layout and value constraint. -/
structure IeDef where
  type : Nat
  layout : Layout
  /-- Constraint stated by the IE clause; reserved values make it false. -/
  valid : Env → Bool := fun _ => true

/-- Well-formed values: they match the layout, satisfy the constraint and fit
the 2-octet length. -/
def IeDef.wf (d : IeDef) (vs : Env) : Bool :=
  wfFrom [] d.layout vs && d.valid vs && decide ((encodeVals d.layout vs).length < 65536)

/-- The IE carrying a value. -/
def IeDef.encode (d : IeDef) (vs : Env) (inst : Nat := 0) : Ie :=
  { type := d.type, inst, content := encodeVals d.layout vs }

/-- The value of a received IE; unknown trailing octets are ignored. -/
@[req "REQ-29274-8.1-004" "REQ-29274-7.7.7-004"]
def IeDef.decode (d : IeDef) (ie : Ie) : Option Env :=
  if ie.type ≠ d.type then none
  else
    match decodeFrom [] d.layout ie.content with
    | none => none
    | some (vs, _) => if d.valid vs then some vs else none

theorem IeDef.decode_encode (d : IeDef) (vs : Env) (inst : Nat) (h : d.wf vs = true) :
    d.decode (d.encode vs inst) = some vs := by
  simp only [IeDef.wf, Bool.and_eq_true] at h
  have := FiveGLean.TS29244.Ie.decodeFrom_encode d.layout [] vs [] h.1.1 (.inl rfl)
  simp only [List.append_nil] at this
  simp [IeDef.decode, IeDef.encode, this, h.1.2]

/-- A receiver ignores octets appended to an extendable IE by a later release. -/
theorem IeDef.decode_ignores_unknown_octets (d : IeDef) (vs : Env) (inst : Nat)
    (extra : List UInt8) (h : d.wf vs = true)
    (hr : d.layout.all (fun s => s.field != .rest) = true) :
    d.decode { d.encode vs inst with content := (d.encode vs inst).content ++ extra } = some vs := by
  simp only [IeDef.wf, Bool.and_eq_true] at h
  have := FiveGLean.TS29244.Ie.decodeFrom_encode d.layout [] vs extra h.1.1 (.inr hr)
  simp [IeDef.decode, IeDef.encode, this, h.1.2]

end FiveGLean.TS29274
