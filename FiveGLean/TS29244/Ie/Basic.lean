/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Ie.Layout

/-!
# Common shapes of clause 8.2 information elements

Flag bitmaps, fixed-width integers and OctetStrings, and the accessors and
presence lemmas shared by the IE catalogue.
-/

namespace FiveGLean.TS29244.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29244

/-- OctetString value of field `i`, empty when absent. -/
def bytesAt (env : Env) (i : Nat) : List UInt8 :=
  match env[i]? with
  | some (some (.bytes b)) => b
  | _ => []

/-- Counted list value of field `i`, empty when absent. -/
def itemsAt (env : Env) (i : Nat) : List (List UInt8) :=
  match env[i]? with
  | some (some (.items l)) => l
  | _ => []

/-- A field carried by a well-formed value exactly when its condition holds. -/
theorem IeDef.present (d : IeDef) {vs : Env} (h : d.wf vs = true) (i : Nat) {s : Slot}
    {v : Option Val} (hs : d.layout[i]? = some s) (hv : vs[i]? = some v) :
    v.isSome = s.present (vs.take i) := by
  simp only [IeDef.wf, Bool.and_eq_true] at h
  simpa using wfFrom_isSome d.layout [] vs h.1.1 i s v hs hv

/-- The value constraint of a well-formed value holds. -/
theorem IeDef.valid_of_wf (d : IeDef) {vs : Env} (h : d.wf vs = true) : d.valid vs = true := by
  simp only [IeDef.wf, Bool.and_eq_true] at h
  exact h.1.2

@[simp] theorem numAt_take (vs : Env) {i n : Nat} (h : i < n) : numAt (vs.take n) i = numAt vs i := by
  simp [numAt, h]

@[simp] theorem bitAt_take (vs : Env) {i n : Nat} (b : Nat) (h : i < n) :
    bitAt (vs.take n) i b = bitAt vs i b := by
  simp [bitAt, numAt_take vs h]

/-! ## Flag bitmaps

Bitmap IEs grow octet by octet across releases, so their value is the whole
OctetString: an absent octet reads as all zeros and undefined bits are never
evaluated. -/

/-- Position of a flag: value octet (0 is octet 5 of the IE) and bit (1 to 8). -/
structure Flag where
  /-- Index of the value octet. -/
  octet : Nat
  /-- Bit number, 1 being the least significant. -/
  bit : Nat
  deriving DecidableEq, Repr

/-- Whether a flag is set in a bitmap OctetString. -/
def Flag.inBytes (f : Flag) (b : List UInt8) : Bool :=
  (b[f.octet]?.getD 0).toNat.testBit (f.bit - 1)

/-- Whether a flag is set in the value of a bitmap IE. -/
def Flag.isSet (f : Flag) (vs : Env) : Bool := f.inBytes (bytesAt vs 0)

/-- A sender that omits trailing octets leaves their flags clear. -/
theorem Flag.inBytes_absent_octet (f : Flag) (b : List UInt8) (h : b.length ≤ f.octet) :
    f.inBytes b = false := by
  simp [Flag.inBytes, List.getElem?_eq_none h]

/-- At least one bit of the bitmap is set. -/
def anyBit (vs : Env) : Bool := (bytesAt vs 0).any (· != 0)

/-- A bitmap IE with at least `min` octets. -/
def bitmap (type min : Nat) (valid : Env → Bool := fun _ => true) : IeDef :=
  { type := type, layout := [tailOctets],
    valid := fun vs => decide (min ≤ (bytesAt vs 0).length) && valid vs }

/-- An IE carrying a single Unsigned integer on `w` octets. -/
def uintIe (type w : Nat) : IeDef := { type := type, layout := [uint w] }

/-- An IE carrying a single OctetString. -/
def octetStringIe (type : Nat) : IeDef := { type := type, layout := [tailOctets] }

/-- Unit conversion rounding up, used for bit rates. -/
def bpsToKbps (bps : Nat) : Nat := (bps + 999) / 1000

theorem bpsToKbps_ceil (bps : Nat) :
    bps ≤ 1000 * bpsToKbps bps ∧ 1000 * bpsToKbps bps < bps + 1000 := by
  unfold bpsToKbps; omega

end FiveGLean.TS29244.Ie
