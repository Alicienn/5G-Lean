/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Codec

/-!
# TS 38.415 clause 5.5.1 and 5.5.3: frame format conventions

Common machinery of the frames of the PDU session user plane protocol: padding
to a length of `n * 4 - 2` octets (clause 5.5.3.5), optional fixed-width
big-endian fields whose presence is given by a flag, and the future extension
field.

Bit numbering follows `Bytes.field`: 3GPP "bit 1" is the least significant bit
(the figures of TS 38.415 label the same bit "bit 0").
-/

namespace FiveGLean.TS38415

open FiveGLean.Core FiveGLean.Core.Bytes

/-- `1` for `true`, `0` for `false`. -/
def bnat (b : Bool) : Nat := if b then 1 else 0

theorem bnat_le (b : Bool) : bnat b ≤ 1 := by cases b <;> simp [bnat]

/-! ## Padding (clause 5.5.3.5) -/

/-- Number of padding octets for a frame whose other fields (including any future
extension) take `n` octets: the total length must be `n' * 4 - 2`. -/
@[req "REQ-38415-5.5.3.5-001" "REQ-38415-5.5.1-003" "REQ-38415-6.5.3.13-001"]
def padLen (n : Nat) : Nat := (6 - n % 4) % 4

/-- The padding is 0 to 3 octets long. -/
@[req "REQ-38415-5.5.3.5-001"]
theorem padLen_lt (n : Nat) : padLen n < 4 := by unfold padLen; omega

/-- The padded length is congruent to 2 modulo 4, i.e. `n' * 4 - 2`. -/
@[req "REQ-38415-5.5.3.5-001"]
theorem padLen_total (n : Nat) : (n + padLen n) % 4 = 2 := by unfold padLen; omega

/-- The padding octets (set to zero by this sender). -/
def padding (n : Nat) : Bytes := List.replicate (padLen n) 0

@[simp] theorem length_padding (n : Nat) : (padding n).length = padLen n := by
  simp [padding]

variable {α : Type}

/-- Runs `d`, then skips the padding that completes the octets `d` consumed to
`n * 4 - 2`. The number of octets to skip is computed from what `d` consumed. -/
def padded (d : Decoder α) : Decoder α := fun bs =>
  match d bs with
  | .error e => .error e
  | .ok (a, r) =>
    let k := padLen (bs.length - r.length)
    if k ≤ r.length then .ok (a, r.drop k) else .error (.truncated k r.length)

/-- Round trip of `padded`: if `d` decodes `enc` in front of any bytes, `padded d`
decodes `enc` followed by its padding. -/
theorem padded_append {d : Decoder α} {a : α} {enc : Bytes}
    (h : ∀ r, d (enc ++ r) = .ok (a, r)) (rest : Bytes) :
    padded d (enc ++ padding enc.length ++ rest) = .ok (a, rest) := by
  have h' := h (padding enc.length ++ rest)
  simp only [padded, List.append_assoc, h']
  have hl : (enc ++ (padding enc.length ++ rest)).length -
      (padding enc.length ++ rest).length = enc.length := by simp
  rw [hl]
  have hk : padLen enc.length ≤ (padding enc.length ++ rest).length := by simp
  simp only [hk, ite_true]
  have : (padding enc.length ++ rest).drop (padLen enc.length) = rest := by
    have := List.drop_left (l₁ := padding enc.length) (l₂ := rest)
    simp
  rw [this]

/-! ## Optional fixed-width fields -/

/-- Encoding of an optional big-endian field of `k` octets. -/
def encOpt (k : Nat) : Option Nat → Bytes
  | none => []
  | some n => beEncode k n

/-- The value fits in `k` octets (or the field is absent). -/
def wfOpt (k : Nat) : Option Nat → Prop
  | none => True
  | some n => n < 256 ^ k

/-- Decodes a `k`-octet field when `flag` says it is present. -/
def optNat (flag : Bool) (k : Nat) : Decoder (Option Nat) :=
  if flag then do
    let n ← Decoder.beNat k
    pure (some n)
  else pure none

theorem optNat_append (k : Nat) (o : Option Nat) (h : wfOpt k o) (rest : Bytes) :
    optNat o.isSome k (encOpt k o ++ rest) = .ok (o, rest) := by
  cases o with
  | none => rfl
  | some n =>
    simp only [optNat, encOpt, Option.isSome_some, ite_true]
    rw [Decoder.bind_ok (Decoder.beNat_append k n rest h)]
    rfl

@[simp] theorem length_encOpt (k : Nat) (o : Option Nat) :
    (encOpt k o).length = if o.isSome then k else 0 := by
  cases o <;> simp [encOpt]

/-! ## Bit field facts -/

theorem field_bit_one (b : UInt8) (i : Nat) : (bit b i = true) ↔ field b i 1 = 1 := by
  simp [bit]

/-- A field depends only on the bits above the first one: spare bit 1 is ignored. -/
theorem field_of_div2 {b c : UInt8} (h : b.toNat / 2 = c.toNat / 2) {lo : Nat} (hlo : 2 ≤ lo)
    (len : Nat) : field b lo len = field c lo len := by
  unfold field
  have e : lo - 1 = (lo - 2) + 1 := by omega
  rw [e, Nat.pow_succ, Nat.mul_comm (2 ^ (lo - 2)) 2, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, h]

end FiveGLean.TS38415
