/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/


/-!
# Bit fields, position-aware encoders and decoders

PER (ITU-T X.691) produces a list of bit fields, some of them octet-aligned
relative to the start of the outermost encoding (X.691 clause 11.1.4). This
file provides:

* conversions between natural numbers, bits and octets (X.691 clause 11.3,
  non-negative-binary-integer encodings, most significant bit first);
* `Enc`: an encoder is a function from the current bit position to the bits it
  appends, or `none` when the value cannot be encoded;
* `Dec α`: a decoder reads from the current bit position and the remaining
  input, and returns a value, the new position and the rest of the input;
* `RT e d x`: the round-trip property "whatever `e` emits, `d` reads back as
  `x`, whatever follows", and the composition lemmas that make the proof of the
  generic PER codec compositional.

Encoders check at run time the local inverse properties they rely on (for
example that a number fits its bit field). The checks always succeed on values
that X.691 can encode; they keep the round-trip proof purely structural.
-/

namespace FiveGLean.ASN1

/-- A bit string, first bit first. -/
abbrev Bits := List Bool

/-! ## Numbers and bits -/

/-- The `w`-bit non-negative-binary-integer encoding of `n mod 2^w`, most
significant bit first (X.691 clause 11.3). -/
def natBits : Nat → Nat → Bits
  | 0, _ => []
  | w + 1, n => natBits w (n / 2) ++ [n % 2 == 1]

/-- The value of a non-negative-binary-integer encoding. -/
def ofBits (bs : Bits) : Nat := bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

@[simp] theorem length_natBits (w n : Nat) : (natBits w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [natBits, ih]

/-- The number of bits needed to write `n` (zero for `n = 0`). -/
def bitLen (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

/-- The octet `o` as 8 bits, most significant first. -/
def octetBits (o : UInt8) : Bits := natBits 8 o.toNat

/-- Octets as bits. -/
def octetsToBits (os : List UInt8) : Bits := os.flatMap octetBits

/-- Bits as octets; the length should be a multiple of 8 (an incomplete last
octet is padded with zero bits). -/
def bitsToOctets : Bits → List UInt8
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    UInt8.ofNat (ofBits [b0, b1, b2, b3, b4, b5, b6, b7]) :: bitsToOctets rest
  | [] => []
  | bs => [UInt8.ofNat (ofBits (bs ++ List.replicate (8 - bs.length) false))]

/-- The minimum-octet non-negative-binary-integer encoding (X.691 clause
11.3.6): at least one octet. -/
def natOctets (n : Nat) : List UInt8 :=
  let k := max 1 ((bitLen n + 7) / 8)
  bitsToOctets (natBits (8 * k) n)

/-- The value of a non-negative-binary-integer encoding in octets. -/
def ofOctets (os : List UInt8) : Nat := ofBits (octetsToBits os)

/-- The minimum-octet 2's-complement-binary-integer encoding (X.691 clause
11.4.6): at least one octet. -/
def intOctets (i : Int) : List UInt8 :=
  let m := if i < 0 then (-i - 1).toNat else i.toNat
  let k := bitLen m / 8 + 1
  bitsToOctets (natBits (8 * k) (i % (2 ^ (8 * k) : Int)).toNat)

/-- The value of a 2's-complement-binary-integer encoding (X.691 clause
11.4.4). -/
def ofOctetsInt (os : List UInt8) : Int :=
  let n := ofOctets os
  let w := 8 * os.length
  if w > 0 ∧ n ≥ 2 ^ (w - 1) then (n : Int) - 2 ^ w else n

/-! ## Encoders -/

/-- An encoder: given the bit position at which its output starts (relative to
the start of the outermost encoding), the bits it appends, or `none` if the
value is not encodable. -/
def Enc := Nat → Option Bits

namespace Enc

/-- Emit fixed bits. -/
def emit (bs : Bits) : Enc := fun _ => some bs

/-- The encoder that always fails. -/
def fail : Enc := fun _ => none

/-- Sequential composition: `e₂` starts where `e₁` ends. -/
def seq (e₁ e₂ : Enc) : Enc := fun p =>
  match e₁ p with
  | none => none
  | some a =>
    match e₂ (p + a.length) with
    | none => none
    | some b => some (a ++ b)

instance : Append Enc := ⟨seq⟩

/-- Continue with `e` if `c` holds, fail otherwise. -/
def guard (c : Bool) (e : Enc) : Enc := if c then e else fail

/-- One bit. -/
def bit (b : Bool) : Enc := emit [b]

/-- `n` as a `w`-bit non-negative-binary-integer (fails if `n ≥ 2^w`). -/
def nat (w n : Nat) : Enc :=
  let bs := natBits w n
  guard (ofBits bs == n) (emit bs)

/-- Padding to the next octet boundary when `al` (ALIGNED variant). -/
def padLen (al : Bool) (p : Nat) : Nat := if al then (8 - p % 8) % 8 else 0

/-- Zero bits up to the next octet boundary in the ALIGNED variant
(X.691 clause 11.1.4); nothing in the UNALIGNED variant. -/
def align (al : Bool) : Enc := fun p => some (List.replicate (padLen al p) false)

/-- Encode a list of items one after the other. -/
def list {β : Type} (e : β → Enc) : List β → Enc
  | [] => emit []
  | x :: xs => e x ++ list e xs

/-- Octets as an 8-bit-per-octet bit field. -/
def octets (os : List UInt8) : Enc :=
  let bs := octetsToBits os
  guard (bitsToOctets bs == os && bs.length == 8 * os.length) (emit bs)

end Enc

/-! ## Decoders -/

/-- A decoder: from the current bit position and the remaining input, a value,
the new position and the rest of the input. -/
structure Dec (α : Type) where
  run : Nat → Bits → Option (α × Nat × Bits)

namespace Dec

instance : Monad Dec where
  pure a := ⟨fun p s => some (a, p, s)⟩
  bind d f := ⟨fun p s =>
    match d.run p s with
    | none => none
    | some (a, p', s') => (f a).run p' s'⟩

/-- The decoder that always fails. -/
def fail {α : Type} : Dec α := ⟨fun _ _ => none⟩

/-- Read `w` bits. -/
def bits (w : Nat) : Dec Bits := ⟨fun p s =>
  if w ≤ s.length then some (s.take w, p + w, s.drop w) else none⟩

/-- Read one bit. -/
def bit : Dec Bool := ⟨fun p s =>
  match s with
  | [] => none
  | b :: s => some (b, p + 1, s)⟩

/-- Read a `w`-bit non-negative-binary-integer. -/
def nat (w : Nat) : Dec Nat := do
  let bs ← bits w
  pure (ofBits bs)

/-- Skip the padding bits up to the next octet boundary (ALIGNED variant);
padding bits must be zero. -/
def align (al : Bool) : Dec Unit := ⟨fun p s =>
  let k := Enc.padLen al p
  if k ≤ s.length ∧ (s.take k).all (· == false) then some ((), p + k, s.drop k) else none⟩

/-- Decode `n` items one after the other. -/
def list {β : Type} (d : Dec β) : Nat → Dec (List β)
  | 0 => pure []
  | n + 1 => do
    let x ← d
    let xs ← list d n
    pure (x :: xs)

/-- Read `n` octets. -/
def octets (n : Nat) : Dec (List UInt8) := do
  let bs ← bits (8 * n)
  pure (bitsToOctets bs)

/-- Fail unless `c`. -/
def guard (c : Bool) : Dec Unit := if c then pure () else fail

/-- Lift an optional value. -/
def ofOption {α : Type} : Option α → Dec α
  | none => fail
  | some a => pure a

end Dec

/-! ## Round trip -/

/-- `RT e d x`: every output of the encoder `e`, at any position `p` and
followed by any bits `s`, is decoded by `d` as `x`, consuming exactly the
encoder's output. -/
def RT {α : Type} (e : Enc) (d : Dec α) (x : α) : Prop :=
  ∀ p bs, e p = some bs → ∀ s, d.run p (bs ++ s) = some (x, p + bs.length, s)

namespace RT

variable {α β : Type}

@[simp] theorem bind_run (d : Dec α) (f : α → Dec β) (p : Nat) (s : Bits) :
    (d >>= f).run p s =
      match d.run p s with
      | none => none
      | some (a, p', s') => (f a).run p' s' := rfl

@[simp] theorem pure_run (a : α) (p : Nat) (s : Bits) :
    (pure a : Dec α).run p s = some (a, p, s) := rfl

theorem seq_eq_some {e₁ e₂ : Enc} {p : Nat} {bs : Bits} (h : (e₁ ++ e₂) p = some bs) :
    ∃ a b, e₁ p = some a ∧ e₂ (p + a.length) = some b ∧ bs = a ++ b := by
  change Enc.seq e₁ e₂ p = some bs at h
  unfold Enc.seq at h
  split at h
  · cases h
  · rename_i a ha
    split at h
    · cases h
    · rename_i b hb
      cases h
      exact ⟨a, b, ha, hb, rfl⟩

/-- Sequential composition of round trips. -/
theorem seq {e₁ e₂ : Enc} {d₁ : Dec α} {d₂ : α → Dec β} {x : α} {y : β}
    (h₁ : RT e₁ d₁ x) (h₂ : RT e₂ (d₂ x) y) : RT (e₁ ++ e₂) (d₁ >>= d₂) y := by
  intro p bs he s
  obtain ⟨a, b, ha, hb, rfl⟩ := seq_eq_some he
  have h1 := h₁ p a ha (b ++ s)
  have h2 := h₂ (p + a.length) b hb s
  simp only [bind_run, List.append_assoc, h1, h2, List.length_append, Nat.add_assoc]

theorem pure (x : α) : RT (Enc.emit []) (Pure.pure x) x := by
  intro p bs he s
  cases he
  simp

theorem fail {d : Dec α} {x : α} : RT Enc.fail d x := by
  intro p bs he
  cases he

theorem guard {c : Bool} {e : Enc} {d : Dec α} {x : α} (h : c = true → RT e d x) :
    RT (Enc.guard c e) d x := by
  cases c
  · exact fail
  · exact h rfl

theorem map {e : Enc} {d : Dec α} {x : α} (f : α → β) (h : RT e d x) :
    RT e (d >>= fun a => Pure.pure (f a)) (f x) := by
  intro p bs he s
  simp [h p bs he s]

/-- Change the value read back when it is provably the same. -/
theorem congr {e : Enc} {d : Dec α} {x y : α} (h : RT e d x) (hxy : x = y) : RT e d y :=
  hxy ▸ h

theorem bits (bs : Bits) : RT (Enc.emit bs) (Dec.bits bs.length) bs := by
  intro p bs' he s
  cases he
  simp [Dec.bits]

theorem bit (b : Bool) : RT (Enc.bit b) Dec.bit b := by
  intro p bs he s
  cases he
  simp [Dec.bit]

theorem ofBits_natBits_of (w n : Nat) (h : (ofBits (natBits w n) == n) = true) :
    ofBits (natBits w n) = n := by simpa using h

theorem nat (w n : Nat) : RT (Enc.nat w n) (Dec.nat w) n := by
  unfold Enc.nat Dec.nat
  refine guard fun h => ?_
  have hb := bits (natBits w n)
  rw [length_natBits] at hb
  have := map ofBits hb
  rwa [ofBits_natBits_of w n h] at this

theorem align (al : Bool) : RT (Enc.align al) (Dec.align al) () := by
  intro p bs he s
  cases he
  simp only [Dec.align, List.length_append, List.length_replicate, Nat.le_add_right,
    true_and]
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simp [List.all_replicate]

theorem list {e : β → Enc} {d : Dec β} :
    ∀ (xs : List β), (∀ x ∈ xs, RT (e x) d x) → RT (Enc.list e xs) (Dec.list d xs.length) xs
  | [], _ => pure []
  | x :: xs, h => by
    have hx := h x (by simp)
    have hxs := list xs (fun y hy => h y (by simp [hy]))
    simp only [Enc.list, Dec.list, List.length_cons]
    exact seq hx (map (x :: ·) hxs)

theorem octets (os : List UInt8) : RT (Enc.octets os) (Dec.octets os.length) os := by
  unfold Enc.octets Dec.octets
  refine guard fun h => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hb := bits (octetsToBits os)
  rw [h.2] at hb
  have := map bitsToOctets hb
  rwa [h.1] at this

theorem ofOption {e : Enc} {o : Option α} {x : α} (ho : o = some x) (h : RT e (Pure.pure x) x) :
    RT e (Dec.ofOption o) x := by
  subst ho
  exact h

theorem dguard {e : Enc} {d : Dec α} {x : α} {c : Bool} (hc : c = true) (h : RT e d x) :
    RT e (Dec.guard c >>= fun _ => d) x := by
  subst hc
  intro p bs he s
  simp [Dec.guard, h p bs he s]

end RT

end FiveGLean.ASN1
