/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Bytes

/-!
# Decoders, codecs and round-trip proofs

A decoder reads a prefix of a byte string and returns the decoded value with
the remaining bytes:

```
Decoder α = List UInt8 → Except DecodeError (α × List UInt8)
```

`Decoder` is `StateT Bytes (Except DecodeError)`, so decoders compose with
`do` notation. A `Codec α` packs an encoder, a decoder and a well-formedness
predicate; `Codec.RoundTrip` is the property every codec of the library proves:

```
decode (encode x ++ rest) = .ok (x, rest)      for every well-formed x
```

and `Codec.Canonical` is the converse on accepted inputs (the decoder accepts
only encodings produced by the encoder). The lemmas `bind_ok`, `byte_cons`,
`take_append` and the combinators `Codec.seq`, `Codec.map` make round-trip
proofs compositional.
-/

namespace FiveGLean.Core

open Bytes

/-- Why a decoder rejected its input. -/
inductive DecodeError where
  /-- The input ended: `needed` more octets were required, `available` were left. -/
  | truncated (needed available : Nat)
  /-- A field holds a value the decoder does not accept. -/
  | invalid (what : String)
  deriving Repr, DecidableEq, Inhabited

deriving instance DecidableEq for Except

/-- A decoder: reads a prefix of the input, returns the value and the rest. -/
abbrev Decoder := StateT Bytes (Except DecodeError)

namespace Decoder

variable {α β : Type}

/-- Reads one octet. -/
def byte : Decoder UInt8 := fun bs =>
  match bs with
  | [] => .error (.truncated 1 0)
  | b :: r => .ok (b, r)

/-- Reads exactly `n` octets. -/
def take (n : Nat) : Decoder Bytes := fun bs =>
  if n ≤ bs.length then .ok (bs.take n, bs.drop n) else .error (.truncated n bs.length)

/-- Fails with an error. -/
def fail (e : DecodeError) : Decoder α := fun _ => .error e

/-- Reads a `k`-octet big-endian unsigned integer. -/
def beNat (k : Nat) : Decoder Nat := do
  let bs ← take k
  return beDecode bs

/-- Runs `d` on the whole input and checks that nothing is left. -/
def runAll (d : Decoder α) (bs : Bytes) : Except DecodeError α :=
  match d bs with
  | .ok (a, []) => .ok a
  | .ok (_, r) => .error (.invalid s!"{r.length} trailing octets")
  | .error e => .error e

/-- Runs `d` on a value part and ignores any octets it did not consume. -/
def runPrefix (d : Decoder α) (bs : Bytes) : Except DecodeError α :=
  (d bs).map Prod.fst

theorem bind_ok {d : Decoder α} {f : α → Decoder β} {bs : Bytes} {a : α} {r : Bytes}
    (h : d bs = .ok (a, r)) : (d >>= f) bs = f a r := by
  show StateT.bind d f bs = _
  simp [StateT.bind, h]
  rfl

theorem bind_error {d : Decoder α} {f : α → Decoder β} {bs : Bytes} {e : DecodeError}
    (h : d bs = .error e) : (d >>= f) bs = .error e := by
  show StateT.bind d f bs = _
  simp [StateT.bind, h]
  rfl

@[simp] theorem pure_apply (a : α) (bs : Bytes) : (pure a : Decoder α) bs = .ok (a, bs) := rfl

@[simp] theorem byte_cons (b : UInt8) (r : Bytes) : byte (b :: r) = .ok (b, r) := rfl

@[simp] theorem take_append (xs r : Bytes) : take xs.length (xs ++ r) = .ok (xs, r) := by
  simp [take]

theorem take_append_of_length {n : Nat} {xs : Bytes} (h : xs.length = n) (r : Bytes) :
    take n (xs ++ r) = .ok (xs, r) := by
  subst h; exact take_append xs r

theorem beNat_append (k n : Nat) (r : Bytes) (h : n < 256 ^ k) :
    beNat k (beEncode k n ++ r) = .ok (n, r) := by
  unfold beNat
  rw [bind_ok (take_append_of_length (length_beEncode k n) r)]
  simp [beDecode_beEncode_of_lt h]

end Decoder

/-- An encoder, a decoder and the set of values the encoder is meant for. -/
structure Codec (α : Type) where
  /-- Encoder. -/
  encode : α → Bytes
  /-- Decoder. -/
  decode : Decoder α
  /-- Well-formed values (e.g. a length that fits in its length indicator). -/
  wf : α → Prop

namespace Codec

variable {α β : Type}

/-- The round-trip property: decoding an encoding followed by any bytes gives
back the value and leaves the following bytes. -/
def RoundTrip (c : Codec α) : Prop :=
  ∀ x rest, c.wf x → c.decode (c.encode x ++ rest) = .ok (x, rest)

/-- The converse: every accepted input is an encoding of a well-formed value
followed by the rest (no two encodings of the same value). -/
def Canonical (c : Codec α) : Prop :=
  ∀ bs x rest, c.decode bs = .ok (x, rest) → c.wf x ∧ c.encode x ++ rest = bs

/-- One octet, any value. -/
def octet : Codec UInt8 where
  encode b := [b]
  decode := Decoder.byte
  wf _ := True

theorem octet_roundTrip : octet.RoundTrip := fun _ _ _ => rfl

theorem octet_canonical : octet.Canonical := by
  intro bs x rest h
  cases bs with
  | nil => simp [octet, Decoder.byte] at h
  | cons b r =>
    simp only [octet, Decoder.byte_cons, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨trivial, rfl⟩

/-- Fixed-length octet string. -/
def fixed (k : Nat) : Codec Bytes where
  encode v := v
  decode := Decoder.take k
  wf v := v.length = k

theorem fixed_roundTrip (k : Nat) : (fixed k).RoundTrip := fun _ rest h =>
  Decoder.take_append_of_length h rest

theorem fixed_canonical (k : Nat) : (fixed k).Canonical := by
  intro bs x rest h
  change Decoder.take k bs = .ok (x, rest) at h
  unfold Decoder.take at h
  split at h
  · cases h
    exact ⟨by simp [fixed]; omega, List.take_append_drop _ _⟩
  · cases h

/-- Big-endian unsigned integer on `k` octets. -/
def beNat (k : Nat) : Codec Nat where
  encode n := beEncode k n
  decode := Decoder.beNat k
  wf n := n < 256 ^ k

theorem beNat_roundTrip (k : Nat) : (beNat k).RoundTrip := fun n rest h =>
  Decoder.beNat_append k n rest h

/-- Sequential composition: `x` then `y`. -/
def seq (c₁ : Codec α) (c₂ : Codec β) : Codec (α × β) where
  encode p := c₁.encode p.1 ++ c₂.encode p.2
  decode := do
    let a ← c₁.decode
    let b ← c₂.decode
    return (a, b)
  wf p := c₁.wf p.1 ∧ c₂.wf p.2

theorem seq_roundTrip {c₁ : Codec α} {c₂ : Codec β} (h₁ : c₁.RoundTrip) (h₂ : c₂.RoundTrip) :
    (c₁.seq c₂).RoundTrip := by
  intro ⟨a, b⟩ rest ⟨wa, wb⟩
  simp only [seq, List.append_assoc]
  rw [Decoder.bind_ok (h₁ a _ wa), Decoder.bind_ok (h₂ b rest wb)]
  rfl

/-- Transport a codec along a decoding function `f` and its inverse `g`.
Decoded values outside the image are rejected by `f` returning `none`. -/
def map (c : Codec α) (f : α → Option β) (g : β → α) (what : String) : Codec β where
  encode y := c.encode (g y)
  decode := do
    let a ← c.decode
    match f a with
    | some y => return y
    | none => Decoder.fail (.invalid what)
  wf y := c.wf (g y) ∧ f (g y) = some y

theorem map_roundTrip {c : Codec α} {f : α → Option β} {g : β → α} {what : String}
    (h : c.RoundTrip) : (c.map f g what).RoundTrip := by
  intro y rest ⟨w, hf⟩
  simp only [map]
  rw [Decoder.bind_ok (h (g y) rest w)]
  simp [hf]

end Codec
end FiveGLean.Core
