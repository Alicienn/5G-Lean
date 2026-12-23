/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Crypto.Aes

/-!
# TS 37.355 clause 7: broadcast of positioning assistance data

Deciphering of `AssistanceDataSIBelement` with AES-128 in counter mode, the two segmentation
options and the segment numbers.

Main results: `decipher_cipher` (deciphering undoes ciphering), and `counters_disjoint`, the
reason for the 16 zero bits of `D0`: two elements with different `D0` never use the same counter
block, as long as each has at most 65536 blocks.
-/

namespace FiveGLean.TS37355.Broadcast

open FiveGLean.Spec FiveGLean.Crypto FiveGLean.Crypto.Aes

/-! ## Counter construction -/

/-- The value of a bit string, first bit most significant. -/
def value (bits : List Bool) : Nat := bits.foldl (fun a b => 2 * a + b.toNat) 0

/-- `C0`, padded with zeroes on the most significant side to 128 bits. -/
@[req "REQ-37355-7.3-002" "REQ-37355-7.3-010" "REQ-37355-7.3-019"]
def padC0 (c0 : List Bool) : List Bool := List.replicate (128 - c0.length) false ++ c0

/-- `d0`, padded with zeroes on the least significant side to 128 bits. -/
@[req "REQ-37355-7.3-003" "REQ-37355-7.3-011" "REQ-37355-7.3-020"]
def padD0 (d0 : List Bool) : List Bool := d0 ++ List.replicate (128 - d0.length) false

theorem value_append (a : List Bool) :
    ∀ b : List Bool, value (a ++ b) = value a * 2 ^ b.length + value b := by
  have key : ∀ (b : List Bool) (x : Nat),
      b.foldl (fun a c => 2 * a + c.toNat) x = x * 2 ^ b.length + value b := by
    intro b
    induction b with
    | nil => simp [value]
    | cons c b ih =>
      intro x
      have h0 := ih (2 * 0 + c.toNat)
      simp only [value, List.foldl_cons] at h0 ⊢
      rw [ih, h0]
      simp only [value, List.length_cons, Nat.pow_succ, Nat.mul_zero, Nat.zero_add]
      rw [Nat.add_mul, Nat.mul_assoc 2 x, Nat.mul_comm 2 (x * _), Nat.mul_assoc x,
        Nat.add_assoc]
  intro b
  rw [show value (a ++ b) = b.foldl (fun x c => 2 * x + c.toNat) (value a) by
    simp [value, List.foldl_append]]
  exact key b (value a)

theorem value_replicate_false : ∀ n, value (List.replicate n false) = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simpa [value, List.replicate_succ] using ih

/-- Padding on the most significant side keeps the value, on the least significant side it shifts
it. -/
theorem value_padC0 (c : List Bool) : value (padC0 c) = value c := by
  simp [padC0, value_append, value_replicate_false]

theorem value_padD0 (d : List Bool) : value (padD0 d) = value d * 2 ^ (128 - d.length) := by
  simp [padD0, value_append, value_replicate_false]

/-- The initial counter. -/
@[req "REQ-37355-7.3-004" "REQ-37355-7.3-012" "REQ-37355-7.3-021"]
def c1 (c0 d0 : List Bool) : Nat := (value (padC0 c0) + value (padD0 d0)) % 2 ^ 128

/-- The `i`-th counter, `i` from 0: the previous one plus one, modulo `2^128`. -/
@[req "REQ-37355-7.3-005" "REQ-37355-7.3-013" "REQ-37355-7.3-022"]
def counter (first i : Nat) : Nat := (first + i) % 2 ^ 128

theorem counter_succ (first i : Nat) :
    counter first (i + 1) = (counter first i + 1) % 2 ^ 128 := by
  simp only [counter]
  omega

/-- `D0` has its 16 least significant bits at zero. -/
@[req "REQ-37355-7.3-028"]
def d0Valid (d0 : List Bool) : Bool := value (padD0 d0) % 65536 == 0

/-- With different values of `D0` (each with 16 zero least significant bits), no counter block of
one element is used by another, for elements of at most 65536 blocks. -/
@[req "REQ-37355-7.3-027" "REQ-37355-7.3-028"]
theorem counters_disjoint (c0 d d' i j : Nat) (hd : d < 2 ^ 112) (hd' : d' < 2 ^ 112)
    (hne : d ≠ d') (hi : i < 65536) (hj : j < 65536) :
    counter ((c0 + 65536 * d) % 2 ^ 128) i ≠ counter ((c0 + 65536 * d') % 2 ^ 128) j := by
  simp only [counter]
  omega

/-! ## Ciphering (7.5) -/

/-- The 16 octets of a counter. -/
def counterBlock (n : Nat) : List UInt8 :=
  (List.range 16).map fun i => UInt8.ofNat (n / 256 ^ (15 - i))

/-- A cipher output block of exactly 16 octets. -/
def block16 (b : List UInt8) : List UInt8 := (b ++ List.replicate 16 0).take 16

theorem block16_length (b : List UInt8) : (block16 b).length = 16 := by
  simp [block16]

/-- The key stream of `len` octets: the encrypted counter blocks. It does not depend on the data,
so a device can compute it before the data arrives. -/
@[req "REQ-37355-7.5-001" "REQ-37355-7.5-002"]
def keyStream (key : List UInt8) (first len : Nat) : List UInt8 :=
  ((List.range ((len + 15) / 16)).flatMap fun i =>
    block16 (encryptBlock key (counterBlock (counter first i)))).take len

theorem keyStream_length (key : List UInt8) (first len : Nat) :
    (keyStream key first len).length = len := by
  have h : ∀ n, ((List.range n).flatMap fun i =>
      block16 (encryptBlock key (counterBlock (counter first i)))).length = 16 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, block16_length]
      omega
  unfold keyStream
  rw [List.length_take, h]
  omega

/-- Ciphering and deciphering: the data is combined with the key stream. A last block of fewer
than 128 bits uses the most significant bits of its key stream block. -/
@[req "REQ-37355-7.5-001" "REQ-37355-7.5-003"]
def cipher (key : List UInt8) (first : Nat) (data : List UInt8) : List UInt8 :=
  xorBytes data (keyStream key first data.length)

theorem cipher_length (key : List UInt8) (first : Nat) (data : List UInt8) :
    (cipher key first data).length = data.length := by
  simp [cipher, xorBytes, keyStream_length]

theorem xor_cancel : ∀ (m k : List UInt8), m.length ≤ k.length →
    xorBytes (xorBytes m k) k = m
  | [], _, _ => by simp [xorBytes]
  | a :: m, [], h => by simp at h
  | a :: m, b :: k, h => by
    have ih := xor_cancel m k (by simpa using h)
    simp only [xorBytes] at ih
    simp [xorBytes, ih, UInt8.xor_assoc]

/-- Deciphering undoes ciphering. -/
@[req "REQ-37355-7.3-006" "REQ-37355-7.5-003"]
theorem decipher_cipher (key : List UInt8) (first : Nat) (data : List UInt8) :
    cipher key first (cipher key first data) = data := by
  have h : (cipher key first data).length = data.length := cipher_length ..
  show xorBytes (cipher key first data) (keyStream key first (cipher key first data).length) = data
  rw [h]
  exact xor_cancel _ _ (by rw [keyStream_length]; exact Nat.le_refl _)

-- The key stream agrees with the AES-CTR of the shared library (NIST SP 800-38A F.5.1).
#guard
  let key := hex "2b7e151628aed2a6abf7158809cf4f3c"
  let data := hex "6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e5130c81c46"
  cipher key 0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff data ==
    ctr key (hex "f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff") data

/-! ## Receiving a positioning SIB element (7.3) -/

/-- How a segmented element is split. -/
inductive SegmentationOption where
  | pseudoSegmentation
  | octetStringSegmentation
  deriving DecidableEq, Repr

/-- The ciphering data carried with an element: the identifier of the key set and `d0`. -/
structure CipheringData where
  cipherSet : Nat
  d0 : List Bool
  deriving Repr, DecidableEq

/-- What the device obtained over NAS signalling for a key set. -/
structure KeySet where
  key : List UInt8
  c0 : List Bool
  deriving Repr, DecidableEq

/-- Deciphers with the keys of the key set, or `none` when the device has none for it. -/
def decipherWith (keys : Nat → Option KeySet) (c : CipheringData) (data : List UInt8) :
    Option (List UInt8) :=
  (keys c.cipherSet).map fun k => cipher k.key (c1 k.c0 c.d0) data

/-- What is done with a received element, after decoding. -/
inductive SibAction where
  | deliver (data : List UInt8)
  | deliverPortion (data : List UInt8) (segmentType segmentNumber : Nat)
  | discard
  deriving Repr, DecidableEq

/-- An element that is not segmented: deciphered first if ciphered, and discarded without the
key. -/
@[req "REQ-37355-7.3-001" "REQ-37355-7.3-007" "REQ-37355-7.3-008" "REQ-37355-7.3-009"]
def onElement (keys : Nat → Option KeySet) (ciphering : Option CipheringData)
    (data : List UInt8) : SibAction :=
  match ciphering with
  | none => .deliver data
  | some c =>
    match decipherWith keys c data with
    | some plain => .deliver plain
    | none => .discard

/-- A pseudo segment: deciphered and delivered on its own, with its segment type and number. -/
@[req "REQ-37355-7.3-014" "REQ-37355-7.3-015" "REQ-37355-7.3-016" "REQ-37355-7.3-017"]
def onPseudoSegment (keys : Nat → Option KeySet) (ciphering : Option CipheringData)
    (data : List UInt8) (segmentType segmentNumber : Nat) : SibAction :=
  match ciphering with
  | none => .deliverPortion data segmentType segmentNumber
  | some c =>
    match decipherWith keys c data with
    | some plain => .deliverPortion plain segmentType segmentNumber
    | none => .discard

/-- Octet string segments: assembled once all are received, then treated as one element, with the
ciphering data of the first segment. -/
@[req "REQ-37355-7.3-018" "REQ-37355-7.3-023" "REQ-37355-7.3-024" "REQ-37355-7.3-025"]
def onOctetSegments (keys : Nat → Option KeySet) (first : Option CipheringData)
    (segments : List (List UInt8)) : SibAction :=
  onElement keys first segments.flatten

@[req "REQ-37355-7.3-026"]
theorem onOctetSegments_clear (keys : Nat → Option KeySet) (segments : List (List UInt8)) :
    onOctetSegments keys none segments = .deliver segments.flatten := rfl

/-- A server ciphering an assembled element gets the same element back at a device holding the
key set. -/
@[req "REQ-37355-7.3-006" "REQ-37355-7.3-023"]
theorem onElement_roundTrip (keys : Nat → Option KeySet) (c : CipheringData) (k : KeySet)
    (h : keys c.cipherSet = some k) (data : List UInt8) :
    onElement keys (some c) (cipher k.key (c1 k.c0 c.d0) data) = .deliver data := by
  simp [onElement, decipherWith, h, decipher_cipher]

/-- The segment number: it wraps around beyond 64 segments. -/
@[req "REQ-37355-7.4.2-001"]
def segmentNumber (index : Nat) : Fin 64 := Fin.ofNat 64 index

theorem segmentNumber_wraps (i : Nat) : segmentNumber (i + 64) = segmentNumber i := by
  apply Fin.ext
  simp [segmentNumber, Fin.ofNat]

end FiveGLean.TS37355.Broadcast
