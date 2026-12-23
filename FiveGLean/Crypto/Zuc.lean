/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Crypto.Bytes

/-!
# ZUC, 128-EEA3/128-EIA3 and 128-NEA3/128-NIA3

Computable model of the ZUC stream cipher and of the confidentiality (EEA3) and
integrity (EIA3) algorithms built on it.

Sources:
* TS 35.221 / 35.222 / 35.223 (the EEA3/EIA3 specification set) do not contain
  the algorithm text: their technical provisions are the ETSI SAGE
  "Specification of the 3GPP Confidentiality and Integrity Algorithms
  128-EEA3 & 128-EIA3; Document 2: ZUC Specification" version 1.6 (reference
  [2] of those specifications). The definitions below follow that document;
  the 3GPP clause files therefore yield no requirement IDs for TS 35.22x.
* TS 33.501 Annex D.2.1.4 / D.3.1.4: 128-NEA3 and 128-NIA3 are identical to
  128-EEA3 and 128-EIA3 (Annex B of TS 33.401). TS 33.501 Annex D.1 defines
  the null algorithms NEA0 / NIA0.

Byte strings are `List UInt8`; bit strings are big-endian bit strings packed in
bytes (bit 0 is the most significant bit of byte 0). The 31-bit LFSR cells and
the 32-bit words are `UInt32`.
-/

namespace FiveGLean.Crypto.Zuc

open FiveGLean.Crypto

/-! ## S-boxes and constants -/

/-- The S-box `S0` of the ZUC specification. -/
def S0 : Array UInt8 := #[
  0x3e,0x72,0x5b,0x47,0xca,0xe0,0x00,0x33,0x04,0xd1,0x54,0x98,0x09,0xb9,0x6d,0xcb,
  0x7b,0x1b,0xf9,0x32,0xaf,0x9d,0x6a,0xa5,0xb8,0x2d,0xfc,0x1d,0x08,0x53,0x03,0x90,
  0x4d,0x4e,0x84,0x99,0xe4,0xce,0xd9,0x91,0xdd,0xb6,0x85,0x48,0x8b,0x29,0x6e,0xac,
  0xcd,0xc1,0xf8,0x1e,0x73,0x43,0x69,0xc6,0xb5,0xbd,0xfd,0x39,0x63,0x20,0xd4,0x38,
  0x76,0x7d,0xb2,0xa7,0xcf,0xed,0x57,0xc5,0xf3,0x2c,0xbb,0x14,0x21,0x06,0x55,0x9b,
  0xe3,0xef,0x5e,0x31,0x4f,0x7f,0x5a,0xa4,0x0d,0x82,0x51,0x49,0x5f,0xba,0x58,0x1c,
  0x4a,0x16,0xd5,0x17,0xa8,0x92,0x24,0x1f,0x8c,0xff,0xd8,0xae,0x2e,0x01,0xd3,0xad,
  0x3b,0x4b,0xda,0x46,0xeb,0xc9,0xde,0x9a,0x8f,0x87,0xd7,0x3a,0x80,0x6f,0x2f,0xc8,
  0xb1,0xb4,0x37,0xf7,0x0a,0x22,0x13,0x28,0x7c,0xcc,0x3c,0x89,0xc7,0xc3,0x96,0x56,
  0x07,0xbf,0x7e,0xf0,0x0b,0x2b,0x97,0x52,0x35,0x41,0x79,0x61,0xa6,0x4c,0x10,0xfe,
  0xbc,0x26,0x95,0x88,0x8a,0xb0,0xa3,0xfb,0xc0,0x18,0x94,0xf2,0xe1,0xe5,0xe9,0x5d,
  0xd0,0xdc,0x11,0x66,0x64,0x5c,0xec,0x59,0x42,0x75,0x12,0xf5,0x74,0x9c,0xaa,0x23,
  0x0e,0x86,0xab,0xbe,0x2a,0x02,0xe7,0x67,0xe6,0x44,0xa2,0x6c,0xc2,0x93,0x9f,0xf1,
  0xf6,0xfa,0x36,0xd2,0x50,0x68,0x9e,0x62,0x71,0x15,0x3d,0xd6,0x40,0xc4,0xe2,0x0f,
  0x8e,0x83,0x77,0x6b,0x25,0x05,0x3f,0x0c,0x30,0xea,0x70,0xb7,0xa1,0xe8,0xa9,0x65,
  0x8d,0x27,0x1a,0xdb,0x81,0xb3,0xa0,0xf4,0x45,0x7a,0x19,0xdf,0xee,0x78,0x34,0x60]

/-- The S-box `S1` of the ZUC specification. -/
def S1 : Array UInt8 := #[
  0x55,0xc2,0x63,0x71,0x3b,0xc8,0x47,0x86,0x9f,0x3c,0xda,0x5b,0x29,0xaa,0xfd,0x77,
  0x8c,0xc5,0x94,0x0c,0xa6,0x1a,0x13,0x00,0xe3,0xa8,0x16,0x72,0x40,0xf9,0xf8,0x42,
  0x44,0x26,0x68,0x96,0x81,0xd9,0x45,0x3e,0x10,0x76,0xc6,0xa7,0x8b,0x39,0x43,0xe1,
  0x3a,0xb5,0x56,0x2a,0xc0,0x6d,0xb3,0x05,0x22,0x66,0xbf,0xdc,0x0b,0xfa,0x62,0x48,
  0xdd,0x20,0x11,0x06,0x36,0xc9,0xc1,0xcf,0xf6,0x27,0x52,0xbb,0x69,0xf5,0xd4,0x87,
  0x7f,0x84,0x4c,0xd2,0x9c,0x57,0xa4,0xbc,0x4f,0x9a,0xdf,0xfe,0xd6,0x8d,0x7a,0xeb,
  0x2b,0x53,0xd8,0x5c,0xa1,0x14,0x17,0xfb,0x23,0xd5,0x7d,0x30,0x67,0x73,0x08,0x09,
  0xee,0xb7,0x70,0x3f,0x61,0xb2,0x19,0x8e,0x4e,0xe5,0x4b,0x93,0x8f,0x5d,0xdb,0xa9,
  0xad,0xf1,0xae,0x2e,0xcb,0x0d,0xfc,0xf4,0x2d,0x46,0x6e,0x1d,0x97,0xe8,0xd1,0xe9,
  0x4d,0x37,0xa5,0x75,0x5e,0x83,0x9e,0xab,0x82,0x9d,0xb9,0x1c,0xe0,0xcd,0x49,0x89,
  0x01,0xb6,0xbd,0x58,0x24,0xa2,0x5f,0x38,0x78,0x99,0x15,0x90,0x50,0xb8,0x95,0xe4,
  0xd0,0x91,0xc7,0xce,0xed,0x0f,0xb4,0x6f,0xa0,0xcc,0xf0,0x02,0x4a,0x79,0xc3,0xde,
  0xa3,0xef,0xea,0x51,0xe6,0x6b,0x18,0xec,0x1b,0x2c,0x80,0xf7,0x74,0xe7,0xff,0x21,
  0x5a,0x6a,0x54,0x1e,0x41,0x31,0x92,0x35,0xc4,0x33,0x07,0x0a,0xba,0x7e,0x0e,0x34,
  0x88,0xb1,0x98,0x7c,0xf3,0x3d,0x60,0x6c,0x7b,0xca,0xd3,0x1f,0x32,0x65,0x04,0x28,
  0x64,0xbe,0x85,0x9b,0x2f,0x59,0x8a,0xd7,0xb0,0x25,0xac,0xaf,0x12,0x03,0xe2,0xf2]

/-- The 16 constants `d_i` (15 bits) loaded into the LFSR at initialisation. -/
def D : List UInt32 :=
  [0x44D7, 0x26BC, 0x626B, 0x135E, 0x5789, 0x35E2, 0x7135, 0x09AF,
   0x4D78, 0x2F13, 0x6BC4, 0x1AF1, 0x5E26, 0x3C4D, 0x789A, 0x47AC]

/-! ## Word operations -/

/-- Rotate a 32-bit word left by `n` bits. -/
def rol (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- Linear transform `L1`. -/
def L1 (x : UInt32) : UInt32 := x ^^^ rol x 2 ^^^ rol x 10 ^^^ rol x 18 ^^^ rol x 24

/-- Linear transform `L2`. -/
def L2 (x : UInt32) : UInt32 := x ^^^ rol x 8 ^^^ rol x 14 ^^^ rol x 22 ^^^ rol x 30

/-- The 32x32 S-box layer: `S0, S1, S0, S1` on the four bytes, most significant first. -/
def sbox (x : UInt32) : UInt32 :=
  let b (sh : UInt32) : Nat := ((x >>> sh) &&& 0xFF).toNat
  ((S0[b 24]!).toUInt32 <<< 24) ||| ((S1[b 16]!).toUInt32 <<< 16) |||
  ((S0[b 8]!).toUInt32 <<< 8) ||| (S1[b 0]!).toUInt32

/-- Addition modulo `2^31 - 1` on 31-bit values (`0` and `2^31 - 1` both
represent zero, as in the reference implementation). -/
def add31 (a b : UInt32) : UInt32 :=
  let c := a + b
  (c &&& (0x7FFFFFFF : UInt32)) + (c >>> (31 : UInt32))

/-- Rotate a 31-bit value left by `n` bits. -/
def rol31 (x : UInt32) (n : UInt32) : UInt32 :=
  ((x <<< n) ||| (x >>> (31 - n))) &&& (0x7FFFFFFF : UInt32)

/-! ## The ZUC state -/

/-- ZUC state: sixteen 31-bit LFSR cells `s0 .. s15` and the two 32-bit memory
cells `R1`, `R2` of the finite state machine. -/
structure State where
  s : List UInt32
  r1 : UInt32
  r2 : UInt32
  deriving Repr, DecidableEq

/-- Bit reorganisation: the four 32-bit words `X0 .. X3` extracted from the LFSR. -/
def bitReorg (st : State) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let c (i : Nat) : UInt32 := st.s[i]!
  let hi (i : Nat) : UInt32 := (c i >>> 15) &&& 0xFFFF
  let lo (i : Nat) : UInt32 := c i &&& 0xFFFF
  ((hi 15 <<< 16) ||| lo 14, (lo 11 <<< 16) ||| hi 9,
   (lo 7 <<< 16) ||| hi 5, (lo 2 <<< 16) ||| hi 0)

/-- The nonlinear function `F`: returns the output word `W` and updates `R1`, `R2`. -/
def nlf (st : State) (x0 x1 x2 : UInt32) : UInt32 × State :=
  let w := (x0 ^^^ st.r1) + st.r2
  let w1 := st.r1 + x1
  let w2 := st.r2 ^^^ x2
  let r1' := sbox (L1 ((w1 <<< 16) ||| (w2 >>> 16)))
  let r2' := sbox (L2 ((w2 <<< 16) ||| (w1 >>> 16)))
  (w, { st with r1 := r1', r2 := r2' })

/-- The LFSR feedback value (before reduction of the extra input). -/
def lfsrFeedback (s : List UInt32) : UInt32 :=
  let c (i : Nat) : UInt32 := s[i]!
  add31 (add31 (add31 (add31 (rol31 (c 15) 15) (rol31 (c 13) 17)) (rol31 (c 10) 21))
    (rol31 (c 4) 20)) (add31 (c 0) (rol31 (c 0) 8))

/-- Shift the LFSR, appending `v` as the new cell `s15`. -/
def lfsrShift (s : List UInt32) (v : UInt32) : List UInt32 := s.tail ++ [v]

/-- LFSR step in initialisation mode with the 31-bit input `u = W >> 1`. -/
def lfsrInit (s : List UInt32) (u : UInt32) : List UInt32 :=
  let v := add31 (lfsrFeedback s) u
  lfsrShift s (if v == 0 then 0x7FFFFFFF else v)

/-- LFSR step in work mode. -/
def lfsrWork (s : List UInt32) : List UInt32 :=
  let v := lfsrFeedback s
  lfsrShift s (if v == 0 then 0x7FFFFFFF else v)

/-- One initialisation round. -/
def initRound (st : State) : State :=
  let (x0, x1, x2, _) := bitReorg st
  let (w, st') := nlf st x0 x1 x2
  { st' with s := lfsrInit st.s (w >>> 1) }

/-- Initialise ZUC with a 128-bit key and a 128-bit IV (16 bytes each):
load the LFSR, run 32 initialisation rounds and one discarded work round. -/
def init (key iv : List UInt8) : State :=
  let s := (List.range 16).map fun i =>
    ((key.getD i 0).toUInt32 <<< 23) ||| ((D.getD i 0) <<< 8) ||| (iv.getD i 0).toUInt32
  let st0 : State := { s := s, r1 := 0, r2 := 0 }
  let st1 := (List.range 32).foldl (fun st _ => initRound st) st0
  let (x0, x1, x2, _) := bitReorg st1
  let (_, st2) := nlf st1 x0 x1 x2
  { st2 with s := lfsrWork st1.s }

/-- Produce one 32-bit keystream word and advance the state. -/
def step (st : State) : UInt32 × State :=
  let (x0, x1, x2, x3) := bitReorg st
  let (w, st') := nlf st x0 x1 x2
  (w ^^^ x3, { st' with s := lfsrWork st.s })

/-- The first `n` keystream words under `key` and `iv`. -/
def keystreamWords (key iv : List UInt8) (n : Nat) : List UInt32 :=
  let rec go : Nat → State → List UInt32
    | 0, _ => []
    | k + 1, st => let (z, st') := step st; z :: go k st'
  go n (init key iv)

/-- ZUC keystream generation (TS 35.221 / SAGE document 2): the first `n`
32-bit words of the keystream for a 128-bit key and 128-bit IV. -/
def zuc (key iv : List UInt8) (n : Nat) : List UInt32 := keystreamWords key iv n

/-! ## EEA3 / EIA3 -/

/-- Number of 32-bit words needed for `bits` bits. -/
def words (bits : Nat) : Nat := (bits + 31) / 32

/-- Big-endian byte rendering of a list of words. -/
def wordsToBytes (ws : List UInt32) : List UInt8 := ws.flatMap u32ToBE

/-- The first `n` bytes of the ZUC keystream. -/
def keystreamBytes (key iv : List UInt8) (n : Nat) : List UInt8 :=
  (wordsToBytes (zuc key iv (words (8 * n)))).take n

/-- IV of 128-EEA3: `COUNT || BEARER || DIRECTION || 0^26` repeated twice. -/
def eeaIV (count : UInt32) (bearer : UInt8) (dir : Bool) : List UInt8 :=
  let h := u32ToBE count ++
    [((bearer &&& 0x1F) <<< 3) ||| (if dir then 4 else 0), 0, 0, 0]
  h ++ h

/-- IV of 128-EIA3 (TS 35.222): as for EEA3 except that the direction bit is
also XORed into bytes 8 and 14. -/
def eiaIV (count : UInt32) (bearer : UInt8) (dir : Bool) : List UInt8 :=
  let c := u32ToBE count
  let d : UInt8 := if dir then 0x80 else 0
  [c[0]!, c[1]!, c[2]!, c[3]!, (bearer &&& 0x1F) <<< 3, 0, 0, 0,
   c[0]! ^^^ d, c[1]!, c[2]!, c[3]!, (bearer &&& 0x1F) <<< 3, 0, 0 ^^^ d, 0]

/-- Mask selecting the first `len` bits of a byte string of `n` bytes. -/
def bitMask (len n : Nat) : List UInt8 :=
  (List.range n).map fun i =>
    if 8 * (i + 1) ≤ len then 0xFF
    else if len ≤ 8 * i then 0x00
    else (0xFF : UInt8) <<< (UInt8.ofNat (8 - (len - 8 * i)))

/-- Zero every bit of `m` at position `len` or beyond. -/
def maskBits (len : Nat) (m : List UInt8) : List UInt8 :=
  List.zipWith (· &&& ·) m (bitMask len m.length)

/-- 128-EEA3 (also 128-NEA3): XOR the first `len` bits of `m` with the ZUC
keystream; the bits of the result beyond `len` are zero. The same function
encrypts and decrypts. -/
def eea3 (key : List UInt8) (count : UInt32) (bearer : UInt8) (dir : Bool)
    (len : Nat) (m : List UInt8) : List UInt8 :=
  maskBits len (xorBytes m (keystreamBytes key (eeaIV count bearer dir) m.length))

/-- Bit `i` of a byte string (bit 0 is the most significant bit of byte 0). -/
def getBit (m : List UInt8) (i : Nat) : Bool :=
  ((m.getD (i / 8) 0) >>> (UInt8.ofNat (7 - i % 8))) &&& 1 == 1

/-- The 32-bit word made of the keystream bits `i .. i+31`. -/
def getWord (z : List UInt32) (i : Nat) : UInt32 :=
  let a := z.getD (i / 32) 0
  let b := z.getD (i / 32 + 1) 0
  let k := UInt32.ofNat (i % 32)
  if k == 0 then a else (a <<< k) ||| (b >>> (32 - k))

/-- 128-EIA3 (also 128-NIA3): the 32-bit MAC of the first `len` bits of `m`. -/
def eia3 (key : List UInt8) (count : UInt32) (bearer : UInt8) (dir : Bool)
    (len : Nat) (m : List UInt8) : UInt32 :=
  let l := words len + 2
  let z := zuc key (eiaIV count bearer dir) l
  let t := (List.range len).foldl
    (fun t i => if getBit m i then t ^^^ getWord z i else t) (0 : UInt32)
  (t ^^^ getWord z len) ^^^ z.getD (l - 1) 0

/-! ## 5G aliases: 128-NEA3 / 128-NIA3 (TS 33.501 Annex D) -/

/-- 128-NEA3 is identical to 128-EEA3 (TS 33.501 D.2.1.4). The `dir` flag is
`false` for uplink and `true` for downlink. -/
def nea3 (key : List UInt8) (count : UInt32) (bearer : UInt8) (dir : Bool)
    (len : Nat) (m : List UInt8) : List UInt8 :=
  eea3 key count bearer dir len m

/-- 128-NIA3 is identical to 128-EIA3 (TS 33.501 D.3.1.4); MAC-I / NAS-MAC. -/
def nia3 (key : List UInt8) (count : UInt32) (bearer : UInt8) (dir : Bool)
    (len : Nat) (m : List UInt8) : UInt32 :=
  eia3 key count bearer dir len m

/-- NEA0 keystream: all zeroes, of exactly the requested length in bytes. -/
@[req "REQ-33501-D.1-001" "REQ-33501-D.1-002"]
def nea0Keystream (length : Nat) : List UInt8 := List.replicate length 0

/-- NEA0 ciphering is the identity (XOR with the all-zero keystream). -/
@[req "REQ-33501-D.1-003"]
def nea0 (m : List UInt8) : List UInt8 := xorBytes m (nea0Keystream m.length)

/-- NIA0: the 32-bit MAC-I / NAS-MAC is all zeroes. -/
@[req "REQ-33501-D.1-004"]
def nia0 (_m : List UInt8) : UInt32 := 0

/-! ## Properties -/

theorem zuc_go_prefix (m n : Nat) (st : State) (h : m ≤ n) :
    keystreamWords.go m st = (keystreamWords.go n st).take m := by
  induction m generalizing n st with
  | zero => simp [keystreamWords.go]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => simp [keystreamWords.go, ← ih n _ (by omega)]

theorem byte_mask_xor (a k m : UInt8) :
    ((((a ^^^ k) &&& m) ^^^ k) &&& m) = a &&& m := by
  apply UInt8.eq_of_toBitVec_eq
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_xor]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp [BitVec.getElem_and, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases k.toBitVec[i] <;> cases m.toBitVec[i] <;> simp

theorem zuc_go_length (n : Nat) (st : State) :
    (keystreamWords.go n st).length = n := by
  induction n generalizing st with
  | zero => simp [keystreamWords.go]
  | succ k ih => simp [keystreamWords.go, ih]

theorem zuc_length (key iv : List UInt8) (n : Nat) : (zuc key iv n).length = n :=
  zuc_go_length n _

theorem wordsToBytes_length (ws : List UInt32) : (wordsToBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => simp [wordsToBytes]
  | cons w r ih =>
    simp only [wordsToBytes, List.flatMap_cons, List.length_append, u32ToBE, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- The keystream length is exactly the requested one. -/
theorem keystreamBytes_length (key iv : List UInt8) (n : Nat) :
    (keystreamBytes key iv n).length = n := by
  simp only [keystreamBytes, List.length_take, wordsToBytes_length, zuc_length, words]
  omega

theorem wordsToBytes_take (k : Nat) (ws : List UInt32) :
    wordsToBytes (ws.take k) = (wordsToBytes ws).take (4 * k) := by
  induction ws generalizing k with
  | nil => simp [wordsToBytes]
  | cons w r ih =>
    cases k with
    | zero => simp [wordsToBytes]
    | succ k =>
      have h4 : (u32ToBE w).length = 4 := by simp [u32ToBE]
      have e : 4 * (k + 1) = (u32ToBE w).length + 4 * k := by omega
      simp only [wordsToBytes, List.take_succ_cons, List.flatMap_cons] at ih ⊢
      rw [e, List.take_length_add_append, ih k]

/-- LENGTH affects only the length of the keystream block, not the bits in it: a
shorter keystream is a prefix of a longer one. -/
@[req "REQ-33501-D.2.1.1-003"]
theorem keystreamBytes_prefix (key iv : List UInt8) (m n : Nat) (h : m ≤ n) :
    keystreamBytes key iv m = (keystreamBytes key iv n).take m := by
  have hw : words (8 * m) ≤ words (8 * n) := by simp only [words]; omega
  have hz : zuc key iv (words (8 * m)) = (zuc key iv (words (8 * n))).take (words (8 * m)) :=
    zuc_go_prefix _ _ _ hw
  have hm : m ≤ 4 * words (8 * m) := by simp only [words]; omega
  simp only [keystreamBytes]
  rw [hz, wordsToBytes_take, List.take_take, List.take_take, Nat.min_eq_left hm,
    Nat.min_eq_left h]

theorem length_xorBytes {a b : List UInt8} (h : a.length = b.length) :
    (xorBytes a b).length = a.length := by
  simp [xorBytes, h]

theorem length_bitMask (len n : Nat) : (bitMask len n).length = n := by
  simp [bitMask]

theorem length_maskBits (len : Nat) (m : List UInt8) : (maskBits len m).length = m.length := by
  simp [maskBits, length_bitMask]

theorem maskBits_getElem (len : Nat) (m : List UInt8) (i : Nat) (hi : i < (maskBits len m).length) :
    (maskBits len m)[i] = m[i]'(by rw [length_maskBits] at hi; exact hi) &&&
      (bitMask len m.length)[i]'(by rw [length_bitMask]; rw [length_maskBits] at hi; exact hi) := by
  simp [maskBits]

theorem xorBytes_getElem (a b : List UInt8) (i : Nat) (hi : i < (xorBytes a b).length) :
    (xorBytes a b)[i] = a[i]'(by simp [xorBytes] at hi; omega) ^^^
      b[i]'(by simp [xorBytes] at hi; omega) := by
  simp [xorBytes]

/-- Masking and XOR with a common keystream: the core of EEA3 involution. -/
theorem mask_xor_xor (len : Nat) (a k : List UInt8) (h : k.length = a.length) :
    maskBits len (xorBytes (maskBits len (xorBytes a k)) k) = maskBits len a := by
  have h1 : (xorBytes a k).length = a.length := length_xorBytes h.symm
  have h2 : (maskBits len (xorBytes a k)).length = a.length := by
    rw [length_maskBits, h1]
  have h3 : (xorBytes (maskBits len (xorBytes a k)) k).length = a.length := by
    rw [length_xorBytes (by rw [h2, h]), h2]
  apply List.ext_getElem
  · rw [length_maskBits, length_maskBits, h3]
  · intro i hi hi'
    rw [maskBits_getElem, maskBits_getElem, xorBytes_getElem, maskBits_getElem,
      xorBytes_getElem]
    simp only [h3, h1]
    exact byte_mask_xor _ _ _

/-- 128-EEA3 / 128-NEA3 decryption is encryption again: applying the
algorithm twice with the same parameters yields the plaintext with every bit
beyond `len` cleared. -/
@[req "REQ-33501-D.2.1.1-002"]
theorem eea3_involutive (key : List UInt8) (count : UInt32) (bearer : UInt8) (dir : Bool)
    (len : Nat) (m : List UInt8) :
    eea3 key count bearer dir len (eea3 key count bearer dir len m)
      = maskBits len m := by
  have hk := keystreamBytes_length key (eeaIV count bearer dir) m.length
  unfold eea3
  have hl : (maskBits len (xorBytes m (keystreamBytes key (eeaIV count bearer dir) m.length))).length
      = m.length := by
    rw [length_maskBits, length_xorBytes hk.symm]
  rw [hl]
  exact mask_xor_xor len m _ hk

/-- Decryption inverts encryption for every plaintext whose bits beyond `len`
are zero (the padding bits of the last byte). -/
theorem eea3_decrypt_encrypt (key : List UInt8) (count : UInt32) (bearer : UInt8) (dir : Bool)
    (len : Nat) (m : List UInt8) (h : maskBits len m = m) :
    eea3 key count bearer dir len (eea3 key count bearer dir len m) = m := by
  rw [eea3_involutive, h]

/-- The same for 128-NEA3. -/
theorem nea3_decrypt_encrypt (key : List UInt8) (count : UInt32) (bearer : UInt8) (dir : Bool)
    (len : Nat) (m : List UInt8) (h : maskBits len m = m) :
    nea3 key count bearer dir len (nea3 key count bearer dir len m) = m :=
  eea3_decrypt_encrypt key count bearer dir len m h

/-- NEA0 does not change the message. -/
theorem nea0_id (m : List UInt8) : nea0 m = m := by
  unfold nea0 nea0Keystream xorBytes
  induction m with
  | nil => rfl
  | cons x r ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons]
    have : x ^^^ 0 = x := by apply UInt8.eq_of_toBitVec_eq; simp
    rw [this]
    rw [ih]

end FiveGLean.Crypto.Zuc
