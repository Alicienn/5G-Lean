/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Crypto.Bytes

/-!
# SNOW 3G, UEA2/UIA2 (f8, f9) and 5G 128-NEA1 / 128-NIA1

Computable model of

* the SNOW 3G keystream generator (TS 35.216, which refers to the ETSI SAGE
  specification, document 2),
* the UEA2 confidentiality function `f8` and the UIA2 integrity function `f9`
  (TS 35.215, ETSI SAGE document 1),
* 128-NEA1 and 128-NIA1 of TS 33.501 Annex D (clauses D.2.1.4 and D.3.1.4,
  "identical to 128-EEA1 / 128-EIA1" of TS 33.401 Annex B, which are `f8` and
  `f9` instantiated as below).

The 3GPP documents TS 35.215/216/217 only point to the ETSI SAGE documents
and contain no technical text, so the algorithm definitions below are taken
from the ETSI SAGE specification and validated against the implementors' test
data (see `FiveGLean.Crypto.Snow3GTests`). Byte strings are `List UInt8`;
words are big-endian. The key and the IV are 16-byte strings; the first four
bytes are the most significant word (`k3`, resp. `IV3`).

Bit strings are byte strings with a separate bit length `bitLen`: bits are
numbered from the most significant bit of the first byte. Bits of the last byte
beyond `bitLen` are ignored by `f9`; `f8` does not touch them (the output bits
beyond `bitLen` are unspecified).
-/

namespace FiveGLean.Crypto.Snow3G

open FiveGLean.Crypto

/-! ## Constants -/

/-- The AES S-box `S_R`. -/
def sr : Array UInt8 := #[
  0x63, 0x7C, 0x77, 0x7B, 0xF2, 0x6B, 0x6F, 0xC5, 0x30, 0x01, 0x67, 0x2B, 0xFE, 0xD7, 0xAB, 0x76,
  0xCA, 0x82, 0xC9, 0x7D, 0xFA, 0x59, 0x47, 0xF0, 0xAD, 0xD4, 0xA2, 0xAF, 0x9C, 0xA4, 0x72, 0xC0,
  0xB7, 0xFD, 0x93, 0x26, 0x36, 0x3F, 0xF7, 0xCC, 0x34, 0xA5, 0xE5, 0xF1, 0x71, 0xD8, 0x31, 0x15,
  0x04, 0xC7, 0x23, 0xC3, 0x18, 0x96, 0x05, 0x9A, 0x07, 0x12, 0x80, 0xE2, 0xEB, 0x27, 0xB2, 0x75,
  0x09, 0x83, 0x2C, 0x1A, 0x1B, 0x6E, 0x5A, 0xA0, 0x52, 0x3B, 0xD6, 0xB3, 0x29, 0xE3, 0x2F, 0x84,
  0x53, 0xD1, 0x00, 0xED, 0x20, 0xFC, 0xB1, 0x5B, 0x6A, 0xCB, 0xBE, 0x39, 0x4A, 0x4C, 0x58, 0xCF,
  0xD0, 0xEF, 0xAA, 0xFB, 0x43, 0x4D, 0x33, 0x85, 0x45, 0xF9, 0x02, 0x7F, 0x50, 0x3C, 0x9F, 0xA8,
  0x51, 0xA3, 0x40, 0x8F, 0x92, 0x9D, 0x38, 0xF5, 0xBC, 0xB6, 0xDA, 0x21, 0x10, 0xFF, 0xF3, 0xD2,
  0xCD, 0x0C, 0x13, 0xEC, 0x5F, 0x97, 0x44, 0x17, 0xC4, 0xA7, 0x7E, 0x3D, 0x64, 0x5D, 0x19, 0x73,
  0x60, 0x81, 0x4F, 0xDC, 0x22, 0x2A, 0x90, 0x88, 0x46, 0xEE, 0xB8, 0x14, 0xDE, 0x5E, 0x0B, 0xDB,
  0xE0, 0x32, 0x3A, 0x0A, 0x49, 0x06, 0x24, 0x5C, 0xC2, 0xD3, 0xAC, 0x62, 0x91, 0x95, 0xE4, 0x79,
  0xE7, 0xC8, 0x37, 0x6D, 0x8D, 0xD5, 0x4E, 0xA9, 0x6C, 0x56, 0xF4, 0xEA, 0x65, 0x7A, 0xAE, 0x08,
  0xBA, 0x78, 0x25, 0x2E, 0x1C, 0xA6, 0xB4, 0xC6, 0xE8, 0xDD, 0x74, 0x1F, 0x4B, 0xBD, 0x8B, 0x8A,
  0x70, 0x3E, 0xB5, 0x66, 0x48, 0x03, 0xF6, 0x0E, 0x61, 0x35, 0x57, 0xB9, 0x86, 0xC1, 0x1D, 0x9E,
  0xE1, 0xF8, 0x98, 0x11, 0x69, 0xD9, 0x8E, 0x94, 0x9B, 0x1E, 0x87, 0xE9, 0xCE, 0x55, 0x28, 0xDF,
  0x8C, 0xA1, 0x89, 0x0D, 0xBF, 0xE6, 0x42, 0x68, 0x41, 0x99, 0x2D, 0x0F, 0xB0, 0x54, 0xBB, 0x16]

def sq : Array UInt8 := #[
  0x25, 0x24, 0x73, 0x67, 0xD7, 0xAE, 0x5C, 0x30, 0xA4, 0xEE, 0x6E, 0xCB, 0x7D, 0xB5, 0x82, 0xDB,
  0xE4, 0x8E, 0x48, 0x49, 0x4F, 0x5D, 0x6A, 0x78, 0x70, 0x88, 0xE8, 0x5F, 0x5E, 0x84, 0x65, 0xE2,
  0xD8, 0xE9, 0xCC, 0xED, 0x40, 0x2F, 0x11, 0x28, 0x57, 0xD2, 0xAC, 0xE3, 0x4A, 0x15, 0x1B, 0xB9,
  0xB2, 0x80, 0x85, 0xA6, 0x2E, 0x02, 0x47, 0x29, 0x07, 0x4B, 0x0E, 0xC1, 0x51, 0xAA, 0x89, 0xD4,
  0xCA, 0x01, 0x46, 0xB3, 0xEF, 0xDD, 0x44, 0x7B, 0xC2, 0x7F, 0xBE, 0xC3, 0x9F, 0x20, 0x4C, 0x64,
  0x83, 0xA2, 0x68, 0x42, 0x13, 0xB4, 0x41, 0xCD, 0xBA, 0xC6, 0xBB, 0x6D, 0x4D, 0x71, 0x21, 0xF4,
  0x8D, 0xB0, 0xE5, 0x93, 0xFE, 0x8F, 0xE6, 0xCF, 0x43, 0x45, 0x31, 0x22, 0x37, 0x36, 0x96, 0xFA,
  0xBC, 0x0F, 0x08, 0x52, 0x1D, 0x55, 0x1A, 0xC5, 0x4E, 0x23, 0x69, 0x7A, 0x92, 0xFF, 0x5B, 0x5A,
  0xEB, 0x9A, 0x1C, 0xA9, 0xD1, 0x7E, 0x0D, 0xFC, 0x50, 0x8A, 0xB6, 0x62, 0xF5, 0x0A, 0xF8, 0xDC,
  0x03, 0x3C, 0x0C, 0x39, 0xF1, 0xB8, 0xF3, 0x3D, 0xF2, 0xD5, 0x97, 0x66, 0x81, 0x32, 0xA0, 0x00,
  0x06, 0xCE, 0xF6, 0xEA, 0xB7, 0x17, 0xF7, 0x8C, 0x79, 0xD6, 0xA7, 0xBF, 0x8B, 0x3F, 0x1F, 0x53,
  0x63, 0x75, 0x35, 0x2C, 0x60, 0xFD, 0x27, 0xD3, 0x94, 0xA5, 0x7C, 0xA1, 0x05, 0x58, 0x2D, 0xBD,
  0xD9, 0xC7, 0xAF, 0x6B, 0x54, 0x0B, 0xE0, 0x38, 0x04, 0xC8, 0x9D, 0xE7, 0x14, 0xB1, 0x87, 0x9C,
  0xDF, 0x6F, 0xF9, 0xDA, 0x2A, 0xC4, 0x59, 0x16, 0x74, 0x91, 0xAB, 0x26, 0x61, 0x76, 0x34, 0x2B,
  0xAD, 0x99, 0xFB, 0x72, 0xEC, 0x33, 0x12, 0xDE, 0x98, 0x3B, 0xC0, 0x9B, 0x3E, 0x18, 0x10, 0x3A,
  0x56, 0xE1, 0x77, 0xC9, 0x1E, 0x9E, 0x95, 0xA3, 0x90, 0x19, 0xA8, 0x6C, 0x09, 0xD0, 0xF0, 0x86]

/-- `MULx(V, c)`: multiplication by `x` in GF(2^8) with reduction constant `c`. -/
def mulx (v c : UInt8) : UInt8 :=
  if v &&& 0x80 != 0 then (v <<< 1) ^^^ c else v <<< 1

/-- `MULxPOW(V, i, c)`: `i`-fold application of `MULx`. -/
def mulxPow (v c : UInt8) : Nat → UInt8
  | 0 => v
  | i + 1 => mulx (mulxPow v c i) c

/-- `MULalpha(c)`: multiplication by `alpha` in GF(2^32), as a 32-bit word. -/
def mulAlpha (c : UInt8) : UInt32 :=
  (mulxPow c 0xA9 23).toUInt32 <<< 24 ||| (mulxPow c 0xA9 245).toUInt32 <<< 16 |||
  (mulxPow c 0xA9 48).toUInt32 <<< 8 ||| (mulxPow c 0xA9 239).toUInt32

/-- `DIValpha(c)`: division by `alpha` in GF(2^32), as a 32-bit word. -/
def divAlpha (c : UInt8) : UInt32 :=
  (mulxPow c 0xA9 16).toUInt32 <<< 24 ||| (mulxPow c 0xA9 39).toUInt32 <<< 16 |||
  (mulxPow c 0xA9 6).toUInt32 <<< 8 ||| (mulxPow c 0xA9 64).toUInt32

/-- Shared shape of the transformations `S1` and `S2`: a byte substitution by
`box` followed by the 4x4 mixing matrix over GF(2^8) with reduction `c`. -/
def sTransform (box : Array UInt8) (c : UInt8) (w : UInt32) : UInt32 :=
  let a := box[(w >>> 24).toUInt8.toNat]!
  let b := box[(w >>> 16).toUInt8.toNat]!
  let d := box[(w >>> 8).toUInt8.toNat]!
  let e := box[w.toUInt8.toNat]!
  let r0 := mulx a c ^^^ b ^^^ d ^^^ (mulx e c ^^^ e)
  let r1 := (mulx a c ^^^ a) ^^^ mulx b c ^^^ d ^^^ e
  let r2 := a ^^^ (mulx b c ^^^ b) ^^^ mulx d c ^^^ e
  let r3 := a ^^^ b ^^^ (mulx d c ^^^ d) ^^^ mulx e c
  r0.toUInt32 <<< 24 ||| r1.toUInt32 <<< 16 ||| r2.toUInt32 <<< 8 ||| r3.toUInt32

/-- `S1`: Rijndael S-box with the AES MixColumn matrix (reduction `0x1B`). -/
def s1 (w : UInt32) : UInt32 := sTransform sr 0x1B w

/-- `S2`: the S-box `S_Q` with the analogous matrix (reduction `0x69`). -/
def s2 (w : UInt32) : UInt32 := sTransform sq 0x69 w

/-! ## Generator -/

/-- Generator state: the LFSR cells `s0 … s15` (head is `s0`) and the three
FSM registers. -/
structure State where
  s : List UInt32
  r1 : UInt32
  r2 : UInt32
  r3 : UInt32
  deriving Repr, DecidableEq

/-- LFSR cell `s_i` (0 if out of range). -/
def State.cell (st : State) (i : Nat) : UInt32 := st.s.getD i 0

/-- Output word `F` of the FSM. -/
def State.fsmOut (st : State) : UInt32 := (st.cell 15 + st.r1) ^^^ st.r2

/-- One FSM clock. -/
def State.fsmNext (st : State) : State :=
  { st with r1 := st.r2 + (st.r3 ^^^ st.cell 5), r2 := s1 st.r1, r3 := s2 st.r2 }

/-- Feedback value of the LFSR (without the FSM word). -/
def State.feedback (st : State) : UInt32 :=
  (st.cell 0 <<< 8) ^^^ mulAlpha (st.cell 0 >>> 24).toUInt8 ^^^ st.cell 2 ^^^
  (st.cell 11 >>> 8) ^^^ divAlpha (st.cell 11).toUInt8

/-- LFSR clock in initialization mode (the FSM word `f` is added). -/
def State.lfsrInit (st : State) (f : UInt32) : State :=
  { st with s := st.s.tail ++ [st.feedback ^^^ f] }

/-- LFSR clock in keystream mode. -/
def State.lfsrKey (st : State) : State :=
  { st with s := st.s.tail ++ [st.feedback] }

/-- Initial LFSR contents for the key words `k0 … k3` and IV words
`iv0 … iv3`. -/
def initLFSR (k0 k1 k2 k3 iv0 iv1 iv2 iv3 : UInt32) : List UInt32 :=
  let ones : UInt32 := 0xFFFFFFFF
  [k0 ^^^ ones, k1 ^^^ ones, k2 ^^^ ones, k3 ^^^ ones,
   k0, k1, k2, k3,
   k0 ^^^ ones, k1 ^^^ ones ^^^ iv3, k2 ^^^ ones ^^^ iv2, k3 ^^^ ones,
   k0 ^^^ iv1, k1, k2, k3 ^^^ iv0]

/-- Initialization: load the key words `[k0, k1, k2, k3]` and the IV words
`[iv0, iv1, iv2, iv3]`, then 32 clocks in initialization mode, then one FSM
clock and one LFSR clock in keystream mode whose output is discarded. Lists of
the wrong length give the all-zero state. -/
def init (key iv : List UInt32) : State :=
  match key, iv with
  | [k0, k1, k2, k3], [iv0, iv1, iv2, iv3] =>
    let st : State := { s := initLFSR k0 k1 k2 k3 iv0 iv1 iv2 iv3, r1 := 0, r2 := 0, r3 := 0 }
    let st := (List.range 32).foldl (fun st _ => (st.fsmNext).lfsrInit st.fsmOut) st
    st.fsmNext.lfsrKey
  | _, _ => { s := List.replicate 16 0, r1 := 0, r2 := 0, r3 := 0 }

/-- The first `n` keystream words from state `st` (already initialized). -/
def words : Nat → State → List UInt32
  | 0, _ => []
  | n + 1, st => (st.fsmOut ^^^ st.cell 0) :: words n st.fsmNext.lfsrKey

/-- SNOW 3G keystream of `n` 32-bit words for the key words `[k0 … k3]` and
the IV words `[iv0 … iv3]` (the order in which the implementors' test data of
TS 35.217 lists them). -/
def keystream (key iv : List UInt32) (n : Nat) : List UInt32 := words n (init key iv)

/-- Keystream as big-endian bytes. -/
def keystreamBytes (key iv : List UInt32) (n : Nat) : List UInt8 :=
  (keystream key iv n).flatMap u32ToBE

/-- Key words `[k0, k1, k2, k3]` of a 16-byte key as used by `f8` and `f9`:
the first four bytes form `k3`. -/
def keyWords (key : List UInt8) : List UInt32 := (beToU32s key).reverse

/-- Clear the bits of the last byte that lie beyond `bitLen` (the reference
implementation does this for the output of `f8` and for the input of `f9`). -/
def maskTail (bitLen : Nat) (l : List UInt8) : List UInt8 :=
  if bitLen % 8 = 0 then l
  else l.mapIdx fun i b =>
    if i + 1 = (bitLen + 7) / 8 then b &&& (0xFF <<< (8 - bitLen % 8).toUInt8) else b

/-! ## f8 (UEA2 confidentiality) and 128-NEA1 -/

/-- The IV words `[IV0, IV1, IV2, IV3]` of `f8`: `IV3 = COUNT`,
`IV2 = BEARER << 27 | DIRECTION << 26`, `IV1 = IV3`, `IV0 = IV2`. -/
def f8IV (count bearer dir : UInt32) : List UInt32 :=
  let iv2 := ((bearer &&& 0x1F) <<< 27) ||| ((dir &&& 1) <<< 26)
  [iv2, count, iv2, count]

/-- `f8`: XOR the first `⌈bitLen/8⌉` bytes of `msg` with the keystream of
`⌈bitLen/32⌉` words and clear the bits beyond `bitLen`. Encryption and
decryption are the same function. -/
def f8 (key : List UInt8) (count bearer dir : UInt32) (bitLen : Nat) (msg : List UInt8) :
    List UInt8 :=
  maskTail bitLen <| xorBytes (msg.take ((bitLen + 7) / 8))
    (keystreamBytes (keyWords key) (f8IV count bearer dir) ((bitLen + 31) / 32))

/-- 128-NEA1 (TS 33.501 D.2.1.4): identical to 128-EEA1, that is `f8` with
`COUNT`, `BEARER`, `DIRECTION` and `LENGTH` as input parameters. -/
@[req "REQ-33501-D.2.1.1-001" "REQ-33501-D.2.1.1-002" "REQ-33501-D.2.1.1-003"]
def nea1 (key : List UInt8) (count bearer dir : UInt32) (bitLen : Nat) (msg : List UInt8) :
    List UInt8 :=
  f8 key count bearer dir bitLen msg

/-! ## f9 (UIA2 integrity) and 128-NIA1 -/

/-- The IV words `[IV0, IV1, IV2, IV3]` of `f9`: `IV3 = COUNT`, `IV2 = FRESH`,
`IV1 = COUNT xor (DIRECTION << 31)`, `IV0 = FRESH xor (DIRECTION << 15)`. -/
def f9IV (count fresh dir : UInt32) : List UInt32 :=
  let d := dir &&& 1
  [fresh ^^^ (d <<< 15), count ^^^ (d <<< 31), fresh, count]

/-- Multiplication by `x` in GF(2^64) (reduction constant `c`). -/
def mul64x (v c : UInt64) : UInt64 :=
  if v &&& 0x8000000000000000 != 0 then (v <<< 1) ^^^ c else v <<< 1

/-- `MUL64(V, P, c)`: product of `V` and `P` in GF(2^64), by shift and add. -/
def mul64 (v p c : UInt64) : UInt64 :=
  ((List.range 64).foldl
    (fun (acc : UInt64 × UInt64) i =>
      (if (p >>> i.toUInt64) &&& 1 != 0 then acc.1 ^^^ acc.2 else acc.1, mul64x acc.2 c))
    (0, v)).1

/-- Big-endian 64-bit words from bytes (length truncated to a multiple of 8). -/
def beToU64s : List UInt8 → List UInt64
  | a :: b :: c :: d :: e :: f :: g :: h :: r =>
    ((a.toUInt64 <<< 56) ||| (b.toUInt64 <<< 48) ||| (c.toUInt64 <<< 40) |||
      (d.toUInt64 <<< 32) ||| (e.toUInt64 <<< 24) ||| (f.toUInt64 <<< 16) |||
      (g.toUInt64 <<< 8) ||| h.toUInt64) :: beToU64s r
  | _ => []

/-- The message of `bitLen` bits as `⌈bitLen/64⌉` 64-bit blocks, zero-padded;
bits beyond `bitLen` are cleared. -/
def f9Blocks (bitLen : Nat) (msg : List UInt8) : List UInt64 :=
  let nb := (bitLen + 7) / 8
  let bytes := maskTail bitLen (msg.take nb ++ List.replicate (nb - msg.length) 0)
  beToU64s (bytes ++ List.replicate (8 * ((bitLen + 63) / 64) - nb) 0)

/-- `f9`: the 32-bit MAC (as 4 big-endian bytes). -/
def f9 (key : List UInt8) (count fresh dir : UInt32) (bitLen : Nat) (msg : List UInt8) :
    List UInt8 :=
  match keystream (keyWords key) (f9IV count fresh dir) 5 with
  | [z0, z1, z2, z3, z4] =>
    let p : UInt64 := (z0.toUInt64 <<< 32) ||| z1.toUInt64
    let q : UInt64 := (z2.toUInt64 <<< 32) ||| z3.toUInt64
    let eval := (f9Blocks bitLen msg).foldl (fun e m => mul64 (e ^^^ m) p 0x1B) 0
    let eval := mul64 (eval ^^^ bitLen.toUInt64) q 0x1B
    u32ToBE ((eval >>> 32).toUInt32 ^^^ z4)
  | _ => []

/-- 128-NIA1 (TS 33.501 D.3.1.4): identical to 128-EIA1, that is `f9` with
`FRESH = BEARER << 27`. The result is the 32-bit MAC-I / NAS-MAC. -/
@[req "REQ-33501-D.3.1.1-001"]
def nia1 (key : List UInt8) (count bearer dir : UInt32) (bitLen : Nat) (msg : List UInt8) :
    List UInt8 :=
  f9 key count ((bearer &&& 0x1F) <<< 27) dir bitLen msg

/-! ## Properties -/

theorem u8_xor_cancel (a b : UInt8) : a ^^^ b ^^^ b = a := by
  rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

theorem u8_mask (a k mk : UInt8) (h : a &&& mk = a) :
    (((a ^^^ k) &&& mk) ^^^ k) &&& mk = a := by
  have h' := congrArg UInt8.toBitVec h
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_xor] at h' ⊢
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have := congrArg (fun v => v[i]'hi) h'
  simp only [BitVec.getElem_and, BitVec.getElem_xor] at this ⊢
  revert this
  cases a.toBitVec[i] <;> cases k.toBitVec[i] <;> cases mk.toBitVec[i] <;> simp

theorem xorBytes_length (a b : List UInt8) :
    (xorBytes a b).length = min a.length b.length := by
  simp [xorBytes]

theorem xorBytes_xorBytes (a b : List UInt8) (h : a.length ≤ b.length) :
    xorBytes (xorBytes a b) b = a := by
  induction a generalizing b with
  | nil => simp [xorBytes]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have h' : xs.length ≤ ys.length := by simpa using h
      have := ih ys h'
      simp only [xorBytes, List.zipWith_cons_cons] at this ⊢
      rw [this]
      congr 1
      exact u8_xor_cancel _ _

theorem words_length (n : Nat) (st : State) : (words n st).length = n := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih => simp [words, ih]

theorem keystreamBytes_length (key iv : List UInt32) (n : Nat) :
    (keystreamBytes key iv n).length = 4 * n := by
  have : ∀ l : List UInt32, (l.flatMap u32ToBE).length = 4 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, ih, u32ToBE]; omega
  simp [keystreamBytes, this, keystream, words_length]

theorem maskTail_length (bitLen : Nat) (l : List UInt8) :
    (maskTail bitLen l).length = l.length := by
  unfold maskTail; split <;> simp

/-- `f8` is an involution on messages of exactly `⌈bitLen/8⌉` bytes whose
bits beyond `bitLen` are zero: decryption is encryption with the same
parameters. -/
theorem f8_involutive (key : List UInt8) (count bearer dir : UInt32) (bitLen : Nat)
    (msg : List UInt8) (h : msg.length = (bitLen + 7) / 8) (hm : maskTail bitLen msg = msg) :
    f8 key count bearer dir bitLen (f8 key count bearer dir bitLen msg) = msg := by
  have hks := keystreamBytes_length (keyWords key) (f8IV count bearer dir) ((bitLen + 31) / 32)
  generalize hk : keystreamBytes (keyWords key) (f8IV count bearer dir) ((bitLen + 31) / 32) = ks at hks
  have hx : (xorBytes msg ks).length = (bitLen + 7) / 8 := by
    rw [xorBytes_length, h, hks]; omega
  have hf : f8 key count bearer dir bitLen msg = maskTail bitLen (xorBytes msg ks) := by
    unfold f8; rw [hk, List.take_of_length_le (by omega)]
  have hl : (maskTail bitLen (xorBytes msg ks)).length = (bitLen + 7) / 8 := by
    rw [maskTail_length, hx]
  have hg : f8 key count bearer dir bitLen (maskTail bitLen (xorBytes msg ks)) =
      maskTail bitLen (xorBytes (maskTail bitLen (xorBytes msg ks)) ks) := by
    unfold f8; rw [hk, List.take_of_length_le (by omega)]
  rw [hf, hg]
  by_cases hr : bitLen % 8 = 0
  · simp only [maskTail, hr, ite_true]
    exact xorBytes_xorBytes _ _ (by rw [h, hks]; omega)
  · apply List.ext_getElem
    · rw [maskTail_length, xorBytes_length, maskTail_length, hx, hks, h]; omega
    · intro i h1 h2
      have hmi := congrArg (fun l => l[i]?) hm
      simp only [maskTail, hr, ite_false, List.getElem?_mapIdx] at hmi
      have hmsg : i < msg.length := h2
      have hksi : i < ks.length := by rw [hks]; omega
      simp only [maskTail, hr, ite_false, List.getElem_mapIdx, xorBytes,
        List.getElem_zipWith] at hmi ⊢
      rw [List.getElem?_eq_getElem hmsg] at hmi
      simp only [Option.map_some, Option.some.injEq] at hmi
      by_cases hi : i + 1 = (bitLen + 7) / 8
      · simp only [hi, ↓reduceIte] at hmi ⊢
        exact u8_mask _ _ _ hmi
      · simp only [hi, ↓reduceIte]
        exact u8_xor_cancel _ _

theorem nea1_involutive (key : List UInt8) (count bearer dir : UInt32) (bitLen : Nat)
    (msg : List UInt8) (h : msg.length = (bitLen + 7) / 8) (hm : maskTail bitLen msg = msg) :
    nea1 key count bearer dir bitLen (nea1 key count bearer dir bitLen msg) = msg :=
  f8_involutive key count bearer dir bitLen msg h hm

end FiveGLean.Crypto.Snow3G
