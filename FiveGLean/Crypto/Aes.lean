/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Crypto.Bytes

/-!
# AES-128, AES-CMAC and AES-CTR

* AES-128 block cipher: FIPS 197 (the S-box is computed from its definition in
  clause 5.1.1: multiplicative inverse in GF(2^8) followed by the affine map).
* AES-CMAC: RFC 4493 / NIST SP 800-38B.
* AES-CTR: NIST SP 800-38A clause 6.5 (128-bit big-endian counter block).

They are prerequisites of MILENAGE (TS 35.206), 128-NEA2 and 128-NIA2
(TS 33.501 Annex D); they are not 3GPP text and carry no `@[req]` link.
-/

namespace FiveGLean.Crypto.Aes

/-- Multiplication by `x` in GF(2^8) modulo `x^8 + x^4 + x^3 + x + 1`. -/
def xtime (a : UInt8) : UInt8 := (a <<< 1) ^^^ (if a &&& 0x80 != 0 then 0x1b else 0)

/-- Multiplication in GF(2^8). -/
def gmul (a b : UInt8) : UInt8 := Id.run do
  let mut r : UInt8 := 0
  let mut x := a
  let mut y := b
  for _ in [0:8] do
    if y &&& 1 != 0 then r := r ^^^ x
    x := xtime x
    y := y >>> 1
  return r

/-- Multiplicative inverse in GF(2^8) (`0` maps to `0`). -/
def ginv (a : UInt8) : UInt8 :=
  match (List.range 256).find? (fun b => gmul a (UInt8.ofNat b) == 1) with
  | some b => UInt8.ofNat b
  | none => 0

private def rotl8 (x : UInt8) (n : UInt8) : UInt8 := (x <<< n) ||| (x >>> (8 - n))

/-- The S-box of FIPS 197, clause 5.1.1. -/
def sboxFn (a : UInt8) : UInt8 :=
  let b := ginv a
  b ^^^ rotl8 b 1 ^^^ rotl8 b 2 ^^^ rotl8 b 3 ^^^ rotl8 b 4 ^^^ 0x63

/-- Tabulated S-box. -/
def sbox : Array UInt8 := (Array.range 256).map fun i => sboxFn (UInt8.ofNat i)

/-- Round constants `Rcon[1..10]`. -/
def rcon : List UInt8 := [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36]

/-- Key expansion of FIPS 197 clause 5.2 for a 128-bit key: the 176 bytes of
the 11 round keys, concatenated. -/
def expandKey (key : List UInt8) : Array UInt8 := Id.run do
  let mut w := key.toArray
  for i in [4:44] do
    let mut t : Array UInt8 := #[w[4*(i-1)]!, w[4*(i-1)+1]!, w[4*(i-1)+2]!, w[4*(i-1)+3]!]
    if i % 4 == 0 then
      let r := #[t[1]!, t[2]!, t[3]!, t[0]!]
      let s := r.map fun b => sbox[b.toNat]!
      t := s.set! 0 (s[0]! ^^^ rcon[i / 4 - 1]!)
    for j in [0:4] do
      w := w.push (w[4*(i-4)+j]! ^^^ t[j]!)
  return w

private def addRoundKey (st rk : Array UInt8) (r : Nat) : Array UInt8 :=
  (Array.range 16).map fun i => st[i]! ^^^ rk[16 * r + i]!

private def subBytes (st : Array UInt8) : Array UInt8 := st.map fun b => sbox[b.toNat]!

/-- State is column-major: byte `4c + r` is row `r`, column `c`. -/
private def shiftRows (st : Array UInt8) : Array UInt8 :=
  (Array.range 16).map fun i => st[4 * ((i / 4 + i % 4) % 4) + i % 4]!

private def mixColumns (st : Array UInt8) : Array UInt8 :=
  (Array.range 16).map fun i =>
    let c := i / 4
    let r := i % 4
    let a (k : Nat) := st[4 * c + (r + k) % 4]!
    gmul 2 (a 0) ^^^ gmul 3 (a 1) ^^^ a 2 ^^^ a 3

/-- AES-128 encryption of one 16-byte block (FIPS 197, clause 5.1). -/
def encryptBlock (key block : List UInt8) : List UInt8 := Id.run do
  let rk := expandKey key
  let mut st := addRoundKey block.toArray rk 0
  for r in [1:10] do
    st := addRoundKey (mixColumns (shiftRows (subBytes st))) rk r
  st := addRoundKey (shiftRows (subBytes st)) rk 10
  return st.toList

/-- AES-CMAC (RFC 4493), for any message length; the MAC has 16 bytes. -/
def cmac (key msg : List UInt8) : List UInt8 :=
  let dbl (b : List UInt8) : List UInt8 :=
    let hi : UInt8 := b.headD 0
    let sh : List UInt8 := (b.zip (b.drop 1 ++ [(0 : UInt8)])).map fun (x, y) => (x <<< 1) ||| (y >>> 7)
    if hi &&& 0x80 != 0 then sh.mapIdx fun i x => if i == 15 then x ^^^ 0x87 else x else sh
  let l := encryptBlock key (List.replicate 16 0)
  let k1 := dbl l
  let k2 := dbl k1
  let n := (msg.length + 15) / 16
  let complete := msg.length != 0 && msg.length % 16 == 0
  let nb := if n == 0 then 1 else n
  let blocks := (List.range nb).map fun i => (msg.drop (16 * i)).take 16
  let last := blocks.getLast!
  let lastBlock :=
    if complete then xorBytes last k1
    else xorBytes (last ++ [0x80] ++ List.replicate (15 - last.length) 0) k2
  let init := blocks.take (nb - 1)
  let x := init.foldl (fun x b => encryptBlock key (xorBytes x b)) (List.replicate 16 0)
  encryptBlock key (xorBytes x lastBlock)

/-- Increment a 16-byte big-endian counter block modulo `2^128`. -/
def incCounter (c : List UInt8) : List UInt8 :=
  let n := c.foldl (fun a b => a * 256 + b.toNat) 0 + 1
  (List.range 16).map fun i => UInt8.ofNat ((n / 256 ^ (15 - i)) % 256)

/-- AES-CTR keystream of `len` bytes from the initial counter block. -/
def ctrKeystream (key : List UInt8) (ctr : List UInt8) (len : Nat) : List UInt8 :=
  let nb := (len + 15) / 16
  let rec go : Nat → List UInt8 → List UInt8
    | 0, _ => []
    | k + 1, c => encryptBlock key c ++ go k (incCounter c)
  (go nb ctr).take len

theorem encryptBlock_length (key block : List UInt8) : (encryptBlock key block).length = 16 := by
  simp [encryptBlock, addRoundKey]

private theorem ctrGo_length (key : List UInt8) (k : Nat) (c : List UInt8) :
    (ctrKeystream.go key k c).length = 16 * k := by
  induction k generalizing c with
  | zero => simp [ctrKeystream.go]
  | succ k ih => simp [ctrKeystream.go, encryptBlock_length, ih]; omega

private theorem ctrGo_prefix (key : List UInt8) (m n : Nat) (h : m ≤ n) (c : List UInt8) :
    ctrKeystream.go key m c <+: ctrKeystream.go key n c := by
  induction m generalizing n c with
  | zero => simp [ctrKeystream.go]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [ctrKeystream.go]
      exact (List.prefix_append_right_inj _).mpr (ih n (by omega) _)

/-- A shorter AES-CTR keystream is a prefix of a longer one from the same counter block. -/
theorem ctrKeystream_prefix (key ctr : List UInt8) (m n : Nat) (h : m ≤ n) :
    ctrKeystream key ctr m = (ctrKeystream key ctr n).take m := by
  simp only [ctrKeystream]
  have hp := ctrGo_prefix key ((m + 15) / 16) ((n + 15) / 16) (by omega) ctr
  have hl : m ≤ (ctrKeystream.go key ((m + 15) / 16) ctr).length := by
    rw [ctrGo_length]; omega
  obtain ⟨t, ht⟩ := hp
  rw [List.take_take, Nat.min_eq_left h, ← ht, List.take_append_of_le_length hl]

/-- AES-CTR encryption/decryption (the same operation). -/
def ctr (key ctr0 msg : List UInt8) : List UInt8 :=
  xorBytes msg (ctrKeystream key ctr0 msg.length)

end FiveGLean.Crypto.Aes

namespace FiveGLean.Crypto.AesTests
open FiveGLean.Crypto FiveGLean.Crypto.Aes

-- FIPS 197 Appendix C.1 and B
#guard toHex (encryptBlock (hex "000102030405060708090a0b0c0d0e0f") (hex "00112233445566778899aabbccddeeff")) == "69c4e0d86a7b0430d8cdb78070b4c55a"
#guard toHex (encryptBlock (hex "2b7e151628aed2a6abf7158809cf4f3c") (hex "3243f6a8885a308d313198a2e0370734")) == "3925841d02dc09fbdc118597196a0b32"
-- RFC 4493 section 4 (AES-CMAC)
#guard toHex (cmac (hex "2b7e151628aed2a6abf7158809cf4f3c") []) == "bb1d6929e95937287fa37d129b756746"
#guard toHex (cmac (hex "2b7e151628aed2a6abf7158809cf4f3c") (hex "6bc1bee22e409f96e93d7e117393172a")) == "070a16b46b4d4144f79bdd9dd04a287c"
#guard toHex (cmac (hex "2b7e151628aed2a6abf7158809cf4f3c") (hex "6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e5130c81c46a35ce411")) == "dfa66747de9ae63030ca32611497c827"
#guard toHex (cmac (hex "2b7e151628aed2a6abf7158809cf4f3c") (hex "6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e5130c81c46a35ce411e5fbc1191a0a52eff69f2445df4f9b17ad2b417be66c3710")) == "51f0bebf7e3b9d92fc49741779363cfe"
-- NIST SP 800-38A F.5.1 (CTR-AES128)
#guard toHex (ctr (hex "2b7e151628aed2a6abf7158809cf4f3c") (hex "f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff") (hex "6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e5130c81c46a35ce411e5fbc1191a0a52eff69f2445df4f9b17ad2b417be66c3710")) == "874d6191b620e3261bef6864990db6ce9806f66b7970fdff8617187bb9fffdff5ae4df3edbd5d35e5b4f09020db03eab1e031dda2fbe03d1792170a0f3009cee"

end FiveGLean.Crypto.AesTests
