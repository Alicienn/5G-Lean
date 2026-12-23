/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.Security.Protect
import FiveGLean.Crypto.Nea2
import FiveGLean.Crypto.Kdf

/-!
# The NAS security procedures with real algorithms

`TS24501.Security` takes the cryptographic functions as parameters. `nasAlgorithms`
instantiates them with 128-NIA2, 128-NEA2 and the key derivation of TS 33.501 A.8, so that
the security procedures can be run on the octets of a real exchange. Only the algorithm
identity 2 is instantiated: with any other identity the MAC is zero and the ciphering leaves
the message unchanged, so a check against a real peer fails.
-/

namespace FiveGLean.Interop

open FiveGLean.Core FiveGLean.Crypto FiveGLean.TS24501.Security

/-- A 32-bit MAC from its four octets, most significant first. -/
def macOfBytes (bs : Bytes) : BitVec 32 :=
  BitVec.ofNat 32 (bs.foldl (fun a b => a * 256 + b.toNat) 0)

/-- DIRECTION bit of the algorithm input (TS 33.501 D.1): 0 uplink, 1 downlink. -/
def dirBit : Direction → Bool
  | .uplink => false
  | .downlink => true

/-- The counter block of 128-NEA2: `COUNT ‖ BEARER ‖ DIRECTION ‖ 0…0`. -/
def nea2Block (count : BitVec 32) (bearer : Fin 32) (dir : Direction) : Bytes :=
  Nea2.header (UInt32.ofBitVec count) (UInt8.ofNat bearer.val) (dirBit dir) ++ List.replicate 8 0

/-- XOR of a message with a key stream, octet by octet; the length is that of the message. -/
def xorStream (stream m : Bytes) : Bytes :=
  m.mapIdx fun i x => x ^^^ stream.getD i 0

theorem xorStream_length (s m : Bytes) : (xorStream s m).length = m.length := by
  simp [xorStream]

theorem xorStream_twice (s m : Bytes) : xorStream s (xorStream s m) = m := by
  apply List.ext_getElem
  · simp [xorStream]
  · intro i h₁ h₂
    simp [xorStream, UInt8.xor_assoc]

/-- 128-NEA2 on whole octets (TS 33.501 D.2.1). -/
def nea2Octets (key : Bytes) (count : BitVec 32) (bearer : Fin 32) (dir : Direction)
    (m : Bytes) : Bytes :=
  xorStream (Aes.ctrKeystream key (nea2Block count bearer dir) m.length) m

theorem nea2Octets_length (k : Bytes) (c : BitVec 32) (b : Fin 32) (d : Direction) (m : Bytes) :
    (nea2Octets k c b d m).length = m.length := xorStream_length _ _

theorem nea2Octets_twice (k : Bytes) (c : BitVec 32) (b : Fin 32) (d : Direction) (m : Bytes) :
    nea2Octets k c b d (nea2Octets k c b d m) = m := by
  unfold nea2Octets
  rw [xorStream_length]
  exact xorStream_twice _ _

/-- The NAS algorithms of TS 33.501 with identity 2 (128-NIA2, 128-NEA2). -/
def nasAlgorithms : Algorithms where
  mac a key count bearer dir m :=
    if a = 2 then
      macOfBytes (Nea2.nia2 key (UInt32.ofBitVec count) (UInt8.ofNat bearer.val) (dirBit dir) m)
    else 0
  cipher a key count bearer dir m := if a = 2 then nea2Octets key count bearer dir m else m
  kNasInt kamf a := Kdf.algKey kamf .nasInt (UInt8.ofNat a.val) 128
  kNasEnc kamf a := Kdf.algKey kamf .nasEnc (UInt8.ofNat a.val) 128
  cipher_cipher a k c b d m := by
    by_cases h : a = 2 <;> simp [h, nea2Octets_twice]

-- `nea2Octets` is `Nea2.nea2` on whole octets (vectors of `Crypto/Nea2.lean`).
#guard toHex (nea2Octets (hex "2447e3404300026b6e545594a065685d") 2966284567 24 .downlink
    (hex "0bb8d4544a8721a99a01ad219eb59cf6")) = "1a60d5a19fb705f634ccb9eb74098aca"
#guard toHex (nea2Octets (hex "9fa29c5a284c9ef7521829cf1079b080") 1811433748 3 .uplink
    (hex "fcab6a4243d33656debe4c1ed79648e856e8f9a2f58c95f0ce4b39c15bffad")) =
    "9306eb28670c8a93c3e4e2cb8e3d950ac0d504761d27ffc8262eb75037f3e7"

end FiveGLean.Interop
