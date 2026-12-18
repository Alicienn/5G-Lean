/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Crypto.Aes

/-!
# 128-NEA2 and 128-NIA2

TS 33.501 clauses D.2.1.3 and D.3.1.3: 128-NEA2 and 128-NIA2 are identical to
128-EEA2 and 128-EIA2 of TS 33.401 Annex B (AES in counter mode, and AES-CMAC
truncated to 32 bits). The 33.401 text is outside the locked set, so the
construction below follows 33.401 B.1.3 and B.2.3: the initial counter block is
`COUNT || BEARER || DIRECTION || 0^26 || 0^64`; the CMAC input is
`COUNT || BEARER || DIRECTION || 0^26 || MESSAGE`, the MAC being the 32 most
significant bits of the tag. Messages are byte strings; for `nea2` the length in
bits may be given and trailing bits are cleared. `nia2` takes whole octets.

Test vectors come from an independent implementation (Python `cryptography`
AES-CTR and CMAC), since TS 33.501 has no numeric examples.
-/

namespace FiveGLean.Crypto.Nea2

open FiveGLean.Crypto

/-- The 5-bit bearer and 1-bit direction packed with the COUNT:
`COUNT || BEARER || DIRECTION || 0^26` (8 bytes). -/
def header (count : UInt32) (bearer : UInt8) (dir : Bool) : List UInt8 :=
  u32ToBE count ++ [(bearer &&& 0x1F) <<< 3 ||| (if dir then 4 else 0), 0, 0, 0]

/-- Clear the bits beyond `bitLen` in a byte string of `⌈bitLen/8⌉` bytes. -/
def maskBits (bitLen : Nat) (m : List UInt8) : List UInt8 :=
  m.mapIdx fun i b =>
    if 8 * (i + 1) ≤ bitLen then b
    else if 8 * i ≥ bitLen then 0
    else b &&& (0xFF <<< (UInt8.ofNat (8 - (bitLen - 8 * i))))

/-- 128-NEA2 keystream-XOR (the same operation encrypts and decrypts). -/
@[req "REQ-33501-D.2.1.1-001" "REQ-33501-D.2.1.1-002" "REQ-33501-D.2.1.1-003"]
def nea2 (key : List UInt8) (count : UInt32) (bearer : UInt8) (dir : Bool)
    (bitLen : Nat) (msg : List UInt8) : List UInt8 :=
  maskBits bitLen (Aes.ctr key (header count bearer dir ++ List.replicate 8 0) (maskBits bitLen msg))

/-- 128-NIA2: 32-bit MAC of a message of whole octets. -/
@[req "REQ-33501-D.3.1.1-001"]
def nia2 (key : List UInt8) (count : UInt32) (bearer : UInt8) (dir : Bool)
    (msg : List UInt8) : List UInt8 :=
  (Aes.cmac key (header count bearer dir ++ msg)).take 4

theorem maskBits_length (n : Nat) (m : List UInt8) : (maskBits n m).length = m.length := by
  simp [maskBits]

end FiveGLean.Crypto.Nea2

namespace FiveGLean.Crypto.Nea2Tests
open FiveGLean.Crypto FiveGLean.Crypto.Nea2

#guard toHex (nea2 (hex "82b70eee7f1a5039bef07ec2347f066e") 1752995436 11 true 8 (hex "51")) == "cf"
#guard toHex (nia2 (hex "82b70eee7f1a5039bef07ec2347f066e") 1752995436 11 true (hex "51")) == "e80aebd4"
#guard toHex (nea2 (hex "2447e3404300026b6e545594a065685d") 2966284567 24 true 128 (hex "0bb8d4544a8721a99a01ad219eb59cf6")) == "1a60d5a19fb705f634ccb9eb74098aca"
#guard toHex (nia2 (hex "2447e3404300026b6e545594a065685d") 2966284567 24 true (hex "0bb8d4544a8721a99a01ad219eb59cf6")) == "4766e75e"
#guard toHex (nea2 (hex "a15ef6f15a1d830bb7ce09d6bbc004e7") 844054145 15 true 136 (hex "b0b580ec37bc9712dd2e6aaeb94bae8d2f")) == "1ce86fb0075b73969c432907e4f29fe533"
#guard toHex (nia2 (hex "a15ef6f15a1d830bb7ce09d6bbc004e7") 844054145 15 true (hex "b0b580ec37bc9712dd2e6aaeb94bae8d2f")) == "96cd46f5"
#guard toHex (nea2 (hex "9fa29c5a284c9ef7521829cf1079b080") 1811433748 3 false 248 (hex "fcab6a4243d33656debe4c1ed79648e856e8f9a2f58c95f0ce4b39c15bffad")) == "9306eb28670c8a93c3e4e2cb8e3d950ac0d504761d27ffc8262eb75037f3e7"
#guard toHex (nia2 (hex "9fa29c5a284c9ef7521829cf1079b080") 1811433748 3 false (hex "fcab6a4243d33656debe4c1ed79648e856e8f9a2f58c95f0ce4b39c15bffad")) == "7e6310e4"
#guard toHex (nea2 (hex "5c2dfb8bb820b6119cba8ff88796ae5b") 49738557 16 true 512 (hex "8ced93b6b28cb0d1b358e6baab485565b9f49028d557d79a8a0e6451e15c705c15f173541b4438a25cf76312d4eeb3c2246879bf00b3cf8ed13abf129a3097ad")) == "e45331c7941d4c20096728e6b7cfd3ce75f97b012da23fdb3bc81d81b4f129ac4273eb9ac39e12648611db6cea4ebda22825ab4162088ae1d8821dcdebe6947c"
#guard toHex (nia2 (hex "5c2dfb8bb820b6119cba8ff88796ae5b") 49738557 16 true (hex "8ced93b6b28cb0d1b358e6baab485565b9f49028d557d79a8a0e6451e15c705c15f173541b4438a25cf76312d4eeb3c2246879bf00b3cf8ed13abf129a3097ad")) == "fe0d9cad"
#guard toHex (nea2 (hex "96b442d6d1bdef4850c3f465442eb300") 1640049669 20 false 800 (hex "a6c0dbdd73fc95f5c2c451859afe80d40aa39dfb9249f40c3ee37d961445c806f58c7cf2127dfa894f9296fcf33c08409990ac970dedb3b843120181e9376107dbdaf6c5f3c86497ee219b01dd92f19f4954f4fea94ed9182375882b200daadb23cff919")) == "debedf8f26f776583af2dfe05f217e6ecee9b060411b7130cfbe54bd58ad1c35f0416295f43e6857013191c1d5004df6b05632123371e7f8f9423117816ec15bee335be2b9cab35e72a58a3b6849d90b34b2bdd817aed2bddcb9bcdf2ff02f9c6703e241"
#guard toHex (nia2 (hex "96b442d6d1bdef4850c3f465442eb300") 1640049669 20 false (hex "a6c0dbdd73fc95f5c2c451859afe80d40aa39dfb9249f40c3ee37d961445c806f58c7cf2127dfa894f9296fcf33c08409990ac970dedb3b843120181e9376107dbdaf6c5f3c86497ee219b01dd92f19f4954f4fea94ed9182375882b200daadb23cff919")) == "06f3a99e"

end FiveGLean.Crypto.Nea2Tests
