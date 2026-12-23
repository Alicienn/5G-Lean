/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS31102.Access
import FiveGLean.TS31102.Annexes

/-!
# TS 31.102: executable checks

Values taken from the specification text (the forbidden PLMN example of clause 4.2.16), round
trips of the codecs, a resynchronisation run on MILENAGE test set 1 of TS 35.207 and a card
access scenario.
-/

namespace FiveGLean.TS31102.Tests

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Crypto FiveGLean.TS31102 FiveGLean.TS33501

/-- MCC 246, MNC 81. -/
def example246 : Plmn := { mcc := (2, 4, 6), mnc1 := 8, mnc2 := 1, mnc3 := none }

-- Clause 4.2.16: stored as PLMN 3 the contents of bytes 7 to 9 are '42' 'F6' '18'.
#guard ((encodeFplmn [none, none, some example246]).drop 6 == [0x42, 0xF6, 0x18])

#guard (decodeImsi (encodeImsi 2 [0, 8, 0, 1, 1, 2, 3]) == some (2, [0, 8, 0, 1, 1, 2, 3]))

#guard (decodeDigits (encodeGroupId [1, 2, 3, 4, 5]) == some [1, 2, 3, 4, 5])

#guard ((encodeRoutingIndicator ⟨[1, 2, 3], by decide⟩) == [0x21, 0xF3, 0xFF, 0xFF])

#guard (decodeDial (encodeDial 10 [1, 2, 10, 11, 12]) == [1, 2, 10, 11, 12])

#guard ((encodeCsgId 5) == [0, 0, 0, 0xBF])

#guard ((AuthResponse.success [1] [2] [3] none).encode == [0xDB, 1, 1, 1, 2, 1, 3])

#guard ((mbmsSuccess []).encode == [0x53, 0x01, 0xDB])

#guard (flipLsb [0xAA, 0xBB] == [0xAA, 0xBA])

#guard ((packBits [true, false]) == [0xBF])

#guard (getIdentityStatus false false [] == .insNotSupported)

#guard (getIdentityStatus true false [] == .conditionsNotSatisfied)

/-! ## Resynchronisation on MILENAGE test set 1 -/

def k1 : Octets := hex "465b5ce8 b199b49f aa5f0a2e e238a6bc"

def opc1 : Octets := hex "cd63cb71 954a9f4e 48a5994e 37a02baf"

def rand1 : Octets := hex "23553cbe 9637a89d 218ae64d ae47bf35"

/-- A card whose highest accepted sequence number is 100. -/
def usim1 : UsimAuth := { k := k1, opc := opc1, ust := [], sqn := ⟨100, []⟩ }

def amf1 : Octets := [0x80, 0x00]

/-- The AUTS returned for a challenge of sequence number `sqn`, if it is refused as stale. -/
def autsFor (sqn : Nat) : Option Octets :=
  match (authenticate3g usim1 rand1 (autnFor k1 opc1 rand1 sqn amf1)).1.1 with
  | some (.syncFailure a) => some a
  | _ => none

def succeeds (sqn : Nat) : Bool :=
  match (authenticate3g usim1 rand1 (autnFor k1 opc1 rand1 sqn amf1)).1.1 with
  | some (.success ..) => true
  | _ => false

#guard (succeeds 101)

#guard (!succeeds 50 && (autsFor 50).isSome)

-- The home network recovers SQN_MS from AUTS and its next number is accepted.
#guard (((autsFor 50).bind (udmResync k1 opc1 rand1)).map octetsToNat == some 100)

/-! ## A card access scenario -/

def pinValue : Bytes := [0x31, 0x32, 0x33, 0x34]

def admValue : Bytes := [1, 2, 3, 4, 5, 6, 7, 8]

def card1 : Card :=
  { secrets := fun r => match r with | .adm => admValue | _ => pinValue
    choice := ⟨fun _ => false, fun _ => false⟩
    verified := fun _ => false
    data := fun _ => [0xAA]
    active := fun _ => true }

def fileOf (clause : String) : Option EfAccess := accessTable.find? (·.clause == clause)

/-- The data read by `read f` after the commands `cmds`. -/
def readAfter (cmds : List FileCmd) (f : EfAccess) : Option Bytes :=
  ((card1.run cmds).step (.read f)).2

-- EF_IMSI is read only after the PIN.
#guard ((fileOf "4.2.2").map (fun f => readAfter [] f) == some none)

#guard ((fileOf "4.2.2").map (fun f => readAfter [.verify .pin pinValue] f) == some (some [0xAA]))

-- The PIN does not allow to change it, the administrative key does.
#guard ((fileOf "4.2.2").map (fun f =>
  readAfter [.verify .pin pinValue, .update f [0xBB]] f) == some (some [0xAA]))

#guard ((fileOf "4.2.2").map (fun f =>
  readAfter [.verify .pin pinValue, .verify .adm admValue, .update f [0xBB]] f)
    == some (some [0xBB]))

-- EF_ICEDN is read without the PIN, until the user deactivates it.
#guard ((fileOf "4.5.6").map (fun f => readAfter [] f) == some (some [0xAA]))

#guard ((fileOf "4.5.6").map (fun f =>
  readAfter [.verify .pin pinValue, .deactivate f] f) == some none)

end FiveGLean.TS31102.Tests
