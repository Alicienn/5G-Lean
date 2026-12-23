/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS31102.Annexes

/-!
# TS 31.102: executable checks

Values taken from the specification text (the forbidden PLMN example of clause 4.2.16) and
round trips of the codecs.
-/

namespace FiveGLean.TS31102.Tests

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS31102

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

end FiveGLean.TS31102.Tests
