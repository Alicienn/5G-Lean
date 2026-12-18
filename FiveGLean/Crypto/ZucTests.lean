/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Crypto.Zuc

/-!
# Test vectors for ZUC, 128-EEA3 / 128-EIA3 and 128-NEA3 / 128-NIA3

The vectors are the published test data of the SAGE ZUC specification and of
TS 35.223 (which reuses it; 5G 128-NEA3 / 128-NIA3 reuse the 128-EEA3 /
128-EIA3 data, TS 33.501 D.4.6 / D.4.7). The clause files of TS 35.221-35.223
in `raw/` do not reproduce the data, so the vectors below were typed in from
the published document. Their agreement with this independent implementation
(including the S-box tables) is the evidence that they are transcribed
correctly. Only the sets whose transcription could be confirmed are included.
-/

namespace FiveGLean.Crypto.Zuc.Tests
open FiveGLean.Crypto

/-- The first words of the keystream, as hexadecimal text. -/
def zucHex (k iv : String) (n : Nat) : String :=
  String.intercalate " " ((zuc (hex k) (hex iv) n).map fun w => toHex (u32ToBE w))

/-! ### ZUC keystream (SAGE ZUC specification, test sets 1-3) -/

#guard zucHex "00000000000000000000000000000000" "00000000000000000000000000000000" 2
  == "27bede74 018082da"
#guard zucHex "ffffffffffffffffffffffffffffffff" "ffffffffffffffffffffffffffffffff" 2
  == "0657cfa0 7096398b"
#guard zucHex "3d4c4be96a82fdaeb58f641db17b455b" "84319aa8de6915ca1f6bda6bfbd8c766" 2
  == "14f1c272 3279c419"

example : zucHex "00000000000000000000000000000000" "00000000000000000000000000000000" 2
  = "27bede74 018082da" := by decide +kernel

/-! ### 128-EEA3 / 128-NEA3 -/

-- Test set 1.
#guard eea3 (hex "173d14ba5003731d7a60049470f00a29") 0x66035492 0xf false 193
    (hex "6cf65340735552ab0c9752fa6f9025fe0bd675d9005875b200000000")
  == hex "a6c85fc66afb8533aafc2518dfe784940ee1e4b030238cc800000000"

#guard nea3 (hex "173d14ba5003731d7a60049470f00a29") 0x66035492 0xf false 193
    (hex "a6c85fc66afb8533aafc2518dfe784940ee1e4b030238cc800000000")
  == hex "6cf65340735552ab0c9752fa6f9025fe0bd675d9005875b200000000"

/-! ### 128-EIA3 / 128-NIA3 -/

-- Test set 1.
#guard eia3 (hex "00000000000000000000000000000000") 0 0 false 1 [0] == 0xc8a9595e

-- Test set 3 (577-bit message).
#guard eia3 (hex "c9e6cec4607c72db000aefa88385ab0a") 0xa94059da 0xa true 577
    (hex "983b41d47d780c9e1ad11d7eb70391b1de0b35da2dc62f83e7b78d6306ca0ea07e941b7be91348f9fcb170e2217fecd97f9f68adb16e5d7d21e569d280ed775cebde3f4093c5388100000000")
  == 0xfae8ff0b

#guard nia3 (hex "c9e6cec4607c72db000aefa88385ab0a") 0xa94059da 0xa true 577
    (hex "983b41d47d780c9e1ad11d7eb70391b1de0b35da2dc62f83e7b78d6306ca0ea07e941b7be91348f9fcb170e2217fecd97f9f68adb16e5d7d21e569d280ed775cebde3f4093c5388100000000")
  == 0xfae8ff0b

/-! ### Null algorithms (TS 33.501 Annex D.1) -/

#guard nea0 [1, 2, 3] == [1, 2, 3]
#guard nea0Keystream 4 == [0, 0, 0, 0]
#guard nia0 [1, 2, 3] == 0

end FiveGLean.Crypto.Zuc.Tests
