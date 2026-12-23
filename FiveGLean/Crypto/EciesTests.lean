/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Crypto.Ecies

/-!
# ECIES test data (TS 33.501 clause C.4 and RFC 7748)

Implementers' test data of clauses C.4.3 (profile A) and C.4.4 (profile B), for an
IMSI-based SUPI with MSIN `001002086` and for a network specific identifier, and the X25519
vectors of RFC 7748 section 6.1.
-/

namespace FiveGLean.Crypto.EciesTests

open FiveGLean.Crypto FiveGLean.Crypto.Ecies

-- RFC 7748 section 6.1
def rfcAPriv := hex "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a"
def rfcBPriv := hex "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb"
#guard toHex (x25519 rfcAPriv basePointA) ==
  "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"
#guard toHex (x25519 rfcBPriv basePointA) ==
  "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"
#guard toHex (x25519 rfcAPriv (x25519 rfcBPriv basePointA)) ==
  "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742"

-- the curve constants: G lies on the curve and has order n
#guard onCurve pG
#guard smul pN pG == none
#guard pP % 4 == 3

/-! ## Profile A, clause C.4.3.1 -/

def aHnPriv := hex "c53c22208b61860b06c62e5406a7b330c2b577aa5558981510d128247d38bd1d"
def aHnPub := hex "5a8d38864820197c3394b92613b20b91633cbd897119273bf8e4a6f4eec0a650"
def aEphPriv := hex "c80949f13ebe61af4ebdbd293ea4f942696b9e815d7e8f0096bbf6ed7de62256"
def aEphPub := hex "b2e92f836055a255837debf850b528997ce0201cb82adfe4be1f587d07d8457d"
def aShared := hex "028ddf890ec83cdf163947ce45f6ec1a0e3070ea5fe57e2b1f05139f3e82422a"
def schemeInput := hex "00012080f6"
def aOutput := hex ("b2e92f836055a255837debf850b528997ce0201cb82adfe4be1f587d07d8457d" ++
  "cb02352410" ++ "cddd9e730ef3fa87")

#guard ephPublic .A aHnPriv == some aHnPub
#guard ephPublic .A aEphPriv == some aEphPub
#guard sharedSecret .A aEphPriv aHnPub == some aShared
#guard sharedSecret .A aHnPriv aEphPub == some aShared
#guard toHex (encKey aShared aEphPub) == "2ba342cabd2b3b1e5e4e890da11b65f6"
#guard toHex (icbOf aShared aEphPub) == "e2622cb0cdd08204e721c8ea9b95a7c6"
#guard toHex (macKey aShared aEphPub) ==
  "d9846966fb7cf5fcf11266c5957dea60b83fff2b7c940690a4bfe57b1eb52bd2"
#guard toHex (sealParts aShared aEphPub schemeInput).1 == "cb02352410"
#guard toHex (sealParts aShared aEphPub schemeInput).2 == "cddd9e730ef3fa87"
#guard conceal .A aHnPub aEphPriv schemeInput == some aOutput
#guard deconceal .A aHnPriv aOutput == some schemeInput
-- a flipped bit anywhere is refused by the MAC
#guard deconceal .A aHnPriv (aOutput.set 33 0x00) == none
#guard deconceal .A aHnPriv (aOutput.set 40 0x00) == none

/-! ## Profile B, clause C.4.4.1 -/

def bHnPubCompressed := hex "0272DA71976234CE833A6907425867B82E074D44EF907DFB4B3E21C1C2256EBCD1"
def bHnPubUncompressed := hex ("0472DA71976234CE833A6907425867B82E074D44EF907DFB4B3E21C1C2256EBCD1" ++
  "5A7DED52FCBB097A4ED250E036C7B9C8C7004C4EEDC4F068CD7BF8D3F900E3B4")
def bHnPriv := hex "F1AB1074477EBCC7F554EA1C5FC368B1616730155E0041AC447D6301975FECDA"
def bEphPriv := hex "99798858A1DC6A2C68637149A4B1DBFD1FDFF5ADDD62A2142F06699ED7602529"
def bEphPub := hex "039AAB8376597021E855679A9778EA0B67396E68C66DF32C0F41E9ACCA2DA9B9D1"
def bShared := hex "6C7E6518980025B982FBB2FF746E3C2E85A196D252099A7AD23EA7B4C0959CAE"
def bOutput := hex ("039AAB8376597021E855679A9778EA0B67396E68C66DF32C0F41E9ACCA2DA9B9D1" ++
  "46A33FC271" ++ "6AC7DAE96AA30A4D")

#guard ephPublic .B bHnPriv == some bHnPubCompressed
#guard ephPublic .B bEphPriv == some bEphPub
#guard (decompress bHnPubCompressed).map compress == some bHnPubCompressed
#guard decompress bHnPubCompressed == decompress bHnPubUncompressed
#guard sharedSecret .B bEphPriv bHnPubCompressed == some bShared
#guard sharedSecret .B bEphPriv bHnPubUncompressed == some bShared
#guard sharedSecret .B bHnPriv bEphPub == some bShared
#guard toHex (encKey bShared bEphPub) == "8a65c3aed80295c12bd55087e965702a"
#guard toHex (icbOf bShared bEphPub) == "ef285b4061c3baee858ab6ec68487dae"
#guard toHex (macKey bShared bEphPub) ==
  "a5ebac0bc48d9cf7ae5ce39cd840ac6c761aec04078fab954d634f923e901c64"
#guard conceal .B bHnPubCompressed bEphPriv schemeInput == some bOutput
#guard deconceal .B bHnPriv bOutput == some schemeInput
#guard deconceal .B bHnPriv (bOutput.set 34 0x00) == none

-- a point off the curve is refused
#guard (decompress (0x04 :: List.replicate 64 1)).isNone

/-! ## Network specific identifier, clauses C.4.3.2 and C.4.4.2

The input `verylongusername1` has 17 octets, so these two cases use two AES counter blocks.
Their initial counter blocks do not overflow the last 32 bits: the width of the counter
(clause C.3.4.0) is tested by the `#guard` next to `counterBlock`, not by these data. -/

def nsiInput := hex "766572796C6F6E67757365726E616D6531"
def aNsiEphPriv := hex "BE9EFF3E9F22A4B42A3D236E7A6C500B3F2E7E0C7449988BA800D664BF4FCD97"
def aNsiOutput := hex ("977D8B2FDAA7B64AA700D04227D5B440630EA4EC50F9082273A26BB678C92222" ++
  "8E358A1582ADB15322C10E515141D2039A" ++ "12E1D7783A97F1AC")
def bNsiEphPriv := hex "90A5898BD29FFA3F261E00E980067C70A2B1B992A21F5B4FEF6D4DF69FE804AD"
def bNsiOutput := hex ("03759BB22C563D9F4A6B3C1419E543FC2F39D6823F02A9D71162B39399218B244B" ++
  "BE22D8B9F856A52ED381CD7EAF4CF2D525" ++ "3CDDC61A0A7882EB")

#guard conceal .A aHnPub aNsiEphPriv nsiInput == some aNsiOutput
#guard deconceal .A aHnPriv aNsiOutput == some nsiInput
#guard conceal .B bHnPubCompressed bNsiEphPriv nsiInput == some bNsiOutput
#guard deconceal .B bHnPriv bNsiOutput == some nsiInput

end FiveGLean.Crypto.EciesTests
