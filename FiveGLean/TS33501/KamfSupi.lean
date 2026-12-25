/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Crypto.Kdf
import FiveGLean.TS23003.Subscriber

/-!
# TS 33.501 clause A.7.0: the SUPI as input of the K_AMF derivation

The SUPI is the one of TS 23.003 clause 2.2A: an IMSI, or a network specific identifier,
Global Line Identifier or Global Cable Identifier in NAI form.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf FiveGLean.TS23003.Subscriber

/-- P0 of the K_AMF derivation: the digits of the IMSI (TS 23.003 clause 2.2), or
`username@realm` for the other SUPI types, as a character string in UTF-8 (TS 33.220 clause
B.2.1.2). -/
@[req "REQ-33501-A.7.0-003" "REQ-33501-A.7.0-004" "REQ-33501-A.7.0-005"
  "REQ-33501-A.7.0-006"]
def supiP0 : Supi → List UInt8
  | .imsi i => utf8 (String.ofList i.toChars)
  | .nsi n => utf8 (String.ofList n.toChars)
  | .gli n => utf8 (String.ofList n.toChars)
  | .gci n => utf8 (String.ofList n.toChars)

/-- K_AMF of a SUPI of any type. -/
def kamfOfSupi (kseaf : List UInt8) (supi : Supi) (abba : List UInt8) : List UInt8 :=
  kamf kseaf (supiP0 supi) abba

/-- For both SUPI types, IMSI and network specific identifier, P0 of the K_AMF derivation is the
UTF-8 encoding of the character string. -/
@[req "REQ-33501-A.7.0-007"]
theorem kamf_p0_is_character_string (kseaf abba : List UInt8) (imsi : Imsi) (nsi : Nai) :
    kamfOfSupi kseaf (.imsi imsi) abba =
        kamf kseaf (utf8 (String.ofList imsi.toChars)) abba ∧
      kamfOfSupi kseaf (.nsi nsi) abba =
        kamf kseaf (utf8 (String.ofList nsi.toChars)) abba := ⟨rfl, rfl⟩

end FiveGLean.TS33501
