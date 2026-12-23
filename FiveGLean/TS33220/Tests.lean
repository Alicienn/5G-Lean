/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33220.Transport
import FiveGLean.TS33220.Selection

/-!
# TS 33.220: executable checks

Key derivations are compared with values from an independent Python
implementation (`hmac`, `hashlib`, `base64`) of the input strings of Annex B.
The base64 vectors are those of RFC 4648 clause 10. The end-to-end run uses the
Milenage inputs of TS 35.208 test set 1.
-/

namespace FiveGLean.TS33220.Tests

open FiveGLean.Crypto FiveGLean.Crypto.Kdf FiveGLean.Crypto.Milenage
open FiveGLean.TS33501 FiveGLean.TS33220

private def rand := hex "23553cbe9637a89d218ae64dae47bf35"
private def k := hex "465b5ce8b199b49faa5f0a2ee238a6bc"
private def opc' := hex "cd63cb71954a9f4e48a5994e37a02baf"
private def sqn := hex "ff9bb4d0b607"
private def amf := hex "b9b9"
private def ks := hex "b40ba9a3c58b2a05bbf0d987b21bf8cbf769bcd751044604127672711c6d3441"
private def impi := utf8 "user@example.org"
private def naf : NafId := ⟨utf8 "naf.example.org", Ua.httpDigest⟩
private def bsfName := utf8 "bsf.example.org"

#guard toHex (ksNaf ks rand impi naf) ==
  "a18c16a2d745879246c29b70769652db157fba89044a4d77853ae0650a5e44e5"
#guard toHex (ksIntNaf ks rand impi naf) ==
  "9c114a580099f6dd1d2e9fbca8df99039c75adf811540f12a8056b2bda111e84"
#guard tmpi ks rand impi bsfName == "LxO6RqWWQX9cTo1ArhLLQIUyFIFKML+V@tmpi.bsf.3gppnetwork.org"
#guard (btidOfRand rand "bsf.example.org").nai == "I1U8vpY3qJ0hiuZNrke/NQ==@bsf.example.org"

#guard String.ofList (base64 (utf8 "f")) == "Zg=="
#guard String.ofList (base64 (utf8 "fo")) == "Zm8="
#guard String.ofList (base64 (utf8 "foo")) == "Zm9v"
#guard String.ofList (base64 (utf8 "foob")) == "Zm9vYg=="
#guard String.ofList (base64 (utf8 "fooba")) == "Zm9vYmE="
#guard String.ofList (base64 (utf8 "foobar")) == "Zm9vYmFy"

private def hA1 : Octets := (List.range 32).map UInt8.ofNat
private def mk' : Octets := (List.range 48).map UInt8.ofNat

#guard toHex (digestPasswd hA1 mk') ==
  "f35d074b39d83f90f9b77586d3c60af141f452b9986a0358c47c349df278fc5c"
#guard toHex (digestKs hA1 mk' (utf8 "resp")) ==
  "e12968791d8f64e045eaf5713096c8eacefba3fcc0d116e58931cd0c4c16b0e1"
#guard toHex (digestKsNaf (digestKs hA1 mk' (utf8 "resp")) (utf8 "nonce123") impi naf) ==
  "ae20d929bc2950c1224124e8109b65bab61949517095134a1715418d39da359d"

#guard toHex (res2g (hex "0001020304050607") rand (hex "09080706")) ==
  "ff3f91aa5c63c64fddee4d64933a846d"
#guard toHex (ks2g (hex "0001020304050607") rand (hex "000102030405060708090a0b0c0d0e0f")
    (hex "09080706")) == "dcbe70bae3b95db45e520d16d29aa7686ae0b78fce10d9ebcfa411a81662b91a"

/-! ## A complete run: USIM, BSF and NAF -/

/-- A stand-in for the Digest response computation (RFC 3310 uses MD5). -/
private def digest : Digest := fun p c => sha256 (p ++ c)

private def usim : Usim :=
  usimOf 32 { k := k, opc := opc', sqnMs := octetsToNat sqn - 1 }

private def av : Av := genAv k opc' rand sqn amf

private def policy : Nat → Option NafPolicy
  | 1 => some { hosts := [naf.fqdn], apps := [7], mayImpi := false }
  | _ => none

private def guss : Guss := { usses := [{ app := 7, group := some 3 }, { app := 8 }] }

private def run : Option (UeKey × Session × Bsf) :=
  runUb digest usim { name := "bsf.example.org" } av impi 1000 3600 guss .gbaMe true

private def answer (nafNo : Nat) (now : Nat) : Option (Except ZnError ZnAnswer) :=
  run.map fun (ue, _, b) =>
    bsfZn policy b now { naf := nafNo, btid := ue.btid, nafId := naf, apps := [7, 8] }

-- the UE and the BSF hold Ks = CK || IK of test set 1
#guard run.map (fun (ue, s, _) => (toHex ue.ks, toHex s.ks, ue.expiry)) ==
  some (toHex ks, toHex ks, 4600)
-- the NAF receives the Ks_NAF of the UE
#guard (match answer 1 2000 with
  | some (.ok a) => toHex a.keys.ksNaf == toHex (ksNaf ks rand impi naf) && a.impi.isNone
  | _ => false)
-- no USS of another NAF group and no group attribute leave the BSF
#guard (match answer 1 2000 with
  | some (.ok a) => a.usses == []
  | _ => false)
-- an unauthorised NAF and an expired key get nothing
#guard (match answer 2 2000 with
  | some (.error .notAuthorised) => true
  | _ => false)
#guard (match answer 1 4600 with
  | some (.error .unknownBtid) => true
  | _ => false)
-- a replayed challenge is refused by the USIM
#guard (ueAnswer digest (usimOf 32 { k := k, opc := opc', sqnMs := octetsToNat sqn }) av.rand
  av.autn).isNone

/-! ## UICC application selection -/

private def usimApp : UiccApp := ⟨.usim, "USIM", utf8 "u", true⟩
private def isimApp : UiccApp := ⟨.isim, "ISIM", utf8 "i", true⟩
private def otherUsim : UiccApp := ⟨.usim, "USIM2", utf8 "v", false⟩
private def apps := [isimApp, usimApp, otherUsim]
private def noLast : AppType → Option UiccApp := fun _ => none

#guard select apps {} noLast == .selected usimApp
#guard select apps { type := some .isim } noLast == .selected isimApp
#guard select apps { label := some "USIM2" } noLast == .rejected
#guard select apps { label := some "USIM2", impi := some (utf8 "i") } noLast == .selected isimApp
#guard select [usimApp] { type := some .isim } noLast == .selected usimApp

#guard dnsMatch ["*", "example", "org"] ["naf", "example", "org"]
#guard !dnsMatch ["*", "example", "org"] ["a", "b", "example", "org"]

end FiveGLean.TS33220.Tests
