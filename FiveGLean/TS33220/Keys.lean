/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Crypto.Kdf

/-!
# TS 33.220: Ua security protocol identifiers and the GBA key derivations

Annex H (Ua security protocol identifiers) and Annex B (the derivations of
`Ks_NAF`, `Ks_ext_NAF`, `Ks_int_NAF`, TMPI, the GBA_Digest keys) together with
the 2G GBA derivations of clause I.5.2. All of them use the KDF of clause B.2
(`FiveGLean.Crypto.Kdf.kdf`) with FC `0x01`.

`nafParams_injective` is the separation property behind clause 4.4: two key
requests give the same KDF input only if they agree on the static label, the
challenge, the private identity and the NAF_Id. Character strings are taken as
their octets (UTF-8 after NFKC, done by the caller).
-/

namespace FiveGLean.TS33220

open FiveGLean.Crypto FiveGLean.Crypto.Kdf

/-- Octet string. -/
abbrev Octets := List UInt8

/-- A KDF parameter whose length fits the two-octet length field (clause B.2.0). -/
def Fits (p : Octets) : Prop := p.length < 65536

instance (p : Octets) : Decidable (Fits p) := inferInstanceAs (Decidable (p.length < 65536))

/-- The FC value of every GBA derivation (clauses B.3 to B.6). -/
def fcGba : UInt8 := 0x01

/-! ## Ua security protocol identifiers (Annex H) -/

/-- A Ua security protocol identifier: five octets, the first one naming the
organisation that specifies the protocol. -/
structure UaId where
  org : UInt8
  b1 : UInt8
  b2 : UInt8
  b3 : UInt8
  b4 : UInt8
  deriving DecidableEq, Repr

def UaId.octets (u : UaId) : Octets := [u.org, u.b1, u.b2, u.b3, u.b4]

theorem UaId.octets_length (u : UaId) : u.octets.length = 5 := rfl

theorem UaId.octets_injective {u v : UaId} (h : u.octets = v.octets) : u = v := by
  cases u; cases v
  simp only [UaId.octets, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  subst h0 h1 h2 h3 h4
  rfl

/-- The organisations of clause H.2. -/
inductive Organisation where
  | default | threeGpp | threeGpp2 | openMobileAlliance | gsma | privateRange | unassigned
  deriving DecidableEq, Repr

@[req "REQ-33220-H.2-001"]
def organisationOf (o : UInt8) : Organisation :=
  if o = 0x00 then .default
  else if o = 0x01 then .threeGpp
  else if o = 0x02 then .threeGpp2
  else if o = 0x03 then .openMobileAlliance
  else if o = 0x04 then .gsma
  else if o = 0xFF then .privateRange
  else .unassigned

/-- With organisation octet `0x00` only the all-zero identifier may be used. -/
@[req "REQ-33220-H.2-002"]
def UaId.wellFormed (u : UaId) : Bool :=
  u.org != 0x00 || u.octets == [0, 0, 0, 0, 0]

namespace Ua

/-- The default identifier of protocols not specified otherwise. -/
def unspecified : UaId := ⟨0, 0, 0, 0, 0⟩
def ts33221 : UaId := ⟨1, 0, 0, 0, 0⟩
def mbms : UaId := ⟨1, 0, 0, 0, 1⟩
def httpDigest : UaId := ⟨1, 0, 0, 0, 2⟩
def mbmsHttp : UaId := ⟨1, 0, 0, 0, 3⟩
def mbmsSip : UaId := ⟨1, 0, 0, 0, 4⟩
def genericPushLayer : UaId := ⟨1, 0, 0, 0, 5⟩
def imsKms : UaId := ⟨1, 0, 0, 0, 6⟩
def tls13PreShared : UaId := ⟨1, 0, 0, 0, 7⟩
def oscore : UaId := ⟨1, 0, 0, 0, 8⟩
def dtls : UaId := ⟨1, 0, 0, 0, 9⟩
/-- Not strictly a Ua protocol: it is the identifier used to derive the TMPI. -/
def tmpi : UaId := ⟨1, 0, 0, 1, 0⟩
/-- TLS 1.2 with shared keys and the CipherSuite code `yy,zz`. -/
def tls (yy zz : UInt8) : UaId := ⟨1, 0, 1, yy, zz⟩
/-- Shared-key authentication inside a certificate-based TLS tunnel. -/
def tlsTunnel (yy zz : UInt8) : UaId := ⟨1, 0, 2, yy, zz⟩

/-- The fixed identifiers specified by 3GPP in clause H.3. -/
@[req "REQ-33220-4.4.9-007"]
def fixed : List UaId :=
  [ts33221, mbms, httpDigest, mbmsHttp, mbmsSip, genericPushLayer, imsKms,
   tls13PreShared, oscore, dtls, tmpi]

/-- The list of clause H.3 has no duplicate, so two 3GPP protocols never share an
identifier. -/
@[req "REQ-33220-H.1-001"]
theorem fixed_nodup : fixed.Nodup := by decide

/-- Every 3GPP identifier carries the 3GPP organisation octet: other organisations
only need their organisation octet from this annex. -/
@[req "REQ-33220-H.1-002"]
theorem fixed_threeGpp : ∀ u ∈ fixed, organisationOf u.org = .threeGpp := by decide

/-- TLS identifiers never collide with the fixed ones. -/
theorem tls_not_fixed (yy zz : UInt8) : tls yy zz ∉ fixed ∧ tlsTunnel yy zz ∉ fixed := by
  constructor <;> intro h <;>
    simp [fixed, tls, tlsTunnel, ts33221, mbms, httpDigest, mbmsHttp, mbmsSip, genericPushLayer,
      imsKms, tls13PreShared, oscore, dtls, tmpi] at h

end Ua

/-! ## NAF_Id and the NAF-specific keys (Annex B.3) -/

/-- `NAF_Id = FQDN of the NAF || Ua security protocol identifier` (clause 4.5.2): every
protocol over Ua has an identifier. -/
@[req "REQ-33220-4.4.9-006" "REQ-33220-M.6.3-034"]
structure NafId where
  fqdn : Octets
  ua : UaId
  deriving DecidableEq, Repr

def NafId.octets (n : NafId) : Octets := n.fqdn ++ n.ua.octets

/-- The NAF_Id string determines both the FQDN and the Ua protocol identifier. -/
theorem NafId.octets_injective {a b : NafId} (h : a.octets = b.octets) : a = b := by
  obtain ⟨f, u⟩ := a
  obtain ⟨g, v⟩ := b
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp [UaId.octets])
  simp only [] at h1 h2
  rw [h1, UaId.octets_injective h2]

/-- `"gba-me"`. -/
def lblGbaMe : Octets := [0x67, 0x62, 0x61, 0x2d, 0x6d, 0x65]

/-- `"gba-u"`. -/
def lblGbaU : Octets := [0x67, 0x62, 0x61, 0x2d, 0x75]

/-- `"gba-digest"`. -/
def lblGbaDigest : Octets := [0x67, 0x62, 0x61, 0x2d, 0x64, 0x69, 0x67, 0x65, 0x73, 0x74]

/-- The parameters P0 to P3 of a NAF key derivation. -/
def nafParams (lbl chal impi nafId : Octets) : List Octets := [lbl, chal, impi, nafId]

/-- A NAF key derivation with static label `lbl` and challenge `chal`. -/
def nafKdf (ks lbl chal impi : Octets) (naf : NafId) : Octets :=
  kdf ks [fcGba] (nafParams lbl chal impi naf.octets)

/-- `Ks_NAF = KDF (Ks, "gba-me", RAND, IMPI, NAF_Id)` in GBA_ME. -/
@[req "REQ-33220-B.3-001" "REQ-33220-B.3-002" "REQ-33220-B.3-003" "REQ-33220-B.3-010"]
def ksNaf (ks rand impi : Octets) (naf : NafId) : Octets := nafKdf ks lblGbaMe rand impi naf

/-- `Ks_ext_NAF` of GBA_U: the same derivation as `Ks_NAF`, so that a NAF or ME
unaware of GBA_U computes the same key. -/
def ksExtNaf (ks rand impi : Octets) (naf : NafId) : Octets := ksNaf ks rand impi naf

/-- `Ks_int_NAF = KDF (Ks, "gba-u", RAND, IMPI, NAF_Id)`. -/
@[req "REQ-33220-B.3-009"]
def ksIntNaf (ks rand impi : Octets) (naf : NafId) : Octets := nafKdf ks lblGbaU rand impi naf

/-- The KDF input of a NAF key determines the label, the challenge, the private
identity and the NAF_Id. -/
@[req "REQ-33220-B.3-004" "REQ-33220-B.3-005" "REQ-33220-B.3-006" "REQ-33220-B.3-007"]
theorem nafParams_injective {l₁ c₁ i₁ n₁ l₂ c₂ i₂ n₂ : Octets}
    (h₁ : Fits l₁ ∧ Fits c₁ ∧ Fits i₁ ∧ Fits n₁)
    (h₂ : Fits l₂ ∧ Fits c₂ ∧ Fits i₂ ∧ Fits n₂)
    (h : inputString [fcGba] (nafParams l₁ c₁ i₁ n₁) =
      inputString [fcGba] (nafParams l₂ c₂ i₂ n₂)) :
    l₁ = l₂ ∧ c₁ = c₂ ∧ i₁ = i₂ ∧ n₁ = n₂ := by
  have e := inputString_injective [fcGba] (nafParams l₁ c₁ i₁ n₁) (nafParams l₂ c₂ i₂ n₂)
    (by
      intro p hp
      simp only [nafParams, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact h₁.1
      · exact h₁.2.1
      · exact h₁.2.2.1
      · exact h₁.2.2.2)
    (by
      intro p hp
      simp only [nafParams, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact h₂.1
      · exact h₂.2.1
      · exact h₂.2.2.1
      · exact h₂.2.2.2) h
  simpa [nafParams] using e

/-- The key material is restricted to one NAF (clauses 4.2.1 and 4.4): two
different NAF_Ids give two different KDF inputs, so a breach at one NAF or in one
Ua protocol does not give the KDF input of another one. -/
@[req "REQ-33220-4.2.1-002" "REQ-33220-4.4-005" "REQ-33220-4.4-006" "REQ-33220-B.3-008"]
theorem nafKey_input_separation (lbl rand impi : Octets) (a b : NafId) (hab : a ≠ b)
    (hl : Fits lbl) (hr : Fits rand) (hi : Fits impi) (ha : Fits a.octets) (hb : Fits b.octets) :
    inputString [fcGba] (nafParams lbl rand impi a.octets) ≠
      inputString [fcGba] (nafParams lbl rand impi b.octets) := by
  intro h
  exact hab (NafId.octets_injective
    (nafParams_injective ⟨hl, hr, hi, ha⟩ ⟨hl, hr, hi, hb⟩ h).2.2.2)

/-- `Ks_ext_NAF` and `Ks_int_NAF` of the same NAF are derived from different
inputs, because the static labels differ (clause 5.3.2). -/
theorem ext_int_input_separation (rand impi nafId : Octets)
    (hr : Fits rand) (hi : Fits impi) (hn : Fits nafId) :
    inputString [fcGba] (nafParams lblGbaMe rand impi nafId) ≠
      inputString [fcGba] (nafParams lblGbaU rand impi nafId) := by
  intro h
  have := (nafParams_injective ⟨by decide, hr, hi, hn⟩ ⟨by decide, hr, hi, hn⟩ h).1
  exact absurd this (by decide)

/-! ## Base64, B-TID and TMPI (Annex B.4) -/

/-- The base64 alphabet (RFC 4648 clause 4). -/
def b64Alphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList

def b64Char (n : Nat) : Char := b64Alphabet.getD (n % 64) 'A'

/-- Base64 with padding (RFC 4648 clause 4). -/
def base64 : Octets → List Char
  | a :: b :: c :: rest =>
    let v := a.toNat * 65536 + b.toNat * 256 + c.toNat
    b64Char (v / 262144) :: b64Char (v / 4096) :: b64Char (v / 64) :: b64Char v :: base64 rest
  | [a, b] =>
    let v := a.toNat * 65536 + b.toNat * 256
    [b64Char (v / 262144), b64Char (v / 4096), b64Char (v / 64), '=']
  | [a] =>
    let v := a.toNat * 65536
    [b64Char (v / 262144), b64Char (v / 4096), '=', '=']
  | [] => []

/-- `BSF_Id`: the BSF server name followed by the identifier for TMPI. -/
def bsfId (bsfName : Octets) : NafId := ⟨bsfName, Ua.tmpi⟩

/-- The domain part of every TMPI. -/
def tmpiDomain : String := "tmpi.bsf.3gppnetwork.org"

/-- The KDF output of the TMPI derivation: the parameters of `Ks_NAF` with the
`BSF_Id` in place of the NAF_Id. In GBA_U the ME uses the `Ks_ext_NAF` procedure,
which is this same derivation. -/
@[req "REQ-33220-B.4-001" "REQ-33220-B.4-002" "REQ-33220-B.4-003" "REQ-33220-B.4-011"]
def tmpiKdf (ks rand impi bsfName : Octets) : Octets := ksNaf ks rand impi (bsfId bsfName)

/-- `TMPI = TEMP@tmpi.bsf.3gppnetwork.org`, TEMP the base64 of the 24 most
significant octets of the KDF output. -/
@[req "REQ-33220-B.4-005" "REQ-33220-B.4-007" "REQ-33220-B.4-009" "REQ-33220-B.4-012"]
def tmpi (ks rand impi bsfName : Octets) : String :=
  String.ofList (base64 ((tmpiKdf ks rand impi bsfName).take 24)) ++ "@" ++ tmpiDomain

/-- A NAF cannot obtain the TMPI derivation as one of its keys unless it asks for
the TMPI identifier itself. -/
@[req "REQ-33220-B.4-004" "REQ-33220-B.4-006" "REQ-33220-B.4-008" "REQ-33220-B.4-010"]
theorem tmpi_input_separation (rand impi bsfName : Octets) (naf : NafId) (h : naf.ua ≠ Ua.tmpi)
    (hr : Fits rand) (hi : Fits impi) (hb : Fits (bsfId bsfName).octets) (hn : Fits naf.octets) :
    inputString [fcGba] (nafParams lblGbaMe rand impi naf.octets) ≠
      inputString [fcGba] (nafParams lblGbaMe rand impi (bsfId bsfName).octets) := by
  refine nafKey_input_separation lblGbaMe rand impi naf (bsfId bsfName) ?_
    (by decide) hr hi hn hb
  intro e
  exact h (by rw [e]; rfl)

/-! ## GBA_Digest derivations (Annexes B.5 and B.6) -/

/-- `"GBA_Digest_RESP"`. -/
def lblDigestResp : Octets :=
  [0x47, 0x42, 0x41, 0x5F, 0x44, 0x69, 0x67, 0x65, 0x73, 0x74, 0x5F, 0x52, 0x45, 0x53, 0x50]

/-- `"GBA_Digest_Ks"`. -/
def lblDigestKs : Octets :=
  [0x47, 0x42, 0x41, 0x5F, 0x44, 0x69, 0x67, 0x65, 0x73, 0x74, 0x5F, 0x4B, 0x73]

/-- `passwd = KDF (H(A1), "GBA_Digest_RESP", TLS_MK_Extr)`. -/
@[req "REQ-33220-B.5-001" "REQ-33220-B.5-002" "REQ-33220-B.5-003" "REQ-33220-B.5-004"]
def digestPasswd (hA1 tlsMkExtr : Octets) : Octets :=
  kdf hA1 [fcGba] [lblDigestResp, tlsMkExtr]

/-- `Ks = KDF (H(A1), "GBA_Digest_Ks", TLS_MK_Extr, RESP)`. -/
@[req "REQ-33220-B.5-005" "REQ-33220-B.5-006" "REQ-33220-B.5-007"]
def digestKs (hA1 tlsMkExtr resp : Octets) : Octets :=
  kdf hA1 [fcGba] [lblDigestKs, tlsMkExtr, resp]

/-- `Ks_NAF = KDF (Ks, "gba-digest", nonce, IMPI, NAF_Id)`. -/
@[req "REQ-33220-B.6-001" "REQ-33220-B.6-002" "REQ-33220-B.6-003" "REQ-33220-B.6-005"]
def digestKsNaf (ks nonce impi : Octets) (naf : NafId) : Octets :=
  nafKdf ks lblGbaDigest nonce impi naf

/-- A GBA_Digest NAF key never has the KDF input of an AKA-based one. -/
@[req "REQ-33220-B.6-004" "REQ-33220-B.6-007" "REQ-33220-B.6-009" "REQ-33220-B.6-011"]
theorem digest_aka_input_separation (nonce rand impi nafId : Octets)
    (hc : Fits nonce) (hr : Fits rand) (hi : Fits impi) (hn : Fits nafId) :
    inputString [fcGba] (nafParams lblGbaDigest nonce impi nafId) ≠
      inputString [fcGba] (nafParams lblGbaMe rand impi nafId) := by
  intro h
  have := (nafParams_injective ⟨by decide, hc, hi, hn⟩ ⟨by decide, hr, hi, hn⟩ h).1
  exact absurd this (by decide)

/-! ## 2G GBA derivations (clause I.5.2) -/

/-- `"3gpp-gba-res"`. -/
def lbl2gRes : Octets :=
  [0x33, 0x67, 0x70, 0x70, 0x2d, 0x67, 0x62, 0x61, 0x2d, 0x72, 0x65, 0x73]

/-- `"3gpp-gba-ks"`. -/
def lbl2gKs : Octets := [0x33, 0x67, 0x70, 0x70, 0x2d, 0x67, 0x62, 0x61, 0x2d, 0x6b, 0x73]

/-- `key = Kc || Kc || RAND`. -/
def key2g (kc rand : Octets) : Octets := kc ++ kc ++ rand

/-- `RES = KDF (key, "3gpp-gba-res", SRES)` truncated to 128 bits. The text does
not restate FC; `0x01` is taken as for the other GBA derivations. -/
def res2g (kc rand sres : Octets) : Octets :=
  (kdf (key2g kc rand) [fcGba] [lbl2gRes, sres]).take 16

/-- `Ks = KDF (key, Ks-input, "3gpp-gba-ks", SRES)`, parameters in the order
written. -/
@[req "REQ-33220-I.5.2-013"]
def ks2g (kc rand ksInput sres : Octets) : Octets :=
  kdf (key2g kc rand) [fcGba] [ksInput, lbl2gKs, sres]

end FiveGLean.TS33220
