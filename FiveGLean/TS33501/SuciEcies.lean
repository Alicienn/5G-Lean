/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Crypto.Aes
import FiveGLean.Crypto.Sha256
import FiveGLean.Crypto.Kdf
import FiveGLean.TS33501.AnnexCtoL

/-!
# TS 33.501 annex C.3: executable ECIES scheme output (profiles A and B)

Everything after the Diffie-Hellman step is computed here: the ANSI X9.63 KDF with SHA-256
(SECG SEC 1 v2 clause 3.6.1, as required by C.3.4.1 and C.3.4.2), the split of the keying
data into EK, ICB and MK (C.3.2), AES-128-CTR with a 32-bit counter increment (C.3.4.0),
and the MAC tag (the `maclen` most significant octets of HMAC-SHA-256 over the ciphertext).
The shared secret `Z` (X25519 for profile A, ECCDH for profile B) is an input, because the
curve arithmetic is not implemented; the implementers' test data of clause C.4 give `Z`
and check every later step.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto FiveGLean.Crypto.Aes

/-- ANSI X9.63 KDF with SHA-256: `SHA-256 (Z || counter || SharedInfo)` for the 32-bit
big-endian counters 1, 2, ..., concatenated and cut to `len` octets. -/
def x963Kdf (z sharedInfo : Octets) (len : Nat) : Octets :=
  ((List.range ((len + 31) / 32)).flatMap fun i =>
    sha256 (z ++ Kdf.natBE 4 (i + 1) ++ sharedInfo)).take len

/-- The keying data of clause C.3.2: leftmost `enckeylen` octets are EK, the next `icblen`
octets the ICB, the rightmost `mackeylen` octets the MAC key. -/
structure EciesKeys where
  enc : Octets
  icb : Octets
  mac : Octets
  deriving DecidableEq, Repr

/-- The ephemeral public key is SharedInfo1 of the KDF (clause C.3.2, Figure C.3.2-1). -/
@[req "REQ-33501-C.3.2-001" "REQ-33501-C.3.2-002"]
def eciesKeys (p : EciesProfile) (z ephPublic : Octets) : EciesKeys :=
  let k := x963Kdf z ephPublic (p.encKeyLen + p.icbLen + p.macKeyLen)
  ⟨k.take p.encKeyLen, (k.drop p.encKeyLen).take p.icbLen, k.drop (p.encKeyLen + p.icbLen)⟩

/-- Increment of the counter block with `m = 32` bits (NIST SP 800-38A B.1): only the
last four octets are incremented, modulo 2^32. -/
def inc32 (c : Octets) : Octets :=
  c.take (c.length - 4) ++
    Kdf.natBE 4 ((c.drop (c.length - 4)).foldl (fun a b => a * 256 + b.toNat) 0 + 1)

/-- AES-CTR keystream with the 32-bit increment, from the ICB (which is `T_1`). -/
def ctr32Keystream (key icb : Octets) (len : Nat) : Octets :=
  (((List.range ((len + 15) / 16)).foldl
    (fun (acc : Octets × Octets) _ => (acc.1 ++ encryptBlock key acc.2, inc32 acc.2))
    ([], icb)).1).take len

/-- AES-128-CTR encryption or decryption. -/
def ctr32 (key icb msg : Octets) : Octets := xorBytes msg (ctr32Keystream key icb msg.length)

/-- The scheme output of clause C.3.2 for a given shared secret `Z`: the ephemeral public
key, the ciphertext and the MAC tag (the `maclen` most significant octets of
HMAC-SHA-256 over the ciphertext). -/
@[req "REQ-33501-C.3.2-003" "REQ-33501-C.3.4.0-002" "REQ-33501-C.3.4.0-003"]
def eciesSchemeOutput (p : EciesProfile) (z ephPublic plaintext : Octets) : Octets :=
  let k := eciesKeys p z ephPublic
  let c := ctr32 k.enc k.icb plaintext
  ephPublic ++ c ++ (hmacSha256 k.mac c).take p.macLen

/-- The scheme output starts with the ephemeral public key (so that the home network can
find it, clause C.3.3). -/
theorem eciesSchemeOutput_prefix (p : EciesProfile) (z e m : Octets) :
    ∃ rest, eciesSchemeOutput p z e m = e ++ rest := by
  refine ⟨ctr32 (eciesKeys p z e).enc (eciesKeys p z e).icb m ++
    (hmacSha256 (eciesKeys p z e).mac
      (ctr32 (eciesKeys p z e).enc (eciesKeys p z e).icb m)).take p.macLen, ?_⟩
  simp [eciesSchemeOutput]

/-! ### Implementers' test data of clause C.4 (V19.7.0) -/

-- C.4.3.1: profile A, IMSI based SUPI, MSIN 001002086
#guard toHex (eciesKeys profileA (hex "028ddf890ec83cdf163947ce45f6ec1a0e3070ea5fe57e2b1f05139f3e82422a") (hex "b2e92f836055a255837debf850b528997ce0201cb82adfe4be1f587d07d8457d")).enc == "2ba342cabd2b3b1e5e4e890da11b65f6"
#guard toHex (eciesKeys profileA (hex "028ddf890ec83cdf163947ce45f6ec1a0e3070ea5fe57e2b1f05139f3e82422a") (hex "b2e92f836055a255837debf850b528997ce0201cb82adfe4be1f587d07d8457d")).icb == "e2622cb0cdd08204e721c8ea9b95a7c6"
#guard toHex (eciesKeys profileA (hex "028ddf890ec83cdf163947ce45f6ec1a0e3070ea5fe57e2b1f05139f3e82422a") (hex "b2e92f836055a255837debf850b528997ce0201cb82adfe4be1f587d07d8457d")).mac == "d9846966fb7cf5fcf11266c5957dea60b83fff2b7c940690a4bfe57b1eb52bd2"
#guard msinOctets [0, 0, 1, 0, 0, 2, 0, 8, 6] == hex "00012080f6"
#guard toHex (eciesSchemeOutput profileA (hex "028ddf890ec83cdf163947ce45f6ec1a0e3070ea5fe57e2b1f05139f3e82422a") (hex "b2e92f836055a255837debf850b528997ce0201cb82adfe4be1f587d07d8457d") (msinOctets [0, 0, 1, 0, 0, 2, 0, 8, 6])) == "b2e92f836055a255837debf850b528997ce0201cb82adfe4be1f587d07d8457dcb02352410cddd9e730ef3fa87"

-- C.4.3.2: profile A, network specific identifier (two counter blocks)
#guard toHex (eciesSchemeOutput profileA (hex "511C1DF473BB88317F923501F8BA944FD3B667D25699DCB552DBCEF60BBDC56D") (hex "977D8B2FDAA7B64AA700D04227D5B440630EA4EC50F9082273A26BB678C92222") (utf8 "verylongusername1")) == "977d8b2fdaa7b64aa700d04227d5b440630ea4ec50f9082273a26bb678c92222" ++ "8e358a1582adb15322c10e515141d2039a" ++ "12e1d7783a97f1ac"

-- C.4.4.1: profile B, compressed ephemeral public key
#guard toHex (eciesSchemeOutput profileB (hex "6C7E6518980025B982FBB2FF746E3C2E85A196D252099A7AD23EA7B4C0959CAE") (hex "039AAB8376597021E855679A9778EA0B67396E68C66DF32C0F41E9ACCA2DA9B9D1") (hex "00012080F6")) == "039aab8376597021e855679a9778ea0b67396e68c66df32c0f41e9acca2da9b9d146a33fc2716ac7dae96aa30a4d"

end FiveGLean.TS33501
