/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Crypto.Sha256
import FiveGLean.Crypto.Aes
import FiveGLean.Crypto.Kdf
import FiveGLean.Crypto.Snow3G

/-!
# ECIES for SUCI protection (TS 33.501 Annex C.3, profiles A and B)

Executable model of the Elliptic Curve Integrated Encryption Scheme used to conceal the
SUPI. Profile A uses X25519 (RFC 7748), profile B uses secp256r1 with point compression
(SEC 1, FIPS 186). Both use the ANSI X9.63 KDF with SHA-256 and the ephemeral public key
as SharedInfo1, AES-128 in CTR mode, and HMAC-SHA-256 truncated to 8 octets with an empty
SharedInfo2. The keying data of 64 octets is parsed as encryption key (16), initial counter
block (16) and MAC key (32).

The curve arithmetic is plain modular arithmetic on natural numbers. It is checked by the
test data of TS 33.501 clause C.4 (see `FiveGLean.Crypto.EciesTests`). The Diffie-Hellman
agreement `x25519 a (x25519 b 9) = x25519 b (x25519 a 9)` is not proved in general: the
theorems below take it as a hypothesis and prove everything else (parsing, MAC, CTR mode).

Two definitions carry a padding that is a no-op on every real digest and keystream
(`macTag`, `ksFix`): it makes the length facts provable without reasoning about the
AES and SHA-256 implementations.
-/

namespace FiveGLean.Crypto.Ecies

open FiveGLean.Crypto

/-! ## Number helpers -/

/-- Big-endian value of a byte string. -/
def bytesToNat (bs : List UInt8) : Nat := bs.foldl (fun a b => a * 256 + b.toNat) 0

/-- Little-endian value of a byte string. -/
def leToNat (bs : List UInt8) : Nat := bs.foldr (fun b a => a * 256 + b.toNat) 0

/-- `w` little-endian bytes of `n`. -/
def natToLE (w n : Nat) : List UInt8 := (List.range w).map fun i => UInt8.ofNat (n / 256 ^ i % 256)

/-- Modular exponentiation (square and multiply). -/
def powModAux (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
    if e = 0 then acc
    else powModAux m f (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

def powMod (m b e : Nat) : Nat := powModAux m (e.log2 + 1) (b % m) e 1

/-! ## X25519 (RFC 7748, section 5) -/

def p25519 : Nat := 2 ^ 255 - 19

/-- Scalar decoding with clamping (RFC 7748 `decodeScalar25519`). -/
def clamp25519 (k : List UInt8) : Nat :=
  let n := leToNat k % 2 ^ 255
  let n := n - n % 8
  if n / 2 ^ 254 % 2 = 1 then n else n + 2 ^ 254

/-- The Montgomery ladder of RFC 7748, on the u-coordinate only. -/
def x25519Mul (k u : Nat) : Nat :=
  let p := p25519
  let x1 := u % p
  let r := (List.range 255).reverse.foldl
    (fun (st : Nat × Nat × Nat × Nat) t =>
      let bit := k.testBit t
      let (x2, z2, x3, z3) := if bit then (st.2.2.1, st.2.2.2, st.1, st.2.1) else st
      let a := (x2 + z2) % p
      let aa := a * a % p
      let b := (x2 + p - z2) % p
      let bb := b * b % p
      let e := (aa + p - bb) % p
      let c := (x3 + z3) % p
      let d := (x3 + p - z3) % p
      let da := d * a % p
      let cb := c * b % p
      let s := (da + cb) % p
      let df := (da + p - cb) % p
      let nx3 := s * s % p
      let nz3 := x1 * (df * df % p) % p
      let nx2 := aa * bb % p
      let nz2 := e * ((aa + 121665 * e) % p) % p
      if bit then (nx3, nz3, nx2, nz2) else (nx2, nz2, nx3, nz3))
    (1, 0, x1, 1)
  r.1 * powMod p r.2.1 (p - 2) % p

/-- X25519 on octet strings: scalar and u-coordinate of 32 octets, 32 octets out. -/
def x25519 (k u : List UInt8) : List UInt8 :=
  natToLE 32 (x25519Mul (clamp25519 k) (leToNat u % 2 ^ 255))

/-- The base point u = 9. -/
def basePointA : List UInt8 := 9 :: List.replicate 31 0

/-! ## secp256r1 (FIPS 186-4 D.1.2.3, SEC 1) -/

abbrev Pt := Nat × Nat

def pP : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
def pB : Nat := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
def pN : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
def pG : Pt := (0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
                0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5)

def pInv (x : Nat) : Nat := powMod pP x (pP - 2)

/-- Curve equation `y^2 = x^3 - 3x + b`. -/
def onCurve (q : Pt) : Bool :=
  q.2 * q.2 % pP == (q.1 * q.1 % pP * q.1 + (pP - 3) * q.1 + pB) % pP

/-- Point addition in affine coordinates; `none` is the point at infinity. -/
def padd : Option Pt → Option Pt → Option Pt
  | none, q => q
  | q, none => q
  | some (x1, y1), some (x2, y2) =>
    if x1 = x2 then
      if y1 = y2 ∧ y1 ≠ 0 then
        let l := (3 * (x1 * x1 % pP) + (pP - 3)) % pP * pInv (2 * y1 % pP) % pP
        let x3 := (l * l + 2 * pP - 2 * x1) % pP
        some (x3, (l * ((x1 + pP - x3) % pP) + pP - y1) % pP)
      else none
    else
      let l := (y2 + pP - y1) % pP * pInv ((x2 + pP - x1) % pP) % pP
      let x3 := (l * l + 2 * pP - x1 - x2) % pP
      some (x3, (l * ((x1 + pP - x3) % pP) + pP - y1) % pP)

/-- Scalar multiplication, double and add from the most significant bit. -/
def smul (k : Nat) (q : Pt) : Option Pt :=
  (List.range (k.log2 + 1)).reverse.foldl
    (fun acc i =>
      let d := padd acc acc
      if k.testBit i then padd d (some q) else d) none

/-- SEC 1 compressed encoding: `02` or `03` then the x coordinate. -/
def compress (q : Pt) : List UInt8 :=
  (if q.2 % 2 = 0 then 2 else 3) :: Kdf.natBE 32 q.1

/-- Decoding of a compressed (33 octets) or uncompressed (65 octets) point; the point is
checked to lie on the curve. -/
def decompress : List UInt8 → Option Pt
  | t :: rest =>
    if (t = 2 ∨ t = 3) ∧ rest.length = 32 then
      let x := bytesToNat rest
      if x < pP then
        let rhs := (x * x % pP * x + (pP - 3) * x + pB) % pP
        let y := powMod pP rhs ((pP + 1) / 4)
        if y * y % pP = rhs then
          some (x, if y % 2 = t.toNat % 2 then y else pP - y)
        else none
      else none
    else if t = 4 ∧ rest.length = 64 then
      let q := (bytesToNat (rest.take 32), bytesToNat (rest.drop 32))
      if q.1 < pP ∧ q.2 < pP ∧ onCurve q = true then some q else none
    else none
  | [] => none

/-- ECDH shared secret: the x coordinate of `d * Q`, 32 octets. -/
def p256Shared (d : Nat) (q : Pt) : Option (List UInt8) :=
  match smul d q with
  | some (x, _) => some (Kdf.natBE 32 x)
  | none => none

/-! ## Profiles -/

inductive Profile where
  | A
  | B
  deriving DecidableEq, Repr

/-- Length of the ephemeral public key in the scheme output. -/
def Profile.pubLen : Profile → Nat
  | .A => 32
  | .B => 33

/-- The named curves of the two profiles. -/
inductive NamedCurve where
  | curve25519
  | secp256r1
  deriving DecidableEq, Repr

/-- The prime of the field that a named curve is defined over. -/
def NamedCurve.fieldPrime : NamedCurve → Nat
  | .curve25519 => 2 ^ 255 - 19
  | .secp256r1 => pP

/-- Each profile uses a named curve over a prime field: Curve25519 for profile A, secp256r1 for
profile B. -/
@[req "REQ-33501-C.3.4.0-001" "REQ-33501-C.3.4.2-003"]
def Profile.namedCurve : Profile → NamedCurve
  | .A => .curve25519
  | .B => .secp256r1

/-- Whether a profile compresses points. -/
inductive PointCompression where
  | notApplicable
  | compressed
  deriving DecidableEq, Repr

@[req "REQ-33501-C.3.4.1-005" "REQ-33501-C.3.4.2-005"]
def Profile.pointCompression : Profile → PointCompression
  | .A => .notApplicable
  | .B => .compressed

/-- Ephemeral public key from an ephemeral private key (32 octets). -/
@[req "REQ-33501-C.3.4.1-003" "REQ-33501-C.3.4.0-006"]
def ephPublic : Profile → List UInt8 → Option (List UInt8)
  | .A, priv => if priv.length = 32 then some (x25519 priv basePointA) else none
  | .B, priv =>
    let d := bytesToNat priv
    if priv.length = 32 ∧ 0 < d ∧ d < pN then (smul d pG).map compress else none

/-- Diffie-Hellman shared secret from a private key and the peer's public key. Profile A
rejects the all-zero output (low order points), profile B rejects points off the curve. -/
@[req "REQ-33501-C.3.4.1-004" "REQ-33501-C.3.4.2-004" "REQ-33501-C.3.4.0-007"]
def sharedSecret : Profile → List UInt8 → List UInt8 → Option (List UInt8)
  | .A, priv, peer =>
    if priv.length = 32 ∧ peer.length = 32 then
      let z := x25519 priv peer
      if z.all (· == 0) then none else some z
    else none
  | .B, priv, peer =>
    let d := bytesToNat priv
    if priv.length = 32 ∧ 0 < d ∧ d < pN then
      match decompress peer with
      | some q => p256Shared d q
      | none => none
    else none

/-! ## Symmetric part -/

/-- ANSI X9.63 KDF with SHA-256: `Hash (Z || Counter || SharedInfo)` for counters from 1. -/
@[req "REQ-33501-C.3.4.1-006" "REQ-33501-C.3.4.1-007" "REQ-33501-C.3.4.2-006"
  "REQ-33501-C.3.4.2-007"]
def x963Kdf (z info : List UInt8) (len : Nat) : List UInt8 :=
  ((List.range ((len + 31) / 32)).flatMap fun i => sha256 (z ++ Kdf.natBE 4 (i + 1) ++ info)).take len

/-- Keying data, 64 octets: encryption key, initial counter block, MAC key. -/
@[req "REQ-33501-C.3.4.1-008" "REQ-33501-C.3.4.2-008"]
def keyingData (z eph : List UInt8) : List UInt8 := x963Kdf z eph 64

@[req "REQ-33501-C.3.4.1-014" "REQ-33501-C.3.4.2-014"]
def encKey (z eph : List UInt8) : List UInt8 := (keyingData z eph).take 16
@[req "REQ-33501-C.3.4.1-015" "REQ-33501-C.3.4.2-015"]
def icbOf (z eph : List UInt8) : List UInt8 := ((keyingData z eph).drop 16).take 16
def macKey (z eph : List UInt8) : List UInt8 := (keyingData z eph).drop 32

/-- The `i`-th counter block: the standard incrementing function of
NIST SP 800-38A B.1 with `m = 32`, which changes the last 32 bits only. -/
@[req "REQ-33501-C.3.4.0-002"]
def counterBlock (icb : List UInt8) (i : Nat) : List UInt8 :=
  icb.take 12 ++ Kdf.natBE 4 ((bytesToNat (icb.drop 12) + i) % 2 ^ 32)

#guard counterBlock (List.replicate 16 0xff) 1 == List.replicate 12 0xff ++ [0, 0, 0, 0]

/-- AES-128 CTR keystream over these counter blocks. -/
@[req "REQ-33501-C.3.4.1-013" "REQ-33501-C.3.4.2-013"]
def ctr32Keystream (key icb : List UInt8) (n : Nat) : List UInt8 :=
  ((List.range ((n + 15) / 16)).flatMap fun i =>
    Aes.encryptBlock key (counterBlock icb i)).take n

/-- AES-CTR keystream padded with zeroes to at least `n` octets (the padding never
applies to the real AES implementation). -/
def ksFix (key icb : List UInt8) (n : Nat) : List UInt8 :=
  let k := ctr32Keystream key icb n
  k ++ List.replicate (n - k.length) 0

theorem ksFix_length_ge (key icb : List UInt8) (n : Nat) : n ≤ (ksFix key icb n).length := by
  simp only [ksFix, List.length_append, List.length_replicate]
  omega

/-- HMAC-SHA-256 truncated to 8 octets (padded to 8 for the length lemma). -/
@[req "REQ-33501-C.3.4.0-003" "REQ-33501-C.3.4.1-009" "REQ-33501-C.3.4.2-009"]
def macTag (mk ct : List UInt8) : List UInt8 :=
  let t := (hmacSha256 mk ct).take 8
  t ++ List.replicate (8 - t.length) 0

@[req "REQ-33501-C.3.4.1-011" "REQ-33501-C.3.4.2-011"]
theorem macTag_length (mk ct : List UInt8) : (macTag mk ct).length = 8 := by
  simp only [macTag, List.length_append, List.length_replicate, List.length_take]
  omega

/-- Ciphertext and MAC tag of a plaintext under the shared secret and ephemeral key. -/
def sealParts (z eph pt : List UInt8) : List UInt8 × List UInt8 :=
  let ct := xorBytes pt (ksFix (encKey z eph) (icbOf z eph) pt.length)
  (ct, macTag (macKey z eph) ct)

/-- The scheme output: ephemeral public key, ciphertext, MAC tag. -/
def sealWith (z eph pt : List UInt8) : List UInt8 :=
  eph ++ (sealParts z eph pt).1 ++ (sealParts z eph pt).2

/-- The input of the MAC of ECIES: the ciphertext followed by SharedInfo2. -/
def macInput (ciphertext sharedInfo2 : List UInt8) : List UInt8 := ciphertext ++ sharedInfo2

/-- SharedInfo2 is the empty string: the MAC tag of the scheme output is over the ciphertext
followed by nothing. -/
@[req "REQ-33501-C.3.4.1-012" "REQ-33501-C.3.4.2-012"]
theorem mac_tag_with_empty_shared_info2 (z eph pt : List UInt8) :
    (sealParts z eph pt).2 =
      macTag (macKey z eph)
        (macInput (ciphertext := (sealParts z eph pt).1) (sharedInfo2 := [])) := by
  simp [sealParts, macInput]

/-- MAC check, then decryption. -/
def openParts (z eph ct tag : List UInt8) : Option (List UInt8) :=
  if macTag (macKey z eph) ct == tag then
    some (xorBytes ct (ksFix (encKey z eph) (icbOf z eph) ct.length))
  else none

/-- Split a scheme output into ephemeral key (`n` octets), ciphertext and 8 octet tag. -/
def splitOutput (n : Nat) (out : List UInt8) : Option (List UInt8 × List UInt8 × List UInt8) :=
  if out.length < n + 8 then none
  else some (out.take n, (out.drop n).take (out.length - n - 8), out.drop (out.length - 8))

theorem splitOutput_join (n : Nat) (pub ct tag : List UInt8) (hp : pub.length = n)
    (ht : tag.length = 8) : splitOutput n (pub ++ ct ++ tag) = some (pub, ct, tag) := by
  subst hp
  have hl : (pub ++ ct ++ tag).length = pub.length + ct.length + 8 := by
    simp only [List.length_append, ht]
  have e1 : (pub ++ ct ++ tag).take pub.length = pub := by
    rw [List.append_assoc]; exact List.take_left' rfl
  have e2 : ((pub ++ ct ++ tag).drop pub.length).take ((pub ++ ct ++ tag).length - pub.length - 8)
      = ct := by
    rw [hl, List.append_assoc, List.drop_left' rfl]
    have : pub.length + ct.length + 8 - pub.length - 8 = ct.length := by omega
    rw [this]; exact List.take_left' rfl
  have e3 : (pub ++ ct ++ tag).drop ((pub ++ ct ++ tag).length - 8) = tag := by
    rw [hl]
    have h2 : (pub ++ ct).length = pub.length + ct.length := List.length_append ..
    have : pub.length + ct.length + 8 - 8 = (pub ++ ct).length := by omega
    rw [this]; exact List.drop_left' rfl
  have hc : ¬ ((pub ++ ct ++ tag).length < pub.length + 8) := by omega
  unfold splitOutput
  rw [ite_eq_right hc, e1, e2, e3]

theorem sealParts_ct_length (z eph pt : List UInt8) : (sealParts z eph pt).1.length = pt.length := by
  have := ksFix_length_ge (encKey z eph) (icbOf z eph) pt.length
  have e := Snow3G.xorBytes_length pt (ksFix (encKey z eph) (icbOf z eph) pt.length)
  simp only [sealParts]
  rw [e]
  omega

/-- The MAC accepts what was sealed, and decryption inverts encryption. -/
theorem openParts_sealParts (z eph pt : List UInt8) :
    openParts z eph (sealParts z eph pt).1 (sealParts z eph pt).2 = some pt := by
  have hlen := sealParts_ct_length z eph pt
  have hge := ksFix_length_ge (encKey z eph) (icbOf z eph) pt.length
  have key : xorBytes (xorBytes pt (ksFix (encKey z eph) (icbOf z eph) pt.length))
      (ksFix (encKey z eph) (icbOf z eph) pt.length) = pt :=
    Snow3G.xorBytes_xorBytes _ _ hge
  simp only [openParts, sealParts] at hlen ⊢
  rw [hlen]
  simp [key]

/-! ## The scheme -/

/-- Concealment at the UE: ephemeral key pair from `ephPriv`, shared secret with the home
network public key, scheme output. -/
def conceal (pr : Profile) (hnPub ephPriv plain : List UInt8) : Option (List UInt8) :=
  match ephPublic pr ephPriv, sharedSecret pr ephPriv hnPub with
  | some eph, some z => some (sealWith z eph plain)
  | _, _ => none

/-- De-concealment at the SIDF with the home network private key. -/
def deconceal (pr : Profile) (hnPriv out : List UInt8) : Option (List UInt8) :=
  match splitOutput pr.pubLen out with
  | some (eph, ct, tag) =>
    match sharedSecret pr hnPriv eph with
    | some z => openParts z eph ct tag
    | none => none
  | none => none

/-- Profile A generates its key pair and computes its shared secret with X25519 of RFC 7748. -/
@[req "REQ-33501-C.3.4.0-004"]
theorem profileA_key_generation_and_shared_secret_are_x25519 (priv peer : List UInt8)
    (privLength : priv.length = 32) (peerLength : peer.length = 32)
    (nonZero : (x25519 priv peer).all (· == 0) = false) :
    ephPublic .A priv = some (x25519 priv basePointA) ∧
      sharedSecret .A priv peer = some (x25519 priv peer) := by
  simp [ephPublic, sharedSecret, privLength, peerLength, nonZero]

/-- In profile A the shared secret output of X25519 is the input Z of the ECIES KDF that derives
the keys of the concealment. -/
@[req "REQ-33501-C.3.4.0-005"]
theorem profileA_x25519_output_is_kdf_input_z (hnPub ephPriv plain eph z : List UInt8)
    (publicKey : ephPublic .A ephPriv = some eph)
    (shared : sharedSecret .A ephPriv hnPub = some z) :
    z = x25519 ephPriv hnPub ∧ conceal .A hnPub ephPriv plain = some (sealWith z eph plain) ∧
      keyingData z eph = x963Kdf (x25519 ephPriv hnPub) eph 64 := by
  have output : z = x25519 ephPriv hnPub := by
    have h := shared
    simp only [sharedSecret] at h
    split at h
    · split at h
      · simp at h
      · exact (Option.some.inj h).symm
    · simp at h
  refine ⟨output, ?_, ?_⟩
  · simp [conceal, publicKey, shared]
  · rw [output]
    rfl

/-- To de-conceal, the home network uses the ephemeral public key that it received, at the head
of the scheme output, and its own private key. -/
@[req "REQ-33501-C.3.3-001"]
theorem deconceal_uses_received_ephemeral_key_and_private_key (pr : Profile)
    (hnPriv receivedEph ciphertext tag : List UInt8) (ephLength : receivedEph.length = pr.pubLen)
    (tagLength : tag.length = 8) :
    deconceal pr hnPriv (receivedEph ++ ciphertext ++ tag) =
      (sharedSecret pr hnPriv receivedEph).bind fun z => openParts z receivedEph ciphertext tag := by
  unfold deconceal
  rw [splitOutput_join _ _ _ _ ephLength tagLength]
  cases h : sharedSecret pr hnPriv receivedEph <;> simp [h]

theorem deconceal_sealWith (pr : Profile) (hnPriv eph z plain : List UInt8)
    (hl : eph.length = pr.pubLen) (hz : sharedSecret pr hnPriv eph = some z) :
    deconceal pr hnPriv (sealWith z eph plain) = some plain := by
  have hs : splitOutput pr.pubLen (sealWith z eph plain) =
      some (eph, (sealParts z eph plain).1, (sealParts z eph plain).2) := by
    unfold sealWith
    exact splitOutput_join _ _ _ _ hl (macTag_length _ _)
  simp only [deconceal, hs, hz]
  exact openParts_sealParts z eph plain

/-- De-concealment inverts concealment, provided the two Diffie-Hellman computations agree
(`hz`, `hz'`; true for X25519 and ECDH, checked on the Annex C.4 data). -/
theorem deconceal_conceal (pr : Profile) (hnPub hnPriv ephPriv plain out eph z : List UInt8)
    (he : ephPublic pr ephPriv = some eph) (hl : eph.length = pr.pubLen)
    (hz : sharedSecret pr ephPriv hnPub = some z) (hz' : sharedSecret pr hnPriv eph = some z)
    (hout : conceal pr hnPub ephPriv plain = some out) :
    deconceal pr hnPriv out = some plain := by
  have h1 : conceal pr hnPub ephPriv plain = some (sealWith z eph plain) := by
    simp [conceal, he, hz]
  rw [h1] at hout
  injection hout with hout
  subst hout
  exact deconceal_sealWith pr hnPriv eph z plain hl hz'

/-- The scheme output has the ephemeral public key first, then a ciphertext of the length
of the plaintext, then an 8 octet tag. -/
theorem sealWith_length (z eph pt : List UInt8) :
    (sealWith z eph pt).length = eph.length + pt.length + 8 := by
  simp only [sealWith, List.length_append, sealParts_ct_length]
  have h2 : (sealParts z eph pt).2.length = 8 := macTag_length _ _
  omega

/-- The ephemeral public key (and so the whole keying data) does not depend on the
plaintext: only the ciphertext part of the output does. -/
theorem sealWith_prefix (z eph pt pt' : List UInt8) :
    (sealWith z eph pt).take eph.length = (sealWith z eph pt').take eph.length := by
  simp only [sealWith, List.append_assoc]
  rw [List.take_left' rfl, List.take_left' rfl]

/-- With the keystream fixed by the keying data, two plaintexts of the same length give
different ciphertexts: the ciphertext is a one-time pad of the scheme input. -/
theorem sealParts_ct_injective (z eph pt pt' : List UInt8) (hlen : pt.length = pt'.length)
    (h : (sealParts z eph pt).1 = (sealParts z eph pt').1) : pt = pt' := by
  have hge := ksFix_length_ge (encKey z eph) (icbOf z eph) pt.length
  simp only [sealParts] at h
  rw [← hlen] at h
  have a := Snow3G.xorBytes_xorBytes pt (ksFix (encKey z eph) (icbOf z eph) pt.length) hge
  have b := Snow3G.xorBytes_xorBytes pt' (ksFix (encKey z eph) (icbOf z eph) pt.length)
    (by rw [← hlen]; exact hge)
  calc pt = xorBytes (xorBytes pt (ksFix (encKey z eph) (icbOf z eph) pt.length))
        (ksFix (encKey z eph) (icbOf z eph) pt.length) := a.symm
    _ = xorBytes (xorBytes pt' (ksFix (encKey z eph) (icbOf z eph) pt.length))
        (ksFix (encKey z eph) (icbOf z eph) pt.length) := by rw [h]
    _ = pt' := b

/-- The ephemeral public key has the length of the profile. -/
theorem ephPublic_length (pr : Profile) (priv eph : List UInt8)
    (h : ephPublic pr priv = some eph) : eph.length = pr.pubLen := by
  cases pr with
  | A =>
    simp only [ephPublic] at h
    split at h
    · injection h with h
      subst h
      simp [x25519, natToLE, Profile.pubLen]
    · simp at h
  | B =>
    simp only [ephPublic] at h
    split at h
    · cases hs : smul (bytesToNat priv) pG with
      | none => simp [hs] at h
      | some q =>
        simp [hs] at h
        subst h
        simp [compress, Kdf.natBE, Profile.pubLen]
    · simp at h

/-- What a successful concealment consists of. -/
theorem conceal_some (pr : Profile) (hnPub ephPriv plain out : List UInt8)
    (h : conceal pr hnPub ephPriv plain = some out) :
    ∃ eph z, ephPublic pr ephPriv = some eph ∧ sharedSecret pr ephPriv hnPub = some z ∧
      out = sealWith z eph plain := by
  cases hE : ephPublic pr ephPriv with
  | none => simp [conceal, hE] at h
  | some eph =>
    cases hZ : sharedSecret pr ephPriv hnPub with
    | none => simp [conceal, hE, hZ] at h
    | some z =>
      simp [conceal, hE, hZ] at h
      exact ⟨eph, z, rfl, rfl, h.symm⟩

/-- De-concealment inverts concealment whenever the Diffie-Hellman computations of the two
sides agree on the ephemeral key actually used. -/
theorem deconceal_conceal_of_agree (pr : Profile) (hnPub hnPriv ephPriv plain out : List UInt8)
    (hagree : ∀ eph, ephPublic pr ephPriv = some eph →
      sharedSecret pr ephPriv hnPub = sharedSecret pr hnPriv eph)
    (hout : conceal pr hnPub ephPriv plain = some out) :
    deconceal pr hnPriv out = some plain := by
  obtain ⟨eph, z, he, hz, rfl⟩ := conceal_some pr hnPub ephPriv plain out hout
  exact deconceal_sealWith pr hnPriv eph z plain (ephPublic_length pr ephPriv eph he)
    ((hagree eph he).symm.trans hz)

/-- The scheme output of a successful concealment has the layout ephemeral key, ciphertext,
tag, and its length is that of the key, the plaintext and 8 octets: the plaintext length is
the only plaintext property visible in the output size. -/
theorem conceal_length (pr : Profile) (hnPub ephPriv plain out : List UInt8)
    (h : conceal pr hnPub ephPriv plain = some out) :
    out.length = pr.pubLen + plain.length + 8 := by
  obtain ⟨eph, z, he, _, rfl⟩ := conceal_some pr hnPub ephPriv plain out h
  rw [sealWith_length, ephPublic_length pr ephPriv eph he]

theorem sealWith_take (z eph pt : List UInt8) : (sealWith z eph pt).take eph.length = eph := by
  simp only [sealWith, List.append_assoc]
  exact List.take_left' rfl

/-- The first octets of the scheme output are the ephemeral public key, which depends only on
the ephemeral private key and not on the plaintext. -/
theorem conceal_prefix (pr : Profile) (hnPub ephPriv plain out : List UInt8)
    (h : conceal pr hnPub ephPriv plain = some out) :
    ephPublic pr ephPriv = some (out.take pr.pubLen) := by
  obtain ⟨eph, z, he, _, rfl⟩ := conceal_some pr hnPub ephPriv plain out h
  rw [← ephPublic_length pr ephPriv eph he, sealWith_take, he]

/-- The final output is the concatenation of the ECC ephemeral public key, the ciphertext value
and the MAC tag value. -/
@[req "REQ-33501-C.3.2-003"]
theorem sealWith_concatenation (z ephemeralPublicKey plaintext : List UInt8) :
    let ciphertext := xorBytes plaintext
      (ksFix (encKey z ephemeralPublicKey) (icbOf z ephemeralPublicKey) plaintext.length)
    let macTagValue := macTag (macKey z ephemeralPublicKey) ciphertext
    sealWith z ephemeralPublicKey plaintext =
      ephemeralPublicKey ++ ciphertext ++ macTagValue := rfl

end FiveGLean.Crypto.Ecies
