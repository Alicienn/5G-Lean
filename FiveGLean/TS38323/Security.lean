/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38323.Pdu
import FiveGLean.Crypto.Nea2
import FiveGLean.Crypto.Snow3G
import FiveGLean.Crypto.Zuc

/-!
# TS 38.323 clauses 5.8 and 5.9: ciphering and integrity protection

In plain words: before a Data PDU leaves, PDCP computes a 4-octet integrity
tag (MAC-I) over the header and the packet, then encrypts the packet and the
tag (but never the header nor the SDAP header). The receiver decrypts and
checks the tag. Both use the COUNT of the packet, the bearer number and the
direction, so the same COUNT must never be reused with the same key.

The algorithms are those of J3-a (`FiveGLean.Crypto`): NEA0-NEA3 and
NIA0-NIA3 of TS 33.501 annex D. All NEA algorithms are stream ciphers, so
deciphering is the same function as ciphering; `CipherInverse` states the law
the receiver relies on, and it is proved for NEA0, NEA1 and NEA3 on whole
octet strings. (For NEA2 the law depends on AES-CTR, whose involution is not
yet proved in the crypto library: it is a hypothesis of the theorems that
need it.)
-/

namespace FiveGLean.TS38323

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec FiveGLean.Crypto

/-- DIRECTION input of the security algorithms (TS 33.501): 0 for uplink, 1
for downlink. On sidelink the value is set as in TS 33.536 and given by the
caller. -/
inductive Direction where
  | uplink
  | downlink
  deriving Repr, DecidableEq, Inhabited

/-- The DIRECTION bit. -/
def Direction.bit : Direction → Bool
  | .uplink => false
  | .downlink => true

/-- One ciphering algorithm applied to a whole octet string (LENGTH = 8 times
its number of octets). -/
@[req "REQ-38323-5.8-001" "REQ-38323-5.8-006"]
def cipherWith (alg : CipherAlg) (key : Bytes) (count bearer : Nat) (dir : Direction)
    (m : Bytes) : Bytes :=
  let len := 8 * m.length
  match alg with
  | .nea0 => Zuc.nea0 m
  | .nea1 => Snow3G.nea1 key (UInt32.ofNat count) (UInt32.ofNat bearer)
      (if dir.bit then 1 else 0) len m
  | .nea2 => Nea2.nea2 key (UInt32.ofNat count) (UInt8.ofNat bearer) dir.bit len m
  | .nea3 => Zuc.nea3 key (UInt32.ofNat count) (UInt8.ofNat bearer) dir.bit len m

/-- One integrity algorithm: the 32-bit MAC-I of a whole octet string, as 4
octets. -/
@[req "REQ-38323-5.9-001" "REQ-38323-5.9-006"]
def macWith (alg : IntegAlg) (key : Bytes) (count bearer : Nat) (dir : Direction)
    (m : Bytes) : Bytes :=
  let len := 8 * m.length
  match alg with
  | .nia0 => beEncode 4 (Zuc.nia0 m).toNat
  | .nia1 => Snow3G.nia1 key (UInt32.ofNat count) (UInt32.ofNat bearer)
      (if dir.bit then 1 else 0) len m
  | .nia2 => Nea2.nia2 key (UInt32.ofNat count) (UInt8.ofNat bearer) dir.bit m
  | .nia3 => beEncode 4 (Zuc.nia3 key (UInt32.ofNat count) (UInt8.ofNat bearer) dir.bit len m).toNat

namespace SecurityConfig

/-- Ciphering with the configured algorithm and key; the identity when
ciphering is not configured or not activated (5.8). -/
@[req "REQ-38323-5.8-001" "REQ-38323-5.8-002"]
def encipher (sec : SecurityConfig) (dir : Direction) (count : Nat) (m : Bytes) : Bytes :=
  match sec.cipher with
  | some a => cipherWith a sec.cipherKey count sec.bearer dir m
  | none => m

/-- Deciphering: the NEA algorithms are their own inverse (keystream XOR). -/
def decipher (sec : SecurityConfig) (dir : Direction) (count : Nat) (m : Bytes) : Bytes :=
  sec.encipher dir count m

/-- MAC-I computed with the configured integrity algorithm, or 32 zero bits
when integrity protection is not activated (6.3.4: "padded with padding bits
set to 0"). -/
@[req "REQ-38323-5.9-001" "REQ-38323-5.9-002" "REQ-38323-6.3.4-001"]
def macI (sec : SecurityConfig) (dir : Direction) (count : Nat) (m : Bytes) : Bytes :=
  match sec.integrity with
  | some a => macWith a sec.integrityKey count sec.bearer dir m
  | none => [0, 0, 0, 0]

/-- The receiver can undo the transmitter's ciphering for this COUNT. -/
def CipherInverse (sec : SecurityConfig) (dir : Direction) (count : Nat) : Prop :=
  ∀ m, sec.decipher dir count (sec.encipher dir count m) = m

end SecurityConfig

theorem uint8_and_ff (b : UInt8) : b &&& 0xFF = b := by
  revert b; decide

theorem zuc_bitMask_full (n : Nat) : Zuc.bitMask (8 * n) n = List.replicate n 0xFF := by
  unfold Zuc.bitMask
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    simp only [show 8 * (i + 1) ≤ 8 * n from by omega, ↓reduceIte]

theorem zuc_maskBits_full (m : Bytes) : Zuc.maskBits (8 * m.length) m = m := by
  unfold Zuc.maskBits
  rw [zuc_bitMask_full]
  induction m with
  | nil => rfl
  | cons b r ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, uint8_and_ff]
    exact congrArg _ ih

/-- NEA0, NEA1 and NEA3 are inverted by deciphering on whole octet strings. -/
theorem cipherInverse_of_alg (sec : SecurityConfig) (dir : Direction) (count : Nat)
    (h : sec.cipher = none ∨ sec.cipher = some .nea0 ∨ sec.cipher = some .nea1 ∨
      sec.cipher = some .nea3) :
    sec.CipherInverse dir count := by
  intro m
  unfold SecurityConfig.decipher SecurityConfig.encipher
  rcases h with h | h | h | h <;> simp only [h]
  · simp only [cipherWith, Zuc.nea0_id]
  · simp only [cipherWith]
    have hl : (Snow3G.nea1 sec.cipherKey (UInt32.ofNat count) (UInt32.ofNat sec.bearer)
        (if dir.bit then 1 else 0) (8 * m.length) m).length = m.length := by
      unfold Snow3G.nea1 Snow3G.f8 Snow3G.maskTail
      simp only [Nat.mul_mod_right, ↓reduceIte, Snow3G.xorBytes_length,
        Snow3G.keystreamBytes_length, List.length_take]
      omega
    rw [hl]
    exact Snow3G.nea1_involutive _ _ _ _ _ m (by omega) (by simp [Snow3G.maskTail])
  · simp only [cipherWith]
    rw [show (Zuc.nea3 sec.cipherKey (UInt32.ofNat count) (UInt8.ofNat sec.bearer) dir.bit
      (8 * m.length) m).length = m.length from by
        simp [Zuc.nea3, Zuc.eea3, Zuc.length_maskBits, xorBytes, Zuc.keystreamBytes_length]]
    exact Zuc.nea3_decrypt_encrypt _ _ _ _ _ m (zuc_maskBits_full m)

/-! ## Protection of a Data PDU -/

/-- Output of the transmitter's security step: the wire Data PDU and the
octets that went through the ciphering function (the observation used to
state that a (key, COUNT) pair is never reused with different input). -/
structure Protected where
  pdu : DataPdu
  plaintext : Bytes
  deriving Repr, DecidableEq

/-- Builds the wire Data PDU of a (compressed) SDU with COUNT `count`
(5.2.1, 5.8, 5.9): the SN is `count mod 2^n`; the MAC-I is computed over the
header and the SDU before ciphering; the MAC-I and the SDU after the SDAP
header are ciphered, except when upper layers exempt this PDU (`noCipher`:
a sidelink SRB PDU carrying the Direct Security Mode Command, 5.8). -/
@[req "REQ-38323-5.2.1-004" "REQ-38323-5.8-002" "REQ-38323-5.8-005" "REQ-38323-5.9-002"]
def protect (cfg : PdcpConfig) (sec : SecurityConfig) (dir : Direction) (count : Nat)
    (sduType knrp : Nat) (sdu : Bytes) (noCipher : Bool := false) : Protected :=
  let f := DataFormat.ofKind cfg.kind cfg.snLength
  let hdr : DataPdu := { sn := snOf cfg.snLength count, sduType := sduType, knrpSessId := knrp,
                         data := [] }
  let mac := if cfg.macIPresent then
<<<<<<< HEAD
      (if cfg.integrityOn then sec.macI dir count (encodeDataHeader f hdr ++ sdu) else [0, 0, 0, 0])
=======
      (if cfg.integrityOn && sec.active then sec.macI dir count (encodeDataHeader f hdr ++ sdu) else [0, 0, 0, 0])
>>>>>>> origin/main
    else []
  let sdap := sdu.take cfg.sdapHeaderLen
  let body := sdu.drop cfg.sdapHeaderLen
  let plain := body ++ mac
<<<<<<< HEAD
  let ct := if cfg.kind.cipheringApplicable && !noCipher then sec.encipher dir count plain
=======
  let ct := if cfg.kind.cipheringApplicable && sec.active && !noCipher then sec.encipher dir count plain
>>>>>>> origin/main
    else plain
  { pdu := { hdr with data := sdap ++ ct.take body.length,
                      macI := if cfg.macIPresent then some (ct.drop body.length) else none }
    plaintext := plain }

/-- Receiver's security step (5.2.2.1, 5.8, 5.9): deciphers the data after
the SDAP header and the MAC-I with COUNT `count`, then verifies the MAC-I
over the received header octets and the deciphered SDU. `none` means that
<<<<<<< HEAD
integrity verification failed. -/
@[req "REQ-38323-5.2.2.1-007" "REQ-38323-5.9-002" "REQ-38323-5.8-002"]
def unprotect (cfg : PdcpConfig) (sec : SecurityConfig) (dir : Direction) (count : Nat)
    (header : Bytes) (p : DataPdu) : Option Bytes :=
  let sdap := p.data.take cfg.sdapHeaderLen
  let body' := p.data.drop cfg.sdapHeaderLen
  let ct := body' ++ p.macI.getD []
  let plain := if cfg.kind.cipheringApplicable then sec.decipher dir count ct else ct
  let sdu := sdap ++ plain.take body'.length
  let mac := plain.drop body'.length
  if cfg.macIPresent && cfg.integrityOn && sec.integrity.isSome then
=======
integrity verification failed. Nothing is deciphered or verified while
security is not active (5.8, 5.9), and a sidelink SRB PDU that upper layers
indicate as carrying the Direct Security Mode Command is not deciphered
(`noCipher`, 5.8; see AMB-7311). -/
@[req "REQ-38323-5.2.2.1-007" "REQ-38323-5.9-002" "REQ-38323-5.8-002" "REQ-38323-5.8-005"]
def unprotect (cfg : PdcpConfig) (sec : SecurityConfig) (dir : Direction) (count : Nat)
    (header : Bytes) (p : DataPdu) (noCipher : Bool := false) : Option Bytes :=
  let sdap := p.data.take cfg.sdapHeaderLen
  let body' := p.data.drop cfg.sdapHeaderLen
  let ct := body' ++ p.macI.getD []
  let plain := if cfg.kind.cipheringApplicable && sec.active && !noCipher then sec.decipher dir count ct else ct
  let sdu := sdap ++ plain.take body'.length
  let mac := plain.drop body'.length
  if cfg.macIPresent && cfg.integrityOn && sec.active && sec.integrity.isSome then
>>>>>>> origin/main
    if sec.macI dir count (header ++ sdu) == mac then some sdu else none
  else some sdu

end FiveGLean.TS38323
