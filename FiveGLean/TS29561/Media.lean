/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29561.Mri

/-!
# TS 29.561 clauses 22.1 and 22.3: media over QUIC and HTTP/3 towards the data network

The UPF as HTTP/3 client of an application server proxy: the connect-UDP tunnel, the HTTP
Datagram that carries the Media Related Information, the UDP option, the forwarded mode packet
and the Full Nonce Counter capsule. Each format has a round trip theorem.

The QUIC variable length integer (RFC 9000 clause 16) and the MoQ key value pair come from
documents outside the 3GPP set; see `docs/FROM_MEMORY.md`.
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Protocols (clause 22.1) -/

/-- The protocols for media towards the application server. -/
inductive MediaTransport where
  | moqTransport
  | proxyingUdpInHttp
  | quicAwareProxy
  | udpTransportOptions
  deriving DecidableEq, Repr

/-- The UPF may act as an HTTP/3 client that tunnels through a proxy. -/
@[req "REQ-29561-22.1-001"]
def upfMayProxy (http3Stream : Bool) : Bool := http3Stream

/-- For MRI and XR media between the AS and the UPF, at least one of the listed protocols is
supported. -/
@[req "REQ-29561-22.1-002" "REQ-29561-22.1-003" "REQ-29561-22.1-004"
  "REQ-29561-22.1-005"]
def mediaSupported (supported : List MediaTransport) : Bool := !supported.isEmpty

@[req "REQ-29561-22.1-006"]
def allTransports : List MediaTransport :=
  [.moqTransport, .proxyingUdpInHttp, .quicAwareProxy, .udpTransportOptions]

theorem any_transport_is_enough (t : MediaTransport) : mediaSupported [t] = true := rfl

/-! ## The QUIC variable length integer -/

/-- The two top bits of the first octet give the length: 1, 2, 4 or 8 octets. -/
def varint (n : Nat) : Bytes :=
  if n < 2 ^ 6 then beEncode 1 n
  else if n < 2 ^ 14 then beEncode 2 (n + 2 ^ 14)
  else if n < 2 ^ 30 then beEncode 4 (n + 2 * 2 ^ 30)
  else beEncode 8 (n + 3 * 2 ^ 62)

def readVarint : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: rest =>
    let k := 2 ^ (b.toNat / 64)
    let all := b :: rest
    if k ≤ all.length then some (beDecode (all.take k) % 2 ^ (8 * k - 2), all.drop k) else none

theorem readVarint_of_prefix (k p n : Nat) (r : Bytes) (hk : k = 2 ^ p) (hp : p < 4)
    (hn : n < 2 ^ (8 * k - 2)) :
    readVarint (beEncode k (n + p * 2 ^ (8 * k - 2)) ++ r) = some (n, r) := by
  have hk0 : 0 < k := hk ▸ Nat.two_pow_pos _
  have hw : n + p * 2 ^ (8 * k - 2) < 256 ^ k := by
    have h4 : 256 ^ k = 4 * 2 ^ (8 * k - 2) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, show (4 : Nat) = 2 ^ 2 by decide,
        ← Nat.pow_add]
      congr 1; omega
    have : p * 2 ^ (8 * k - 2) ≤ 3 * 2 ^ (8 * k - 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hlen : (beEncode k (n + p * 2 ^ (8 * k - 2))).length = k := length_beEncode _ _
  have hd := beDecode_beEncode_of_lt hw
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hcons : beEncode k (n + p * 2 ^ (8 * k - 2)) =
      octet ((n + p * 2 ^ (8 * k - 2)) / 256 ^ j % 256) ::
        beEncode j (n + p * 2 ^ (8 * k - 2)) := by
    subst hj; rfl
  have hfirst : (octet ((n + p * 2 ^ (8 * k - 2)) / 256 ^ j % 256)).toNat / 64 = p := by
    rw [toNat_octet (Nat.mod_lt _ (by decide))]
    have h256 : 256 ^ j * 64 = 2 ^ (8 * k - 2) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, show (64 : Nat) = 2 ^ 6 by decide,
        ← Nat.pow_add]
      congr 1; omega
    have hq : (n + p * 2 ^ (8 * k - 2)) / 256 ^ j < 256 := by
      apply Nat.div_lt_of_lt_mul
      have : 256 ^ j * 256 = 256 ^ k := by rw [hj, Nat.pow_succ]
      omega
    rw [Nat.mod_eq_of_lt hq, Nat.div_div_eq_div_mul, h256,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hn, Nat.zero_add]
  rw [hcons, List.cons_append]
  simp only [readVarint, hfirst, ← hk]
  have htake : (octet ((n + p * 2 ^ (8 * k - 2)) / 256 ^ j % 256) ::
      (beEncode j (n + p * 2 ^ (8 * k - 2)) ++ r)) =
      beEncode k (n + p * 2 ^ (8 * k - 2)) ++ r := by rw [hcons]; rfl
  rw [htake, ite_eq_left (by simp), List.take_left' hlen, List.drop_left' hlen, hd,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]

/-- **Round trip** of a variable length integer below 2^62. -/
theorem readVarint_varint (n : Nat) (h : n < 2 ^ 62) (r : Bytes) :
    readVarint (varint n ++ r) = some (n, r) := by
  unfold varint
  split
  · have := readVarint_of_prefix 1 0 n r rfl (by omega) (by omega)
    simpa using this
  · split
    · have := readVarint_of_prefix 2 1 n r rfl (by omega) (by omega)
      simpa using this
    · split
      · exact readVarint_of_prefix 4 2 n r rfl (by omega) (by omega)
      · exact readVarint_of_prefix 8 3 n r rfl (by omega) (by omega)

/-! ## The connect-UDP tunnel (clause 22.3.2) -/

/-- The headers of the HTTP/3 CONNECT request of the UPF. -/
structure ConnectRequest where
  protocol : String
  inbandInfo : String
  stream : Nat
  deriving DecidableEq, Repr

@[req "REQ-29561-22.3.2-001" "REQ-29561-22.3.2-002" "REQ-29561-22.3.2-003"]
def connectRequest (stream : Nat) : ConnectRequest :=
  ⟨"connect-udp", "intended-inband-purpose=MRI", stream⟩

/-- The successful response: the purpose and the context id the AS registered. -/
structure ConnectResponse where
  success : Bool
  purpose : String
  contextId : Nat
  deriving DecidableEq, Repr

/-- The AS answers 2XX with `inband-purpose=MRI` and a non zero odd context id. -/
@[req "REQ-29561-22.3.2-004" "REQ-29561-22.3.2-005" "REQ-29561-22.3.2-006"]
def ConnectResponse.valid (r : ConnectResponse) : Bool :=
  r.success && r.purpose == "MRI" && decide (r.contextId % 2 = 1)

theorem valid_contextId_nonzero (r : ConnectResponse) (h : r.valid = true) : r.contextId ≠ 0 := by
  simp only [ConnectResponse.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- On a valid response the UPF takes the tunnel as established for datagrams with that
context id. -/
@[req "REQ-29561-22.3.2-007"]
def establish (r : ConnectResponse) : Option Nat := if r.valid then some r.contextId else none

/-- Several UEs may share a QUIC connection, each with its own stream, or use separate
connections, each with its own TLS context. -/
@[req "REQ-29561-22.3.2-008" "REQ-29561-22.3.2-009"]
def streamsDistinct (requests : List ConnectRequest) : Prop := (requests.map (·.stream)).Nodup

/-- The HTTP Datagram payload: context id, the length of the MRI in one octet, the MRI, and the
UDP proxying payload. -/
structure Datagram3 where
  contextId : Nat
  mri : Bytes
  udp : Bytes
  deriving DecidableEq, Repr

def Datagram3.wf (d : Datagram3) : Prop :=
  d.contextId % 2 = 1 ∧ d.contextId < 2 ^ 62 ∧ d.mri.length < 256

@[req "REQ-29561-22.3.2-010" "REQ-29561-22.3.2-011" "REQ-29561-22.3.2-012"
  "REQ-29561-22.3.2-013"]
def Datagram3.encode (d : Datagram3) : Bytes :=
  varint d.contextId ++ octet d.mri.length :: (d.mri ++ d.udp)

/-- The UPF only takes datagrams with the registered context id, and extracts the MRI for the
GTP-U header of the downlink. -/
@[req "REQ-29561-22.3.2-014" "REQ-29561-22.3.2-015" "REQ-29561-22.3.1-001"]
def Datagram3.decode (registered : Nat) (b : Bytes) : Option Datagram3 := do
  let (c, r) ← readVarint b
  guard (c = registered)
  match r with
  | l :: rest =>
    if l.toNat ≤ rest.length then some ⟨c, rest.take l.toNat, rest.drop l.toNat⟩ else none
  | [] => none

theorem Datagram3.decode_encode (d : Datagram3) (h : d.wf) :
    Datagram3.decode d.contextId d.encode = some d := by
  obtain ⟨c, mri, udp⟩ := d
  obtain ⟨_, hc, hm⟩ := h
  simp only at hc hm
  have hl : (octet mri.length).toNat = mri.length := toNat_octet hm
  simp [Datagram3.encode, Datagram3.decode, readVarint_varint c hc, guard_holds, hl]

/-- A datagram with another context id is not taken. -/
theorem Datagram3.other_context_ignored (d : Datagram3) (h : d.wf) (reg : Nat)
    (hr : d.contextId ≠ reg) : Datagram3.decode reg d.encode = none := by
  obtain ⟨c, mri, udp⟩ := d
  obtain ⟨_, hc, _⟩ := h
  simp only at hc hr
  simp [Datagram3.encode, Datagram3.decode, readVarint_varint c hc, guard, hr]

/-! ## The UDP option (clause 22.3.3) -/

/-- Kind 10, the length of the option in one octet (Kind and Length included), and the
(encrypted) MRI, at most 255 octets in all. -/
@[req "REQ-29561-22.3.3-001" "REQ-29561-22.3.3-002" "REQ-29561-22.3.3-003"
  "REQ-29561-22.3.3-004"]
def udpOption (encrypted : Bytes) : Option Bytes :=
  if encrypted.length + 2 ≤ 255 then some (octet 10 :: octet (encrypted.length + 2) :: encrypted)
  else none

/-- The UPF decrypts what it extracted, as clause 18.3 of TS 33.501 says. -/
@[req "REQ-29561-22.3.3-006" "REQ-29561-22.3.3-007"]
def readUdpOption (decrypt : Bytes → Option Bytes) : Bytes → Option Bytes
  | k :: l :: rest =>
    if k.toNat = 10 ∧ l.toNat = rest.length + 2 then decrypt rest else none
  | _ => none

/-- With a decryption that inverts the encryption, the MRI comes back. -/
@[req "REQ-29561-22.3.3-005"]
theorem readUdpOption_udpOption (encrypt : Bytes → Bytes) (decrypt : Bytes → Option Bytes)
    (inv : ∀ x, decrypt (encrypt x) = some x) (mri opt : Bytes)
    (h : udpOption (encrypt mri) = some opt) : readUdpOption decrypt opt = some mri := by
  unfold udpOption at h
  split at h
  · rename_i hl
    cases h
    have e1 : (octet 10).toNat = 10 := toNat_octet (by decide)
    have e2 : (octet ((encrypt mri).length + 2)).toNat = (encrypt mri).length + 2 :=
      toNat_octet (by omega)
    simp [readUdpOption, e1, e2, inv]
  · cases h

/-! ## Forwarded mode (clause 22.3.4) -/

/-- The UPF asks for forwarded mode with the `3GPP_MRI_AESCCM_8` transform, and the AS answers
with the same one; the packet transform can then be used once the connection ids are
registered. Otherwise packets are tunnelled in HTTP Datagrams. -/
@[req "REQ-29561-22.3.4-001" "REQ-29561-22.3.4-006" "REQ-29561-22.3.4-007"
  "REQ-29561-22.3.4-008"]
def acceptTransform : String := "3GPP_MRI_AESCCM_8"

@[req "REQ-29561-22.3.4-009"]
def respondTransform (offered : String) : Option String :=
  if offered = acceptTransform then some offered else none

inductive PacketMode where
  | tunnelled
  | forwarded
  deriving DecidableEq, Repr

/-- Tunnelled mode stays usable, for the initial exchange for instance, even when forwarded
mode is negotiated. -/
@[req "REQ-29561-22.3.4-003" "REQ-29561-22.3.4-010" "REQ-29561-22.3.4-011"]
def modesUsable (negotiated cidsRegistered : Bool) : List PacketMode :=
  if negotiated && cidsRegistered then [.tunnelled, .forwarded] else [.tunnelled]

/-- Tunnelled packets are encoded as HTTP Datagrams (clause 22.3.2), forwarded ones with the
format below. -/
@[req "REQ-29561-22.3.4-004" "REQ-29561-22.3.4-005"]
def formatClause : PacketMode → String
  | .tunnelled => "22.3.2"
  | .forwarded => "22.3.4"

/-- One connect request, with its own connection id and virtual connection id, per UE on a
shared connection. -/
@[req "REQ-29561-22.3.4-002"]
def cidMap (ues : List Nat) (virtualCid : Nat → Bytes) : List (Nat × Bytes) :=
  ues.map (fun u => (u, virtualCid u))

/-- The transformed short header packet. -/
structure Forwarded where
  spin : Bool
  reserved : Nat
  keyPhase : Bool
  /-- Octets of the packet number, 1 to 4. -/
  pnLen : Nat
  dcid : Bytes
  /-- Nonce counter and protected MRI, absent when the MRI is missing. -/
  mri : Option (Nat × Bytes)
  pn : Nat
  payload : Bytes
  deriving DecidableEq, Repr

/-- The first octet: Header Form 0, Fixed Bit 1, Spin, Reserved, Key Phase and Packet Number
Length, as for a QUIC short header. -/
@[req "REQ-29561-22.3.4-013"]
def Forwarded.first (p : Forwarded) : Nat :=
  64 + 32 * p.spin.toNat + 8 * p.reserved + 4 * p.keyPhase.toNat + (p.pnLen - 1)

/-- The length octet of the protected MRI, then nonce counter and protected MRI only when it
is not zero. -/
@[req "REQ-29561-22.3.4-015" "REQ-29561-22.3.4-016" "REQ-29561-22.3.4-017"
  "REQ-29561-22.3.4-019"]
def mriBlock : Option (Nat × Bytes) → Bytes
  | some (nonce, m) => octet m.length :: (beEncode 2 nonce ++ m)
  | none => [octet 0]

/-- The protected MRI is the output of the security algorithm on the MRI container; Packet
Number and Payload follow. -/
@[req "REQ-29561-22.3.4-012" "REQ-29561-22.3.4-014" "REQ-29561-22.3.4-020"
  "REQ-29561-22.3.4-021"]
def Forwarded.encode (p : Forwarded) : Bytes :=
  octet p.first :: (p.dcid ++ mriBlock p.mri ++ beEncode p.pnLen p.pn ++ p.payload)

/-- When the MRI is missing the length is zero and nonce and MRI are omitted. -/
@[req "REQ-29561-22.3.4-022" "REQ-29561-22.3.4-023" "REQ-29561-22.3.4-018"]
def Forwarded.protect (protectFn : Bytes → Bytes) (nonce : Nat) (mri : Option Bytes) :
    Option (Nat × Bytes) := mri.map (fun m => (nonce, protectFn m))

theorem missing_mri_block (f : Bytes → Bytes) (n : Nat) :
    mriBlock (Forwarded.protect f n none) = [octet 0] := rfl

def Forwarded.wf (p : Forwarded) : Prop :=
  p.reserved < 4 ∧ 1 ≤ p.pnLen ∧ p.pnLen ≤ 4 ∧ p.pn < 256 ^ p.pnLen ∧
    (∀ x ∈ p.mri, x.1 < 65536 ∧ 0 < x.2.length ∧ x.2.length < 256)

def readMriBlock : Bytes → Option (Option (Nat × Bytes) × Bytes)
  | l :: rest =>
    if l.toNat = 0 then some (none, rest)
    else if 2 + l.toNat ≤ rest.length then
      some (some (beDecode (rest.take 2), (rest.drop 2).take l.toNat), rest.drop (2 + l.toNat))
    else none
  | [] => none

/-- The receiver knows the length of the connection id from the registration. -/
def Forwarded.decode (dcidLen : Nat) : Bytes → Option Forwarded
  | b :: rest => do
    guard (b.toNat / 64 = 1 ∧ dcidLen ≤ rest.length)
    let dcid := rest.take dcidLen
    let (mri, r) ← readMriBlock (rest.drop dcidLen)
    let pnLen := b.toNat % 4 + 1
    guard (pnLen ≤ r.length)
    pure ⟨b.toNat / 32 % 2 == 1, b.toNat / 8 % 4, b.toNat / 4 % 2 == 1, pnLen, dcid, mri,
      beDecode (r.take pnLen), r.drop pnLen⟩
  | [] => none

theorem readMriBlock_mriBlock (o : Option (Nat × Bytes)) (r : Bytes)
    (h : ∀ x ∈ o, x.1 < 65536 ∧ 0 < x.2.length ∧ x.2.length < 256) :
    readMriBlock (mriBlock o ++ r) = some (o, r) := by
  cases o with
  | none => simp [mriBlock, readMriBlock, toNat_octet (show 0 < 256 by decide)]
  | some x =>
    obtain ⟨nonce, m⟩ := x
    obtain ⟨hn, h0, h1⟩ := h (nonce, m) rfl
    simp only at hn h0 h1
    have hl : (octet m.length).toNat = m.length := toNat_octet h1
    have hb : (beEncode 2 nonce).length = 2 := length_beEncode _ _
    have hd : beDecode (beEncode 2 nonce) = nonce :=
      beDecode_beEncode_of_lt (k := 2) (by simpa using hn)
    have hdrop : (beEncode 2 nonce ++ (m ++ r)).drop (2 + m.length) = r := by
      rw [← List.append_assoc, List.drop_left' (by simp [hb])]
    simp only [mriBlock, List.cons_append, List.append_assoc, readMriBlock, hl]
    rw [ite_eq_right (by omega), ite_eq_left (by simp [hb]), List.take_left' hb,
      List.drop_left' hb, hd, List.take_left, hdrop]

/-- **Round trip** of the forwarded mode packet. -/
theorem Forwarded.decode_encode (p : Forwarded) (h : p.wf) :
    Forwarded.decode p.dcid.length p.encode = some p := by
  obtain ⟨spin, res, kp, pl, dcid, mri, pn, payload⟩ := p
  obtain ⟨hr, h1, h4, hpn, hm⟩ := h
  simp only at hr h1 h4 hpn hm
  have hf : (octet (64 + 32 * spin.toNat + 8 * res + 4 * kp.toNat + (pl - 1))).toNat =
      64 + 32 * spin.toNat + 8 * res + 4 * kp.toNat + (pl - 1) :=
    toNat_octet (by cases spin <;> cases kp <;> simp [Bool.toNat] <;> omega)
  have q0 : (64 + 32 * spin.toNat + 8 * res + 4 * kp.toNat + (pl - 1)) / 64 = 1 := by
    cases spin <;> cases kp <;> simp [Bool.toNat] <;> omega
  have q1 : ((64 + 32 * spin.toNat + 8 * res + 4 * kp.toNat + (pl - 1)) / 32 % 2 == 1)
      = spin := by
    have : (64 + 32 * spin.toNat + 8 * res + 4 * kp.toNat + (pl - 1)) / 32 = 2 + spin.toNat := by
      cases spin <;> cases kp <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    rw [this]; cases spin <;> rfl
  have q2 : (64 + 32 * spin.toNat + 8 * res + 4 * kp.toNat + (pl - 1)) / 8 % 4 = res := by
    cases spin <;> cases kp <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have q3 : ((64 + 32 * spin.toNat + 8 * res + 4 * kp.toNat + (pl - 1)) / 4 % 2 == 1)
      = kp := by
    have : (64 + 32 * spin.toNat + 8 * res + 4 * kp.toNat + (pl - 1)) / 4 % 2 = kp.toNat := by
      cases spin <;> cases kp <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    rw [this]; cases kp <;> rfl
  have q4 : (64 + 32 * spin.toNat + 8 * res + 4 * kp.toNat + (pl - 1)) % 4 + 1 = pl := by
    cases spin <;> cases kp <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have hb : (beEncode pl pn).length = pl := length_beEncode _ _
  have hd : beDecode (beEncode pl pn) = pn := beDecode_beEncode_of_lt hpn
  have mb := readMriBlock_mriBlock mri (beEncode pl pn ++ payload) hm
  have g1 : (64 + 32 * spin.toNat + 8 * res + 4 * kp.toNat + (pl - 1)) / 64 = 1 ∧
      dcid.length ≤ (dcid ++ (mriBlock mri ++ (beEncode pl pn ++ payload))).length :=
    ⟨q0, by simp⟩
  have g2 : pl ≤ (beEncode pl pn ++ payload).length := by simp [hb]
  simp only [Forwarded.encode, Forwarded.first, List.append_assoc, Forwarded.decode, hf,
    guard_holds g1, List.take_left, List.drop_left, mb, q4, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some]
  rw [guard_holds g2, Option.bind_some, List.take_left' hb, List.drop_left' hb, hd, q1, q2, q3]

/-! ## The Full Nonce Counter Capsule -/

/-- Capsule Type `0x243f`, then the length, the 64 bit counter and the virtual connection id
when required. -/
structure NonceCapsule where
  counter : Nat
  vcid : Bytes
  deriving DecidableEq, Repr

def NonceCapsule.wf (c : NonceCapsule) : Prop := c.counter < 256 ^ 8 ∧ c.vcid.length ≤ 20

@[req "REQ-29561-22.3.4-024" "REQ-29561-22.3.4-025" "REQ-29561-22.3.4-026"
  "REQ-29561-22.3.4-027"]
def NonceCapsule.encode (c : NonceCapsule) : Bytes :=
  varint 0x243f ++ varint (8 + c.vcid.length) ++ beEncode 8 c.counter ++ c.vcid

@[req "REQ-29561-22.3.4-028"]
def NonceCapsule.decode (b : Bytes) : Option NonceCapsule := do
  let (t, r) ← readVarint b
  let (l, v) ← readVarint r
  guard (t = 0x243f ∧ 8 ≤ l ∧ l = v.length)
  pure ⟨beDecode (v.take 8), v.drop 8⟩

theorem NonceCapsule.decode_encode (c : NonceCapsule) (h : c.wf) :
    NonceCapsule.decode c.encode = some c := by
  obtain ⟨n, vcid⟩ := c
  obtain ⟨hn, hv⟩ := h
  simp only at hn hv
  have hb : (beEncode 8 n).length = 8 := length_beEncode _ _
  have hd : beDecode (beEncode 8 n) = n := beDecode_beEncode_of_lt hn
  have h1 := readVarint_varint 0x243f (by decide)
    (varint (8 + vcid.length) ++ (beEncode 8 n ++ vcid))
  have h2 := readVarint_varint (8 + vcid.length) (by omega) (beEncode 8 n ++ vcid)
  have g : True ∧ 8 ≤ 8 + vcid.length ∧ 8 + vcid.length = (beEncode 8 n ++ vcid).length :=
    ⟨trivial, by omega, by simp [hb]⟩
  simp only [NonceCapsule.encode, NonceCapsule.decode, List.append_assoc, h1, h2,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [guard_holds g, Option.bind_some, List.take_left' hb, List.drop_left' hb, hd]

/-- The AS sends the counter, and the mapping connection id when needed, and the UPF
acknowledges with the same capsule. -/
@[req "REQ-29561-22.3.4-029" "REQ-29561-22.3.4-030"]
def acknowledge (received : NonceCapsule) : NonceCapsule := received

theorem acknowledge_echoes (c : NonceCapsule) : (acknowledge c).encode = c.encode := rfl

/-! ## Media over QUIC (clause 22.3.5) -/

/-- The MoQ object extension header: Type 65, the length and the MRI, as a key value pair. -/
@[req "REQ-29561-22.3.5-001" "REQ-29561-22.3.5-002" "REQ-29561-22.3.5-003"
  "REQ-29561-22.3.5-004"]
def moqHeader (mri : Bytes) : Bytes := varint 65 ++ varint mri.length ++ mri

@[req "REQ-29561-22.3.5-005"]
def readMoqHeader (b : Bytes) : Option (Bytes × Bytes) := do
  let (t, r) ← readVarint b
  let (l, v) ← readVarint r
  guard (t = 65 ∧ l ≤ v.length)
  pure (v.take l, v.drop l)

theorem readMoqHeader_moqHeader (mri rest : Bytes) (h : mri.length < 2 ^ 62) :
    readMoqHeader (moqHeader mri ++ rest) = some (mri, rest) := by
  have h1 := readVarint_varint 65 (by decide) (varint mri.length ++ (mri ++ rest))
  have h2 := readVarint_varint mri.length h (mri ++ rest)
  have g : True ∧ mri.length ≤ (mri ++ rest).length := ⟨trivial, by simp⟩
  simp only [moqHeader, readMoqHeader, List.append_assoc, h1, h2, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some]
  rw [guard_holds g, Option.bind_some, List.take_left, List.drop_left]

/-- End to end: an MRI survives the MoQ header. -/
theorem mri_over_moq (m : Mri) (h : m.wf) :
    (readMoqHeader (moqHeader m.encode)).bind (fun x => Mri.decode x.1) = some m := by
  have hl : m.encode.length < 2 ^ 62 := by
    have := m.encode_length; omega
  have e := readMoqHeader_moqHeader m.encode [] hl
  rw [List.append_nil] at e
  rw [e]
  simpa using Mri.decode_encode m h []

end FiveGLean.TS29561
