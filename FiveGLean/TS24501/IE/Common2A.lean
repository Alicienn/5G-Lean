/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes
import FiveGLean.TS24501.IE.Basic

/-!
# TS 24.501 clause 9.11.2: typed information elements (part A)

Value parts (no IEI, no length indicator) of the IEs of clause 9.11.2 except the
Service-level-AA container (9.11.2.10, in `Common2B`). Every IE has an `encode`
(to `Bytes`, or to a half octet for type 1 IEs), a `decode` and a round-trip
theorem for well-formed values.

* 9.11.2.1 Additional information, 9.11.2.1A Access type, 9.11.2.1B DNN
* 9.11.2.2 EAP message
* 9.11.2.3 to 9.11.2.5 GPRS timers (defined in TS 24.008, see the notes below)
* 9.11.2.6 Intra N1 mode NAS transparent container
* 9.11.2.7 N1 mode to S1 mode NAS transparent container
* 9.11.2.8 S-NSSAI (the type `SNssai` is `FiveGLean.TS24501.IE.SNssai`)
* 9.11.2.9 S1 mode to N1 mode NAS transparent container
* 9.11.2.11 to 9.11.2.15, 9.11.2.17, 9.11.2.18 Service-level-AA IEs
* 9.11.2.16 is empty in the specification; 9.11.2.19 to 9.11.2.21 are defined in
  TS 24.301 (clauses 9.9.3.68 to 9.9.3.70) and are not typed here.
-/

namespace FiveGLean.TS24501.IE.Common2

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Length-bounded opaque contents -/

/-- Accepts a byte string whose length is between `lo` and `hi`. -/
def decodeBounded (lo hi : Nat) (b : Bytes) : Option Bytes :=
  if lo ≤ b.length ∧ b.length ≤ hi then some b else none

theorem decodeBounded_of {lo hi : Nat} {b : Bytes} (h : lo ≤ b.length ∧ b.length ≤ hi) :
    decodeBounded lo hi b = some b := by
  simp [decodeBounded, h]

/-! ## Additional information (9.11.2.1) -/

/-- Additional information value, octets 3 to n; its coding depends on the LCS
application, hence opaque. Type 4, minimum length 3 octets, so at least one
value octet; the one-octet length indicator allows at most 255. -/
structure AdditionalInformation where
  value : Bytes
  deriving Repr, DecidableEq

namespace AdditionalInformation

def WellFormed (a : AdditionalInformation) : Prop := 1 ≤ a.value.length ∧ a.value.length ≤ 255

def encode (a : AdditionalInformation) : Bytes := a.value

def decode (b : Bytes) : Option AdditionalInformation :=
  (decodeBounded 1 255 b).map (⟨·⟩)

theorem decode_encode (a : AdditionalInformation) (h : a.WellFormed) :
    decode a.encode = some a := by
  simp [decode, encode, decodeBounded_of h]

example : decode [0x01, 0x02] = some ⟨[1, 2]⟩ := by decide

end AdditionalInformation

/-! ## Access type (9.11.2.1A), half octet -/

/-- Access type value, bits 2 and 1; bits 4 and 3 are spare. -/
inductive AccessType where
  | threeGpp
  | nonThreeGpp
  deriving Repr, DecidableEq

namespace AccessType

def toNibble : AccessType → Fin 16
  | threeGpp => 1
  | nonThreeGpp => 2

/-- The other values of the two-bit field (0 and 3) are reserved and rejected; the
spare bits are ignored. -/
def ofNibble (n : Fin 16) : Option AccessType :=
  match n.val % 4 with
  | 1 => some threeGpp
  | 2 => some nonThreeGpp
  | _ => none

theorem ofNibble_toNibble (a : AccessType) : ofNibble a.toNibble = some a := by
  cases a <;> decide

example : toNibble nonThreeGpp = 2 := rfl
example : ofNibble 3 = none := by decide

end AccessType

/-! ## DNN (9.11.2.1B) -/

/-- DNN value: an APN as defined in TS 23.003 (a sequence of length-prefixed labels,
kept as octets). Type 4, minimum length 3 and maximum length 102 octets, so the
value has 1 to 100 octets. -/
structure Dnn where
  value : Bytes
  deriving Repr, DecidableEq

namespace Dnn

def WellFormed (d : Dnn) : Prop := 1 ≤ d.value.length ∧ d.value.length ≤ 100

def encode (d : Dnn) : Bytes := d.value

def decode (b : Bytes) : Option Dnn := (decodeBounded 1 100 b).map (⟨·⟩)

theorem decode_encode (d : Dnn) (h : d.WellFormed) : decode d.encode = some d := by
  simp [decode, encode, decodeBounded_of h]

/-- The DNN "internet" as one label. -/
example : (decode [8, 105, 110, 116, 101, 114, 110, 101, 116]).isSome = true := by decide

end Dnn

/-! ## EAP message (9.11.2.2) -/

/-- An EAP message as specified in RFC 3748, opaque. Type 6, minimum length 7 and
maximum length 1503 octets, so the value has 4 to 1500 octets. -/
structure EapMessage where
  value : Bytes
  deriving Repr, DecidableEq

namespace EapMessage

def WellFormed (m : EapMessage) : Prop := 4 ≤ m.value.length ∧ m.value.length ≤ 1500

def encode (m : EapMessage) : Bytes := m.value

def decode (b : Bytes) : Option EapMessage := (decodeBounded 4 1500 b).map (⟨·⟩)

theorem decode_encode (m : EapMessage) (h : m.WellFormed) : decode m.encode = some m := by
  simp [decode, encode, decodeBounded_of h]

/-- An EAP-Request/Identity: code 1, identifier 1, length 5, type 1. -/
example : (decode [1, 1, 0, 5, 1]).isSome = true := by decide
example : decode [1, 1, 0] = none := by decide

end EapMessage

/-! ## GPRS timers (9.11.2.3 to 9.11.2.5) -/

/-! The three timer IEs are only a reference to clauses 10.5.7.3, 10.5.7.4 and
10.5.7.4a of TS 24.008, which are not part of the TS 24.501 specification text.
Each is a type 3 IE with one value octet (unit and timer value); the value is kept
as an opaque octet and the unit/value split is not modelled (partial typing). -/

/-- GPRS timer (9.11.2.3). -/
structure GprsTimer where
  octet : UInt8
  deriving Repr, DecidableEq

/-- GPRS timer 2 (9.11.2.4). -/
structure GprsTimer2 where
  octet : UInt8
  deriving Repr, DecidableEq

/-- GPRS timer 3 (9.11.2.5). -/
structure GprsTimer3 where
  octet : UInt8
  deriving Repr, DecidableEq

namespace GprsTimer
def encode (t : GprsTimer) : Bytes := [t.octet]
def decode : Bytes → Option GprsTimer
  | [b] => some ⟨b⟩
  | _ => none
theorem decode_encode (t : GprsTimer) : decode t.encode = some t := rfl
end GprsTimer

namespace GprsTimer2
def encode (t : GprsTimer2) : Bytes := [t.octet]
def decode : Bytes → Option GprsTimer2
  | [b] => some ⟨b⟩
  | _ => none
theorem decode_encode (t : GprsTimer2) : decode t.encode = some t := rfl
end GprsTimer2

namespace GprsTimer3
def encode (t : GprsTimer3) : Bytes := [t.octet]
def decode : Bytes → Option GprsTimer3
  | [b] => some ⟨b⟩
  | _ => none
theorem decode_encode (t : GprsTimer3) : decode t.encode = some t := rfl
end GprsTimer3

/-! ## Intra N1 mode NAS transparent container (9.11.2.6) -/

/-- The four octets of a message authentication code (clause 9.8). -/
abbrev Mac := UInt8 × UInt8 × UInt8 × UInt8

/-- Value part, octets 3 to 9 (the IE has a length of 9 octets with IEI and length).
Octet 7 is the pair of algorithm types as in the NAS security algorithms IE
(9.11.3.34); octet 8 holds KACF (bit 5), TSC (bit 4) and the key set identifier
(bits 3 to 1) as in the NAS key set identifier IE (9.11.3.32); bits 8 to 6 are
spare. -/
structure IntraN1ModeContainer where
  mac : Mac
  algorithms : NasSecurityAlgorithms
  /-- K_AMF_change_flag: a new K_AMF has been calculated by the network. -/
  kacf : Bool
  ksi : NgKSI
  sequenceNumber : UInt8
  deriving Repr, DecidableEq

namespace IntraN1ModeContainer

/-- Octet 8: spare bits 8 to 6 as zero, KACF, then TSC and key set identifier. -/
def octet8 (c : IntraN1ModeContainer) : UInt8 :=
  ofNibbles (if c.kacf then 1 else 0) c.ksi.toNibble

def encode (c : IntraN1ModeContainer) : Bytes :=
  let (m0, m1, m2, m3) := c.mac
  [m0, m1, m2, m3, c.algorithms.encode, c.octet8, c.sequenceNumber]

/-- The value part has exactly 7 octets; spare bits are ignored. -/
def decode : Bytes → Option IntraN1ModeContainer
  | [m0, m1, m2, m3, o7, o8, sq] =>
    some ⟨(m0, m1, m2, m3), NasSecurityAlgorithms.decode o7, decide ((hi o8).val % 2 = 1),
      NgKSI.ofNibble (lo o8), sq⟩
  | _ => none

theorem decode_encode (c : IntraN1ModeContainer) : decode c.encode = some c := by
  obtain ⟨⟨m0, m1, m2, m3⟩, a, k, s, q⟩ := c
  cases k <;> simp [encode, decode, octet8, NasSecurityAlgorithms.decode_encode,
    NgKSI.ofNibble_toNibble]

/-- Octet 8 of KACF = 0, TSC = 0, KSI = 3. -/
example : (octet8 ⟨(0, 0, 0, 0), ⟨0, 0⟩, false, ⟨false, 3⟩, 0⟩) = 0x03 := by decide
/-- A realistic container: ciphering 5G-EA2, integrity 5G-IA2, new K_AMF, TSC native
(bit 4 = 0), KSI 5, sequence number 7. -/
example : encode ⟨(0xDE, 0xAD, 0xBE, 0xEF), ⟨2, 2⟩, true, ⟨false, 5⟩, 7⟩ =
    [0xDE, 0xAD, 0xBE, 0xEF, 0x22, 0x15, 0x07] := by decide

end IntraN1ModeContainer

/-! ## N1 mode to S1 mode NAS transparent container (9.11.2.7) -/

/-- Value part: the sequence number (clause 9.10), one octet. The IE is type 3 with a
length of 2 octets. -/
structure N1ToS1Container where
  sequenceNumber : UInt8
  deriving Repr, DecidableEq

namespace N1ToS1Container
def encode (c : N1ToS1Container) : Bytes := [c.sequenceNumber]
def decode : Bytes → Option N1ToS1Container
  | [s] => some ⟨s⟩
  | _ => none
theorem decode_encode (c : N1ToS1Container) : decode c.encode = some c := rfl
example : encode ⟨0x2A⟩ = [0x2A] := rfl
end N1ToS1Container

/-! ## S-NSSAI (9.11.2.8) -/

/-- The SD value "no SD value associated with the SST". Clause 9.11.2.8 only refers to
TS 23.003 [4] for the coding of the SD value part; the value `0xFFFFFF` is the one of
TS 23.003 (clause 28.4.2, "no SD value associated with the SST"), which is not part of
the raw text of this repository. -/
def noSd : SD := (0xFF, 0xFF, 0xFF)

/-- The S-NSSAI a sender builds when it includes a mapped HPLMN SST and SD: when the
SST has no valid SD (`none`), "the sender shall set the SD value (octets 4 to 6) to
'no SD value associated with the SST'". -/
@[req "REQ-24501-9.11.2.8-001"]
def SNssai.withMapped (s : UInt8) (sd : Option SD) (m : UInt8) (md : SD) : SNssai :=
  .full s (sd.getD noSd) m md

theorem SNssai.withMapped_none (s m : UInt8) (md : SD) :
    SNssai.withMapped s none m md = .full s noSd m md := rfl

theorem SNssai.withMapped_roundtrip (s : UInt8) (sd : Option SD) (m : UInt8) (md : SD) :
    SNssai.decode (SNssai.withMapped s sd m md).encode = some (SNssai.withMapped s sd m md) :=
  SNssai.decode_encode _

/-- The length indicator takes the values 1, 2, 4, 5 and 8 only; all others are reserved. -/
theorem SNssai.length_encode (n : SNssai) : n.encode.length ∈ [1, 2, 4, 5, 8] := by
  cases n <;> simp [SNssai.encode]

theorem SNssai.decode_reserved (l : Bytes) (h : l.length ∉ [1, 2, 4, 5, 8]) :
    SNssai.decode l = none := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h', _ | ⟨i, t⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [SNssai.decode]

/-- SST 1 (eMBB) with SD 0x000001 and no mapped value: length 4. -/
example : (SNssai.sstSd 1 (0, 0, 1)).encode = [1, 0, 0, 1] := rfl
example : (SNssai.withMapped 1 none 2 (0, 0, 2)).encode =
    [1, 0xFF, 0xFF, 0xFF, 2, 0, 0, 2] := rfl

/-! ## S1 mode to N1 mode NAS transparent container (9.11.2.9) -/

/-- Value part, octets 3 to 10 (the IE has a length of 10 octets with IEI and length).
Octet 8: spare bit 8, NCC (bits 7 to 5), TSC and key set identifier (bits 4 to 1).
Octets 9 and 10 are spare. -/
structure S1ToN1ModeContainer where
  mac : Mac
  algorithms : NasSecurityAlgorithms
  /-- Next hop chaining counter (3 bits). -/
  ncc : Fin 8
  ksi : NgKSI
  deriving Repr, DecidableEq

namespace S1ToN1ModeContainer

def octet8 (c : S1ToN1ModeContainer) : UInt8 :=
  ofNibbles ⟨c.ncc.val, by have := c.ncc.isLt; omega⟩ c.ksi.toNibble

/-- "Octets 9 and 10 are spare and shall be coded as zero." -/
@[req "REQ-24501-9.11.2.9-001"]
def encode (c : S1ToN1ModeContainer) : Bytes :=
  let (m0, m1, m2, m3) := c.mac
  [m0, m1, m2, m3, c.algorithms.encode, c.octet8, 0, 0]

/-- Octets 9 and 10 "can always be ignored by the UE" (the NOTE: earlier versions of
the protocol can send any value there). -/
def decode : Bytes → Option S1ToN1ModeContainer
  | [m0, m1, m2, m3, o7, o8, _, _] =>
    some ⟨(m0, m1, m2, m3), NasSecurityAlgorithms.decode o7,
      ⟨(hi o8).val % 8, Nat.mod_lt _ (by decide)⟩, NgKSI.ofNibble (lo o8)⟩
  | _ => none

theorem decode_encode (c : S1ToN1ModeContainer) : decode c.encode = some c := by
  obtain ⟨⟨m0, m1, m2, m3⟩, a, n, s⟩ := c
  have hn := n.isLt
  simp [encode, decode, octet8, NasSecurityAlgorithms.decode_encode, NgKSI.ofNibble_toNibble]
  exact Fin.ext (by simp)

/-- The spare octets 9 and 10 are zero in every encoding. -/
theorem encode_spare_zero (c : S1ToN1ModeContainer) :
    (c.encode.drop 6) = [0, 0] := by
  obtain ⟨⟨m0, m1, m2, m3⟩, a, n, s⟩ := c
  simp [encode]

/-- Octets 9 and 10 are ignored by the decoder. -/
theorem decode_ignores_spare (m0 m1 m2 m3 o7 o8 x y : UInt8) :
    decode [m0, m1, m2, m3, o7, o8, x, y] = decode [m0, m1, m2, m3, o7, o8, 0, 0] := rfl

/-- NCC 1, native KSI 2. -/
example : encode ⟨(1, 2, 3, 4), ⟨1, 1⟩, 1, ⟨false, 2⟩⟩ = [1, 2, 3, 4, 0x11, 0x12, 0, 0] := by decide

end S1ToN1ModeContainer

/-! ## Service-level device ID (9.11.2.11) -/

/-- A service-level device ID, encoded as a UTF-8 string (kept as octets, UTF-8
validity is not checked). Type 4, minimum length 3 and maximum length 257 octets:
1 to 255 value octets. -/
structure ServiceLevelDeviceId where
  value : Bytes
  deriving Repr, DecidableEq

namespace ServiceLevelDeviceId
def WellFormed (d : ServiceLevelDeviceId) : Prop := 1 ≤ d.value.length ∧ d.value.length ≤ 255
def encode (d : ServiceLevelDeviceId) : Bytes := d.value
def decode (b : Bytes) : Option ServiceLevelDeviceId := (decodeBounded 1 255 b).map (⟨·⟩)
theorem decode_encode (d : ServiceLevelDeviceId) (h : d.WellFormed) :
    decode d.encode = some d := by
  simp [decode, encode, decodeBounded_of h]
/-- "UAV1" as UTF-8. -/
example : (decode [0x55, 0x41, 0x56, 0x31]).isSome = true := by decide
end ServiceLevelDeviceId

/-! ## Service-level-AA server address (9.11.2.12) -/

/-- Octet 3 is the address type (1 IPv4, 2 IPv6, 3 IPv4v6, 4 FQDN); "all other values
are spare". Octets 4 to z hold the address: 4 octets for IPv4, 16 for IPv6, an IPv4
address in octets 4 to 7 followed by an IPv6 address in octets 8 to 23 for IPv4v6, and
an FQDN encoded as in clause 19.4.2.1 of TS 23.003 (kept as octets). Type 4, minimum
length 4 and maximum length 257 octets: 1 to 254 address octets. -/
inductive ServerAddress where
  | ipv4 (a : Bytes)
  | ipv6 (a : Bytes)
  | ipv4v6 (v4 v6 : Bytes)
  | fqdn (name : Bytes)
  /-- A spare address type with its undecoded address octets. -/
  | spare (t : UInt8) (a : Bytes)
  deriving Repr, DecidableEq

namespace ServerAddress

def WellFormed : ServerAddress → Prop
  | ipv4 a => a.length = 4
  | ipv6 a => a.length = 16
  | ipv4v6 v4 v6 => v4.length = 4 ∧ v6.length = 16
  | fqdn n => 1 ≤ n.length ∧ n.length ≤ 254
  | spare t a => t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 4 ∧ 1 ≤ a.length ∧ a.length ≤ 254

def encode : ServerAddress → Bytes
  | ipv4 a => 1 :: a
  | ipv6 a => 2 :: a
  | ipv4v6 v4 v6 => 3 :: (v4 ++ v6)
  | fqdn n => 4 :: n
  | spare t a => t :: a

def decode : Bytes → Option ServerAddress
  | [] => none
  | t :: a =>
    if t = 1 then (if a.length = 4 then some (ipv4 a) else none)
    else if t = 2 then (if a.length = 16 then some (ipv6 a) else none)
    else if t = 3 then
      (if a.length = 20 then some (ipv4v6 (a.take 4) (a.drop 4)) else none)
    else if t = 4 then (if 1 ≤ a.length ∧ a.length ≤ 254 then some (fqdn a) else none)
    else if 1 ≤ a.length ∧ a.length ≤ 254 then some (spare t a) else none

theorem decode_encode (x : ServerAddress) (h : x.WellFormed) : decode x.encode = some x := by
  cases x with
  | ipv4 a => simp_all [WellFormed, encode, decode]
  | ipv6 a => simp_all [WellFormed, encode, decode]
  | ipv4v6 v4 v6 =>
    obtain ⟨h4, h6⟩ := h
    simp [encode, decode, h4, h6, List.take_left', List.drop_left']
  | fqdn n => simp_all [WellFormed, encode, decode]
  | spare t a =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    simp [encode, decode, h1, h2, h3, h4, h5, h6]

/-- "All other values are spare. If received they shall be ignored." -/
@[req "REQ-24501-9.11.2.12-001"]
def ignoreSpare : ServerAddress → Option ServerAddress
  | spare _ _ => none
  | x => some x

theorem ignoreSpare_spare (t : UInt8) (a : Bytes) : ignoreSpare (spare t a) = none := rfl

/-- The address type octet is one of the defined values 1 to 4. -/
def definedType : Bytes → Bool
  | t :: _ => t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4
  | [] => false

/-- Receiver decoding of the value part: `some none` means that the server address
carries a spare type and is ignored whatever follows the type octet (REQ-24501-9.11.2.12-001),
`none` means malformed. -/
@[req "REQ-24501-9.11.2.12-001"]
def decodeIgnoring (b : Bytes) : Option (Option ServerAddress) :=
  match b with
  | [] => none
  | _ :: _ => if definedType b then (decode b).map some else some none

theorem decodeIgnoring_spare (t : UInt8) (a : Bytes) (h1 : t ≠ 1) (h2 : t ≠ 2) (h3 : t ≠ 3)
    (h4 : t ≠ 4) : decodeIgnoring (t :: a) = some none := by
  simp [decodeIgnoring, definedType, h1, h2, h3, h4]

theorem decodeIgnoring_encode (x : ServerAddress) (h : x.WellFormed) :
    decodeIgnoring x.encode = some (ignoreSpare x) := by
  cases x with
  | spare t a =>
    obtain ⟨h1, h2, h3, h4, _⟩ := h
    simpa [encode, ignoreSpare] using decodeIgnoring_spare t a h1 h2 h3 h4
  | ipv4 a => simp_all [WellFormed, encode, decodeIgnoring, definedType, decode, ignoreSpare]
  | ipv6 a => simp_all [WellFormed, encode, decodeIgnoring, definedType, decode, ignoreSpare]
  | ipv4v6 v4 v6 =>
    obtain ⟨h4, h6⟩ := h
    simp [encode, decodeIgnoring, definedType, decode, h4, h6, List.take_left', List.drop_left',
      ignoreSpare]
  | fqdn n => simp_all [WellFormed, encode, decodeIgnoring, definedType, decode, ignoreSpare]

/-- 192.0.2.1 as IPv4. -/
example : encode (ipv4 [192, 0, 2, 1]) = [1, 192, 0, 2, 1] := rfl
example : decode [1, 192, 0, 2] = none := by decide
example : (decode [9, 1, 2]).bind ignoreSpare = none := by decide
example : decodeIgnoring [9] = some none := by decide
example : decodeIgnoring [1, 192, 0, 2] = none := by decide

end ServerAddress

/-! ## Service-level-AA payload (9.11.2.13) -/

/-- The upper layer payload, transported transparently. Type 6, minimum length 4 and
maximum length 65538 octets: 1 to 65535 value octets. -/
structure ServiceLevelAAPayload where
  value : Bytes
  deriving Repr, DecidableEq

namespace ServiceLevelAAPayload
def WellFormed (p : ServiceLevelAAPayload) : Prop := 1 ≤ p.value.length ∧ p.value.length ≤ 65535
def encode (p : ServiceLevelAAPayload) : Bytes := p.value
def decode (b : Bytes) : Option ServiceLevelAAPayload := (decodeBounded 1 65535 b).map (⟨·⟩)
theorem decode_encode (p : ServiceLevelAAPayload) (h : p.WellFormed) :
    decode p.encode = some p := by
  simp [decode, encode, decodeBounded_of h]
example : (decode [1, 2, 3]).isSome = true := by decide
example : decode [] = none := by decide
end ServiceLevelAAPayload

/-! ## Service-level-AA response (9.11.2.14) -/

/-- A two-bit result field: SLAR (bits 2 and 1) or C2AR (bits 4 and 3). -/
inductive AAResult where
  | noInformation
  | successful
  | unsuccessfulOrRevoked
  | reserved
  deriving Repr, DecidableEq

namespace AAResult

def toBits : AAResult → Nat
  | noInformation => 0
  | successful => 1
  | unsuccessfulOrRevoked => 2
  | reserved => 3

def ofBits (n : Nat) : AAResult :=
  match n % 4 with
  | 0 => noInformation
  | 1 => successful
  | 2 => unsuccessfulOrRevoked
  | _ => reserved

/-- Exchanges the two bits of a two-bit value. The tables of 9.11.2.14 list the columns
in ascending bit order (first the lower-numbered bit), so the pattern "0 1" of a row has
the lower bit of the field at 0 and the higher bit at 1. -/
def swap2 (n : Nat) : Nat := (n % 2) * 2 + (n / 2) % 2

theorem swap2_swap2 (n : Nat) (h : n < 4) : swap2 (swap2 n) = n := by
  match n, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- The two bits of the field, lower bit of the field first as in the table. -/
def toField (r : AAResult) : Nat := swap2 r.toBits

def ofField (n : Nat) : AAResult := ofBits (swap2 (n % 4))

theorem ofBits_toBits (r : AAResult) : ofBits r.toBits = r := by cases r <;> rfl

theorem toBits_lt (r : AAResult) : r.toBits < 4 := by cases r <;> decide

theorem ofField_toField (r : AAResult) : ofField r.toField = r := by cases r <;> decide

theorem toField_lt (r : AAResult) : r.toField < 4 := by cases r <;> decide

end AAResult

/-- Value part, octet 3: SLAR in bits 1 and 2 (service level authentication and
authorization result), C2AR in bits 3 and 4 (C2 authorization result), bits 8 to 5
spare.

Bit order. Table 9.11.2.14.1 heads the SLAR columns "1 2" and the C2AR columns "3 4"
(ascending, unlike the descending "8 7 ... 1" headers of the other tables of the
clause), and the figure only shows C2AR left of SLAR. Read literally, the first value
column is the lower-numbered bit: "0 1" (successful) is bit 1 = 0, bit 2 = 1, i.e. the
field value 2 (octet 0x02 for SLAR, 0x08 for C2AR) and "1 0" (not successful or revoked)
is bit 1 = 1, bit 2 = 0, i.e. 1 (octet 0x01 for SLAR, 0x04 for C2AR). This is the
reading implemented (`AAResult.toField`); the conventional descending reading would
exchange the two non-trivial values (see the ambiguity notes). -/
structure ServiceLevelAAResponse where
  slar : AAResult
  c2ar : AAResult
  deriving Repr, DecidableEq

namespace ServiceLevelAAResponse

def octet (r : ServiceLevelAAResponse) : UInt8 := Bytes.octet (r.slar.toField + 4 * r.c2ar.toField)

/-- "Bits 5 to 8 of octet 3 are spare and shall be coded as zero." -/
@[req "REQ-24501-9.11.2.14-001"]
def encode (r : ServiceLevelAAResponse) : Bytes := [r.octet]

/-- Spare bits are ignored on receipt; the value part has exactly one octet. -/
def decode : Bytes → Option ServiceLevelAAResponse
  | [b] => some ⟨AAResult.ofField (field b 1 2), AAResult.ofField (field b 3 2)⟩
  | _ => none

theorem decode_encode (r : ServiceLevelAAResponse) : decode r.encode = some r := by
  obtain ⟨a, b⟩ := r
  cases a <;> cases b <;> decide

theorem encode_spare_zero (r : ServiceLevelAAResponse) : field r.octet 5 4 = 0 := by
  obtain ⟨a, b⟩ := r
  cases a <;> cases b <;> decide

/-- Successful service level authorization (bits 1, 2 = "0 1"), no C2 information:
octet value 0x02. -/
example : encode ⟨.successful, .noInformation⟩ = [0x02] := by decide
/-- Revoked service level authorization (bits 1, 2 = "1 0") and successful C2
authorization (bits 3, 4 = "0 1"): 0b0000_1001. -/
example : encode ⟨.unsuccessfulOrRevoked, .successful⟩ = [0x09] := by decide

end ServiceLevelAAResponse

/-! ## Service-level-AA payload type (9.11.2.15) -/

/-- Payload type, octet 3: 1 UUAA payload, 2 C2 authorization payload, all other values
spare. -/
inductive PayloadType where
  | uuaa
  | c2Authorization
  | spare (v : UInt8)
  deriving Repr, DecidableEq

namespace PayloadType

def WellFormed : PayloadType → Prop
  | spare v => v ≠ 1 ∧ v ≠ 2
  | _ => True

def encode : PayloadType → Bytes
  | uuaa => [1]
  | c2Authorization => [2]
  | spare v => [v]

def decode : Bytes → Option PayloadType
  | [b] => if b = 1 then some uuaa else if b = 2 then some c2Authorization else some (spare b)
  | _ => none

theorem decode_encode (t : PayloadType) (h : t.WellFormed) : decode t.encode = some t := by
  cases t with
  | uuaa => rfl
  | c2Authorization => rfl
  | spare v =>
    obtain ⟨h1, h2⟩ := h
    simp [encode, decode, h1, h2]

/-- "The receiving entity shall ignore the service-level-AA payload type value set to a
spare value." -/
@[req "REQ-24501-9.11.2.15-001"]
def ignoreSpare : PayloadType → Option PayloadType
  | spare _ => none
  | t => some t

/-- Receiver decoding of the value part: `some none` for a spare payload type value, which
is ignored (REQ-24501-9.11.2.15-001); `none` for a malformed value part. -/
@[req "REQ-24501-9.11.2.15-001"]
def decodeIgnoring (b : Bytes) : Option (Option PayloadType) :=
  (decode b).map ignoreSpare

theorem decodeIgnoring_encode (t : PayloadType) (h : t.WellFormed) :
    decodeIgnoring t.encode = some (ignoreSpare t) := by
  simp [decodeIgnoring, decode_encode t h]

example : decodeIgnoring [0x7F] = some none := by decide
example : decodeIgnoring [2] = some (some c2Authorization) := by decide

example : encode c2Authorization = [2] := rfl
example : (decode [0x7F]).bind ignoreSpare = none := by decide

end PayloadType

/-! ## Service-level-AA pending indication (9.11.2.17), half octet -/

/-- SLAPI, bit 1 (bits 4 to 2 spare): 1 means that the service-level-AA procedure is to
be performed, 0 is reserved. -/
structure ServiceLevelAAPendingIndication where
  procedureToBePerformed : Bool
  deriving Repr, DecidableEq

namespace ServiceLevelAAPendingIndication

def toNibble (p : ServiceLevelAAPendingIndication) : Fin 16 :=
  if p.procedureToBePerformed then 1 else 0

def ofNibble (n : Fin 16) : ServiceLevelAAPendingIndication := ⟨decide (n.val % 2 = 1)⟩

theorem ofNibble_toNibble (p : ServiceLevelAAPendingIndication) :
    ofNibble p.toNibble = p := by
  obtain ⟨b⟩ := p
  cases b <;> decide

example : toNibble ⟨true⟩ = 1 := rfl

end ServiceLevelAAPendingIndication

/-! ## Service-level-AA service status indication (9.11.2.18) -/

/-- UAS, octet 3 bit 1: UAS services enabled; bits 2 to 8 spare. -/
structure ServiceLevelAAServiceStatus where
  uasEnabled : Bool
  deriving Repr, DecidableEq

namespace ServiceLevelAAServiceStatus

/-- "Bits 2 to 8 of octet 3 are spare and shall be encoded as zero." -/
@[req "REQ-24501-9.11.2.18-001"]
def encode (s : ServiceLevelAAServiceStatus) : Bytes := [if s.uasEnabled then 1 else 0]

def decode : Bytes → Option ServiceLevelAAServiceStatus
  | [b] => some ⟨bit b 1⟩
  | _ => none

theorem decode_encode (s : ServiceLevelAAServiceStatus) : decode s.encode = some s := by
  obtain ⟨b⟩ := s
  cases b <;> decide

theorem encode_spare_zero (s : ServiceLevelAAServiceStatus) :
    ∀ b ∈ s.encode, field b 2 7 = 0 := by
  obtain ⟨b⟩ := s
  cases b <;> decide

example : encode ⟨true⟩ = [1] := rfl

end ServiceLevelAAServiceStatus

end FiveGLean.TS24501.IE.Common2
