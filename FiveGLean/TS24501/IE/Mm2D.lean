/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.Mm2A

/-!
# TS 24.501 clauses 9.11.3.31 to 9.11.3.57: small and medium IEs (part D)

Value parts only (no IEI, no length indicator; the half octet for type 1 IEs).
The parsing toolkit is in `Mm2A`; the large IEs are in `Mm2B` (access categories,
payload container, service area list) and `Mm2C` (SOR and UE parameters update
transparent containers).
-/

namespace FiveGLean.TS24501.IE.Mm2

open FiveGLean.Core FiveGLean.Core.Bytes

variable {α : Type}

/-! ## MICO indication (9.11.3.31), half octet -/

/-- RAAI in bit 1 (network to UE only), SPRTI in bit 2; bits 3 and 4 spare. -/
structure MicoIndication where
  raai : Bool
  sprti : Bool
  deriving Repr, DecidableEq

namespace MicoIndication

/-- Spare bits 3 and 4 are coded as zero. -/
@[req "REQ-24501-9.11.3.31-002"]
def toNibble (m : MicoIndication) : Fin 16 := nib m.raai m.sprti false false

def ofNibble (n : Fin 16) : MicoIndication := ⟨nibBit n 0, nibBit n 1⟩

/-- In the UE to network direction bit 1 is spare and the UE sets it to zero. -/
@[req "REQ-24501-9.11.3.31-001"]
def WfUeToNetwork (m : MicoIndication) : Prop := m.raai = false

theorem ofNibble_toNibble (m : MicoIndication) : ofNibble m.toNibble = m := by
  obtain ⟨a, b⟩ := m
  have := nib_bits a b false false
  simp [toNibble, ofNibble, this]

example : (MicoIndication.mk true false).toNibble = 1 := by decide
example : MicoIndication.ofNibble 3 = ⟨true, true⟩ := by decide

end MicoIndication

/-! ## MA PDU session information (9.11.3.31A), half octet -/

inductive MaPduSessionInformation where
  | noAdditionalInformation
  | networkUpgradeAllowed
  deriving Repr, DecidableEq

namespace MaPduSessionInformation

def toNibble : MaPduSessionInformation → Fin 16
  | noAdditionalInformation => 0
  | networkUpgradeAllowed => 1

/-- All other values are spare and, if received, ignored (`none`). -/
@[req "REQ-24501-9.11.3.31A-001"]
def ofNibble : Fin 16 → Option MaPduSessionInformation
  | 0 => some noAdditionalInformation
  | 1 => some networkUpgradeAllowed
  | _ => none

theorem ofNibble_toNibble (m : MaPduSessionInformation) : ofNibble m.toNibble = some m := by
  cases m <;> rfl

example : ofNibble 1 = some networkUpgradeAllowed := rfl
example : ofNibble 5 = none := rfl

end MaPduSessionInformation

/-! ## Mapped NSSAI (9.11.3.31B) -/

/-- SST with an optional SD: the contents of a mapped S-NSSAI (octets 4 to 7). -/
structure SstSd where
  sst : UInt8
  sd : Option SD
  deriving Repr, DecidableEq

namespace SstSd
def encode : SstSd → Bytes
  | ⟨s, none⟩ => [s]
  | ⟨s, some (a, b, c)⟩ => [s, a, b, c]

/-- Octet 4 is always included; if octet 5 is included, octets 6 and 7 are too. -/
def decode : Bytes → Option SstSd
  | [s] => some ⟨s, none⟩
  | [s, a, b, c] => some ⟨s, some (a, b, c)⟩
  | _ => none

theorem decode_encode (x : SstSd) : decode x.encode = some x := by
  obtain ⟨s, d⟩ := x
  cases d with
  | none => rfl
  | some d => obtain ⟨a, b, c⟩ := d; rfl

theorem length_encode_le (x : SstSd) : x.encode.length ≤ 4 := by
  obtain ⟨s, d⟩ := x; cases d <;> simp [encode] <;> (try rename_i d; obtain ⟨a, b, c⟩ := d) <;> simp [encode]
end SstSd

/-- Value part of the Mapped NSSAI IE: one to eight mapped S-NSSAI contents,
each with a one-octet length (IE length 4 to 42 octets). -/
structure MappedNssai where
  items : List SstSd
  deriving Repr, DecidableEq

namespace MappedNssai
def encode (m : MappedNssai) : Bytes := m.items.flatMap (lv1Enc SstSd.encode)
def decode (b : Bytes) : Option MappedNssai :=
  (decodeAll (lv1Parser SstSd.decode) b).map (⟨·⟩)

/-- Note 1: at most eight S-NSSAI values; the IE carries at least one. -/
def Wf (m : MappedNssai) : Prop := 1 ≤ m.items.length ∧ m.items.length ≤ 8

theorem decode_encode (m : MappedNssai) : decode m.encode = some m := by
  obtain ⟨xs⟩ := m
  have hp : ∀ x r, lv1Parser SstSd.decode (lv1Enc SstSd.encode x ++ r) = some (x, r) :=
    fun x r => lv1Parser_enc SstSd.decode_encode (by have := SstSd.length_encode_le x; omega) r
  simp [decode, encode, decodeAll_flatMap hp (lv1Enc_ne _)]

example : (MappedNssai.mk [⟨1, none⟩, ⟨2, some (0, 0, 5)⟩]).encode = [1, 1, 4, 2, 0, 0, 5] := by
  decide
end MappedNssai

/-! ## NAS message container (9.11.3.33) -/

/-- Contents are a plain 5GS NAS message (or non-cleartext IEs); at most 65535 octets. -/
abbrev NasMessageContainer := Opaque 65535

/-! ## Network slicing indication (9.11.3.36), half octet -/

structure NetworkSlicingIndication where
  nssci : Bool
  dcni : Bool
  deriving Repr, DecidableEq

namespace NetworkSlicingIndication
@[req "REQ-24501-9.11.3.36-003"]
def toNibble (m : NetworkSlicingIndication) : Fin 16 := nib m.nssci m.dcni false false
def ofNibble (n : Fin 16) : NetworkSlicingIndication := ⟨nibBit n 0, nibBit n 1⟩

/-- UE to network: bit 1 (NSSCI) is spare and set to zero by the UE. -/
@[req "REQ-24501-9.11.3.36-001"]
def WfUeToNetwork (m : NetworkSlicingIndication) : Prop := m.nssci = false

/-- Network to UE: bit 2 (DCNI) is spare and set to zero by the network. -/
@[req "REQ-24501-9.11.3.36-002"]
def WfNetworkToUe (m : NetworkSlicingIndication) : Prop := m.dcni = false

theorem ofNibble_toNibble (m : NetworkSlicingIndication) : ofNibble m.toNibble = m := by
  obtain ⟨a, b⟩ := m
  have := nib_bits a b false false
  simp [toNibble, ofNibble, this]

example : (NetworkSlicingIndication.mk false true).toNibble = 2 := by decide
end NetworkSlicingIndication

/-! ## NSSAI (9.11.3.37) -/

/-- Value part of the NSSAI IE: S-NSSAI values, each coded as the length and value of
the S-NSSAI IE (9.11.2.8) from its second octet. The IE is 4 to 146 octets. -/
structure Nssai where
  items : List SNssai
  deriving Repr, DecidableEq

namespace Nssai
def encode (n : Nssai) : Bytes := n.items.flatMap (lv1Enc SNssai.encode)

/-- Decode at most `limit` S-NSSAI values and ignore the remaining octets
(8 for an allowed NSSAI, 16 for a configured or pending NSSAI). -/
def decode (limit : Nat) (b : Bytes) : Option Nssai :=
  (parseFirst (lv1Parser SNssai.decode) limit b).map (⟨·⟩)

/-- An allowed NSSAI: the first 8 S-NSSAI values are stored, the remaining octets ignored. -/
@[req "REQ-24501-9.11.3.37-002"]
def decodeAllowed (b : Bytes) : Option Nssai := decode 8 b

/-- A configured (including default configured) or pending NSSAI: the first 16 S-NSSAI values
are stored, the remaining octets ignored. -/
@[req "REQ-24501-9.11.3.37-003"]
def decodeConfiguredOrPending (b : Bytes) : Option Nssai := decode 16 b

/-- At least one S-NSSAI value and at most 16 (notes 2 and 3). -/
def Wf (n : Nssai) : Prop := 1 ≤ n.items.length ∧ n.items.length ≤ 16

theorem length_snssai_le (x : SNssai) : x.encode.length ≤ 8 := by
  cases x with
  | sst s => simp [SNssai.encode]
  | sstMapped s m => simp [SNssai.encode]
  | sstSd s d => obtain ⟨a, b, c⟩ := d; simp [SNssai.encode]
  | sstSdMapped s d m => obtain ⟨a, b, c⟩ := d; simp [SNssai.encode]
  | full s d m md => obtain ⟨a, b, c⟩ := d; obtain ⟨x, y, z⟩ := md; simp [SNssai.encode]

/-- The complete list is stored; with a limit only its first values are. -/
@[req "REQ-24501-9.11.3.37-001"]
theorem decode_encode (limit : Nat) (n : Nssai) :
    decode limit n.encode = some ⟨n.items.take limit⟩ := by
  obtain ⟨xs⟩ := n
  have hp : ∀ x r, lv1Parser SNssai.decode (lv1Enc SNssai.encode x ++ r) = some (x, r) :=
    fun x r => lv1Parser_enc SNssai.decode_encode (by have := length_snssai_le x; omega) r
  simp [decode, encode, parseFirst_flatMap hp (lv1Enc_ne _)]

theorem decode_encode_of_le {limit : Nat} (n : Nssai) (h : n.items.length ≤ limit) :
    decode limit n.encode = some n := by
  rw [decode_encode, List.take_of_length_le h]

example : (Nssai.mk [SNssai.sst 1, SNssai.sstSd 1 (0, 0, 1)]).encode = [1, 1, 4, 1, 0, 0, 1] := by
  decide
end Nssai

/-! ## NSSAI inclusion mode (9.11.3.37A), half octet -/

inductive NssaiInclusionMode where
  | a | b | c | d
  deriving Repr, DecidableEq

namespace NssaiInclusionMode
def toNibble : NssaiInclusionMode → Fin 16
  | a => 0 | b => 1 | c => 2 | d => 3
/-- Bits 3 and 4 are spare. -/
def ofNibble (n : Fin 16) : NssaiInclusionMode :=
  match n.val % 4 with | 0 => a | 1 => b | 2 => c | _ => d
theorem ofNibble_toNibble (m : NssaiInclusionMode) : ofNibble m.toNibble = m := by
  cases m <;> rfl
example : ofNibble 2 = c := rfl
end NssaiInclusionMode

/-! ## Payload container type (9.11.3.40), half octet -/

inductive PayloadContainerType where
  | n1SmInformation | sms | lpp | sorTransparent | uePolicy | ueParametersUpdate
  | locationServices | ciotUserData | serviceLevelAa | eventNotification | uppCmi
  | slpp | multiplePayloads
  deriving Repr, DecidableEq

namespace PayloadContainerType
def toNibble : PayloadContainerType → Fin 16
  | n1SmInformation => 1 | sms => 2 | lpp => 3 | sorTransparent => 4 | uePolicy => 5
  | ueParametersUpdate => 6 | locationServices => 7 | ciotUserData => 8
  | serviceLevelAa => 9 | eventNotification => 10 | uppCmi => 11 | slpp => 12
  | multiplePayloads => 15

/-- All other values are reserved (`none`). -/
def ofNibble : Fin 16 → Option PayloadContainerType
  | 1 => some n1SmInformation | 2 => some sms | 3 => some lpp | 4 => some sorTransparent
  | 5 => some uePolicy | 6 => some ueParametersUpdate | 7 => some locationServices
  | 8 => some ciotUserData | 9 => some serviceLevelAa | 10 => some eventNotification
  | 11 => some uppCmi | 12 => some slpp | 15 => some multiplePayloads
  | _ => none

theorem ofNibble_toNibble (t : PayloadContainerType) : ofNibble t.toNibble = some t := by
  cases t <;> rfl
example : toNibble multiplePayloads = 15 := rfl
end PayloadContainerType

/-! ## PDU session identity 2 (9.11.3.41), one octet -/

/-- The value is coded as the PDU session identity of TS 24.007. -/
structure PduSessionIdentity2 where
  value : UInt8
  deriving Repr, DecidableEq

namespace PduSessionIdentity2
def encode (p : PduSessionIdentity2) : Bytes := [p.value]
def decode : Bytes → Option PduSessionIdentity2
  | [v] => some ⟨v⟩
  | _ => none
theorem decode_encode (p : PduSessionIdentity2) : decode p.encode = some p := by
  obtain ⟨v⟩ := p; rfl
example : (PduSessionIdentity2.mk 5).encode = [5] := rfl
end PduSessionIdentity2

/-! ## PSI bitmaps (9.11.3.42, 9.11.3.44, 9.11.3.57) -/

/-- Value part of the three PSI bitmap IEs. `psi` holds PSI(0) to PSI(15) in
bits 0 to 15 (PSI(x) is bit `x`: octet 3 bit `x+1` for x < 8, octet 4 for x >= 8).
`extra` is the number of optional spare octets (octets 5 to 34) included. -/
structure PsiBitmap where
  psi : Fin 65536
  extra : Nat
  deriving Repr, DecidableEq

namespace PsiBitmap
/-- PSI(x). -/
def get (p : PsiBitmap) (x : Nat) : Bool := p.psi.val / 2 ^ x % 2 == 1

/-- PSI(0) is spare and the optional octets are spare: coded as zero. -/
def encode (p : PsiBitmap) : Bytes :=
  octet (p.psi.val % 256 / 2 * 2) :: octet (p.psi.val / 256) :: List.replicate p.extra 0

/-- Octets 5 to 34, if present, are spare and ignored; length 2 to 32. -/
def decode : Bytes → Option PsiBitmap
  | a :: b :: r =>
    if r.length ≤ 30 then
      some ⟨⟨(a.toNat / 2 * 2) + 256 * b.toNat, by have := a.toNat_lt; have := b.toNat_lt; omega⟩,
        r.length⟩
    else none
  | _ => none

/-- Octets 5 to 34: at most 30 optional octets; PSI(0) is zero. -/
def Wf (p : PsiBitmap) : Prop := p.extra ≤ 30 ∧ p.psi.val % 2 = 0

theorem decode_encode (p : PsiBitmap) (h : p.Wf) : decode p.encode = some p := by
  obtain ⟨⟨v, hv⟩, e⟩ := p
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  have e1 : (octet (v % 256 / 2 * 2)).toNat = v % 256 / 2 * 2 := toNat_octet (by omega)
  have e2 : (octet (v / 256)).toNat = v / 256 := toNat_octet (by omega)
  simp only [encode, decode, e1, e2, List.length_replicate, h1, ite_true]
  congr 2
  apply Fin.ext
  simp only
  omega
end PsiBitmap

/-- PDU session reactivation result (9.11.3.42), type 4, 4 to 34 octets. -/
abbrev PduSessionReactivationResult := PsiBitmap
def PduSessionReactivationResult.encode (p : PsiBitmap) : Bytes := p.encode

/-- Bit 1 of octet 3 (PSI(0)) and the optional octets are spare and coded as zero. -/
@[req "REQ-24501-9.11.3.42-002" "REQ-24501-9.11.3.42-003"]
theorem PduSessionReactivationResult.encode_spare (p : PsiBitmap) : PduSessionReactivationResult.encode p =
    octet (p.psi.val % 256 / 2 * 2) :: octet (p.psi.val / 256) :: List.replicate p.extra 0 := rfl
def PduSessionReactivationResult.decode (b : Bytes) : Option PsiBitmap := PsiBitmap.decode b

/-- PDU session status (9.11.3.44), type 4, 4 to 34 octets. -/
abbrev PduSessionStatus := PsiBitmap
def PduSessionStatus.encode (p : PsiBitmap) : Bytes := p.encode

/-- Bit 1 of octet 3 (PSI(0)) and the optional octets are spare and coded as zero. -/
@[req "REQ-24501-9.11.3.44-002" "REQ-24501-9.11.3.44-003"]
theorem PduSessionStatus.encode_spare (p : PsiBitmap) : PduSessionStatus.encode p =
    octet (p.psi.val % 256 / 2 * 2) :: octet (p.psi.val / 256) :: List.replicate p.extra 0 := rfl
def PduSessionStatus.decode (b : Bytes) : Option PsiBitmap := PsiBitmap.decode b

/-- Uplink data status (9.11.3.57), type 4, 4 to 34 octets. -/
abbrev UplinkDataStatus := PsiBitmap
def UplinkDataStatus.encode (p : PsiBitmap) : Bytes := p.encode

/-- Bit 1 of octet 3 (PSI(0)) and the optional octets are spare and coded as zero. -/
@[req "REQ-24501-9.11.3.57-002" "REQ-24501-9.11.3.57-003"]
theorem UplinkDataStatus.encode_spare (p : PsiBitmap) : UplinkDataStatus.encode p =
    octet (p.psi.val % 256 / 2 * 2) :: octet (p.psi.val / 256) :: List.replicate p.extra 0 := rfl
def UplinkDataStatus.decode (b : Bytes) : Option PsiBitmap := PsiBitmap.decode b

-- PDU sessions 1 and 5: octet 3 = 0b0010_0010, octet 4 = 0.
example : (PduSessionStatus.encode ⟨34, 0⟩) = [0x22, 0] := by decide
example : (PduSessionStatus.decode [0x22, 0, 0]) = some ⟨34, 1⟩ := by decide
example : (PsiBitmap.mk 0x8002 0).get 15 = true := by decide

/-! ## PDU session reactivation result error cause (9.11.3.43) -/

structure ErrorCauseEntry where
  psi : UInt8
  cause : Cause5GMM
  deriving Repr, DecidableEq

/-- One to 256 pairs of PDU session ID and 5GMM cause value (IE 5 to 515 octets). -/
structure PduSessionReactivationResultErrorCause where
  entries : List ErrorCauseEntry
  deriving Repr, DecidableEq

namespace PduSessionReactivationResultErrorCause
def encodeEntry (e : ErrorCauseEntry) : Bytes := [e.psi, e.cause.value]
def parseEntry : Parser ErrorCauseEntry
  | a :: b :: r => some (⟨a, ⟨b⟩⟩, r)
  | _ => none
def encode (p : PduSessionReactivationResultErrorCause) : Bytes :=
  p.entries.flatMap encodeEntry
def decode (b : Bytes) : Option PduSessionReactivationResultErrorCause :=
  (decodeAll parseEntry b).map (⟨·⟩)
def Wf (p : PduSessionReactivationResultErrorCause) : Prop :=
  1 ≤ p.entries.length ∧ p.entries.length ≤ 256
theorem decode_encode (p : PduSessionReactivationResultErrorCause) :
    decode p.encode = some p := by
  obtain ⟨xs⟩ := p
  have hp : ∀ x r, parseEntry (encodeEntry x ++ r) = some (x, r) := by
    intro x r; obtain ⟨a, ⟨b⟩⟩ := x; rfl
  have hne : ∀ x, encodeEntry x ≠ [] := by intro x; simp [encodeEntry]
  simp [decode, encode, decodeAll_flatMap hp hne]
example : (PduSessionReactivationResultErrorCause.mk [⟨3, ⟨43⟩⟩]).encode = [3, 43] := by decide
end PduSessionReactivationResultErrorCause

/-! ## Rejected NSSAI (9.11.3.46) -/

inductive RejectCause where
  | notAvailableInPlmnOrSnpn
  | notAvailableInRegistrationArea
  | failedSliceAuthentication
  deriving Repr, DecidableEq

namespace RejectCause
def toNibble : RejectCause → Fin 16
  | notAvailableInPlmnOrSnpn => 0 | notAvailableInRegistrationArea => 1
  | failedSliceAuthentication => 2
/-- All other values are reserved (`none`). -/
def ofNibble : Fin 16 → Option RejectCause
  | 0 => some notAvailableInPlmnOrSnpn | 1 => some notAvailableInRegistrationArea
  | 2 => some failedSliceAuthentication | _ => none
theorem ofNibble_toNibble (c : RejectCause) : ofNibble c.toNibble = some c := by cases c <;> rfl
end RejectCause

/-- A rejected S-NSSAI: cause, SST and optional SD. -/
structure RejectedSNssai where
  cause : RejectCause
  slice : SstSd
  deriving Repr, DecidableEq

namespace RejectedSNssai
/-- Octet 3: length of the SST and SD octets (1 or 4) in bits 8 to 5, cause in bits 4 to 1. -/
def encode (x : RejectedSNssai) : Bytes :=
  ofNibbles ⟨x.slice.encode.length, by have := SstSd.length_encode_le x.slice; omega⟩
    x.cause.toNibble :: x.slice.encode

def parse : Parser RejectedSNssai
  | [] => none
  | h :: r =>
    if (hi h).val ≤ r.length then
      match RejectCause.ofNibble (lo h), SstSd.decode (r.take (hi h).val) with
      | some c, some s => some (⟨c, s⟩, r.drop (hi h).val)
      | _, _ => none
    else none

theorem parse_encode (x : RejectedSNssai) (r : Bytes) : parse (encode x ++ r) = some (x, r) := by
  obtain ⟨c, s⟩ := x
  have hl := SstSd.length_encode_le s
  simp [encode, parse, RejectCause.ofNibble_toNibble, SstSd.decode_encode]
end RejectedSNssai

/-- Value part of the Rejected NSSAI IE: at most eight rejected S-NSSAIs (IE 4 to 42 octets). -/
structure RejectedNssai where
  items : List RejectedSNssai
  deriving Repr, DecidableEq

namespace RejectedNssai
def encode (n : RejectedNssai) : Bytes := n.items.flatMap RejectedSNssai.encode

/-- The UE stores the first eight rejected S-NSSAIs and ignores the remaining octets. -/
@[req "REQ-24501-9.11.3.46-001" "REQ-24501-9.11.3.46-002"]
def decode (b : Bytes) : Option RejectedNssai :=
  (parseFirst RejectedSNssai.parse 8 b).map (⟨·⟩)

def Wf (n : RejectedNssai) : Prop := 1 ≤ n.items.length ∧ n.items.length ≤ 8

theorem decode_encode (n : RejectedNssai) :
    decode n.encode = some ⟨n.items.take 8⟩ := by
  obtain ⟨xs⟩ := n
  have hne : ∀ x, RejectedSNssai.encode x ≠ [] := by intro x; simp [RejectedSNssai.encode]
  simp [decode, encode, parseFirst_flatMap RejectedSNssai.parse_encode hne]

theorem decode_encode_of_wf (n : RejectedNssai) (h : n.Wf) : decode n.encode = some n := by
  rw [decode_encode, List.take_of_length_le h.2]

example : (RejectedNssai.mk [⟨.failedSliceAuthentication, ⟨1, none⟩⟩]).encode = [0x12, 1] := by
  decide
end RejectedNssai

/-! ## Request type (9.11.3.47), half octet -/

inductive RequestType where
  | initialRequest | existingPduSession | initialEmergencyRequest
  | existingEmergencyPduSession | modificationRequest | maPduRequest | reserved
  deriving Repr, DecidableEq

namespace RequestType
def toBits : RequestType → Fin 8
  | initialRequest => 1 | existingPduSession => 2 | initialEmergencyRequest => 3
  | existingEmergencyPduSession => 4 | modificationRequest => 5 | maPduRequest => 6
  | reserved => 7

/-- All other values (0) are unused and interpreted as "initial request" by the network. -/
@[req "REQ-24501-9.11.3.47-001"]
def ofBits : Fin 8 → RequestType
  | 1 => initialRequest | 2 => existingPduSession | 3 => initialEmergencyRequest
  | 4 => existingEmergencyPduSession | 5 => modificationRequest | 6 => maPduRequest
  | 7 => reserved | _ => initialRequest

/-- Half octet: bit 4 is spare. -/
def toNibble (t : RequestType) : Fin 16 := ⟨t.toBits.val, by have := t.toBits.isLt; omega⟩
def ofNibble (n : Fin 16) : RequestType := ofBits ⟨n.val % 8, by omega⟩

/-- Note: MA PDU request is interpreted as "initial request" by a network not
supporting MA PDU sessions. -/
def networkInterpretation (maSupported : Bool) : RequestType → RequestType
  | maPduRequest => if maSupported then maPduRequest else initialRequest
  | t => t

theorem ofNibble_toNibble (t : RequestType) : ofNibble t.toNibble = t := by cases t <;> rfl
example : ofNibble 0 = initialRequest := rfl
example : toNibble maPduRequest = 6 := rfl
end RequestType

/-! ## Service type (9.11.3.50), half octet -/

inductive ServiceType where
  | signalling | data | mobileTerminatedServices | emergencyServices
  | emergencyServicesFallback | highPriorityAccess | elevatedSignalling
  deriving Repr, DecidableEq

namespace ServiceType
def toNibble : ServiceType → Fin 16
  | signalling => 0 | data => 1 | mobileTerminatedServices => 2 | emergencyServices => 3
  | emergencyServicesFallback => 4 | highPriorityAccess => 5 | elevatedSignalling => 6

/-- Values 7 and 8 are unused and read as "signalling", 9 to 11 as "data" by the
network; 12 to 15 are reserved (`none`). -/
@[req "REQ-24501-9.11.3.50-001" "REQ-24501-9.11.3.50-002" "REQ-24501-9.11.3.50-003"
  "REQ-24501-9.11.3.50-004" "REQ-24501-9.11.3.50-005"]
def ofNibble : Fin 16 → Option ServiceType
  | 0 => some signalling | 1 => some data | 2 => some mobileTerminatedServices
  | 3 => some emergencyServices | 4 => some emergencyServicesFallback
  | 5 => some highPriorityAccess | 6 => some elevatedSignalling
  | 7 => some signalling | 8 => some signalling
  | 9 => some data | 10 => some data | 11 => some data
  | _ => none

theorem ofNibble_toNibble (t : ServiceType) : ofNibble t.toNibble = some t := by cases t <;> rfl
example : ofNibble 9 = some data := rfl
example : ofNibble 13 = none := rfl
end ServiceType

/-! ## SMS indication (9.11.3.50A), half octet -/

/-- SMS availability indication in bit 1. -/
structure SmsIndication where
  sai : Bool
  deriving Repr, DecidableEq

namespace SmsIndication
@[req "REQ-24501-9.11.3.50A-001"]
def toNibble (s : SmsIndication) : Fin 16 := nib s.sai false false false
def ofNibble (n : Fin 16) : SmsIndication := ⟨nibBit n 0⟩
theorem ofNibble_toNibble (s : SmsIndication) : ofNibble s.toNibble = s := by
  obtain ⟨a⟩ := s
  have := nib_bits a false false false
  simp [toNibble, ofNibble, this]
example : (SmsIndication.mk true).toNibble = 1 := by decide
end SmsIndication

/-! ## UE security capability (9.11.3.54) -/

/-- Value part (2 to 8 octets: the whole IE has 4 to 10 octets). `ea` and `ia` are octets 3
and 4 (5G-EA0 in bit 8 down to 5G-EA7 in bit 1, likewise the integrity algorithms); `eps`
holds octets 5 and 6 (EEA, EIA) when present; `spare` holds octets 7 to 10 and is filled
only by the AMF view of decoding (`decodeStoring`), which stores them as received. -/
structure UeSecurityCapability where
  ea : UInt8
  ia : UInt8
  eps : Option (UInt8 × UInt8)
  spare : Bytes
  deriving Repr, DecidableEq

namespace UeSecurityCapability

/-- Octets 5 and 6 are emitted together or not at all. -/
@[req "REQ-24501-9.11.3.54-001"]
def encode (c : UeSecurityCapability) : Bytes :=
  [c.ea, c.ia] ++ (match c.eps with | none => [] | some (a, b) => [a, b]) ++ c.spare

/-- AMF view (REQ-24501-9.11.3.54-009): octets 7 to 10 are stored as received so that
they can be sent back to the UE. Value lengths 2 to 8 are accepted; octet 5 without octet
6 (length 3) is incomplete and ignored. -/
def decodeStoring : Bytes → Option UeSecurityCapability
  | a :: b :: r =>
    if r.length ≤ 6 then
      match r with
      | c :: d :: r' => some ⟨a, b, some (c, d), r'⟩
      | _ => some ⟨a, b, none, []⟩
    else none
  | _ => none

/-- UE side decoding: octets 7 to 10 are spare and ignored ("shall be ignored, if the
respective octet is received"), whatever their number, and so is an incomplete octet 5. -/
@[req "REQ-24501-9.11.3.54-008"]
def decode (b : Bytes) : Option UeSecurityCapability :=
  (decodeStoring b).map fun c => { c with spare := [] }

/-- Octets 7 to 10 can only be placed after octets 5 and 6 (octet 5 implies octet 6, and
octets 7 and 9 imply 8 and 10), so the length of `spare` is 0, 2 or 4. -/
@[req "REQ-24501-9.11.3.54-005" "REQ-24501-9.11.3.54-006"]
def Wf (c : UeSecurityCapability) : Prop :=
  (c.spare.length = 0 ∨ c.spare.length = 2 ∨ c.spare.length = 4) ∧ (c.spare ≠ [] → c.eps.isSome)

/-- Network side: when the UE supports no algorithm for AS security over E-UTRA connected
to 5GCN (`noEutra`) and the network includes octets 7 to 10, it also includes octets 5 and
6. -/
@[req "REQ-24501-9.11.3.54-004"]
def WfNetwork (noEutra : Bool) (c : UeSecurityCapability) : Prop :=
  c.Wf ∧ (noEutra = true → c.spare ≠ [] → c.eps.isSome)

/-- For a UE supporting no algorithm for AS security over E-UTRA connected to 5GCN, all
bits of the received octets 5 to 10 are spare and ignored; otherwise only octets 7 to 10
are (already dropped by `decode`). -/
@[req "REQ-24501-9.11.3.54-007"]
def ignoreSpare (noEutra : Bool) (c : UeSecurityCapability) : UeSecurityCapability :=
  if noEutra then { c with eps := none, spare := [] } else { c with spare := [] }

/-- Sender side of the UE: it never includes octets 7 to 10, and does not
include octets 5 and 6 when it supports no algorithm for AS security over E-UTRA
connected to 5GCN (all EEA and EIA bits zero). -/
@[req "REQ-24501-9.11.3.54-002" "REQ-24501-9.11.3.54-003"]
def WfUe (c : UeSecurityCapability) : Prop :=
  c.Wf ∧ c.spare = [] ∧ c.eps ≠ some (0, 0)

/-- 5G-EAx supported (octet 3, bit 8 - x). -/
def supportsEa (c : UeSecurityCapability) (x : Fin 8) : Bool := bit c.ea (8 - x.val)
def supportsIa (c : UeSecurityCapability) (x : Fin 8) : Bool := bit c.ia (8 - x.val)

theorem Wf_WfNetwork (noEutra : Bool) (c : UeSecurityCapability) (h : c.Wf) :
    c.WfNetwork noEutra := ⟨h, fun _ => h.2⟩

theorem decodeStoring_encode (c : UeSecurityCapability) (h : c.Wf) :
    decodeStoring c.encode = some c := by
  obtain ⟨ea, ia, eps, sp⟩ := c
  obtain ⟨h1, h2⟩ := h
  cases eps with
  | none =>
    have : sp = [] := Classical.byContradiction fun hne => by simpa using h2 hne
    subst this; rfl
  | some p =>
    obtain ⟨a, b⟩ := p
    simp only [encode, decodeStoring, List.cons_append, List.nil_append, List.length_cons] at *
    rcases h1 with h | h | h <;> simp [h]

/-- The UE side round trip, for capabilities without octets 7 to 10. -/
theorem decode_encode (c : UeSecurityCapability) (h : c.Wf) (hs : c.spare = []) :
    decode c.encode = some c := by
  have := decodeStoring_encode c h
  simp [decode, this, ← hs]

theorem decode_ignores_octets_7_to_10 (ea ia a b : UInt8) (sp : Bytes) (h : sp.length ≤ 4) :
    decode ([ea, ia, a, b] ++ sp) = some ⟨ea, ia, some (a, b), []⟩ := by
  simp [decode, decodeStoring]
  omega

-- UE supporting 5G-EA0, 128-5G-EA1, 128-5G-EA2 and the same integrity algorithms.
example : (UeSecurityCapability.mk 0xE0 0xE0 none []).encode = [0xE0, 0xE0] := by decide
example : (UeSecurityCapability.mk 0xE0 0xE0 none []).supportsEa 2 = true := by decide
-- Lengths 3 and 7 are accepted; octets 7 to 10 are ignored by the UE side.
example : decode [0xE0, 0xE0, 0x80] = some ⟨0xE0, 0xE0, none, []⟩ := by decide
example : decode [0xE0, 0xE0, 0x80, 0x80, 1, 2, 3] = some ⟨0xE0, 0xE0, some (0x80, 0x80), []⟩ := by
  decide
example : decodeStoring [0xE0, 0xE0, 0x80, 0x80, 1, 2] = some ⟨0xE0, 0xE0, some (0x80, 0x80), [1, 2]⟩ := by
  decide
example : decode [0xE0] = none := by decide
end UeSecurityCapability

/-! ## UE's usage setting (9.11.3.55) and UE status (9.11.3.56), one octet -/

/-- Bit 1: 0 voice centric, 1 data centric; other bits spare. -/
structure UeUsageSetting where
  dataCentric : Bool
  deriving Repr, DecidableEq

namespace UeUsageSetting
@[req "REQ-24501-9.11.3.55-001"]
def encode (u : UeUsageSetting) : Bytes := [flagsOctet u.dataCentric false false false false false false false]
def decode : Bytes → Option UeUsageSetting
  | [o] => some ⟨bit o 1⟩
  | _ => none
theorem decode_encode (u : UeUsageSetting) : decode u.encode = some u := by
  obtain ⟨a⟩ := u
  have := bit_flagsOctet a false false false false false false false
  simp [encode, decode, this]
example : (UeUsageSetting.mk true).encode = [1] := by decide
end UeUsageSetting

/-- S1 mode registration status in bit 1, N1 mode in bit 2. -/
structure UeStatus where
  s1ModeReg : Bool
  n1ModeReg : Bool
  deriving Repr, DecidableEq

namespace UeStatus
@[req "REQ-24501-9.11.3.56-001"]
def encode (u : UeStatus) : Bytes := [flagsOctet u.s1ModeReg u.n1ModeReg false false false false false false]
def decode : Bytes → Option UeStatus
  | [o] => some ⟨bit o 1, bit o 2⟩
  | _ => none
theorem decode_encode (u : UeStatus) : decode u.encode = some u := by
  obtain ⟨a, b⟩ := u
  have := bit_flagsOctet a b false false false false false false
  simp [encode, decode, this]
example : (UeStatus.mk false true).encode = [2] := by decide
end UeStatus

/-! ## Clauses that only refer to other specifications

These clauses contain no coding of their own; the value part is defined in the
referenced clause and is kept as opaque octets here. -/

/-- 9.11.3.31C, see 3GPP TS 24.008 clause 10.5.1.6. -/
abbrev Ts24008Ref_10_5_1_6 := Bytes
/-- 9.11.3.35, see 3GPP TS 24.008 clause 10.5.3.5a. -/
abbrev Ts24008Ref_10_5_3_5a := Bytes
/-- 9.11.3.36A, see 3GPP TS 24.008 clause 10.5.5.37. -/
abbrev Ts24008Ref_10_5_5_37 := Bytes
/-- 9.11.3.45, see 3GPP TS 24.008 clause 10.5.1.13. -/
abbrev Ts24008Ref_10_5_1_13 := Bytes
/-- 9.11.3.46A, see 3GPP TS 24.301 clause 9.9.4.25. -/
abbrev Ts24301Ref_9_9_4_25 := Bytes
/-- 9.11.3.48, see 3GPP TS 24.301 clause 9.9.3.34. -/
abbrev Ts24301Ref_9_9_3_34 := Bytes
/-- 9.11.3.48A, see 3GPP TS 24.301 clause 9.9.3.36. -/
abbrev Ts24301Ref_9_9_3_36 := Bytes
/-- 9.11.3.51A, see 3GPP TS 24.008 clause 10.5.4.32. -/
abbrev Ts24008Ref_10_5_4_32 := Bytes
/-- 9.11.3.52, see 3GPP TS 24.008 clause 10.5.3.8. -/
abbrev Ts24008Ref_10_5_3_8 := Bytes
/-- 9.11.3.53, see 3GPP TS 24.008 clause 10.5.3.9. -/
abbrev Ts24008Ref_10_5_3_9 := Bytes


/-! ## Counted lists (one-octet count followed by the elements) -/

def encCounted (enc : α → Bytes) (xs : List α) : Bytes := octet xs.length :: xs.flatMap enc

def parseCounted (p : Parser α) : Parser (List α)
  | [] => none
  | n :: r => parseCount p n.toNat r

theorem parseCounted_enc {p : Parser α} {enc : α → Bytes}
    (hp : ∀ x r, p (enc x ++ r) = some (x, r)) (xs : List α) (h : xs.length < 256) (r : Bytes) :
    parseCounted p (encCounted enc xs ++ r) = some (xs, r) := by
  have := parseCount_flatMap hp xs r
  simp [encCounted, parseCounted, toNat_octet h, this]

theorem parseCounted_enc_mem {p : Parser α} {enc : α → Bytes} {xs : List α}
    (hp : ∀ x ∈ xs, ∀ r, p (enc x ++ r) = some (x, r)) (h : xs.length < 256) (r : Bytes) :
    parseCounted p (encCounted enc xs ++ r) = some (xs, r) := by
  have := parseCount_flatMap_mem xs r hp
  simp [encCounted, parseCounted, toNat_octet h, this]


end FiveGLean.TS24501.IE.Mm2


