/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.Mm1D

/-!
# TS 24.501 clause 9.11.3 (part E): ABBA, PSI bitmaps, LADN, containers and IEs defined by reference

* 9.11.3.10 ABBA
* 9.11.3.13 Allowed PDU session status
* 9.11.3.18D Control plane service type (half octet)
* 9.11.3.24 EPS NAS message container
* 9.11.3.29 LADN indication
* 9.11.3.30 LADN information
* 9.11.3.14, .15, .16, .17, .19, .23, .23A, .25, .26, .26A, .28: clauses that only refer to
  TS 24.008 or TS 24.301 (not available in `raw/`). They are typed from the layouts of those
  specifications (documented per IE) and carry no requirement IDs.
-/

namespace FiveGLean.TS24501.IE.Mm1

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## ABBA (9.11.3.10) -/

/-- ABBA contents: the set of security features of TS 33.501, opaque octets. IE length 4 to 257
octets, so 2 to 255 octets of contents. The UE uses the length and the contents as received
(notes 1 and 2), also for the length 2 value 0000H. -/
structure Abba where
  contents : Bytes
  deriving Repr, DecidableEq

namespace Abba

def wf (a : Abba) : Prop := 2 ≤ a.contents.length ∧ a.contents.length ≤ 255

def encode (a : Abba) : Bytes := a.contents

def decode (bs : Bytes) : Option Abba :=
  if 2 ≤ bs.length ∧ bs.length ≤ 255 then some ⟨bs⟩ else none

theorem decode_encode (a : Abba) (h : a.wf) : decode a.encode = some a := by
  obtain ⟨h1, h2⟩ := h
  simp [decode, encode, h1, h2]

end Abba

#guard (Abba.decode [0, 0]) = some ⟨[0, 0]⟩
#guard (Abba.decode [0]) = none

/-! ## Allowed PDU session status (9.11.3.13) -/

/-- The PDU session status bits of octets 3 and 4. PSI(0) (bit 1 of octet 3) is spare and has no field. -/
structure PsiBits where
  /-- PSI(1) (octet 3, bit 2) -/
  psi1 : Bool
  /-- PSI(2) (octet 3, bit 3) -/
  psi2 : Bool
  /-- PSI(3) (octet 3, bit 4) -/
  psi3 : Bool
  /-- PSI(4) (octet 3, bit 5) -/
  psi4 : Bool
  /-- PSI(5) (octet 3, bit 6) -/
  psi5 : Bool
  /-- PSI(6) (octet 3, bit 7) -/
  psi6 : Bool
  /-- PSI(7) (octet 3, bit 8) -/
  psi7 : Bool
  /-- PSI(8) (octet 4, bit 1) -/
  psi8 : Bool
  /-- PSI(9) (octet 4, bit 2) -/
  psi9 : Bool
  /-- PSI(10) (octet 4, bit 3) -/
  psi10 : Bool
  /-- PSI(11) (octet 4, bit 4) -/
  psi11 : Bool
  /-- PSI(12) (octet 4, bit 5) -/
  psi12 : Bool
  /-- PSI(13) (octet 4, bit 6) -/
  psi13 : Bool
  /-- PSI(14) (octet 4, bit 7) -/
  psi14 : Bool
  /-- PSI(15) (octet 4, bit 8) -/
  psi15 : Bool
  deriving Repr, DecidableEq

namespace PsiBits

/-- Octet 3 (spare bits zero). -/
def val0 (x : PsiBits) : Nat := 2 * b2n x.psi1 + 4 * b2n x.psi2 + 8 * b2n x.psi3 + 16 * b2n x.psi4 + 32 * b2n x.psi5 + 64 * b2n x.psi6 + 128 * b2n x.psi7

/-- Octet 4 (spare bits zero). -/
def val1 (x : PsiBits) : Nat := b2n x.psi8 + 2 * b2n x.psi9 + 4 * b2n x.psi10 + 8 * b2n x.psi11 + 16 * b2n x.psi12 + 32 * b2n x.psi13 + 64 * b2n x.psi14 + 128 * b2n x.psi15

theorem val_lt (x : PsiBits) : x.val0 < 256 ∧ x.val1 < 256 := by
  have := b2n_le x.psi1
  have := b2n_le x.psi2
  have := b2n_le x.psi3
  have := b2n_le x.psi4
  have := b2n_le x.psi5
  have := b2n_le x.psi6
  have := b2n_le x.psi7
  have := b2n_le x.psi8
  have := b2n_le x.psi9
  have := b2n_le x.psi10
  have := b2n_le x.psi11
  have := b2n_le x.psi12
  have := b2n_le x.psi13
  have := b2n_le x.psi14
  have := b2n_le x.psi15
  simp only [val0, val1]
  omega

/-- The value of the octets (spare bits are ignored). -/
def ofOctets (o0 o1 : UInt8) : PsiBits where
  psi1 := bit o0 2
  psi2 := bit o0 3
  psi3 := bit o0 4
  psi4 := bit o0 5
  psi5 := bit o0 6
  psi6 := bit o0 7
  psi7 := bit o0 8
  psi8 := bit o1 1
  psi9 := bit o1 2
  psi10 := bit o1 3
  psi11 := bit o1 4
  psi12 := bit o1 5
  psi13 := bit o1 6
  psi14 := bit o1 7
  psi15 := bit o1 8

theorem ofOctets_val (x : PsiBits) :
    ofOctets (octet x.val0) (octet x.val1) = x := by
  obtain ⟨psi1, psi2, psi3, psi4, psi5, psi6, psi7, psi8, psi9, psi10, psi11, psi12, psi13, psi14, psi15⟩ := x
  have hv := val_lt ⟨psi1, psi2, psi3, psi4, psi5, psi6, psi7, psi8, psi9, psi10, psi11, psi12, psi13, psi14, psi15⟩
  simp only [val0, val1] at hv ⊢
  have := b2n_le psi1
  have := b2n_le psi2
  have := b2n_le psi3
  have := b2n_le psi4
  have := b2n_le psi5
  have := b2n_le psi6
  have := b2n_le psi7
  have := b2n_le psi8
  have := b2n_le psi9
  have := b2n_le psi10
  have := b2n_le psi11
  have := b2n_le psi12
  have := b2n_le psi13
  have := b2n_le psi14
  have := b2n_le psi15
  simp only [ofOctets, PsiBits.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (apply bit_of_field; rw [field_octet (by omega)]; simp <;> omega)
    | (apply Fin.ext; dsimp only; rw [field_octet (by omega)]; simp <;> omega)

end PsiBits

/-- Value part of the Allowed PDU session status IE: two octets of PSI bits and zero to 30
spare octets (IE length 4 to 34 octets). -/
structure AllowedPduSessionStatus where
  psi : PsiBits
  spareOctets : Nat
  deriving Repr, DecidableEq

namespace AllowedPduSessionStatus

def wf (a : AllowedPduSessionStatus) : Prop := a.spareOctets ≤ 30

/-- "PSI(0): Bit 1 octet 3 is spare and shall be coded as zero." "All bits in octet 5 to 34 are
spare and shall be coded as zero, if the respective octet is included." -/
@[req "REQ-24501-9.11.3.13-002" "REQ-24501-9.11.3.13-004"]
def encode (a : AllowedPduSessionStatus) : Bytes :=
  octet a.psi.val0 :: octet a.psi.val1 :: List.replicate a.spareOctets 0

def decode : Bytes → Option AllowedPduSessionStatus
  | a :: b :: rest =>
    if rest.length ≤ 30 then some ⟨PsiBits.ofOctets a b, rest.length⟩ else none
  | _ => none

theorem decode_encode (a : AllowedPduSessionStatus) (h : a.wf) : decode a.encode = some a := by
  obtain ⟨psi, n⟩ := a
  simp only [wf] at h
  simp [encode, decode, PsiBits.ofOctets_val, h]

def noPduSession : AllowedPduSessionStatus :=
  ⟨⟨false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false⟩, 0⟩

/-- The IE for the PDU sessions whose user-plane resources can be re-established over 3GPP
access, given by their PDU session identities. -/
def ofResumable (resumable : List Nat) : AllowedPduSessionStatus :=
  let b := fun i => resumable.contains i
  ⟨⟨b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, b 9, b 10, b 11, b 12, b 13, b 14, b 15⟩, 0⟩

/-- "If there is no PDU session for which the user-plane resources can be re-established over
3GPP access, all bits in PSI(1) - PSI(15) shall be coded as zero." -/
@[req "REQ-24501-9.11.3.13-003"]
theorem ofResumable_nil : (ofResumable []).encode = [0, 0] := by rfl

end AllowedPduSessionStatus

-- PSI(1) and PSI(5) allowed: octet 3 = 0010 0100, octet 4 = 0.
#guard (AllowedPduSessionStatus.encode
  ⟨{ (AllowedPduSessionStatus.noPduSession).psi with psi1 := true, psi5 := true }, 0⟩) = [0x22, 0x00]
#guard AllowedPduSessionStatus.noPduSession.encode = [0, 0]
#guard (AllowedPduSessionStatus.ofResumable [1, 5]).encode = [0x22, 0x00]
#guard (AllowedPduSessionStatus.decode [0x00, 0x80, 0, 0]).map (fun a => (a.psi.psi15, a.spareOctets)) =
  some (true, 2)
#guard AllowedPduSessionStatus.decode [1] = none

/-! ## Control plane service type (9.11.3.18D), half octet -/

inductive ControlPlaneServiceType where
  | mobileOriginating | mobileTerminating | emergencyServices | emergencyServicesFallback
  deriving Repr, DecidableEq

namespace ControlPlaneServiceType

def toBits : ControlPlaneServiceType → Fin 8
  | mobileOriginating => 0 | mobileTerminating => 1 | emergencyServices => 2
  | emergencyServicesFallback => 3

/-- "unused; shall be interpreted as "mobile originating request", if received by the network." -/
@[req "REQ-24501-9.11.3.18D-001"]
def ofBits : Fin 8 → ControlPlaneServiceType
  | 1 => mobileTerminating | 2 => emergencyServices | 3 => emergencyServicesFallback
  | _ => mobileOriginating

/-- Bit 4 is spare. -/
def encode (t : ControlPlaneServiceType) : Fin 16 := ⟨t.toBits.val, by have := t.toBits.isLt; omega⟩

def decode (n : Fin 16) : ControlPlaneServiceType := ofBits ⟨n.val % 8, by omega⟩

theorem decode_encode (t : ControlPlaneServiceType) : decode t.encode = t := by cases t <;> rfl

end ControlPlaneServiceType

example : ControlPlaneServiceType.encode .emergencyServices = 2 := rfl
example : ControlPlaneServiceType.decode 7 = .mobileOriginating := rfl

/-! ## EPS NAS message container (9.11.3.24) -/

/-- An EPS NAS message of TS 24.301, opaque (type 6 IE: at most 65535 octets). -/
structure EpsNasMessageContainer where
  message : Bytes
  deriving Repr, DecidableEq

namespace EpsNasMessageContainer

def wf (c : EpsNasMessageContainer) : Prop := c.message.length < 65536

def encode (c : EpsNasMessageContainer) : Bytes := c.message

def decode (bs : Bytes) : Option EpsNasMessageContainer :=
  if bs.length < 65536 then some ⟨bs⟩ else none

theorem decode_encode (c : EpsNasMessageContainer) (h : c.wf) : decode c.encode = some c := by
  unfold wf at h
  simp [decode, encode, h]

end EpsNasMessageContainer

#guard (EpsNasMessageContainer.decode [0x07, 0x41]) = some ⟨[0x07, 0x41]⟩

/-! ## LADN indication (9.11.3.29) -/

/-- Reads at most `n` length-and-value fields; the remaining octets are ignored. -/
def decodeLvList : Nat → Bytes → Option (List Bytes)
  | 0, _ => some []
  | _ + 1, [] => some []
  | n + 1, bs =>
    match takeLv bs with
    | some (v, r) => (decodeLvList n r).map (v :: ·)
    | none => none

theorem decodeLvList_encode (vs : List Bytes) (hv : ∀ v ∈ vs, v.length < 256) :
    ∀ n, vs.length ≤ n → decodeLvList n (vs.flatMap lv) = some vs := by
  induction vs with
  | nil => intro n _; cases n <;> simp [decodeLvList]
  | cons v vs ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have h1 : v.length < 256 := hv v (by simp)
    have h2 : ∀ w ∈ vs, w.length < 256 := fun w hw => hv w (by simp [hw])
    have hne : lv v ++ vs.flatMap lv ≠ [] := by simp [lv]
    simp only [List.flatMap_cons]
    cases hh : lv v ++ vs.flatMap lv with
    | nil => exact absurd hh hne
    | cons a b =>
      rw [← hh, decodeLvList]
      · simp [takeLv_lv h1, ih h2 m (by simp at hn; omega)]
      · exact hne

/-- The LADN indication: zero to eight LADN DNN values, each coded as the length and value part
of a DNN IE. -/
structure LadnIndication where
  dnns : List Bytes
  deriving Repr, DecidableEq

namespace LadnIndication

/-- At most eight DNN values, each fitting a length octet; the IE is at most 811 octets. -/
def wf (l : LadnIndication) : Prop :=
  l.dnns.length ≤ 8 ∧ (∀ d ∈ l.dnns, d.length < 256) ∧ (l.dnns.flatMap lv).length ≤ 808

def encode (l : LadnIndication) : Bytes := l.dnns.flatMap lv

/-- "If the LADN indication information element conveys more than 8 LADN DNN values in this
information element, the network shall consider the first 8 LADN DNN values and ignore the
remaining octets of the information element." -/
@[req "REQ-24501-9.11.3.29-001"]
def decode (bs : Bytes) : Option LadnIndication := (decodeLvList 8 bs).map (⟨·⟩)

theorem decode_encode (l : LadnIndication) (h : l.wf) : decode l.encode = some l := by
  obtain ⟨h1, h2, -⟩ := h
  simp [decode, encode, decodeLvList_encode l.dnns h2 8 h1]

end LadnIndication

-- Two DNNs "a.b" and "c": 03 'a' '.' 'b', 01 'c'.
#guard (LadnIndication.encode ⟨[[0x61, 0x2E, 0x62], [0x63]]⟩) = [3, 0x61, 0x2E, 0x62, 1, 0x63]
-- Nine values are present: the first eight are considered.
#guard ((LadnIndication.decode ((List.replicate 9 [1, 0x61]).flatten)).map (·.dnns.length)) = some 8
#guard (LadnIndication.decode [5, 1]) = none
#guard (LadnIndication.decode []) = some ⟨[]⟩

/-! ## LADN information (9.11.3.30) -/

/-- One LADN: the DNN value and the 5GS tracking area identity list of its service area. -/
structure Ladn where
  dnn : Bytes
  serviceArea : TaiList
  deriving Repr, DecidableEq

namespace Ladn

def wf (l : Ladn) : Prop := l.dnn.length < 256 ∧ l.serviceArea.wfLv

/-- Length of DNN value, DNN value, then the TAI list as the length and value part of the
5GS tracking area identity list IE. -/
def encode (l : Ladn) : Bytes := lv l.dnn ++ l.serviceArea.encodeLv

def decodePrefix (bs : Bytes) : Option (Ladn × Bytes) :=
  match takeLv bs with
  | none => none
  | some (d, r) =>
    match takeLv r with
    | none => none
    | some (t, r') => (TaiList.decode t).map fun tl => (⟨d, tl⟩, r')

theorem decodePrefix_encode (l : Ladn) (h : l.wf) (r : Bytes) :
    decodePrefix (l.encode ++ r) = some (l, r) := by
  obtain ⟨d, tl⟩ := l
  obtain ⟨h1, h2⟩ := h
  simp [encode, TaiList.encodeLv, decodePrefix, takeLv_lv h1, takeLv_lv h2.2.2,
    TaiList.decode_encode_of_forall tl h2.1 h2.2.1]

end Ladn

def decodeLadns : Nat → Bytes → Option (List Ladn)
  | 0, _ => some []
  | _ + 1, [] => some []
  | n + 1, bs =>
    match Ladn.decodePrefix bs with
    | some (l, r) => (decodeLadns n r).map (l :: ·)
    | none => none

/-- The LADN information: zero to eight LADNs. -/
structure LadnInformation where
  ladns : List Ladn
  deriving Repr, DecidableEq

namespace LadnInformation

def wf (l : LadnInformation) : Prop := l.ladns.length ≤ 8 ∧ ∀ x ∈ l.ladns, x.wf

def encode (l : LadnInformation) : Bytes := l.ladns.flatMap Ladn.encode

/-- "The UE shall store the complete list as received. If more than 8 LADNs are included in
this information element, the UE shall store the first 8 LADNs and ignore the remaining
octets of the information element." -/
@[req "REQ-24501-9.11.3.30-001" "REQ-24501-9.11.3.30-002"]
def decode (bs : Bytes) : Option LadnInformation := (decodeLadns 8 bs).map (⟨·⟩)

theorem decodeLadns_encode (ls : List Ladn) (hw : ∀ x ∈ ls, x.wf) :
    ∀ n, ls.length ≤ n → decodeLadns n (ls.flatMap Ladn.encode) = some ls := by
  induction ls with
  | nil => intro n _; cases n <;> simp [decodeLadns]
  | cons l ls ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have h1 : l.wf := hw l (by simp)
    have h2 : ∀ x ∈ ls, x.wf := fun x hx => hw x (by simp [hx])
    have hne : l.encode ++ ls.flatMap Ladn.encode ≠ [] := by simp [Ladn.encode, lv]
    simp only [List.flatMap_cons]
    cases hh : l.encode ++ ls.flatMap Ladn.encode with
    | nil => exact absurd hh hne
    | cons a b =>
      rw [← hh, decodeLadns, Ladn.decodePrefix_encode l h1]
      · simp [ih h2 m (by simp at hn; omega)]
      · exact hne

theorem decode_encode (l : LadnInformation) (h : l.wf) : decode l.encode = some l := by
  obtain ⟨h1, h2⟩ := h
  simp [decode, encode, decodeLadns_encode l.ladns h2 8 h1]

end LadnInformation

-- One LADN, DNN "a", service area: one partial list (type 01, 1 element) of PLMN 001/01, TAC 5.
#guard (LadnInformation.encode ⟨[⟨[0x61], ⟨[.consecutive ⟨0, 0, 1, 0, 1, 15⟩ 5 1]⟩⟩]⟩) =
  [1, 0x61, 7, 0x20, 0x00, 0xF1, 0x10, 0, 0, 5]
#guard (LadnInformation.decode [1, 0x61, 7, 0x20, 0x00, 0xF1, 0x10, 0, 0, 5]).map
  (·.ladns.length) = some 1
example : (LadnInformation.mk [⟨[0x61], ⟨[.consecutive ⟨0, 0, 1, 0, 1, 15⟩ 5 1]⟩⟩]).wf := by
  refine ⟨by decide, ?_⟩
  intro x hx
  simp at hx
  subst hx
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro p hp
  simp at hp
  subst hp
  decide


end FiveGLean.TS24501.IE.Mm1
