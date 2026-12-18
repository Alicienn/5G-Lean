/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.Mm1A

/-!
# TS 24.501 clause 9.11.3 (part G): IEs defined by reference to TS 24.008 and TS 24.301

* 9.11.3.14 Authentication failure parameter, 9.11.3.15 Authentication parameter AUTN,
  9.11.3.16 Authentication parameter RAND, 9.11.3.17 Authentication response parameter,
  9.11.3.19 Daylight saving time, 9.11.3.23A EPS bearer context status,
  9.11.3.25 EPS NAS security algorithms, 9.11.3.26 Extended emergency number list,
  9.11.3.26A Extended DRX parameters, 9.11.3.28 IMEISV request (and 9.11.3.23 Emergency
  number list).

These clauses only refer to TS 24.008 or TS 24.301, whose text is not part of `raw/`. They are
typed from the layouts of those specifications (recalled, not checked against the raw text in
this repository) and carry no requirement IDs.
-/

namespace FiveGLean.TS24501.IE.Mm1

open FiveGLean.Core FiveGLean.Core.Bytes

/-- Value part of the Daylight saving time IE (octet 3, layout of TS 24.008 clause 10.5.3.12). -/
structure DaylightSavingTime where
  /-- Adjustment for daylight saving time (bits 2-1): 0 no adjustment, 1 +1 hour, 2 +2 hours, 3 reserved -/
  adjustment : Fin 4
  deriving Repr, DecidableEq

namespace DaylightSavingTime

/-- Octet 3 (spare bits zero). -/
def val0 (x : DaylightSavingTime) : Nat := x.adjustment.val

theorem val_lt (x : DaylightSavingTime) : x.val0 < 256 := by
  have := x.adjustment.isLt
  simp only [val0]
  omega

/-- The value of the octet (spare bits are ignored). -/
def ofOctets (o0 : UInt8) : DaylightSavingTime where
  adjustment := ⟨field o0 1 2, by simpa using field_lt o0 1 2⟩

theorem ofOctets_val (x : DaylightSavingTime) :
    ofOctets (octet x.val0) = x := by
  obtain ⟨adjustment⟩ := x
  have hv := val_lt ⟨adjustment⟩
  simp only [val0] at hv ⊢
  have := adjustment.isLt
  simp only [ofOctets, DaylightSavingTime.mk.injEq]
  all_goals first
    | (apply bit_of_field; rw [field_octet (by omega)]; simp <;> omega)
    | (apply Fin.ext; dsimp only; rw [field_octet (by omega)]; simp <;> omega)

end DaylightSavingTime

namespace DaylightSavingTime

/-- Bits 8 to 3 are spare. -/
def encode (x : DaylightSavingTime) : Bytes := [octet x.val0]

def decode : Bytes → Option DaylightSavingTime
  | [o] => some (ofOctets o)
  | _ => none

theorem decode_encode (x : DaylightSavingTime) : decode x.encode = some x := by
  simp [encode, decode, ofOctets_val]

end DaylightSavingTime

#guard DaylightSavingTime.encode ⟨1⟩ = [1]

/-- Value part of the EPS bearer context status IE (octets 3 and 4; layout of TS 24.301 clause 9.9.2.1: EBI(0) to EBI(4) are spare). -/
structure EpsBearerContextStatus where
  /-- EBI(5) (octet 3, bit 6) -/
  ebi5 : Bool
  /-- EBI(6) (octet 3, bit 7) -/
  ebi6 : Bool
  /-- EBI(7) (octet 3, bit 8) -/
  ebi7 : Bool
  /-- EBI(8) (octet 4, bit 1) -/
  ebi8 : Bool
  /-- EBI(9) (octet 4, bit 2) -/
  ebi9 : Bool
  /-- EBI(10) (octet 4, bit 3) -/
  ebi10 : Bool
  /-- EBI(11) (octet 4, bit 4) -/
  ebi11 : Bool
  /-- EBI(12) (octet 4, bit 5) -/
  ebi12 : Bool
  /-- EBI(13) (octet 4, bit 6) -/
  ebi13 : Bool
  /-- EBI(14) (octet 4, bit 7) -/
  ebi14 : Bool
  /-- EBI(15) (octet 4, bit 8) -/
  ebi15 : Bool
  deriving Repr, DecidableEq

namespace EpsBearerContextStatus

/-- Octet 3 (spare bits zero). -/
def val0 (x : EpsBearerContextStatus) : Nat := 32 * b2n x.ebi5 + 64 * b2n x.ebi6 + 128 * b2n x.ebi7

/-- Octet 4 (spare bits zero). -/
def val1 (x : EpsBearerContextStatus) : Nat := b2n x.ebi8 + 2 * b2n x.ebi9 + 4 * b2n x.ebi10 + 8 * b2n x.ebi11 + 16 * b2n x.ebi12 + 32 * b2n x.ebi13 + 64 * b2n x.ebi14 + 128 * b2n x.ebi15

theorem val_lt (x : EpsBearerContextStatus) : x.val0 < 256 ∧ x.val1 < 256 := by
  have := b2n_le x.ebi5
  have := b2n_le x.ebi6
  have := b2n_le x.ebi7
  have := b2n_le x.ebi8
  have := b2n_le x.ebi9
  have := b2n_le x.ebi10
  have := b2n_le x.ebi11
  have := b2n_le x.ebi12
  have := b2n_le x.ebi13
  have := b2n_le x.ebi14
  have := b2n_le x.ebi15
  simp only [val0, val1]
  omega

/-- The value of the octets (spare bits are ignored). -/
def ofOctets (o0 o1 : UInt8) : EpsBearerContextStatus where
  ebi5 := bit o0 6
  ebi6 := bit o0 7
  ebi7 := bit o0 8
  ebi8 := bit o1 1
  ebi9 := bit o1 2
  ebi10 := bit o1 3
  ebi11 := bit o1 4
  ebi12 := bit o1 5
  ebi13 := bit o1 6
  ebi14 := bit o1 7
  ebi15 := bit o1 8

theorem ofOctets_val (x : EpsBearerContextStatus) :
    ofOctets (octet x.val0) (octet x.val1) = x := by
  obtain ⟨ebi5, ebi6, ebi7, ebi8, ebi9, ebi10, ebi11, ebi12, ebi13, ebi14, ebi15⟩ := x
  have hv := val_lt ⟨ebi5, ebi6, ebi7, ebi8, ebi9, ebi10, ebi11, ebi12, ebi13, ebi14, ebi15⟩
  simp only [val0, val1] at hv ⊢
  have := b2n_le ebi5
  have := b2n_le ebi6
  have := b2n_le ebi7
  have := b2n_le ebi8
  have := b2n_le ebi9
  have := b2n_le ebi10
  have := b2n_le ebi11
  have := b2n_le ebi12
  have := b2n_le ebi13
  have := b2n_le ebi14
  have := b2n_le ebi15
  simp only [ofOctets, EpsBearerContextStatus.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (apply bit_of_field; rw [field_octet (by omega)]; simp <;> omega)
    | (apply Fin.ext; dsimp only; rw [field_octet (by omega)]; simp <;> omega)

end EpsBearerContextStatus

namespace EpsBearerContextStatus

def encode (x : EpsBearerContextStatus) : Bytes := [octet x.val0, octet x.val1]

def decode : Bytes → Option EpsBearerContextStatus
  | [a, b] => some (ofOctets a b)
  | _ => none

theorem decode_encode (x : EpsBearerContextStatus) : decode x.encode = some x := by
  simp [encode, decode, ofOctets_val]

end EpsBearerContextStatus

-- EBI(5) active: octet 3 bit 6.
#guard EpsBearerContextStatus.decode [0x20, 0x00] =
  some (EpsBearerContextStatus.ofOctets 0x20 0x00)
#guard ((EpsBearerContextStatus.decode [0x20, 0x00]).map (·.ebi5)) = some true

/-- Value part of the EPS NAS security algorithms IE (octet 3; layout of TS 24.301 clause 9.9.3.23). -/
structure EpsNasSecurityAlgorithms where
  /-- Type of integrity protection algorithm (bits 3-1, EIA0 to EIA7) -/
  integrity : Fin 8
  /-- Type of ciphering algorithm (bits 7-5, EEA0 to EEA7) -/
  ciphering : Fin 8
  deriving Repr, DecidableEq

namespace EpsNasSecurityAlgorithms

/-- Octet 3 (spare bits zero). -/
def val0 (x : EpsNasSecurityAlgorithms) : Nat := x.integrity.val + 16 * x.ciphering.val

theorem val_lt (x : EpsNasSecurityAlgorithms) : x.val0 < 256 := by
  have := x.integrity.isLt
  have := x.ciphering.isLt
  simp only [val0]
  omega

/-- The value of the octet (spare bits are ignored). -/
def ofOctets (o0 : UInt8) : EpsNasSecurityAlgorithms where
  integrity := ⟨field o0 1 3, by simpa using field_lt o0 1 3⟩
  ciphering := ⟨field o0 5 3, by simpa using field_lt o0 5 3⟩

theorem ofOctets_val (x : EpsNasSecurityAlgorithms) :
    ofOctets (octet x.val0) = x := by
  obtain ⟨integrity, ciphering⟩ := x
  have hv := val_lt ⟨integrity, ciphering⟩
  simp only [val0] at hv ⊢
  have := integrity.isLt
  have := ciphering.isLt
  simp only [ofOctets, EpsNasSecurityAlgorithms.mk.injEq]
  refine ⟨?_, ?_⟩
  all_goals first
    | (apply bit_of_field; rw [field_octet (by omega)]; simp <;> omega)
    | (apply Fin.ext; dsimp only; rw [field_octet (by omega)]; simp <;> omega)

end EpsNasSecurityAlgorithms

namespace EpsNasSecurityAlgorithms

def encode (x : EpsNasSecurityAlgorithms) : Bytes := [octet x.val0]

def decode : Bytes → Option EpsNasSecurityAlgorithms
  | [o] => some (ofOctets o)
  | _ => none

theorem decode_encode (x : EpsNasSecurityAlgorithms) : decode x.encode = some x := by
  simp [encode, decode, ofOctets_val]

end EpsNasSecurityAlgorithms

-- EEA2 and EIA2: 0010 0010.
#guard EpsNasSecurityAlgorithms.encode ⟨2, 2⟩ = [0x22]

/-- Value part of the Extended DRX parameters IE (octet 3; layout of TS 24.008 clause 10.5.5.32). -/
structure ExtendedDrxParameters where
  /-- eDRX value (bits 4-1) -/
  edrxValue : Fin 16
  /-- Paging Time Window (bits 8-5) -/
  pagingTimeWindow : Fin 16
  deriving Repr, DecidableEq

namespace ExtendedDrxParameters

/-- Octet 3 (spare bits zero). -/
def val0 (x : ExtendedDrxParameters) : Nat := x.edrxValue.val + 16 * x.pagingTimeWindow.val

theorem val_lt (x : ExtendedDrxParameters) : x.val0 < 256 := by
  have := x.edrxValue.isLt
  have := x.pagingTimeWindow.isLt
  simp only [val0]
  omega

/-- The value of the octet (spare bits are ignored). -/
def ofOctets (o0 : UInt8) : ExtendedDrxParameters where
  edrxValue := ⟨field o0 1 4, by simpa using field_lt o0 1 4⟩
  pagingTimeWindow := ⟨field o0 5 4, by simpa using field_lt o0 5 4⟩

theorem ofOctets_val (x : ExtendedDrxParameters) :
    ofOctets (octet x.val0) = x := by
  obtain ⟨edrxValue, pagingTimeWindow⟩ := x
  have hv := val_lt ⟨edrxValue, pagingTimeWindow⟩
  simp only [val0] at hv ⊢
  have := edrxValue.isLt
  have := pagingTimeWindow.isLt
  simp only [ofOctets, ExtendedDrxParameters.mk.injEq]
  refine ⟨?_, ?_⟩
  all_goals first
    | (apply bit_of_field; rw [field_octet (by omega)]; simp <;> omega)
    | (apply Fin.ext; dsimp only; rw [field_octet (by omega)]; simp <;> omega)

end ExtendedDrxParameters

namespace ExtendedDrxParameters

def encode (x : ExtendedDrxParameters) : Bytes := [octet x.val0]

def decode : Bytes → Option ExtendedDrxParameters
  | [o] => some (ofOctets o)
  | _ => none

theorem decode_encode (x : ExtendedDrxParameters) : decode x.encode = some x := by
  simp [encode, decode, ofOctets_val]

end ExtendedDrxParameters

#guard ExtendedDrxParameters.encode ⟨5, 3⟩ = [0x35]


/-! ## IEs defined by reference to TS 24.008 and TS 24.301

The raw text of those specifications is not part of `raw/`. The layouts below are the ones of the
referenced clauses (recalled, not checked against the raw text in this repository; see the
report of this module). -/

/-- Authentication failure parameter (9.11.3.14, TS 24.008 clause 10.5.3.2.2): AUTS, 14 octets. -/
structure AuthenticationFailureParameter where
  auts : Bytes
  deriving Repr, DecidableEq

namespace AuthenticationFailureParameter
def wf (a : AuthenticationFailureParameter) : Prop := a.auts.length = 14
def encode (a : AuthenticationFailureParameter) : Bytes := a.auts
def decode (bs : Bytes) : Option AuthenticationFailureParameter :=
  if bs.length = 14 then some ⟨bs⟩ else none
theorem decode_encode (a : AuthenticationFailureParameter) (h : a.wf) :
    decode a.encode = some a := by
  unfold wf at h; simp [decode, encode, h]
end AuthenticationFailureParameter

#guard (AuthenticationFailureParameter.decode (List.replicate 14 0xAB)).isSome
#guard (AuthenticationFailureParameter.decode (List.replicate 13 0xAB)).isNone

/-- Authentication parameter AUTN (9.11.3.15, TS 24.008 clause 10.5.3.1.1): 16 octets. -/
structure AuthenticationParameterAutn where
  autn : Bytes
  deriving Repr, DecidableEq

namespace AuthenticationParameterAutn
def wf (a : AuthenticationParameterAutn) : Prop := a.autn.length = 16
def encode (a : AuthenticationParameterAutn) : Bytes := a.autn
def decode (bs : Bytes) : Option AuthenticationParameterAutn :=
  if bs.length = 16 then some ⟨bs⟩ else none
theorem decode_encode (a : AuthenticationParameterAutn) (h : a.wf) :
    decode a.encode = some a := by
  unfold wf at h; simp [decode, encode, h]
end AuthenticationParameterAutn

#guard (AuthenticationParameterAutn.decode (List.replicate 16 0)).isSome

/-- Authentication parameter RAND (9.11.3.16, TS 24.008 clause 10.5.3.1): 16 octets. -/
structure AuthenticationParameterRand where
  rand : Bytes
  deriving Repr, DecidableEq

namespace AuthenticationParameterRand
def wf (a : AuthenticationParameterRand) : Prop := a.rand.length = 16
def encode (a : AuthenticationParameterRand) : Bytes := a.rand
def decode (bs : Bytes) : Option AuthenticationParameterRand :=
  if bs.length = 16 then some ⟨bs⟩ else none
theorem decode_encode (a : AuthenticationParameterRand) (h : a.wf) :
    decode a.encode = some a := by
  unfold wf at h; simp [decode, encode, h]
end AuthenticationParameterRand

#guard (AuthenticationParameterRand.decode (List.replicate 16 1)) = some ⟨List.replicate 16 1⟩

/-- Authentication response parameter (9.11.3.17, TS 24.301 clause 9.9.3.4): the response, 4 to
16 octets. -/
structure AuthenticationResponseParameter where
  res : Bytes
  deriving Repr, DecidableEq

namespace AuthenticationResponseParameter
def wf (a : AuthenticationResponseParameter) : Prop := 4 ≤ a.res.length ∧ a.res.length ≤ 16
def encode (a : AuthenticationResponseParameter) : Bytes := a.res
def decode (bs : Bytes) : Option AuthenticationResponseParameter :=
  if 4 ≤ bs.length ∧ bs.length ≤ 16 then some ⟨bs⟩ else none
theorem decode_encode (a : AuthenticationResponseParameter) (h : a.wf) :
    decode a.encode = some a := by
  unfold wf at h; simp [decode, encode, h.1, h.2]
end AuthenticationResponseParameter

/-- IMEISV request (9.11.3.28, TS 24.008 clause 10.5.5.10), half octet: bit 4 spare, bits 3 to 1
the request value; 001 means "IMEISV requested", all other values "IMEISV not requested". -/
structure ImeisvRequest where
  requested : Bool
  deriving Repr, DecidableEq

namespace ImeisvRequest

def encode (x : ImeisvRequest) : Fin 16 := if x.requested then 1 else 0

def decode (n : Fin 16) : ImeisvRequest := ⟨n.val % 8 = 1⟩

theorem decode_encode (x : ImeisvRequest) : decode x.encode = x := by
  obtain ⟨b⟩ := x
  cases b <;> rfl

end ImeisvRequest

example : ImeisvRequest.encode ⟨true⟩ = 1 := rfl
example : ImeisvRequest.decode 3 = ⟨false⟩ := rfl

#guard (AuthenticationResponseParameter.decode [1, 2, 3, 4]).isSome
#guard (AuthenticationResponseParameter.decode [1, 2, 3]).isNone

/-- Extended emergency number list (9.11.3.26, TS 24.301 clause 9.9.3.37A), octets 3 to n,
kept opaque (the figure is not part of the raw text in this repository). -/
structure ExtendedEmergencyNumberList where
  octets : Bytes
  deriving Repr, DecidableEq

namespace ExtendedEmergencyNumberList
def encode (l : ExtendedEmergencyNumberList) : Bytes := l.octets
def decode (bs : Bytes) : Option ExtendedEmergencyNumberList := some ⟨bs⟩
theorem decode_encode (l : ExtendedEmergencyNumberList) : decode l.encode = some l := rfl
end ExtendedEmergencyNumberList

/-- Emergency number list (9.11.3.23, TS 24.008 clause 10.5.3.13): entries of a service
category (5 bits) and the digits of the number. Each entry is coded as a length octet, an octet
with the service category in bits 5 to 1 (bits 8 to 6 spare) and the digits in BCD. -/
structure EmergencyNumber where
  serviceCategory : Fin 32
  digits : List (Fin 10)
  deriving Repr, DecidableEq

namespace EmergencyNumber

def decCat (o : UInt8) : Fin 32 := ⟨field o 1 5, by simpa using field_lt o 1 5⟩

def wf (e : EmergencyNumber) : Prop := 1 + (bcdEncode e.digits).length < 256

def encode (e : EmergencyNumber) : Bytes :=
  octet (1 + (bcdEncode e.digits).length) :: octet e.serviceCategory.val :: bcdEncode e.digits

def decodePrefix : Bytes → Option (EmergencyNumber × Bytes)
  | l :: o :: r =>
    if 1 ≤ l.toNat then
      match takeN (l.toNat - 1) r with
      | some (ds, r') =>
        (bcdDecode ds).map fun d => (⟨decCat o, d⟩, r')
      | none => none
    else none
  | _ => none

theorem decodePrefix_encode (e : EmergencyNumber) (h : e.wf) (r : Bytes) :
    decodePrefix (e.encode ++ r) = some (e, r) := by
  obtain ⟨c, ds⟩ := e
  have hc := c.isLt
  have hb : 1 + (bcdEncode ds).length < 256 := h
  have hf : decCat (octet c.val) = c := by
    apply Fin.ext
    simp only [decCat]
    rw [field_octet (by omega)]; simp <;> omega
  have hl : (octet (1 + (bcdEncode ds).length)).toNat - 1 = (bcdEncode ds).length := by
    rw [toNat_octet hb]; omega
  have hpos : 1 ≤ (octet (1 + (bcdEncode ds).length)).toNat := by rw [toNat_octet hb]; omega
  simp only [encode, decodePrefix, List.cons_append, hpos, ite_true, hl]
  rw [takeN_append rfl, hf]
  simp [bcdDecode_bcdEncode]

end EmergencyNumber

/-- The emergency number list: a sequence of entries. -/
structure EmergencyNumberList where
  entries : List EmergencyNumber
  deriving Repr, DecidableEq

namespace EmergencyNumberList

def wf (l : EmergencyNumberList) : Prop := ∀ e ∈ l.entries, e.wf

def encode (l : EmergencyNumberList) : Bytes := l.entries.flatMap EmergencyNumber.encode

def decodeEntries : Nat → Bytes → Option (List EmergencyNumber)
  | _, [] => some []
  | 0, _ => none
  | n + 1, bs =>
    match EmergencyNumber.decodePrefix bs with
    | some (e, r) => (decodeEntries n r).map (e :: ·)
    | none => none

def decode (bs : Bytes) : Option EmergencyNumberList := (decodeEntries bs.length bs).map (⟨·⟩)

theorem decodeEntries_encode (es : List EmergencyNumber) (hw : ∀ e ∈ es, e.wf) :
    ∀ n, es.length ≤ n → decodeEntries n (es.flatMap EmergencyNumber.encode) = some es := by
  induction es with
  | nil => intro n _; simp [decodeEntries]
  | cons e es ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have h1 : e.wf := hw e (by simp)
    have h2 : ∀ x ∈ es, x.wf := fun x hx => hw x (by simp [hx])
    have hne : e.encode ++ es.flatMap EmergencyNumber.encode ≠ [] := by
      simp [EmergencyNumber.encode]
    simp only [List.flatMap_cons]
    cases hh : e.encode ++ es.flatMap EmergencyNumber.encode with
    | nil => exact absurd hh hne
    | cons a b =>
      rw [← hh, decodeEntries, EmergencyNumber.decodePrefix_encode e h1]
      · simp [ih h2 m (by simp at hn; omega)]
      · exact hne

theorem length_le_encode (es : List EmergencyNumber) :
    es.length ≤ (es.flatMap EmergencyNumber.encode).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have : 0 < e.encode.length := by simp [EmergencyNumber.encode]
    omega

theorem decode_encode (l : EmergencyNumberList) (h : l.wf) : decode l.encode = some l := by
  simp only [decode, encode]
  rw [decodeEntries_encode l.entries h _ (length_le_encode l.entries)]
  rfl

end EmergencyNumberList

-- Number "112" with service category "police" (bit 1), digits 1,1,2 in BCD:
-- length 3, category 01, digits 11 F2.
#guard EmergencyNumberList.encode ⟨[⟨1, [1, 1, 2]⟩]⟩ = [3, 0x01, 0x11, 0xF2]
#guard (EmergencyNumberList.decode [3, 0x01, 0x11, 0xF2]) = some ⟨[⟨1, [1, 1, 2]⟩]⟩


end FiveGLean.TS24501.IE.Mm1
