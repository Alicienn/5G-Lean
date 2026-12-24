/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.Mm1A

/-!
# TS 24.501 clause 9.11.3 (part B): 5GS mobile identity

* 9.11.3.4 5GS mobile identity (value part: octets 4 to the end)

The helpers `Plmn`, `Tac`, `takeN`, `lv` are in `Mm1A`.
-/

namespace FiveGLean.TS24501.IE.Mm1

open FiveGLean.Core FiveGLean.Core.Bytes

/-- SUPI format (octet 4, bits 7 to 5) of a SUCI. -/
inductive SupiFormat where
  | imsi | networkSpecific | gci | gli
  deriving Repr, DecidableEq

namespace SupiFormat

def toBits : SupiFormat → Nat
  | imsi => 0 | networkSpecific => 1 | gci => 2 | gli => 3

/-- "All other values are interpreted as IMSI by this version of the protocol." -/
def ofBits : Nat → SupiFormat
  | 1 => networkSpecific | 2 => gci | 3 => gli | _ => imsi

theorem ofBits_toBits (f : SupiFormat) : ofBits f.toBits = f := by cases f <;> rfl

end SupiFormat

/-- Routing indicator: four half octets, one to four decimal digits followed by `1111`
fillers (octets 8 and 9, digit 1 in bits 4 to 1 of octet 8). -/
structure RoutingIndicator where
  d1 : Fin 16
  d2 : Fin 16
  d3 : Fin 16
  d4 : Fin 16
  deriving Repr, DecidableEq

namespace RoutingIndicator

/-- "Routing Indicator shall consist of 1 to 4 digits ... BCD coding ... the remaining digits
shall be coded as "1111"". -/
@[req "REQ-24501-9.11.3.4-010" "REQ-24501-9.11.3.4-011" "REQ-24501-9.11.3.4-012"]
def wf (r : RoutingIndicator) : Prop :=
  r.d1.val < 10 ∧
  (r.d2.val < 10 ∨ (r.d2.val = 15 ∧ r.d3.val = 15 ∧ r.d4.val = 15)) ∧
  (r.d3.val < 10 ∨ (r.d3.val = 15 ∧ r.d4.val = 15)) ∧
  (r.d4.val < 10 ∨ r.d4.val = 15)

/-- "If no Routing Indicator is configured in the USIM or the ME, the UE shall code bits 1 to 4
of octet 8 of the Routing Indicator as "0000" and the remaining digits as "1111"." -/
@[req "REQ-24501-9.11.3.4-013"]
def ofConfigured : Option RoutingIndicator → RoutingIndicator
  | none => ⟨0, 15, 15, 15⟩
  | some r => r

/-- A routing indicator of one to four digits. -/
def ofDigits : List (Fin 10) → Option RoutingIndicator
  | [a] => some ⟨digitNibble a, 15, 15, 15⟩
  | [a, b] => some ⟨digitNibble a, digitNibble b, 15, 15⟩
  | [a, b, c] => some ⟨digitNibble a, digitNibble b, digitNibble c, 15⟩
  | [a, b, c, d] => some ⟨digitNibble a, digitNibble b, digitNibble c, digitNibble d⟩
  | _ => none

def encode (r : RoutingIndicator) : Bytes := [ofNibbles r.d2 r.d1, ofNibbles r.d4 r.d3]

end RoutingIndicator

/-- Scheme output of a SUCI with SUPI format IMSI: the MSIN in BCD for the null scheme
(protection scheme identifier 0), otherwise hexadecimal digits (opaque octets). -/
inductive SchemeOutput where
  | msin (digits : List (Fin 10))
  | protectedOutput (octets : Bytes)
  deriving Repr, DecidableEq

/-- A 5GS mobile identity (value part). -/
inductive MobileIdentity where
  /-- Type of identity "No identity". -/
  | noIdentity
  /-- SUCI with SUPI format IMSI. `scheme` is the 4-bit protection scheme identifier
  (0 null, 1 ECIES profile A, 2 ECIES profile B, 3 to 11 reserved, 12 to 15 operator-specific). -/
  | suciImsi (plmn : Plmn) (routing : RoutingIndicator) (scheme : Fin 16) (pki : UInt8)
      (output : SchemeOutput)
  /-- SUCI with a network specific identifier, GCI or GLI: a UTF-8 NAI. -/
  | suciNai (format : SupiFormat) (nai : Bytes)
  | guti (plmn : Plmn) (amfRegionId : UInt8) (amfSetId : Fin 1024) (amfPointer : Fin 64)
      (tmsi : Fin (2 ^ 32))
  /-- IMEI: first digit, then the digits of octets 5 and following. -/
  | imei (first : Fin 10) (rest : List (Fin 10))
  | imeisv (first : Fin 10) (rest : List (Fin 10))
  | stmsi (amfSetId : Fin 1024) (amfPointer : Fin 64) (tmsi : Fin (2 ^ 32))
  /-- MAC address (six octets) with the usage restriction indication MAURI. -/
  | macAddress (restricted : Bool) (mac : Bytes)
  | eui64 (eui : Bytes)
  deriving Repr, DecidableEq

namespace MobileIdentity

/-- Well-formedness of the sender side. -/
@[req "REQ-24501-9.11.3.4-015"]
def wf : MobileIdentity → Prop
  | noIdentity => True
  | suciImsi p r s k o =>
      p.wf ∧ r.wf ∧ (s = 0 → k = 0) ∧
      (match o with | .msin _ => s = 0 | .protectedOutput _ => s ≠ 0)
  | suciNai f _ => f ≠ .imsi
  | guti p _ _ _ _ => p.wf
  | imei _ _ => True
  | imeisv _ _ => True
  | stmsi _ _ _ => True
  | macAddress _ m => m.length = 6
  | eui64 e => e.length = 8

/-- 5G-GUTI/5G-S-TMSI payload: AMF Set ID (10 bits), AMF Pointer (6 bits), 5G-TMSI. -/
def setPtr (s : Fin 1024) (p : Fin 64) : Bytes :=
  [octet (s.val / 4), octet (s.val % 4 * 64 + p.val)]

/-- Odd/even indication: `true` for an odd number of identity digits. -/
def oddFlag (rest : List (Fin 10)) : Bool := rest.length % 2 == 0

@[req "REQ-24501-9.11.3.4-004" "REQ-24501-9.11.3.4-006" "REQ-24501-9.11.3.4-014"
  "REQ-24501-9.11.3.4-016" "REQ-24501-9.11.3.4-017"]
def encode : MobileIdentity → Bytes
  | noIdentity => [octet 0]
  | suciImsi p r s k o =>
      octet (0 * 16 + 1) :: (p.encode ++ r.encode ++ [octet s.val, k] ++
        match o with
        | .msin ds => bcdEncode ds
        | .protectedOutput b => b)
  | suciNai f nai => octet (f.toBits * 16 + 1) :: nai
  | guti p rg s ptr t =>
      octet 0xF2 :: (p.encode ++ [rg] ++ setPtr s ptr ++ beEncode 4 t.val)
  | imei d r => octet (d.val * 16 + b2n (oddFlag r) * 8 + 3) :: bcdEncode r
  | imeisv d r => octet (d.val * 16 + b2n (oddFlag r) * 8 + 5) :: bcdEncode r
  | stmsi s ptr t => octet 0xF4 :: (setPtr s ptr ++ beEncode 4 t.val)
  | macAddress m mac => octet (b2n m * 8 + 6) :: mac
  | eui64 e => octet 7 :: e

def decodeImei (isSv : Bool) (o4 : UInt8) (rest : Bytes) : Option MobileIdentity := do
  let d ← nibbleDigit? (hi o4)
  let ds ← bcdDecode rest
  if bit o4 4 = oddFlag ds then
    some (if isSv then imeisv d ds else imei d ds)
  else none

def decodeSuci (o4 : UInt8) (rest : Bytes) : Option MobileIdentity :=
  match SupiFormat.ofBits (field o4 5 3) with
  | .imsi =>
    match rest with
    | a :: b :: c :: r1 :: r2 :: p :: k :: out =>
      let scheme : Fin 16 := lo p
      if scheme = 0 then
        (bcdDecode out).map fun ds =>
          suciImsi (Plmn.ofOctets a b c) ⟨lo r1, hi r1, lo r2, hi r2⟩ scheme k (.msin ds)
      else
        some (suciImsi (Plmn.ofOctets a b c) ⟨lo r1, hi r1, lo r2, hi r2⟩ scheme k
          (.protectedOutput out))
    | _ => none
  | f => some (suciNai f rest)

/-- AMF Set ID from octet "AMF Set ID" and the two high bits of the next octet. -/
def decSet (s1 s2 : UInt8) : Fin 1024 :=
  ⟨(s1.toNat * 4 + field s2 7 2) % 1024, Nat.mod_lt _ (by decide)⟩

def decPtr (s2 : UInt8) : Fin 64 := ⟨field s2 1 6, by simpa using field_lt s2 1 6⟩

def decTmsi (bs : Bytes) : Fin (2 ^ 32) := ⟨beDecode bs % 2 ^ 32, Nat.mod_lt _ (by decide)⟩

def decode : Bytes → Option MobileIdentity
  | [] => none
  | o4 :: rest =>
    match field o4 1 3 with
    | 0 => if rest = [] then some noIdentity else none
    | 1 => decodeSuci o4 rest
    | 2 =>
      match rest with
      | a :: b :: c :: rg :: s1 :: s2 :: tm =>
        if tm.length = 4 then
          some (guti (Plmn.ofOctets a b c) rg (decSet s1 s2) (decPtr s2) (decTmsi tm))
        else none
      | _ => none
    | 3 => decodeImei false o4 rest
    | 4 =>
      match rest with
      | s1 :: s2 :: tm =>
        if tm.length = 4 then some (stmsi (decSet s1 s2) (decPtr s2) (decTmsi tm)) else none
      | _ => none
    | 5 => decodeImei true o4 rest
    | 6 => if rest.length = 6 then some (macAddress (bit o4 4) rest) else none
    | _ => if rest.length = 8 then some (eui64 rest) else none

/-! ### Round trip -/

theorem decode_noIdentity : decode (encode noIdentity) = some noIdentity := by
  simp [encode, decode, field_octet]

theorem decode_imei (d : Fin 10) (r : List (Fin 10)) :
    decode (encode (imei d r)) = some (imei d r) := by
  have hd : d.val < 10 := d.isLt
  have hb := b2n_le (oddFlag r)
  have hv : d.val * 16 + b2n (oddFlag r) * 8 + 3 < 256 := by omega
  have h1 : field (octet (d.val * 16 + b2n (oddFlag r) * 8 + 3)) 1 3 = 3 := by
    rw [field_octet hv]; simp; omega
  have h2 : hi (octet (d.val * 16 + b2n (oddFlag r) * 8 + 3)) = digitNibble d := by
    apply Fin.ext
    rw [hi_eq_field, field_octet hv]; simp [digitNibble]; omega
  have h3 : bit (octet (d.val * 16 + b2n (oddFlag r) * 8 + 3)) 4 = oddFlag r := by
    apply bit_of_field
    rw [field_octet hv]; simp; omega
  simp [encode, decode, decodeImei, h1, h2, h3, bcdDecode_bcdEncode]

theorem decSet_setPtr (s : Fin 1024) (p : Fin 64) :
    decSet (octet (s.val / 4)) (octet (s.val % 4 * 64 + p.val)) = s := by
  have hs := s.isLt; have hp := p.isLt
  apply Fin.ext
  simp only [decSet]
  rw [toNat_octet (by omega), field_octet (by omega)]
  simp; omega

theorem decPtr_setPtr (s : Fin 1024) (p : Fin 64) :
    decPtr (octet (s.val % 4 * 64 + p.val)) = p := by
  have hs := s.isLt; have hp := p.isLt
  apply Fin.ext
  simp only [decPtr]
  rw [field_octet (by omega)]
  simp <;> omega

theorem decTmsi_encode (t : Fin (2 ^ 32)) : decTmsi (beEncode 4 t.val) = t := by
  apply Fin.ext
  have h : t.val < 256 ^ 4 := by have := t.isLt; omega
  simp [decTmsi, beDecode_beEncode_of_lt h, Nat.mod_eq_of_lt t.isLt]

theorem decode_guti (p : Plmn) (rg : UInt8) (s : Fin 1024) (ptr : Fin 64) (t : Fin (2 ^ 32)) :
    decode (encode (guti p rg s ptr t)) = some (guti p rg s ptr t) := by
  have : field (octet 0xF2) 1 3 = 2 := by rw [field_octet (by omega)]
  simp [encode, decode, this, setPtr, Plmn.encode, Plmn.ofOctets, decSet_setPtr, decPtr_setPtr,
    decTmsi_encode]

theorem decode_stmsi (s : Fin 1024) (ptr : Fin 64) (t : Fin (2 ^ 32)) :
    decode (encode (stmsi s ptr t)) = some (stmsi s ptr t) := by
  have : field (octet 0xF4) 1 3 = 4 := by rw [field_octet (by omega)]
  simp [encode, decode, this, setPtr, decSet_setPtr, decPtr_setPtr, decTmsi_encode]

theorem lo_octet (s : Fin 16) : lo (octet s.val) = s := by
  have hs := s.isLt
  apply Fin.ext
  rw [lo_eq_field, field_octet (by omega)]; simp <;> omega

theorem decode_imeisv (d : Fin 10) (r : List (Fin 10)) :
    decode (encode (imeisv d r)) = some (imeisv d r) := by
  have hd : d.val < 10 := d.isLt
  have hb := b2n_le (oddFlag r)
  have hv : d.val * 16 + b2n (oddFlag r) * 8 + 5 < 256 := by omega
  have h1 : field (octet (d.val * 16 + b2n (oddFlag r) * 8 + 5)) 1 3 = 5 := by
    rw [field_octet hv]; simp; omega
  have h2 : hi (octet (d.val * 16 + b2n (oddFlag r) * 8 + 5)) = digitNibble d := by
    apply Fin.ext
    rw [hi_eq_field, field_octet hv]; simp [digitNibble]; omega
  have h3 : bit (octet (d.val * 16 + b2n (oddFlag r) * 8 + 5)) 4 = oddFlag r := by
    apply bit_of_field
    rw [field_octet hv]; simp; omega
  simp [encode, decode, decodeImei, h1, h2, h3, bcdDecode_bcdEncode]

theorem decode_mac (m : Bool) (mac : Bytes) (h : mac.length = 6) :
    decode (encode (macAddress m mac)) = some (macAddress m mac) := by
  have hb := b2n_le m
  have hv : b2n m * 8 + 6 < 256 := by omega
  have h1 : field (octet (b2n m * 8 + 6)) 1 3 = 6 := by
    rw [field_octet hv]; simp <;> omega
  have h3 : bit (octet (b2n m * 8 + 6)) 4 = m := by
    apply bit_of_field
    rw [field_octet hv]; simp; omega
  simp [encode, decode, h1, h3, h]

theorem decode_eui64 (e : Bytes) (h : e.length = 8) :
    decode (encode (eui64 e)) = some (eui64 e) := by
  simp [encode, decode, field_octet, h]

theorem decode_suciNai (f : SupiFormat) (nai : Bytes) (hf : f ≠ .imsi) :
    decode (encode (suciNai f nai)) = some (suciNai f nai) := by
  have hv : f.toBits * 16 + 1 < 256 := by cases f <;> simp [SupiFormat.toBits]
  have h1 : field (octet (f.toBits * 16 + 1)) 1 3 = 1 := by
    rw [field_octet hv]; simp; cases f <;> simp [SupiFormat.toBits]
  have h5 : field (octet (f.toBits * 16 + 1)) 5 3 = f.toBits := by
    rw [field_octet hv]; simp; cases f <;> simp [SupiFormat.toBits]
  simp only [encode, decode, h1, decodeSuci, h5, SupiFormat.ofBits_toBits]
  all_goals (cases f <;> simp_all)

theorem decode_suciImsi (p : Plmn) (r : RoutingIndicator) (sc : Fin 16) (k : UInt8)
    (o : SchemeOutput) (h : (suciImsi p r sc k o).wf) :
    decode (encode (suciImsi p r sc k o)) = some (suciImsi p r sc k o) := by
  obtain ⟨-, -, hk, ho⟩ := h
  obtain ⟨d1, d2, d3, d4⟩ := r
  have h1 : field (octet (0 * 16 + 1)) 1 3 = 1 := by simp [field_octet]
  have h5 : field (octet (0 * 16 + 1)) 5 3 = 0 := by simp [field_octet]
  have hl0 : lo (octet 0) = 0 := by
    apply Fin.ext; rw [lo_eq_field, field_octet (by omega)]; simp
  cases o with
  | msin ds =>
    simp only at ho
    subst ho
    simp [encode, decode, h1, decodeSuci, h5, SupiFormat.ofBits, Plmn.encode, Plmn.ofOctets,
      RoutingIndicator.encode, hl0, bcdDecode_bcdEncode]
  | protectedOutput out =>
    simp only at ho
    have : sc ≠ 0 := ho
    simp [encode, decode, h1, decodeSuci, h5, SupiFormat.ofBits, Plmn.encode, Plmn.ofOctets,
      RoutingIndicator.encode, lo_octet, this]

/-- Round trip for every well-formed 5GS mobile identity. -/
theorem decode_encode (x : MobileIdentity) (h : x.wf) : decode x.encode = some x := by
  cases x with
  | noIdentity => exact decode_noIdentity
  | suciImsi p r s k o => exact decode_suciImsi p r s k o h
  | suciNai f nai => exact decode_suciNai f nai h
  | guti p rg s ptr t => exact decode_guti p rg s ptr t
  | imei d r => exact decode_imei d r
  | imeisv d r => exact decode_imeisv d r
  | stmsi s ptr t => exact decode_stmsi s ptr t
  | macAddress m mac => exact decode_mac m mac h
  | eui64 e => exact decode_eui64 e h

end MobileIdentity

/-! ### Examples derived from the figures -/

/-- 5G-GUTI of PLMN 001/01, AMF region 0x01, set 1 (0b0000000001), pointer 2, 5G-TMSI 0x01020304:
octet 4 = 1111 0010, PLMN 00 F1 10, region 01, set ID 9: 0x00, octet 10: set ID bits 2..1 = 01
in bits 8..7, pointer 000010 in bits 6..1 = 0x42, TMSI 01 02 03 04. -/
example : MobileIdentity.encode
    (.guti ⟨0, 0, 1, 0, 1, 15⟩ 1 1 2 0x01020304) =
    [0xF2, 0x00, 0xF1, 0x10, 0x01, 0x00, 0x42, 0x01, 0x02, 0x03, 0x04] := by decide +kernel

/-- SUCI (IMSI of PLMN 001/01, routing indicator 1234, null scheme, MSIN 0123456789):
octet 4 = 0000 0001, routing indicator octets 21 43, protection scheme 00, PKI 00,
scheme output (BCD, digit 1 in bits 4..1) 10 32 54 76 98. -/
example : MobileIdentity.encode
    (.suciImsi ⟨0, 0, 1, 0, 1, 15⟩ ⟨1, 2, 3, 4⟩ 0 0
      (.msin [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) =
    [0x01, 0x00, 0xF1, 0x10, 0x21, 0x43, 0x00, 0x00, 0x10, 0x32, 0x54, 0x76, 0x98] := by
  decide +kernel

-- IMEI 490154203237518 (15 digits, odd): octet 4 = 4 | 1 | 011, then the other digits.
#guard MobileIdentity.encode
    (.imei 4 [9, 0, 1, 5, 4, 2, 0, 3, 2, 3, 7, 5, 1, 8]) =
    [0x4B, 0x09, 0x51, 0x24, 0x30, 0x32, 0x57, 0x81]
#guard MobileIdentity.decode [0x4B, 0x09, 0x51, 0x24, 0x30, 0x32, 0x57, 0x81] =
    some (.imei 4 [9, 0, 1, 5, 4, 2, 0, 3, 2, 3, 7, 5, 1, 8])
#guard MobileIdentity.decode [0] = some .noIdentity
#guard MobileIdentity.decode [0, 1] = none
#guard MobileIdentity.decode [0x00 + 6 + 8, 1, 2, 3, 4, 5, 6] =
    some (.macAddress true [1, 2, 3, 4, 5, 6])
-- SUPI format values 4 to 7 are read as IMSI.
#guard (MobileIdentity.decode [0x41, 0x00, 0xF1, 0x10, 0x00, 0xFF, 0x00, 0x00]).isSome

end FiveGLean.TS24501.IE.Mm1
