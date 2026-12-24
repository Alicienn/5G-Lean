/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes
import FiveGLean.TS24501.IE.Basic
import FiveGLean.TS24501.IE.Mm3A

/-!
# TS 24.501 clauses 9.11.3.82 to 9.11.3.89: typed information elements

Value parts of the IEs (no IEI, no length indicator).

* 9.11.3.82 NSSRG information
* 9.11.3.83 List of PLMNs to be used in disaster condition
* 9.11.3.84 Registration wait range
* 9.11.3.85 PLMN identity
* 9.11.3.86 Extended CAG information list
* 9.11.3.87 NSAG information
* 9.11.3.88 ProSe relay transaction identity
* 9.11.3.89 Relay key request parameters
-/

namespace FiveGLean.TS24501.IE.Mm3

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24501.IE

/-! ## Length-prefixed and fixed-size parsing helpers -/

/-- Parse a one-octet length and the item that fills exactly that many octets. -/
def withLen1 {α : Type} (p : Bytes → Option α) : Bytes → Option (α × Bytes)
  | [] => none
  | l :: r =>
    if l.toNat ≤ r.length then (p (r.take l.toNat)).map fun a => (a, r.drop l.toNat) else none

theorem withLen1_enc {α : Type} (p : Bytes → Option α) (e r : Bytes) (a : α)
    (h : e.length < 256) (hp : p e = some a) :
    withLen1 p (octet e.length :: (e ++ r)) = some (a, r) := by
  simp only [withLen1, toNat_octet h]
  rw [ite_eq_left (by simp), List.take_left, List.drop_left, hp]
  rfl

/-- Parse a two-octet length and the item that fills exactly that many octets. -/
def withLen2 {α : Type} (p : Bytes → Option α) (bs : Bytes) : Option (α × Bytes) :=
  if 2 ≤ bs.length then
    if beDecode (bs.take 2) ≤ (bs.drop 2).length then
      (p ((bs.drop 2).take (beDecode (bs.take 2)))).map fun a =>
        (a, (bs.drop 2).drop (beDecode (bs.take 2)))
    else none
  else none

theorem withLen2_enc {α : Type} (p : Bytes → Option α) (e r : Bytes) (a : α)
    (h : e.length < 65536) (hp : p e = some a) :
    withLen2 p (beEncode 2 e.length ++ (e ++ r)) = some (a, r) := by
  have h2 : (beEncode 2 e.length).length = 2 := length_beEncode 2 _
  have hd : beDecode (beEncode 2 e.length) = e.length :=
    beDecode_beEncode_of_lt (by simpa using h)
  have t1 : (beEncode 2 e.length ++ (e ++ r)).take 2 = beEncode 2 e.length := by
    rw [← h2]; exact List.take_left
  have t2 : (beEncode 2 e.length ++ (e ++ r)).drop 2 = e ++ r := by
    rw [← h2]; exact List.drop_left
  have hl : 2 ≤ (beEncode 2 e.length ++ (e ++ r)).length := by simp
  unfold withLen2
  rw [ite_eq_left hl, t1, t2, hd, ite_eq_left (by simp), List.take_left, List.drop_left, hp]
  rfl

/-- Take exactly `k` octets. -/
def takeChunk (k : Nat) (bs : Bytes) : Option (Bytes × Bytes) :=
  if k ≤ bs.length then some (bs.take k, bs.drop k) else none

theorem takeChunk_enc (c r : Bytes) : takeChunk c.length (c ++ r) = some (c, r) := by
  simp [takeChunk]

theorem length_le_flatMap {α : Type} (enc : α → Bytes) (hne : ∀ a, enc a ≠ []) (as : List α) :
    as.length ≤ (as.flatMap enc).length := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have : 1 ≤ (enc a).length := List.length_pos_iff.mpr (hne a)
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-! ## PLMN identity (9.11.3.85) -/

/-- A PLMN ID: three MCC digits and a two- or three-digit MNC (`mnc3 = none`: two digits). -/
structure PlmnId where
  mcc1 : Fin 10
  mcc2 : Fin 10
  mcc3 : Fin 10
  mnc1 : Fin 10
  mnc2 : Fin 10
  mnc3 : Option (Fin 10)
  deriving Repr, DecidableEq

namespace PlmnId

/-- Octet 3: MCC digit 2 | MCC digit 1; octet 4: MNC digit 3 | MCC digit 3; octet 5:
MNC digit 2 | MNC digit 1. With a two-digit MNC, bits 8 to 5 of octet 4 are `1111`. -/
@[req "REQ-24501-9.11.3.85-001" "REQ-24501-9.11.3.85-002" "REQ-24501-9.11.3.85-003"]
def encode (p : PlmnId) : Bytes :=
  [ofNibbles (digitNibble p.mcc2) (digitNibble p.mcc1),
   ofNibbles (match p.mnc3 with | none => filler | some d => digitNibble d) (digitNibble p.mcc3),
   ofNibbles (digitNibble p.mnc2) (digitNibble p.mnc1)]

/-- Decoding of three octets; a non-digit half octet is rejected (except `1111` for MNC
digit 3). -/
def decodeP : Bytes → Option (PlmnId × Bytes)
  | a :: b :: c :: r => do
    let mcc1 ← nibbleDigit? (lo a)
    let mcc2 ← nibbleDigit? (hi a)
    let mcc3 ← nibbleDigit? (lo b)
    let mnc1 ← nibbleDigit? (lo c)
    let mnc2 ← nibbleDigit? (hi c)
    let mnc3 ← if hi b = filler then some none else (nibbleDigit? (hi b)).map some
    pure (⟨mcc1, mcc2, mcc3, mnc1, mnc2, mnc3⟩, r)
  | _ => none

def decode : Bytes → Option PlmnId
  | [a, b, c] => (decodeP [a, b, c]).map (·.1)
  | _ => none

theorem decodeP_encode (p : PlmnId) (r : Bytes) : decodeP (p.encode ++ r) = some (p, r) := by
  obtain ⟨a, b, c, d, e, f⟩ := p
  have hf : ∀ d, digitNibble d ≠ filler := fun d => (filler_ne_digitNibble d).symm
  cases f <;> simp [encode, decodeP, hf]

theorem decode_encode (p : PlmnId) : decode p.encode = some p := by
  have h := decodeP_encode p []
  obtain ⟨a, b, c, d, e, f⟩ := p
  cases f <;> simp_all [encode, decode]

/-- PLMN 001/01 (test PLMN, two-digit MNC) is `00 F1 10`. -/
example : encode ⟨0, 0, 1, 0, 1, none⟩ = [0x00, 0xF1, 0x10] := by decide +kernel
/-- PLMN 262/01 is `62 F2 10`. -/
example : encode ⟨2, 6, 2, 0, 1, none⟩ = [0x62, 0xF2, 0x10] := by decide +kernel
/-- PLMN 310/410 (three-digit MNC) is `13 00 14`. -/
example : encode ⟨3, 1, 0, 4, 1, some 0⟩ = [0x13, 0x00, 0x14] := by decide +kernel
example : decode [0x13, 0x00, 0x14] = some ⟨3, 1, 0, 4, 1, some 0⟩ := by decide +kernel

end PlmnId

/-! ## List of PLMNs to be used in disaster condition (9.11.3.83) -/

namespace DisasterPlmnList

/-- The PLMN IDs in decreasing order of priority (note). The value part is empty or a
sequence of 3-octet PLMN IDs (no upper bound is stated). -/
abbrev T := List PlmnId

def encode (x : T) : Bytes := x.flatMap PlmnId.encode

def decode (bs : Bytes) : Option T := parseMany PlmnId.decodeP bs.length bs

/-- "BCD coding shall be used. The MNC shall consist of 2 or 3 digits"; with a two-digit MNC,
bits 5 to 8 of the second octet of the PLMN ID are coded as "1111". -/
@[req "REQ-24501-9.11.3.83-001" "REQ-24501-9.11.3.83-002" "REQ-24501-9.11.3.83-003"]
theorem encode_two_digit_mnc (p : PlmnId) (rest : T) (h : p.mnc3 = none) :
    (encode (p :: rest)).take 3 =
      [ofNibbles (digitNibble p.mcc2) (digitNibble p.mcc1), ofNibbles filler (digitNibble p.mcc3),
       ofNibbles (digitNibble p.mnc2) (digitNibble p.mnc1)] := by
  simp [encode, PlmnId.encode, h]

theorem encode_ne_nil (p : PlmnId) : p.encode ≠ [] := by simp [PlmnId.encode]

theorem decode_encode (x : T) : decode (encode x) = some x :=
  parseMany_flatMap _ PlmnId.encode (fun _ => True) (fun a _ => encode_ne_nil a)
    (fun a r _ => PlmnId.decodeP_encode a r) x _ (fun _ _ => trivial)
    (length_le_flatMap _ encode_ne_nil x)

/-- Two PLMNs: 001/01 then 262/01. -/
example : encode [⟨0, 0, 1, 0, 1, none⟩, ⟨2, 6, 2, 0, 1, none⟩] =
    [0x00, 0xF1, 0x10, 0x62, 0xF2, 0x10] := by decide +kernel

end DisasterPlmnList

/-! ## Registration wait range (9.11.3.84) -/

/-- Minimum and maximum registration wait time, each coded as octet 2 of the GPRS timer IE
(TS 24.008 clause 10.5.7.3, outside this specification) and kept as raw octets. -/
structure RegistrationWaitRange where
  minWait : UInt8
  maxWait : UInt8
  deriving Repr, DecidableEq

namespace RegistrationWaitRange

def encode (x : RegistrationWaitRange) : Bytes := [x.minWait, x.maxWait]

def decode : Bytes → Option RegistrationWaitRange
  | [a, b] => some ⟨a, b⟩
  | _ => none

theorem decode_encode (x : RegistrationWaitRange) : decode (encode x) = some x := rfl

example : encode ⟨0x21, 0x23⟩ = [0x21, 0x23] := by decide +kernel

end RegistrationWaitRange

/-! ## NSSRG information (9.11.3.82) -/

/-- NSSRG values for one S-NSSAI of the configured NSSAI: the S-NSSAI and its NSSRG values
(8 bits each, 1 to 16 of them). -/
structure NssrgEntry where
  snssai : SNssai
  values : List UInt8
  deriving Repr, DecidableEq

namespace NssrgEntry

def WellFormed (e : NssrgEntry) : Prop := 1 ≤ e.values.length ∧ e.values.length ≤ 16

/-- Octets 5 to w are the length and value of the S-NSSAI (as in 9.11.2.8 from its second
octet), followed by the NSSRG values. -/
def body (e : NssrgEntry) : Bytes :=
  octet e.snssai.encode.length :: (e.snssai.encode ++ e.values)

def encode (e : NssrgEntry) : Bytes := octet e.body.length :: e.body

/-- "The UE shall retain only the first 16 NSSRG values and ignore the rest" (note 3). -/
def decodeBody : Bytes → Option NssrgEntry
  | [] => none
  | l :: more =>
    if l.toNat ≤ more.length then
      match SNssai.decode (more.take l.toNat) with
      | some s =>
        if (more.drop l.toNat) = [] then none
        else some ⟨s, (more.drop l.toNat).take 16⟩
      | none => none
    else none

def decode : Bytes → Option (NssrgEntry × Bytes) := withLen1 decodeBody

theorem body_length_lt (e : NssrgEntry) (h : e.WellFormed) : e.body.length < 256 := by
  have := RejectedSnssai.length_encode_slice e.snssai
  simp only [body, List.length_cons, List.length_append]
  have := h.2
  omega

theorem decodeBody_body (e : NssrgEntry) (h : e.WellFormed) : decodeBody e.body = some e := by
  obtain ⟨s, vs⟩ := e
  have hl := RejectedSnssai.length_encode_slice s
  have h1 : 1 ≤ vs.length := h.1
  have h2 : vs.length ≤ 16 := h.2
  simp only [body, decodeBody, toNat_octet (by omega : s.encode.length < 256)]
  rw [ite_eq_left (by simp), List.take_left, List.drop_left, SNssai.decode_encode]
  have hne : vs ≠ [] := by intro h; simp [h] at h1
  simp [hne, List.take_of_length_le h2]

theorem decode_encode (e : NssrgEntry) (r : Bytes) (h : e.WellFormed) :
    decode (e.encode ++ r) = some (e, r) := by
  have := withLen1_enc decodeBody e.body r e (body_length_lt e h) (decodeBody_body e h)
  simpa [encode, decode] using this

end NssrgEntry

namespace NssrgInformation

/-- The value part: NSSRG values for each S-NSSAI of the configured NSSAI. The whole IE is 7
to 4099 octets long (value part 4 to 4096 octets). -/
abbrev T := List NssrgEntry

def encode (x : T) : Bytes := x.flatMap NssrgEntry.encode

def WellFormed (x : T) : Prop :=
  (∀ e ∈ x, e.WellFormed) ∧ 4 ≤ (encode x).length ∧ (encode x).length ≤ 4096

def decode (bs : Bytes) : Option T :=
  if bs.length < 4 ∨ 4096 < bs.length then none else parseMany NssrgEntry.decode bs.length bs

theorem encode_ne_nil (e : NssrgEntry) : e.encode ≠ [] := by simp [NssrgEntry.encode]

theorem decode_encode (x : T) (h : WellFormed x) : decode (encode x) = some x := by
  obtain ⟨h1, h3, h4⟩ := h
  unfold decode
  rw [ite_eq_right (by omega)]
  exact parseMany_flatMap _ NssrgEntry.encode NssrgEntry.WellFormed (fun a _ => encode_ne_nil a)
    (fun a r h => NssrgEntry.decode_encode a r h) x _ h1
    (length_le_flatMap _ encode_ne_nil x)

/-- One S-NSSAI (SST 1) with the NSSRG value 7: entry length 4, S-NSSAI length 1. -/
example : encode [⟨.sst 1, [7]⟩] = [0x03, 0x01, 0x01, 0x07] := by decide +kernel
example : decode [0x03, 0x01, 0x01, 0x07] = some [⟨.sst 1, [7]⟩] := by decide +kernel

end NssrgInformation

/-! ## Extended CAG information list (9.11.3.86) -/

/-- Validity information of a CAG-ID with additional information (octet x+7 and the time
validity information). -/
inductive Validity where
  /-- TVII = 0 and SVII = 0. -/
  | absent
  /-- TVII = 1 and SVII = 0: time periods, each 16 octets (a time window of the route
  selection descriptor of TS 24.526), at most 255. -/
  | time (periods : List Bytes)
  /-- SVII not all zero: validity information not specified in this version; the
  receiving entity ignores the whole CAG-ID with additional information. -/
  | unspecified (svii : Fin 64) (tvii : Bool)
  deriving Repr, DecidableEq

/-- A CAG-ID with additional information (figure 9.11.3.86.4). -/
structure CagIdWithInfo where
  cagId : UInt32
  validity : Validity
  deriving Repr, DecidableEq

def encodeCagId (i : UInt32) : Bytes := beEncode 4 i.toNat

def decodeCagId (bs : Bytes) : Option (UInt32 × Bytes) :=
  (takeChunk 4 bs).map fun (c, r) => (UInt32.ofNat (beDecode c), r)

theorem decodeCagId_enc (i : UInt32) (r : Bytes) :
    decodeCagId (encodeCagId i ++ r) = some (i, r) := by
  have hl : (encodeCagId i).length = 4 := length_beEncode 4 _
  have hlt : i.toNat < 256 ^ 4 := by
    have := i.toNat_lt
    simpa [UInt32.size] using this
  have := takeChunk_enc (encodeCagId i) r
  rw [hl] at this
  unfold decodeCagId
  rw [this]
  simp [encodeCagId, beDecode_beEncode_of_lt hlt]

theorem encodeCagId_ne_nil (i : UInt32) : encodeCagId i ≠ [] := by
  simp [encodeCagId, ← List.length_pos_iff]

namespace CagIdWithInfo

def WellFormed (c : CagIdWithInfo) : Prop :=
  match c.validity with
  | .absent => True
  | .time ps => ps.length < 256 ∧ ∀ p ∈ ps, p.length = 16
  | .unspecified s _ => s ≠ 0

/-- Octet x+7 has TVII in bit 1 and the six SVII bits in bits 7 to 2 (bit 8 is spare). -/
def flagsOctet : Validity → UInt8
  | .absent => 0
  | .time _ => 1
  | .unspecified s t => octet (s.val * 2 + if t then 1 else 0)

def tailBytes : Validity → Bytes
  | .time ps => octet ps.length :: ps.flatten
  | _ => []

/-- Contents (without the 2-octet length of figure 9.11.3.86.4). -/
def contents (c : CagIdWithInfo) : Bytes :=
  encodeCagId c.cagId ++ (flagsOctet c.validity :: tailBytes c.validity)

/-- "If the length of CAG-ID with additional information contents field indicates a length
bigger than indicated in figure 9.11.3.86.4, receiving entity shall ignore any superfluous
octets located at the end"; "if the SVII bit is set ..., the receiving entity shall ignore
the CAG-ID with additional information field" (modelled by `unspecified`, see `ignored`). -/
@[req "REQ-24501-9.11.3.86-008"]
def decodeContents (bs : Bytes) : Option CagIdWithInfo :=
  match decodeCagId bs with
  | none => none
  | some (_, []) => none
  | some (i, f :: rest) =>
    let svii := f.toNat / 2 % 64
    if h : svii ≠ 0 then some ⟨i, .unspecified ⟨svii, by omega⟩ (f.toNat % 2 = 1)⟩
    else if f.toNat % 2 = 1 then
      match rest with
      | [] => none
      | n :: ps =>
        (parseN (takeChunk 16) n.toNat ps).map fun (periods, _) => ⟨i, .time periods⟩
    else some ⟨i, .absent⟩

/-- The receiving entity ignores a CAG-ID with additional information whose SVII is set;
`CagEntry.decodeContent` drops such entries. -/
@[req "REQ-24501-9.11.3.86-007"]
def ignored (c : CagIdWithInfo) : Bool :=
  match c.validity with | .unspecified .. => true | _ => false

def encode (c : CagIdWithInfo) : Bytes := beEncode 2 c.contents.length ++ c.contents

def decode : Bytes → Option (CagIdWithInfo × Bytes) := withLen2 decodeContents

theorem contents_length_lt (c : CagIdWithInfo) (h : c.WellFormed) : c.contents.length < 65536 := by
  obtain ⟨i, v⟩ := c
  have hl : (encodeCagId i).length = 4 := length_beEncode 4 _
  cases v with
  | absent => simp [contents, tailBytes, hl]
  | unspecified s t => simp [contents, tailBytes, hl]
  | time ps =>
    obtain ⟨h1, h2⟩ := h
    have : ps.flatten.length ≤ 16 * ps.length := by
      clear h1
      induction ps with
      | nil => simp
      | cons p ps ih =>
        simp only [List.flatten_cons, List.length_append, List.length_cons]
        have := h2 p (by simp)
        have := ih (fun q hq => h2 q (by simp [hq]))
        omega
    simp only [contents, tailBytes, List.length_append, List.length_cons, hl]
    omega

theorem decodeContents_contents (c : CagIdWithInfo) (h : c.WellFormed) :
    decodeContents c.contents = some c := by
  obtain ⟨i, v⟩ := c
  cases v with
  | absent =>
    simp [decodeContents, contents, flagsOctet, tailBytes, decodeCagId_enc]
  | unspecified s t =>
    have hs : s ≠ 0 := h
    have hsv : s.val ≠ 0 := fun e => hs (Fin.ext e)
    have hlt : s.val * 2 + (if t then 1 else 0) < 256 := by
      have := s.isLt; cases t <;> simp <;> omega
    have hn := toNat_octet hlt
    have e1 : (s.val * 2 + (if t then 1 else 0)) / 2 % 64 = s.val := by
      have := s.isLt; cases t <;> simp <;> omega
    have e2 : (s.val * 2 + (if t then 1 else 0)) % 2 = (if t then 1 else 0) := by
      cases t <;> simp <;> omega
    simp only [contents, flagsOctet, tailBytes, decodeContents, decodeCagId_enc, hn, e1, e2]
    rw [dite_eq_left hsv]
    cases t <;> simp
  | time ps =>
    obtain ⟨h1, h2⟩ := h
    have hn := toNat_octet h1
    have key := parseN_flatMap (takeChunk 16) id (fun p => p.length = 16)
      (fun a r h => by simpa [h] using takeChunk_enc a r) ps [] h2
    have hfm : ps.flatMap id = ps.flatten := by simp [List.flatMap]
    simp only [hfm, List.append_nil] at key
    simp only [contents, flagsOctet, tailBytes, decodeContents, decodeCagId_enc, hn]
    simp [key]

theorem decode_encode (c : CagIdWithInfo) (r : Bytes) (h : c.WellFormed) :
    decode (c.encode ++ r) = some (c, r) := by
  have := withLen2_enc decodeContents c.contents r c (contents_length_lt c h)
    (decodeContents_contents c h)
  simpa [encode, decode] using this

end CagIdWithInfo

/-- An entry of the extended CAG information list (figure 9.11.3.86.2). -/
structure CagEntry where
  plmn : PlmnId
  /-- CAGonly, bit 1 of octet q+5. -/
  cagOnly : Bool
  /-- LCI, bit 3: the length of the CAG-IDs without additional information is present. -/
  lci : Bool
  /-- CAG-IDs not associated with additional information. -/
  cagIds : List UInt32
  /-- CAG-ID with additional information list; its presence is CAILI (bit 4). -/
  additional : Option (List CagIdWithInfo)
  deriving Repr, DecidableEq

namespace CagEntry

def idsBytes (e : CagEntry) : Bytes := e.cagIds.flatMap encodeCagId

def infoBytes (l : List CagIdWithInfo) : Bytes := l.flatMap CagIdWithInfo.encode

def addlBytes : Option (List CagIdWithInfo) → Bytes
  | none => []
  | some l => beEncode 2 (infoBytes l).length ++ infoBytes l

def flagsNat (e : CagEntry) : Nat :=
  (if e.additional.isSome then 8 else 0) + (if e.lci then 4 else 0) + (if e.cagOnly then 1 else 0)

/-- Octet q+5: spare bits 8 to 5 and 2 are zero. -/
def content (e : CagEntry) : Bytes :=
  e.plmn.encode ++ (octet e.flagsNat ::
    ((if e.lci then beEncode 2 e.idsBytes.length else []) ++ (e.idsBytes ++ addlBytes e.additional)))

/-- Rules of the clause: CAILI may only be set when LCI is set, and a UE that does not
support enhanced CAG information sets LCI (hence CAILI) to "absent" (the UE capability is a
parameter). -/
@[req "REQ-24501-9.11.3.86-004" "REQ-24501-9.11.3.86-005"]
def CapabilityConsistent (supportsEnhanced : Bool) (e : CagEntry) : Prop :=
  (e.lci = true → supportsEnhanced = true) ∧ (e.additional.isSome = true → e.lci = true)

def WellFormed (e : CagEntry) : Prop :=
  (e.additional.isSome = true → e.lci = true) ∧
  (∀ l, e.additional = some l → ∀ c ∈ l, c.WellFormed ∧ c.ignored = false) ∧
  e.idsBytes.length < 65536 ∧
  (∀ l, e.additional = some l → (infoBytes l).length < 65536) ∧
  e.content.length < 65536

def parseIds (b : Bytes) : Option (List UInt32) := parseMany decodeCagId b.length b

def parseInfos (b : Bytes) : Option (List CagIdWithInfo) :=
  parseMany CagIdWithInfo.decode b.length b

/-- "If the length of entry contents field indicates a length bigger than indicated in
figure 9.11.3.86.1, receiving entity shall ignore any superfluous octets located at the end
of the entry contents": octets after the last present field are dropped. Without LCI the
CAG-IDs extend to the end of the entry, and the octets left after the last complete CAG-ID
(fewer than four) are superfluous. -/
@[req "REQ-24501-9.11.3.86-006"]
def decodeContent (bs : Bytes) : Option CagEntry :=
  match PlmnId.decodeP bs with
  | none => none
  | some (_, []) => none
  | some (p, f :: rest) =>
    let cagOnly := f.toNat % 2 == 1
    let lci := f.toNat / 4 % 2 == 1
    let caili := f.toNat / 8 % 2 == 1
    if lci then
      match withLen2 parseIds rest with
      | none => none
      | some (ids, rest2) =>
        if caili then
          match withLen2 parseInfos rest2 with
          | none => none
          | some (l, _) => some ⟨p, cagOnly, true, ids, some (l.filter fun c => !c.ignored)⟩
        else some ⟨p, cagOnly, true, ids, none⟩
    else if caili then none
    else (parseIds (rest.take (rest.length / 4 * 4))).map fun ids =>
      ⟨p, cagOnly, false, ids, none⟩

def encode (e : CagEntry) : Bytes := beEncode 2 e.content.length ++ e.content

/-- PLMN of an entry: "BCD coding shall be used. The MNC shall consist of 2 or 3 digits"; a
two-digit MNC leaves "1111" in bits 5 to 8 of the second octet. -/
@[req "REQ-24501-9.11.3.86-001" "REQ-24501-9.11.3.86-002" "REQ-24501-9.11.3.86-003"]
theorem content_two_digit_mnc (e : CagEntry) (h : e.plmn.mnc3 = none) :
    e.content.take 3 =
      [ofNibbles (digitNibble e.plmn.mcc2) (digitNibble e.plmn.mcc1),
       ofNibbles filler (digitNibble e.plmn.mcc3),
       ofNibbles (digitNibble e.plmn.mnc2) (digitNibble e.plmn.mnc1)] := by
  simp [content, PlmnId.encode, h]

def decode : Bytes → Option (CagEntry × Bytes) := withLen2 decodeContent

theorem flags_bits (o l c : Bool) :
    (((if c then 8 else 0) + (if l then 4 else 0) + (if o then 1 else 0)) % 2 == 1) = o ∧
    (((if c then 8 else 0) + (if l then 4 else 0) + (if o then 1 else 0)) / 4 % 2 == 1) = l ∧
    (((if c then 8 else 0) + (if l then 4 else 0) + (if o then 1 else 0)) / 8 % 2 == 1) = c := by
  cases o <;> cases l <;> cases c <;> decide

theorem parseIds_enc (ids : List UInt32) : parseIds (ids.flatMap encodeCagId) = some ids :=
  parseMany_flatMap _ encodeCagId (fun _ => True) (fun a _ => encodeCagId_ne_nil a)
    (fun a r _ => decodeCagId_enc a r) ids _ (fun _ _ => trivial)
    (length_le_flatMap _ encodeCagId_ne_nil ids)

theorem take_wholeCagIds (ids : List UInt32) :
    (ids.flatMap encodeCagId).take ((ids.flatMap encodeCagId).length / 4 * 4) =
      ids.flatMap encodeCagId := by
  have h : (ids.flatMap encodeCagId).length = 4 * ids.length := by
    induction ids with
    | nil => rfl
    | cons i ids ih => simp [encodeCagId, ih]; omega
  exact List.take_of_length_le (by omega)

theorem encode_ne_nil (c : CagIdWithInfo) : c.encode ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [CagIdWithInfo.encode] at this

theorem parseInfos_enc (l : List CagIdWithInfo) (h : ∀ c ∈ l, c.WellFormed) :
    parseInfos (infoBytes l) = some l :=
  parseMany_flatMap _ CagIdWithInfo.encode CagIdWithInfo.WellFormed (fun a _ => encode_ne_nil a)
    (fun a r h => CagIdWithInfo.decode_encode a r h) l _ h
    (length_le_flatMap _ encode_ne_nil l)

theorem decodeContent_content (e : CagEntry) (h : e.WellFormed) :
    decodeContent e.content = some e := by
  have hf : ((e.flagsNat % 2 == 1) = e.cagOnly) ∧ ((e.flagsNat / 4 % 2 == 1) = e.lci) ∧
      ((e.flagsNat / 8 % 2 == 1) = e.additional.isSome) := flags_bits _ _ _
  have hlt : e.flagsNat < 256 := by
    simp only [flagsNat]; split <;> split <;> split <;> omega
  have hn := toNat_octet hlt
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hc : e.content = e.plmn.encode ++ (octet e.flagsNat ::
      ((if e.lci then beEncode 2 e.idsBytes.length else []) ++
        (e.idsBytes ++ addlBytes e.additional))) := rfl
  have hids := parseIds_enc e.cagIds
  rw [hc]
  unfold decodeContent
  rw [PlmnId.decodeP_encode]
  simp only [hn, hf.1, hf.2.1, hf.2.2]
  obtain ⟨p, o, l, ids, add⟩ := e
  dsimp only at *
  cases l with
  | false =>
    have : add = none := by
      cases add with
      | none => rfl
      | some _ => simp at h1
    subst this
    simp [addlBytes, -List.length_flatMap, take_wholeCagIds, hids, idsBytes]
  | true =>
    have hl3 : (ids.flatMap encodeCagId).length < 65536 := h3
    cases add with
    | none =>
      simp only [idsBytes, addlBytes, List.append_nil, ite_true, Option.isSome_none, Bool.false_eq_true, ite_false, ite_true]
      have w := withLen2_enc parseIds (ids.flatMap encodeCagId) [] ids hl3 hids
      simp only [List.append_nil] at w
      rw [w]
    | some l =>
      have hl4 := h4 l rfl
      have hl2 := fun c hc => (h2 l rfl c hc).1
      have hl5 : l.filter (fun c => !c.ignored) = l :=
        List.filter_eq_self.mpr fun c hc => by simp [(h2 l rfl c hc).2]
      simp only [idsBytes, addlBytes, ite_true, Option.isSome_some, ite_true]
      rw [withLen2_enc parseIds _ _ ids hl3 hids]
      have w := withLen2_enc parseInfos (infoBytes l) [] l hl4 (parseInfos_enc l hl2)
      simp only [List.append_nil] at w
      dsimp only
      rw [w]
      simp [hl5]

theorem content_length_lt_of (e : CagEntry) (h : e.WellFormed) : e.content.length < 65536 := h.2.2.2.2

theorem decode_encode (e : CagEntry) (r : Bytes) (h : e.WellFormed) :
    decode (e.encode ++ r) = some (e, r) := by
  have := withLen2_enc decodeContent e.content r e h.2.2.2.2 (decodeContent_content e h)
  simpa [encode, decode] using this

end CagEntry

namespace ExtendedCagInformationList

/-- The value part: entries, one per PLMN ID (note 3). The list is empty (length 0) if no
subscription data for the CAG information list exists (note 1). Type 6: at most 65535
octets. -/
abbrev T := List CagEntry

def encode (x : T) : Bytes := x.flatMap CagEntry.encode

def WellFormed (x : T) : Prop :=
  (∀ e ∈ x, e.WellFormed) ∧ (x.map (·.plmn)).Nodup ∧ (encode x).length < 65536

def decode (bs : Bytes) : Option T :=
  if 65536 ≤ bs.length then none else parseMany CagEntry.decode bs.length bs

theorem entry_encode_ne_nil (e : CagEntry) : e.encode ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [CagEntry.encode] at this

theorem decode_encode (x : T) (h : WellFormed x) : decode (encode x) = some x := by
  obtain ⟨h1, _, h3⟩ := h
  unfold decode
  rw [ite_eq_right (by omega)]
  exact parseMany_flatMap _ CagEntry.encode CagEntry.WellFormed
    (fun a _ => entry_encode_ne_nil a)
    (fun a r h => CagEntry.decode_encode a r h) x _ h1
    (length_le_flatMap _ entry_encode_ne_nil x)

/-- PLMN 001/01, CAGonly, no length field (LCI = 0): one CAG-ID `0x00000001`. -/
example : encode [⟨⟨0, 0, 1, 0, 1, none⟩, true, false, [1], none⟩] =
    [0x00, 0x08, 0x00, 0xF1, 0x10, 0x01, 0x00, 0x00, 0x00, 0x01] := by decide +kernel

/-- LCI = 1 with no CAG-ID without additional information and CAILI = 1 with one CAG-ID
`0x00000002` without validity information. -/
example : encode [⟨⟨0, 0, 1, 0, 1, none⟩, false, true, [], some [⟨2, .absent⟩]⟩] =
    [0x00, 0x0F, 0x00, 0xF1, 0x10, 0x0C, 0x00, 0x00, 0x00, 0x07,
     0x00, 0x05, 0x00, 0x00, 0x00, 0x02, 0x00] := by decide +kernel

example : decode [0x00, 0x08, 0x00, 0xF1, 0x10, 0x01, 0x00, 0x00, 0x00, 0x01] =
    some [⟨⟨0, 0, 1, 0, 1, none⟩, true, false, [1], none⟩] := by decide +kernel

/-- LCI = 0 and two superfluous octets after the last complete CAG-ID: they are ignored. -/
example : decode [0x00, 0x0A, 0x00, 0xF1, 0x10, 0x01, 0x00, 0x00, 0x00, 0x01, 0xFF, 0xFF] =
    some [⟨⟨0, 0, 1, 0, 1, none⟩, true, false, [1], none⟩] := by decide +kernel

/-- Time validity: one period of 16 octets (zeros here) after "number of periods = 1". -/
example : (CagIdWithInfo.decodeContents
    ([0x00, 0x00, 0x00, 0x03, 0x01, 0x01] ++ List.replicate 16 0x00)) =
    some ⟨3, .time [List.replicate 16 0x00]⟩ := by decide +kernel

/-- SVII set: the entry is dropped from the decoded CAG-ID with additional information
list. -/
example : (CagEntry.decodeContent ([0x00, 0xF1, 0x10, 0x0C, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07,
    0x00, 0x05, 0x00, 0x00, 0x00, 0x03, 0x04])) =
    some ⟨⟨0, 0, 1, 0, 1, none⟩, false, true, [], some []⟩ := by decide +kernel

/-- SVII set: the CAG-ID with additional information is to be ignored by the receiver. -/
example : (CagIdWithInfo.decodeContents [0x00, 0x00, 0x00, 0x03, 0x04]).map (·.ignored) =
    some true := by decide +kernel

end ExtendedCagInformationList

/-! ## NSAG information (9.11.3.87) -/

/-- An NSAG entry (figure 9.11.3.87.2). -/
structure Nsag where
  /-- NSAG identifier, 8 bits. -/
  id : UInt8
  /-- S-NSSAI list of NSAG: one or more S-NSSAIs without mapped HPLMN values (shapes
  `sst` and `sstSd`). -/
  snssais : List SNssai
  /-- NSAG priority, 0 (highest) to 255. -/
  priority : UInt8
  /-- Optional TAI list: the value part of the 5GS tracking area identity list (9.11.3.9,
  coded by another module), preceded in the entry by its length octet. -/
  taiList : Option Bytes
  deriving Repr, DecidableEq

namespace Nsag

def plain : SNssai → Bool
  | .sst _ => true
  | .sstSd .. => true
  | _ => false

def sliceBytes (s : SNssai) : Bytes := octet s.encode.length :: s.encode

def sliceList (e : Nsag) : Bytes := e.snssais.flatMap sliceBytes

def taiBytes : Option Bytes → Bytes
  | none => []
  | some b => octet b.length :: b

def body (e : Nsag) : Bytes :=
  e.id :: octet e.sliceList.length :: (e.sliceList ++ (e.priority :: taiBytes e.taiList))

def WellFormed (e : Nsag) : Prop :=
  1 ≤ e.snssais.length ∧ (∀ s ∈ e.snssais, plain s = true) ∧ e.sliceList.length < 256 ∧
  (∀ b, e.taiList = some b → b.length < 256) ∧ e.body.length < 256

def encode (e : Nsag) : Bytes := octet e.body.length :: e.body

def decodeSlice : Bytes → Option (SNssai × Bytes) :=
  withLen1 fun b => (SNssai.decode b).filter plain

def decodeTai : Bytes → Option (Option Bytes)
  | [] => some none
  | l :: more => if l.toNat ≤ more.length then some (some (more.take l.toNat)) else none

/-- Octets after the TAI list of the entry are not part of the figure and are dropped. -/
def decodeBody : Bytes → Option Nsag
  | i :: sl :: rest =>
    if sl.toNat ≤ rest.length then
      match parseMany decodeSlice sl.toNat (rest.take sl.toNat), rest.drop sl.toNat with
      | some ss, prio :: tai =>
        match decodeTai tai with
        | some t => if ss = [] then none else some ⟨i, ss, prio, t⟩
        | none => none
      | _, _ => none
    else none
  | _ => none

def decode : Bytes → Option (Nsag × Bytes) := withLen1 decodeBody

theorem decodeSlice_enc (s : SNssai) (r : Bytes) (h : plain s = true) :
    decodeSlice (sliceBytes s ++ r) = some (s, r) := by
  have hl := RejectedSnssai.length_encode_slice s
  have := withLen1_enc (fun b => (SNssai.decode b).filter plain) s.encode r s (by omega)
    (by simp [SNssai.decode_encode, h])
  simpa [decodeSlice, sliceBytes] using this

theorem sliceBytes_ne_nil (s : SNssai) : sliceBytes s ≠ [] := by simp [sliceBytes]

theorem decodeBody_body (e : Nsag) (h : e.WellFormed) : decodeBody e.body = some e := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hfuel := length_le_flatMap sliceBytes sliceBytes_ne_nil e.snssais
  have hp : parseMany decodeSlice e.sliceList.length e.sliceList = some e.snssais :=
    parseMany_flatMap decodeSlice sliceBytes (fun s => plain s = true)
      (fun a _ => sliceBytes_ne_nil a) (fun a r h => decodeSlice_enc a r h) e.snssais _ h2 hfuel
  have hn := toNat_octet h3
  have hs : e.snssais ≠ [] := by intro h; simp [h] at h1
  have htai : decodeTai (taiBytes e.taiList) = some e.taiList := by
    cases ht : e.taiList with
    | none => rfl
    | some b =>
      have := h4 b ht
      simp [taiBytes, decodeTai, toNat_octet this]
  have hbody : e.body = e.id :: octet e.sliceList.length ::
      (e.sliceList ++ (e.priority :: taiBytes e.taiList)) := rfl
  rw [hbody]
  generalize e.sliceList = L at hn hp ⊢
  obtain ⟨i, ss, pr, tl⟩ := e
  dsimp only at *
  simp only [decodeBody, hn]
  rw [ite_eq_left (by simp), List.take_left, List.drop_left, hp]
  simp [htai, hs]

theorem decode_encode (e : Nsag) (r : Bytes) (h : e.WellFormed) :
    decode (e.encode ++ r) = some (e, r) := by
  have := withLen1_enc decodeBody e.body r e h.2.2.2.2 (decodeBody_body e h)
  simpa [encode, decode] using this

end Nsag

namespace NsagInformation

/-- The value part: at most 32 NSAG entries, of which at most 4 contain a TAI list; the
whole IE is 9 to 3143 octets long (value part 6 to 3140 octets). -/
abbrev T := List Nsag

def encode (x : T) : Bytes := x.flatMap Nsag.encode

def WellFormed (x : T) : Prop :=
  (∀ e ∈ x, e.WellFormed) ∧ x.length ≤ 32 ∧ (x.filter (·.taiList.isSome)).length ≤ 4 ∧
  6 ≤ (encode x).length ∧ (encode x).length ≤ 3140

def decode (bs : Bytes) : Option T :=
  if bs.length < 6 ∨ 3140 < bs.length then none else parseMany Nsag.decode bs.length bs

theorem encode_ne_nil (e : Nsag) : e.encode ≠ [] := by simp [Nsag.encode]

theorem decode_encode (x : T) (h : WellFormed x) : decode (encode x) = some x := by
  obtain ⟨h1, _, _, h4, h5⟩ := h
  unfold decode
  rw [ite_eq_right (by omega)]
  exact parseMany_flatMap _ Nsag.encode Nsag.WellFormed (fun a _ => encode_ne_nil a)
    (fun a r h => Nsag.decode_encode a r h) x _ h1 (length_le_flatMap _ encode_ne_nil x)

/-- One NSAG: identifier 5, one S-NSSAI (SST 1, SD 0x000002), priority 9, no TAI list.
Entry length 8: identifier, list length 5, S-NSSAI length 4, SST, SD (3), priority. -/
example : encode [⟨5, [.sstSd 1 (0, 0, 2)], 9, none⟩] =
    [0x08, 0x05, 0x05, 0x04, 0x01, 0x00, 0x00, 0x02, 0x09] := by decide +kernel

/-- With a TAI list of 2 octets: entry length 11. -/
example : encode [⟨5, [.sst 1], 9, some [0xAA, 0xBB]⟩] =
    [0x08, 0x05, 0x02, 0x01, 0x01, 0x09, 0x02, 0xAA, 0xBB] := by decide +kernel

example : decode [0x08, 0x05, 0x02, 0x01, 0x01, 0x09, 0x02, 0xAA, 0xBB] =
    some [⟨5, [.sst 1], 9, some [0xAA, 0xBB]⟩] := by decide +kernel

end NsagInformation

/-! ## ProSe relay transaction identity (9.11.3.88), one octet -/

/-- 0: no identity assigned; 1 to 254: the identity; 255 is reserved. -/
inductive ProseRelayTransactionIdentity where
  | unassigned
  | assigned (value : Nat)
  deriving Repr, DecidableEq

namespace ProseRelayTransactionIdentity

def WellFormed : ProseRelayTransactionIdentity → Prop
  | unassigned => True
  | assigned v => 1 ≤ v ∧ v ≤ 254

def encode : ProseRelayTransactionIdentity → Bytes
  | unassigned => [0]
  | assigned v => [octet v]

/-- The reserved value 255 is rejected. -/
def decode : Bytes → Option ProseRelayTransactionIdentity
  | [b] => if b.toNat = 0 then some unassigned else if b.toNat = 255 then none
           else some (assigned b.toNat)
  | _ => none

theorem decode_encode (x : ProseRelayTransactionIdentity) (h : x.WellFormed) :
    decode (encode x) = some x := by
  cases x with
  | unassigned => rfl
  | assigned v =>
    obtain ⟨h1, h2⟩ := h
    simp only [encode, decode, toNat_octet (by omega : v < 256)]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

example : encode (assigned 254) = [0xFE] := by decide +kernel
example : decode [0xFF] = none := by decide +kernel

end ProseRelayTransactionIdentity

/-! ## Relay key request parameters (9.11.3.89) -/

/-- UE identity: UE ID type (UIT, bit 1 of octet 23) and UE ID. The SUCI is coded as the
5GS mobile identity IE from its octet 2 (clause 9.11.3.4), the CP-PRUK ID as in TS 33.503;
both are kept as octet strings. -/
inductive RelayUeIdentity where
  | suci (id : Bytes)
  | cpPrukId (id : Bytes)
  deriving Repr, DecidableEq

namespace RelayUeIdentity

def uit : RelayUeIdentity → UInt8
  | suci _ => 0
  | cpPrukId _ => 1

def id : RelayUeIdentity → Bytes
  | suci b => b
  | cpPrukId b => b

def mk (t : Nat) (b : Bytes) : RelayUeIdentity := if t % 2 = 1 then cpPrukId b else suci b

theorem mk_uit_id (u : RelayUeIdentity) : mk u.uit.toNat u.id = u := by
  cases u <;> rfl

end RelayUeIdentity

structure RelayKeyRequestParameters where
  /-- 24-bit relay service code (TS 24.554). -/
  relayServiceCode : Nat
  /-- The 128-bit Nonce_1. -/
  nonce1 : Bytes
  ueIdentity : RelayUeIdentity
  deriving Repr, DecidableEq

namespace RelayKeyRequestParameters

def WellFormed (x : RelayKeyRequestParameters) : Prop :=
  x.relayServiceCode < 2 ^ 24 ∧ x.nonce1.length = 16 ∧ x.ueIdentity.id ≠ [] ∧
  x.ueIdentity.id.length + 20 < 65536

/-- Octets 4 to 6, 7 to 22, then octet 23 (spare bits 8 to 2 zero, UIT in bit 1) and the
UE ID. -/
def encode (x : RelayKeyRequestParameters) : Bytes :=
  (beEncode 3 x.relayServiceCode ++ x.nonce1) ++ (x.ueIdentity.uit :: x.ueIdentity.id)

def decode (bs : Bytes) : Option RelayKeyRequestParameters :=
  match bs.drop 19 with
  | u :: id =>
    if id = [] then none
    else some ⟨beDecode (bs.take 3), (bs.drop 3).take 16, RelayUeIdentity.mk u.toNat id⟩
  | [] => none

theorem decode_encode (x : RelayKeyRequestParameters) (h : x.WellFormed) :
    decode (encode x) = some x := by
  obtain ⟨c, n, u⟩ := x
  obtain ⟨h1, h2, h3, _⟩ := h
  dsimp only at *
  have hl : (beEncode 3 c ++ n).length = 19 := by simp [h2]
  have hd : (beEncode 3 c ++ n ++ (u.uit :: u.id)).drop 19 = u.uit :: u.id := by
    rw [← hl]; exact List.drop_left
  have ht : (beEncode 3 c ++ n ++ (u.uit :: u.id)).take 3 = beEncode 3 c := by
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by simp)]
    exact List.take_of_length_le (by simp)
  have hd3 : ((beEncode 3 c ++ n ++ (u.uit :: u.id)).drop 3).take 16 = n := by
    rw [List.drop_append_of_le_length (by simp), List.drop_left' (by simp),
      List.take_append_of_le_length (by simp [h2])]
    exact List.take_of_length_le (by omega)
  simp only [encode, decode, hd, ht, hd3]
  rw [ite_eq_right h3, beDecode_beEncode_of_lt (by simpa using h1), RelayUeIdentity.mk_uit_id]

/-- Service code `0x000102`, nonce of sixteen octets `0x01..0x10`, UE ID type CP-PRUK ID with
a 2-octet identifier. -/
example : encode ⟨0x000102, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
    .cpPrukId [0xAB, 0xCD]⟩ =
    [0x00, 0x01, 0x02, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0x01, 0xAB, 0xCD] := by
  decide +kernel

end RelayKeyRequestParameters

-- waived: REQ-24501-9.11.3.82-*, 9.11.3.84-*, 9.11.3.87-*, 9.11.3.88-*, 9.11.3.89-*: the
-- requirements.json of this range contains no such IDs (those clauses have no "shall" sentence).

end FiveGLean.TS24501.IE.Mm3
