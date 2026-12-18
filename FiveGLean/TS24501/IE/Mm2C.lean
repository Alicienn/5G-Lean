/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.Mm2D

/-!
# TS 24.501 clauses 9.11.3.51 and 9.11.3.53A (part C)

SOR transparent container and UE parameters update transparent container
(value parts only, that is octets 4 to n; the length indicator belongs to the
message description).
-/

namespace FiveGLean.TS24501.IE.Mm2

open FiveGLean.Core FiveGLean.Core.Bytes

variable {α : Type}

/-! ## Helpers -/

/-- Optional element: encoded iff present. -/
def encOpt (enc : α → Bytes) : Option α → Bytes
  | none => []
  | some x => enc x

/-- Optional element whose presence is given by a flag. -/
def parseOpt (present : Bool) (p : Parser α) : Parser (Option α) := fun r =>
  if present then (p r).map fun (x, r') => (some x, r') else some (none, r)

theorem parseOpt_enc {p : Parser α} {enc : α → Bytes} (o : Option α)
    (hp : ∀ x, o = some x → ∀ r, p (enc x ++ r) = some (x, r)) (r : Bytes) :
    parseOpt o.isSome p (encOpt enc o ++ r) = some (o, r) := by
  cases o with
  | none => simp [parseOpt, encOpt]
  | some x => simp [parseOpt, encOpt, hp x rfl r]

/-- A fixed number of octets. -/
def parseOctets (n : Nat) : Parser Bytes := fun b =>
  if n ≤ b.length then some (b.take n, b.drop n) else none

theorem parseOctets_enc {n : Nat} {x : Bytes} (h : x.length = n) (r : Bytes) :
    parseOctets n (x ++ r) = some (x, r) := by
  subst h
  simp [parseOctets, List.take_left', List.drop_left']

/-- Two-octet counter. -/
def encCounter (c : Nat) : Bytes := [octet (c / 256), octet c]

/-! ## SNPN identity and GIN (figures 9.11.3.51.11 and 9.11.3.51.13) -/

/-- MCC and MNC, NID assignment mode (bits 4 to 1 of the fourth octet; bits 8 to 5
spare) and the NID value as five octets of digit pairs (digit 2 in bits 8 to 5). -/
structure SnpnIdentity where
  plmn : PlmnId
  nidMode : Fin 16
  nid : UInt8 × UInt8 × UInt8 × UInt8 × UInt8
  deriving Repr, DecidableEq

namespace SnpnIdentity
def encode (s : SnpnIdentity) : Bytes :=
  s.plmn.encode ++ [ofNibbles 0 s.nidMode, s.nid.1, s.nid.2.1, s.nid.2.2.1, s.nid.2.2.2.1,
    s.nid.2.2.2.2]

def parse : Parser SnpnIdentity
  | a :: b :: c :: d :: e :: f :: g :: h :: i :: r =>
    (PlmnId.decode [a, b, c]).map fun p => (⟨p, lo d, (e, f, g, h, i)⟩, r)
  | _ => none

theorem parse_encode (s : SnpnIdentity) (r : Bytes) : parse (s.encode ++ r) = some (s, r) := by
  obtain ⟨p, m, a, b, c, d, e⟩ := s
  obtain ⟨x, y, z, h1, h2⟩ := PlmnId.encode_eq p
  simp [encode, parse, h1, h2]

theorem encode_ne (s : SnpnIdentity) : s.encode ≠ [] := by simp [encode, PlmnId.encode]

/-- A list of identities, with a two-octet length indicator. -/
def encodeList (l : List SnpnIdentity) : Bytes := lv2Enc (fun l => l.flatMap encode) l
def parseList : Parser (List SnpnIdentity) := lv2Parser (decodeAll parse)

theorem parseList_enc (l : List SnpnIdentity) (h : (l.flatMap encode).length < 65536)
    (r : Bytes) : parseList (encodeList l ++ r) = some (l, r) := by
  have := lv2Parser_enc' (dec := decodeAll parse) (enc := fun l => l.flatMap encode) (x := l)
    (decodeAll_flatMap parse_encode encode_ne l) h r
  simpa [parseList, encodeList] using this
end SnpnIdentity

/-- A GIN has the same layout as an SNPN identity. -/
abbrev Gin := SnpnIdentity

/-! ## SOR-CMCI (figures 9.11.3.51.7 and 9.11.3.51.8) -/

/-- Criterion of a SOR-CMCI rule. -/
inductive SorCriterion where
  | dnn (name : Bytes)
  | sst (sst : UInt8)
  | sstSd (sst : UInt8) (sd : SD)
  | imsRegistrationSignalling
  | mmtelVoiceCall
  | mmtelVideoCall
  | smsOverNas
  | sorSecurityCheckNotSuccessful
  | matchAll
  /-- A spare criterion type with its value octets, kept verbatim. -/
  | spare (type : UInt8) (value : Bytes)
  deriving Repr, DecidableEq

namespace SorCriterion

def typeCode : SorCriterion → UInt8
  | dnn _ => 1 | sst _ => 2 | sstSd _ _ => 3 | imsRegistrationSignalling => 4
  | mmtelVoiceCall => 5 | mmtelVideoCall => 6 | smsOverNas => 7
  | sorSecurityCheckNotSuccessful => 8 | matchAll => 0xFF | spare t _ => t

def valueOctets : SorCriterion → Bytes
  | dnn n => encLen1 n
  | sst s => [s]
  | sstSd s (a, b, c) => [s, a, b, c]
  | spare _ v => v
  | _ => []

/-- Spare criterion types: all values but 1 to 8 and 255. -/
def spareType (t : UInt8) : Prop := t = 0 ∨ (9 ≤ t.toNat ∧ t.toNat ≤ 254)

instance (t : UInt8) : Decidable (spareType t) := by unfold spareType; infer_instance

/-- Superfluous octets after the fields of the figure are ignored by the receiver. -/
def decode (t : UInt8) (v : Bytes) : SorCriterion :=
  if t = 1 then
    match v with
    | l :: r => if l.toNat ≤ r.length then dnn (r.take l.toNat) else spare t v
    | [] => spare t v
  else if t = 2 then (match v with | s :: _ => sst s | [] => spare t v)
  else if t = 3 then (match v with | s :: a :: b :: c :: _ => sstSd s (a, b, c) | _ => spare t v)
  else if t = 4 then imsRegistrationSignalling
  else if t = 5 then mmtelVoiceCall
  else if t = 6 then mmtelVideoCall
  else if t = 7 then smsOverNas
  else if t = 8 then sorSecurityCheckNotSuccessful
  else if t = 0xFF then matchAll
  else spare t v

def Wf : SorCriterion → Prop
  | dnn n => n.length < 256
  | spare t _ => spareType t
  | _ => True

theorem decode_typeCode_valueOctets (c : SorCriterion) (h : c.Wf) :
    decode c.typeCode c.valueOctets = c := by
  cases c with
  | dnn n => simp [typeCode, valueOctets, decode, encLen1, toNat_ofNat_lt h]
  | sst s => simp [typeCode, valueOctets, decode]
  | sstSd s d => obtain ⟨a, b, c⟩ := d; simp [typeCode, valueOctets, decode]
  | imsRegistrationSignalling => simp [typeCode, valueOctets, decode]
  | mmtelVoiceCall => simp [typeCode, valueOctets, decode]
  | mmtelVideoCall => simp [typeCode, valueOctets, decode]
  | smsOverNas => simp [typeCode, valueOctets, decode]
  | sorSecurityCheckNotSuccessful => simp [typeCode, valueOctets, decode]
  | matchAll => simp [typeCode, valueOctets, decode]
  | spare t v =>
    simp only [Wf, spareType] at h
    have hs : t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 4 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 7 ∧ t ≠ 8 ∧ t ≠ 0xFF := by
      rcases h with h | ⟨h1, h2⟩
      · subst h; decide
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro he <;> subst he <;> simp at h1 h2
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hs
    simp [typeCode, valueOctets, decode, n1, n2, n3, n4, n5, n6, n7, n8, n9]

end SorCriterion


/-- A SOR-CMCI rule: Tsor-cm timer value (coded as octet 2 of the GPRS timer IE of
TS 24.008) and the criterion. -/
structure SorCmciRule where
  timer : UInt8
  criterion : SorCriterion
  deriving Repr, DecidableEq

namespace SorCmciRule

/-- A deactivated timer (unit bits 8 to 6 equal to 111) means the infinity value. -/
@[req "REQ-24501-9.11.3.51-001"]
def isInfinite (r : SorCmciRule) : Bool := field r.timer 6 3 == 7

/-- The receiving entity ignores rules with a spare criterion type. -/
@[req "REQ-24501-9.11.3.51-002"]
def effective (rs : List SorCmciRule) : List SorCmciRule :=
  rs.filter fun r => match r.criterion with | .spare _ _ => false | _ => true

/-- Tsor-cm timer, criterion type, criterion value. For "S-NSSAI SST" the value is one
octet SST; for "S-NSSAI SST and SD" an SST followed by three octets of SD. -/
@[req "REQ-24501-9.11.3.51-003" "REQ-24501-9.11.3.51-004" "REQ-24501-9.11.3.51-005"]
def encodeContents (r : SorCmciRule) : Bytes :=
  r.timer :: r.criterion.typeCode :: r.criterion.valueOctets

/-- Superfluous octets at the end of the rule are ignored. -/
@[req "REQ-24501-9.11.3.51-006"]
def decodeContents : Bytes → Option SorCmciRule
  | t :: c :: v => some ⟨t, SorCriterion.decode c v⟩
  | _ => none

def Wf (r : SorCmciRule) : Prop := r.criterion.Wf ∧ r.encodeContents.length < 65536

theorem decodeContents_encodeContents (r : SorCmciRule) (h : r.criterion.Wf) :
    decodeContents r.encodeContents = some r := by
  obtain ⟨t, c⟩ := r
  simp [encodeContents, decodeContents, SorCriterion.decode_typeCode_valueOctets c h]

/-- The SOR-CMCI field: a two-octet length and the rules, each with a two-octet length. -/
def encodeField (rs : List SorCmciRule) : Bytes :=
  lv2Enc (fun rs => rs.flatMap (lv2Enc encodeContents)) rs
def parseField : Parser (List SorCmciRule) := lv2Parser (decodeAll (lv2Parser decodeContents))

theorem parseField_enc (rs : List SorCmciRule) (h : ∀ r ∈ rs, r.Wf)
    (hl : (rs.flatMap (lv2Enc encodeContents)).length < 65536) (r : Bytes) :
    parseField (encodeField rs ++ r) = some (rs, r) := by
  have hp : ∀ x ∈ rs, ∀ r, lv2Parser decodeContents (lv2Enc encodeContents x ++ r) = some (x, r) :=
    fun x hx r => lv2Parser_enc' (decodeContents_encodeContents x (h x hx).1) (h x hx).2 r
  have := lv2Parser_enc' (dec := decodeAll (lv2Parser decodeContents))
    (enc := fun rs => rs.flatMap (lv2Enc encodeContents)) (x := rs)
    (decodeAll_flatMap_mem (lv2Enc_ne _) rs hp) hl r
  simpa [parseField, encodeField] using this
end SorCmciRule

/-! ## SOR-SNPN-SI and SOR-SNPN-SI-LS -/

/-- SOR-SNPN-SI contents: indicator octet (CLSI bit 1, CLGI bit 2), the CH controlled
prioritized list of preferred SNPNs and the list of GINs, each when indicated. -/
structure SorSnpnSi where
  snpns : Option (List SnpnIdentity)
  gins : Option (List Gin)
  deriving Repr, DecidableEq

namespace SorSnpnSi
def encodeContents (s : SorSnpnSi) : Bytes :=
  flagsOctet s.snpns.isSome s.gins.isSome false false false false false false ::
    (encOpt SnpnIdentity.encodeList s.snpns ++ encOpt SnpnIdentity.encodeList s.gins)

/-- Superfluous octets at the end of the contents are ignored. -/
@[req "REQ-24501-9.11.3.51-007"]
def decodeContents : Bytes → Option SorSnpnSi
  | [] => none
  | o :: r =>
    match parseOpt (bit o 1) SnpnIdentity.parseList r with
    | none => none
    | some (a, r1) =>
      match parseOpt (bit o 2) SnpnIdentity.parseList r1 with
      | none => none
      | some (b, _) => some ⟨a, b⟩

def Wf (s : SorSnpnSi) : Prop :=
  (∀ l, s.snpns = some l → (l.flatMap SnpnIdentity.encode).length < 65536) ∧
  (∀ l, s.gins = some l → (l.flatMap SnpnIdentity.encode).length < 65536)

theorem decodeContents_encodeContents (s : SorSnpnSi) (h : s.Wf) :
    decodeContents s.encodeContents = some s := by
  obtain ⟨a, b⟩ := s
  obtain ⟨h1, h2⟩ := h
  have e1 := parseOpt_enc (p := SnpnIdentity.parseList) (enc := SnpnIdentity.encodeList) a
    (fun x hx r => SnpnIdentity.parseList_enc x (h1 x hx) r) (encOpt SnpnIdentity.encodeList b)
  have e2 := parseOpt_enc (p := SnpnIdentity.parseList) (enc := SnpnIdentity.encodeList) b
    (fun x hx r => SnpnIdentity.parseList_enc x (h2 x hx) r) []
  have hf := bit_flagsOctet a.isSome b.isSome false false false false false false
  simp only [encodeContents, decodeContents]
  simp only at hf
  rw [hf.1, e1]
  simp only [hf.2.1, List.append_nil] at e2 ⊢
  rw [e2]

def encodeField (s : SorSnpnSi) : Bytes := lv2Enc encodeContents s
def parseField : Parser SorSnpnSi := lv2Parser decodeContents
theorem parseField_enc (s : SorSnpnSi) (h : s.Wf) (hl : s.encodeContents.length < 65536)
    (r : Bytes) : parseField (encodeField s ++ r) = some (s, r) :=
  lv2Parser_enc' (decodeContents_encodeContents s h) hl r
end SorSnpnSi

/-- SNPN info or GIN info of SOR-SNPN-SI-LS: indicator octet (time indication bit 1,
location assistance information indicator bit 2, location validity information indicator
bit 3), the identity and the time validity information (a count and 16-octet time periods,
coded as the route selection descriptor "time window type" component of TS 24.526). The
location assistance information and location validity information, whose geographical
shape descriptions have lengths determined by TS 23.032, are kept as raw octets. -/
structure LsInfo where
  identity : SnpnIdentity
  time : Option (List Bytes)
  laii : Bool
  lvii : Bool
  locationRest : Bytes
  deriving Repr, DecidableEq

namespace LsInfo
def encTime (ps : List Bytes) : Bytes := encCounted (fun p => p) ps
def parseTime : Parser (List Bytes) := parseCounted (parseOctets 16)

def encodeContents (i : LsInfo) : Bytes :=
  flagsOctet i.time.isSome i.laii i.lvii false false false false false ::
    (i.identity.encode ++ encOpt encTime i.time ++ i.locationRest)

def decodeContents : Bytes → Option LsInfo
  | [] => none
  | o :: r =>
    match SnpnIdentity.parse r with
    | none => none
    | some (id, r1) =>
      match parseOpt (bit o 1) parseTime r1 with
      | none => none
      | some (t, r2) => some ⟨id, t, bit o 2, bit o 3, r2⟩

def Wf (i : LsInfo) : Prop :=
  (∀ ps, i.time = some ps → ps.length < 256 ∧ ∀ p ∈ ps, p.length = 16) ∧
  i.encodeContents.length < 65536

theorem decodeContents_encodeContents (i : LsInfo) (h : i.Wf) :
    decodeContents i.encodeContents = some i := by
  obtain ⟨id, t, a, b, rest⟩ := i
  obtain ⟨h1, _⟩ := h
  have hf := bit_flagsOctet t.isSome a b false false false false false
  have e1 := parseOpt_enc (p := parseTime) (enc := encTime) t
    (fun ps hps r => by
      obtain ⟨hl, hp⟩ := h1 ps hps
      exact parseCounted_enc_mem (fun x hx r => parseOctets_enc (hp x hx) r) hl r) rest
  simp only [encodeContents, decodeContents, List.append_assoc]
  simp only at hf
  rw [hf.1, SnpnIdentity.parse_encode]
  simp only
  rw [e1]
  simp [hf.2.1, hf.2.2.1]
end LsInfo

/-- SOR-SNPN-SI-LS contents: indicator octet (CLSLSI bit 1, CLGLSI bit 2) followed by the
lists of SNPN info and of GIN info, each with a two-octet length. -/
structure SorSnpnSiLs where
  snpns : Option (List LsInfo)
  gins : Option (List LsInfo)
  deriving Repr, DecidableEq

namespace SorSnpnSiLs
def encInfos (l : List LsInfo) : Bytes := lv2Enc (fun l => l.flatMap (lv2Enc LsInfo.encodeContents)) l
def parseInfos : Parser (List LsInfo) := lv2Parser (decodeAll (lv2Parser LsInfo.decodeContents))

def encodeContents (s : SorSnpnSiLs) : Bytes :=
  flagsOctet s.snpns.isSome s.gins.isSome false false false false false false ::
    (encOpt encInfos s.snpns ++ encOpt encInfos s.gins)

/-- Superfluous octets at the end of the contents are ignored. -/
@[req "REQ-24501-9.11.3.51-008"]
def decodeContents : Bytes → Option SorSnpnSiLs
  | [] => none
  | o :: r =>
    match parseOpt (bit o 1) parseInfos r with
    | none => none
    | some (a, r1) =>
      match parseOpt (bit o 2) parseInfos r1 with
      | none => none
      | some (b, _) => some ⟨a, b⟩

def Wf (s : SorSnpnSiLs) : Prop :=
  (∀ l, s.snpns = some l → (∀ i ∈ l, i.Wf) ∧ (l.flatMap (lv2Enc LsInfo.encodeContents)).length < 65536) ∧
  (∀ l, s.gins = some l → (∀ i ∈ l, i.Wf) ∧ (l.flatMap (lv2Enc LsInfo.encodeContents)).length < 65536)

theorem parseInfos_enc (l : List LsInfo) (h : ∀ i ∈ l, i.Wf)
    (hl : (l.flatMap (lv2Enc LsInfo.encodeContents)).length < 65536) (r : Bytes) :
    parseInfos (encInfos l ++ r) = some (l, r) := by
  have hp : ∀ x ∈ l, ∀ r, lv2Parser LsInfo.decodeContents (lv2Enc LsInfo.encodeContents x ++ r)
      = some (x, r) :=
    fun x hx r => lv2Parser_enc' (LsInfo.decodeContents_encodeContents x (h x hx)) (h x hx).2 r
  have := lv2Parser_enc' (dec := decodeAll (lv2Parser LsInfo.decodeContents))
    (enc := fun l => l.flatMap (lv2Enc LsInfo.encodeContents)) (x := l)
    (decodeAll_flatMap_mem (lv2Enc_ne _) l hp) hl r
  simpa [parseInfos, encInfos] using this

theorem decodeContents_encodeContents (s : SorSnpnSiLs) (h : s.Wf) :
    decodeContents s.encodeContents = some s := by
  obtain ⟨a, b⟩ := s
  obtain ⟨h1, h2⟩ := h
  have e1 := parseOpt_enc (p := parseInfos) (enc := encInfos) a
    (fun x hx r => parseInfos_enc x (h1 x hx).1 (h1 x hx).2 r) (encOpt encInfos b)
  have e2 := parseOpt_enc (p := parseInfos) (enc := encInfos) b
    (fun x hx r => parseInfos_enc x (h2 x hx).1 (h2 x hx).2 r) []
  have hf := bit_flagsOctet a.isSome b.isSome false false false false false false
  simp only [encodeContents, decodeContents]
  simp only at hf
  rw [hf.1, e1]
  simp only [hf.2.1, List.append_nil] at e2 ⊢
  rw [e2]

def encodeField (s : SorSnpnSiLs) : Bytes := lv2Enc encodeContents s
def parseField : Parser SorSnpnSiLs := lv2Parser decodeContents
end SorSnpnSiLs


/-! ## SOR transparent container (9.11.3.51) -/

/-- PLMN ID and access technology identifier (five octets, figure 9.11.3.51.3); the
access technology identifier is kept as its two octets (TS 31.102 clause 4.2.5). -/
structure PlmnAt where
  plmn : PlmnId
  act : UInt8 × UInt8
  deriving Repr, DecidableEq

namespace PlmnAt
def encode (x : PlmnAt) : Bytes := x.plmn.encode ++ [x.act.1, x.act.2]
def parse : Parser PlmnAt
  | a :: b :: c :: d :: e :: r => (PlmnId.decode [a, b, c]).map fun p => (⟨p, (d, e)⟩, r)
  | _ => none
theorem parse_encode (x : PlmnAt) (r : Bytes) : parse (x.encode ++ r) = some (x, r) := by
  obtain ⟨p, d, e⟩ := x
  obtain ⟨a, b, c, h1, h2⟩ := PlmnId.encode_eq p
  simp [encode, parse, h1, h2]
theorem encode_ne (x : PlmnAt) : x.encode ≠ [] := by simp [encode, PlmnId.encode]
end PlmnAt

/-- Additional parameters of the steering of roaming information (octet o and the
fields it announces). `storeCmci` is the "store SOR-CMCI in ME" indicator (SSCMI). -/
structure SorAdditional where
  storeCmci : Bool
  cmci : Option (List SorCmciRule)
  snpnSi : Option SorSnpnSi
  snpnSiLs : Option SorSnpnSiLs
  deriving Repr, DecidableEq

/-- Body of the steering of roaming information after the counter. -/
inductive SorBody where
  /-- List type "secured packet" (TS 31.115), at least zero octets. -/
  | securedPacket (packet : Bytes)
  /-- List type "PLMN ID and access technology list": the list when the list indication
  is 1 (at most 16 entries), `none` for the HPLMN indication that no change is needed;
  and the additional parameters, when AP is 1. -/
  | plmnList (list : Option (List PlmnAt)) (additional : Option SorAdditional)
  deriving Repr, DecidableEq

/-- Value part of the SOR transparent container (octets 4 to n). -/
inductive SorContainer where
  /-- SOR data type "0": steering of roaming information with SOR-MAC-I AUSF (16 octets),
  Counter SOR and the body. -/
  | steering (ack : Bool) (macAusf : Bytes) (counter : Fin 65536) (body : SorBody)
  /-- SOR data type "1": acknowledgement with the ME support indicators (MSSI, MSSNPNSI,
  MSSNPNSILS) and SOR-MAC-I UE (16 octets). -/
  | acknowledgement (mssi mssnpnsi mssnpnsils : Bool) (macUe : Bytes)
  deriving Repr, DecidableEq

namespace SorContainer

def encodePlmnList (l : List PlmnAt) : Bytes := l.flatMap PlmnAt.encode

def encodeAdditional (a : SorAdditional) : Bytes :=
  flagsOctet a.cmci.isSome a.storeCmci a.snpnSi.isSome a.snpnSiLs.isSome false false false false ::
    (encOpt SorCmciRule.encodeField a.cmci ++ encOpt SorSnpnSi.encodeField a.snpnSi ++
      encOpt SorSnpnSiLs.encodeField a.snpnSiLs)

def encodeBody : SorBody → Bytes
  | .securedPacket p => p
  | .plmnList l none => encOpt encodePlmnList l
  | .plmnList l (some a) =>
    encOpt (lv1Enc encodePlmnList) l ++ encodeAdditional a

def encode : SorContainer → Bytes
  | .steering ack mac c body =>
    flagsOctet false
      (match body with | .plmnList (some _) _ => true | _ => false)
      (match body with | .plmnList _ _ => true | _ => false)
      ack
      (match body with | .plmnList _ (some _) => true | _ => false) false false false ::
      (mac ++ encCounter c.val ++ encodeBody body)
  | .acknowledgement a b c mac => flagsOctet true a b c false false false false :: mac

def parseAdditional : Parser SorAdditional := fun r =>
  match r with
  | [] => none
  | o :: r1 =>
    match parseOpt (bit o 1) SorCmciRule.parseField r1 with
    | none => none
    | some (c, r2) =>
      match parseOpt (bit o 3) SorSnpnSi.parseField r2 with
      | none => none
      | some (si, r3) =>
        match parseOpt (bit o 4) SorSnpnSiLs.parseField r3 with
        | none => none
        | some (ls, r4) => some (⟨bit o 2, c, si, ls⟩, r4)

def decodeSteering (h : UInt8) (rest : Bytes) : Option SorBody :=
  if bit h 3 then
    if bit h 5 then
      match parseOpt (bit h 2) (lv1Parser (decodeAll PlmnAt.parse)) rest with
      | none => none
      | some (l, r1) =>
        match parseAdditional r1 with
        | some (a, []) => some (.plmnList l (some a))
        | _ => none
    else if bit h 2 then (decodeAll PlmnAt.parse rest).map fun l => .plmnList (some l) none
    else if rest = [] then some (.plmnList none none) else none
  else some (.securedPacket rest)

def decode : Bytes → Option SorContainer
  | [] => none
  | h :: r =>
    if bit h 1 then
      if r.length = 16 then some (.acknowledgement (bit h 2) (bit h 3) (bit h 4) r) else none
    else
      match parseOctets 16 r with
      | none => none
      | some (mac, c1 :: c2 :: rest) =>
        (decodeSteering h rest).map fun body =>
          .steering (bit h 4) mac ⟨(c1.toNat * 256 + c2.toNat) % 65536, Nat.mod_lt _ (by omega)⟩ body
      | some (_, _) => none


def AdditionalWf (a : SorAdditional) : Prop :=
  (∀ rs, a.cmci = some rs → (∀ r ∈ rs, r.Wf) ∧
    (rs.flatMap (lv2Enc SorCmciRule.encodeContents)).length < 65536) ∧
  (∀ x, a.snpnSi = some x → x.Wf ∧ x.encodeContents.length < 65536) ∧
  (∀ x, a.snpnSiLs = some x → x.Wf ∧ x.encodeContents.length < 65536)

def BodyWf : SorBody → Prop
  | .securedPacket _ => True
  | .plmnList l none => ∀ x, l = some x → x.length ≤ 16
  | .plmnList l (some a) => (∀ x, l = some x → x.length ≤ 16) ∧ AdditionalWf a

/-- 16-octet MACs, at most 16 PLMN entries, nested fields that fit their length
indicators; the whole IE has at most 65535 octets of contents. -/
def Wf (c : SorContainer) : Prop :=
  c.encode.length ≤ 65535 ∧
  match c with
  | .steering _ mac _ body => mac.length = 16 ∧ BodyWf body
  | .acknowledgement _ _ _ mac => mac.length = 16

theorem parseAdditional_enc (a : SorAdditional) (h : AdditionalWf a) (r : Bytes) :
    parseAdditional (encodeAdditional a ++ r) = some (a, r) := by
  obtain ⟨sc, c, si, ls⟩ := a
  obtain ⟨h1, h2, h3⟩ := h
  have hf := bit_flagsOctet c.isSome sc si.isSome ls.isSome false false false false
  have e1 := parseOpt_enc (p := SorCmciRule.parseField) (enc := SorCmciRule.encodeField) c
    (fun x hx r => SorCmciRule.parseField_enc x (h1 x hx).1 (h1 x hx).2 r)
    (encOpt SorSnpnSi.encodeField si ++ (encOpt SorSnpnSiLs.encodeField ls ++ r))
  have e2 := parseOpt_enc (p := SorSnpnSi.parseField) (enc := SorSnpnSi.encodeField) si
    (fun x hx r => SorSnpnSi.parseField_enc x (h2 x hx).1 (h2 x hx).2 r)
    (encOpt SorSnpnSiLs.encodeField ls ++ r)
  have e3 := parseOpt_enc (p := SorSnpnSiLs.parseField) (enc := SorSnpnSiLs.encodeField) ls
    (fun x hx r => by
      have := lv2Parser_enc' (dec := SorSnpnSiLs.decodeContents) (enc := SorSnpnSiLs.encodeContents)
        (x := x) (SorSnpnSiLs.decodeContents_encodeContents x (h3 x hx).1) (h3 x hx).2 r
      simpa [SorSnpnSiLs.parseField, SorSnpnSiLs.encodeField] using this) r
  simp only at hf
  simp only [encodeAdditional, parseAdditional, List.cons_append, List.append_assoc]
  rw [hf.1, e1]
  simp only
  rw [hf.2.2.1, e2]
  simp only
  rw [hf.2.2.2.1, e3]
  simp [hf.2.1]


theorem counter_rt (v : Fin 65536) :
    ((octet (v.val / 256)).toNat * 256 + (octet v.val).toNat) % 65536 = v.val := by
  have h1 : (octet (v.val / 256)).toNat = v.val / 256 := toNat_octet (by omega)
  have h2 : (octet v.val).toNat = v.val % 256 := by simp [octet, UInt8.toNat_ofNat]
  rw [h1, h2]; omega

theorem length_encodePlmnList (l : List PlmnAt) : (encodePlmnList l).length = 5 * l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [encodePlmnList, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih]; simp [PlmnAt.encode, PlmnId.encode]; omega

theorem decode_encode (c : SorContainer) (h : c.Wf) : decode c.encode = some c := by
  obtain ⟨_, h⟩ := h
  cases c with
  | acknowledgement a b d mac =>
    have hf := bit_flagsOctet true a b d false false false false
    simp only at hf h
    simp [encode, decode, hf, h]
  | steering ack mac cnt body =>
    obtain ⟨hm, hb⟩ := h
    have hc := counter_rt cnt
    have hp : ∀ rest : Bytes, parseOctets 16 (mac ++ (encCounter cnt.val ++ rest))
        = some (mac, octet (cnt.val / 256) :: octet cnt.val :: rest) := by
      intro rest
      have := parseOctets_enc (x := mac) (n := 16) hm (octet (cnt.val / 256) :: octet cnt.val :: rest)
      simpa [encCounter, List.append_assoc] using this
    cases body with
    | securedPacket pk =>
      have hf := bit_flagsOctet false false false ack false false false false
      simp only [encode, encodeBody, decode]
      generalize flagsOctet false false false ack false false false false = hd at hf ⊢
      obtain ⟨b1, b2, b3, b4, b5, -⟩ := hf
      simp [b1, b3, b4, hp, hc, decodeSteering]
    | plmnList l ao =>
      cases ao with
      | none =>
        cases l with
        | none =>
          have hf := bit_flagsOctet false false true ack false false false false
          simp only [encode, encodeBody, decode]
          generalize flagsOctet false false true ack false false false false = hd at hf ⊢
          obtain ⟨b1, b2, b3, b4, b5, -⟩ := hf
          have hp0 := hp []
          simp only [List.append_nil] at hp0
          simp [b1, b2, b3, b4, b5, hp0, hc, decodeSteering, encOpt]
        | some x =>
          have hf := bit_flagsOctet false true true ack false false false false
          have hdec := decodeAll_flatMap PlmnAt.parse_encode PlmnAt.encode_ne x
          simp only [encode, encodeBody, decode]
          generalize flagsOctet false true true ack false false false false = hd at hf ⊢
          obtain ⟨b1, b2, b3, b4, b5, -⟩ := hf
          simp [b1, b2, b3, b4, b5, hp, hc, decodeSteering, encOpt, encodePlmnList, hdec]
      | some a =>
        obtain ⟨hl, ha⟩ := hb
        have e2 := parseAdditional_enc a ha []
        simp only [List.append_nil] at e2
        cases l with
        | none =>
          have hf := bit_flagsOctet false false true ack true false false false
          simp only [encode, encodeBody, decode]
          generalize flagsOctet false false true ack true false false false = hd at hf ⊢
          obtain ⟨b1, b2, b3, b4, b5, -⟩ := hf
          simp [b1, b2, b3, b4, b5, hp, hc, decodeSteering, encOpt, parseOpt, e2]
        | some x =>
          have hf := bit_flagsOctet false true true ack true false false false
          have e1 := lv1Parser_enc' (dec := decodeAll PlmnAt.parse) (enc := encodePlmnList)
            (decodeAll_flatMap PlmnAt.parse_encode PlmnAt.encode_ne x)
            (by have := length_encodePlmnList x; have := hl x rfl; omega) (encodeAdditional a)
          simp only [encode, encodeBody, decode]
          generalize flagsOctet false true true ack true false false false = hd at hf ⊢
          obtain ⟨b1, b2, b3, b4, b5, -⟩ := hf
          simp [b1, b2, b3, b4, b5, hp, hc, decodeSteering, encOpt, parseOpt, e1, e2]

end SorContainer


/-- MNC coding in the SNPN identity and GIN: BCD, two or three digits, digit 3 coded
`1111` for two-digit MNCs (the digits are `Fin 10` and an absent third digit is the filler). -/
@[req "REQ-24501-9.11.3.51-009" "REQ-24501-9.11.3.51-010" "REQ-24501-9.11.3.51-011"
  "REQ-24501-9.11.3.51-013" "REQ-24501-9.11.3.51-014" "REQ-24501-9.11.3.51-015"]
theorem snpnIdentity_mnc_coding (s : SnpnIdentity) (h : s.plmn.mnc3 = none) :
    ∃ a b c, s.plmn.encode = [a, b, c] ∧ hi b = filler :=
  PlmnId.mnc_two_digits_filler s.plmn h

-- Acknowledgement with MSSI set: header 0b0000_0011.
example : (SorContainer.acknowledgement true false false (List.replicate 16 0)).encode =
    3 :: List.replicate 16 0 := by decide
-- Steering of roaming information with a PLMN list (PLMN 001/01, access technology 0x8000),
-- acknowledgement requested: header 0b0000_1110, counter 1.
example : (SorContainer.steering true (List.replicate 16 0) 1
    (.plmnList (some [⟨⟨(0, 0, 1), 0, 1, none⟩, (0x80, 0)⟩]) none)).encode =
    0x0E :: (List.replicate 16 0 ++ [0, 1, 0x00, 0xF1, 0x10, 0x80, 0x00]) := by decide
example : SorContainer.decode (0x0E :: (List.replicate 16 0 ++ [0, 1, 0x00, 0xF1, 0x10, 0x80, 0x00])) =
    some (.steering true (List.replicate 16 0) 1
      (.plmnList (some [⟨⟨(0, 0, 1), 0, 1, none⟩, (0x80, 0)⟩]) none)) := by decide

-- waived: REQ-24501-9.11.3.51-012 "may": the TAC field is a free 3-octet value (opaque here)

/-! ## UE parameters update transparent container (9.11.3.53A) -/

/-- A routing indicator of one to four decimal digits; unused digit positions are coded
`1111` (two octets, digit 1 in bits 4 to 1 of the first octet). -/
inductive RoutingIndicator where
  | d1 (a : Fin 10)
  | d2 (a b : Fin 10)
  | d3 (a b c : Fin 10)
  | d4 (a b c d : Fin 10)
  deriving Repr, DecidableEq

namespace RoutingIndicator
def encode : RoutingIndicator → Bytes
  | d1 a => [ofNibbles filler (digitNibble a), 0xFF]
  | d2 a b => [ofNibbles (digitNibble b) (digitNibble a), 0xFF]
  | d3 a b c => [ofNibbles (digitNibble b) (digitNibble a), ofNibbles filler (digitNibble c)]
  | d4 a b c d =>
    [ofNibbles (digitNibble b) (digitNibble a), ofNibbles (digitNibble d) (digitNibble c)]

def decode : Bytes → Option RoutingIndicator
  | [x, y] =>
    match nibbleDigit? (lo x), nibbleDigit? (hi x), nibbleDigit? (lo y), nibbleDigit? (hi y) with
    | some a, some b, some c, some d => some (d4 a b c d)
    | some a, some b, some c, none => if hi y = filler then some (d3 a b c) else none
    | some a, some b, none, none => if y = 0xFF then some (d2 a b) else none
    | some a, none, none, none => if hi x = filler ∧ y = 0xFF then some (d1 a) else none
    | _, _, _, _ => none
  | _ => none

theorem nd_filler : nibbleDigit? filler = none := by decide
theorem hi_ff : hi (0xFF : UInt8) = filler := by decide
theorem lo_ff : lo (0xFF : UInt8) = filler := by decide

theorem decode_encode (r : RoutingIndicator) : decode r.encode = some r := by
  cases r <;> simp [encode, decode, nd_filler, hi_ff, lo_ff]
end RoutingIndicator

theorem Nssai.encode_length_le (n : Nssai) : n.encode.length ≤ 9 * n.items.length := by
  obtain ⟨xs⟩ := n
  induction xs with
  | nil => simp [Nssai.encode]
  | cons x xs ih =>
    have h1 := Nssai.length_snssai_le x
    simp only [Nssai.encode, List.flatMap_cons, List.length_append, lv1Enc, encLen1,
      List.length_cons] at ih ⊢
    omega

/-- A UE parameters update data set. -/
inductive UpuDataSet where
  /-- Type "0001": routing indicator update data, a secured packet (TS 31.115). -/
  | routingIndicatorUpdate (securedPacket : Bytes)
  /-- Type "0010": default configured NSSAI, coded as the value part of the NSSAI IE. -/
  | defaultConfiguredNssai (nssai : Nssai)
  /-- Type "0011": disaster roaming information update data: DREI (bit 1), AOL (bit 2),
  DREIEPS (bit 3). -/
  | disasterRoaming (drei aol dreieps : Bool)
  /-- Type "0100": ME routing indicator update data. -/
  | meRoutingIndicator (ri : RoutingIndicator)
  /-- Type "0101": protected UE parameters update header information; the UPU data type
  is set to "0". -/
  | protectedHeader (ack reg : Bool)
  deriving Repr, DecidableEq

namespace UpuDataSet

def typeCode : UpuDataSet → Fin 16
  | routingIndicatorUpdate _ => 1 | defaultConfiguredNssai _ => 2 | disasterRoaming .. => 3
  | meRoutingIndicator _ => 4 | protectedHeader .. => 5

def encodeValue : UpuDataSet → Bytes
  | routingIndicatorUpdate p => p
  | defaultConfiguredNssai n => n.encode
  | disasterRoaming a b c => [flagsOctet a b c false false false false false]
  | meRoutingIndicator ri => ri.encode
  | protectedHeader ack reg => [flagsOctet false ack reg false false false false false]

/-- All other data set types are reserved (rejected). -/
def decodeValue (t : Fin 16) (v : Bytes) : Option UpuDataSet :=
  match t with
  | 1 => some (routingIndicatorUpdate v)
  | 2 => (Nssai.decode 16 v).map defaultConfiguredNssai
  | 3 => match v with | [o] => some (disasterRoaming (bit o 1) (bit o 2) (bit o 3)) | _ => none
  | 4 => (RoutingIndicator.decode v).map meRoutingIndicator
  | 5 => match v with | [o] => some (protectedHeader (bit o 2) (bit o 3)) | _ => none
  | _ => none

/-- Octet with spare bits 8 to 5 and the data set type, then a two-octet length and the value. -/
def encode (d : UpuDataSet) : Bytes := ofNibbles 0 d.typeCode :: lv2Enc encodeValue d

def parse : Parser UpuDataSet
  | [] => none
  | o :: r => lv2Parser (decodeValue (lo o)) r

def Wf : UpuDataSet → Prop
  | routingIndicatorUpdate p => p.length < 65536
  | defaultConfiguredNssai n => n.items.length ≤ 16
  | _ => True

theorem parse_encode (d : UpuDataSet) (h : d.Wf) (r : Bytes) : parse (d.encode ++ r) = some (d, r) := by
  cases d with
  | routingIndicatorUpdate p =>
    have := lv2Parser_enc' (dec := decodeValue 1) (enc := encodeValue) (x := routingIndicatorUpdate p)
      (by simp [decodeValue, encodeValue]) (by simpa [encodeValue] using (show p.length < 65536 from h)) r
    simpa [encode, parse, typeCode] using this
  | defaultConfiguredNssai n =>
    have h' : n.items.length ≤ 16 := h
    have hl := Nssai.encode_length_le n
    have := lv2Parser_enc' (dec := decodeValue 2) (enc := encodeValue)
      (x := defaultConfiguredNssai n)
      (by simp [decodeValue, encodeValue, Nssai.decode_encode_of_le n h']) (by simp [encodeValue]; omega) r
    simpa [encode, parse, typeCode] using this
  | disasterRoaming a b c =>
    have hf := bit_flagsOctet a b c false false false false false
    have := lv2Parser_enc' (dec := decodeValue 3) (enc := encodeValue)
      (x := disasterRoaming a b c) (by simp [decodeValue, encodeValue, hf]) (by simp [encodeValue]) r
    simpa [encode, parse, typeCode] using this
  | meRoutingIndicator ri =>
    have := lv2Parser_enc' (dec := decodeValue 4) (enc := encodeValue)
      (x := meRoutingIndicator ri) (by simp [decodeValue, encodeValue, RoutingIndicator.decode_encode])
      (by cases ri <;> simp [encodeValue, RoutingIndicator.encode]) r
    simpa [encode, parse, typeCode] using this
  | protectedHeader ack reg =>
    have hf := bit_flagsOctet false ack reg false false false false false
    have := lv2Parser_enc' (dec := decodeValue 5) (enc := encodeValue)
      (x := protectedHeader ack reg) (by simp [decodeValue, encodeValue, hf]) (by simp [encodeValue]) r
    simpa [encode, parse, typeCode] using this

theorem encode_ne (d : UpuDataSet) : d.encode ≠ [] := by simp [encode]
end UpuDataSet


/-- Value part of the UE parameters update transparent container (octets 4 to n). -/
inductive UpuContainer where
  /-- UPU data type "0": REG (bit 3) and ACK (bit 2) in the header, UPU-MAC-I AUSF
  (16 octets), Counter UPU and the UE parameters update list. -/
  | list (ack reg : Bool) (macAusf : Bytes) (counter : Fin 65536) (sets : List UpuDataSet)
  /-- UPU data type "1": acknowledgement with UHP (bit 2) and UPU-MAC-I UE (16 octets). -/
  | acknowledgement (uhp : Bool) (macUe : Bytes)
  deriving Repr, DecidableEq

namespace UpuContainer

def encode : UpuContainer → Bytes
  | .list ack reg mac c sets =>
    flagsOctet false ack reg false false false false false ::
      (mac ++ (encCounter c.val ++ sets.flatMap UpuDataSet.encode))
  | .acknowledgement uhp mac => flagsOctet true uhp false false false false false false :: mac

def decode : Bytes → Option UpuContainer
  | [] => none
  | h :: r =>
    if bit h 1 then
      if r.length = 16 then some (.acknowledgement (bit h 2) r) else none
    else
      match parseOctets 16 r with
      | some (mac, c1 :: c2 :: rest) =>
        (decodeAll UpuDataSet.parse rest).map fun sets =>
          .list (bit h 2) (bit h 3) mac ⟨(c1.toNat * 256 + c2.toNat) % 65536, Nat.mod_lt _ (by omega)⟩
            sets
      | _ => none

def Wf : UpuContainer → Prop
  | .list _ _ mac _ sets => mac.length = 16 ∧ ∀ d ∈ sets, d.Wf
  | .acknowledgement _ mac => mac.length = 16

theorem decode_encode (c : UpuContainer) (h : c.Wf) : decode c.encode = some c := by
  cases c with
  | acknowledgement uhp mac =>
    have hf := bit_flagsOctet true uhp false false false false false false
    simp only [encode, decode]
    generalize flagsOctet true uhp false false false false false false = hd at hf ⊢
    obtain ⟨b1, b2, -⟩ := hf
    simp [b1, b2, show mac.length = 16 from h]
  | list ack reg mac cnt sets =>
    obtain ⟨hm, hs⟩ := h
    have hc := SorContainer.counter_rt cnt
    have hf := bit_flagsOctet false ack reg false false false false false
    have hp : parseOctets 16 (mac ++ (encCounter cnt.val ++ sets.flatMap UpuDataSet.encode))
        = some (mac, octet (cnt.val / 256) :: octet cnt.val :: sets.flatMap UpuDataSet.encode) := by
      have := parseOctets_enc (x := mac) (n := 16) hm
        (octet (cnt.val / 256) :: octet cnt.val :: sets.flatMap UpuDataSet.encode)
      simpa [encCounter, List.append_assoc] using this
    have hd := decodeAll_flatMap_mem UpuDataSet.encode_ne sets
      (fun x hx r => UpuDataSet.parse_encode x (hs x hx) r)
    simp only [encode, decode]
    generalize flagsOctet false ack reg false false false false false = hd' at hf ⊢
    obtain ⟨b1, b2, b3, -⟩ := hf
    simp [b1, b2, b3, hp, hc, hd]

end UpuContainer

-- Acknowledgement with UHP set: header 0b0000_0011 (UPU data type 1, UHP 1).
example : (UpuContainer.acknowledgement true (List.replicate 16 0)).encode =
    3 :: List.replicate 16 0 := by decide
-- UPU list with the default configured NSSAI {SST 1}: data set type 2, length 2, value 01 01;
-- ACK requested (bit 2): header 0b0000_0010.
example : (UpuContainer.list true false (List.replicate 16 0) 7
    [.defaultConfiguredNssai ⟨[SNssai.sst 1]⟩]).encode =
    2 :: (List.replicate 16 0 ++ [0, 7, 0x02, 0x00, 0x02, 0x01, 0x01]) := by decide
-- ME routing indicator 1234.
example : (UpuDataSet.meRoutingIndicator (.d4 1 2 3 4)).encode = [0x04, 0, 2, 0x21, 0x43] := by decide

end FiveGLean.TS24501.IE.Mm2
