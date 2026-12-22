/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24502.Codec

/-!
# TS 24.502 clause 9.3.2: EAP-5G messages

EAP expanded type messages (RFC 3748 clause 5.7) with 3GPP Vendor-Id 10415 and
Vendor-Type 3, their AN-parameters and Extended-AN-parameters.
-/

namespace FiveGLean.TS24502.Eap5g

open FiveGLean.Spec FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24502

/-! ## Parameter lists -/

/-- A type, length and value parameter; the length takes `k` octets (1 for AN-parameters,
2 for Extended-AN-parameters). -/
structure Param where
  type : UInt8
  value : Bytes
  deriving DecidableEq, Repr

def encodeParam (k : Nat) (p : Param) : Bytes := p.type :: beEncode k p.value.length ++ p.value

def encodeParams (k : Nat) (ps : List Param) : Bytes := ps.flatMap (encodeParam k)

def decodeParams (k : Nat) : Nat → Bytes → Option (List Param)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, t :: rest =>
    if k ≤ rest.length then
      let n := beDecode (rest.take k)
      let v := rest.drop k
      if n ≤ v.length then
        (decodeParams k fuel (v.drop n)).map (⟨t, v.take n⟩ :: ·)
      else none
    else none

theorem decodeParams_encode (k : Nat) (ps : List Param)
    (h : ∀ p ∈ ps, p.value.length < 256 ^ k) (fuel : Nat) (hf : ps.length ≤ fuel) :
    decodeParams k fuel (encodeParams k ps) = some ps := by
  induction ps generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons p ps ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hp := h p (by simp)
      have := ih (fun q hq => h q (by simp [hq])) fuel (by simpa using hf)
      simp only [encodeParams, List.flatMap_cons, encodeParam, List.cons_append,
        List.append_assoc, decodeParams]
      rw [ite_eq_left (by simp), List.take_left' (by simp), List.drop_left' (by simp),
        beDecode_beEncode_of_lt hp, ite_eq_left (by simp), List.drop_left, List.take_left]
      simp only [encodeParams] at this
      rw [this]; rfl

/-! ## AN-parameters of EAP-Response/5G-NAS -/

/-- GUAMI type values (table 9.3.2.2.2-3). -/
inductive GuamiType where
  | native5gGuti | from4gGuti
  deriving DecidableEq, Repr

/-- The access network parameters a UE sends. -/
inductive AnParam where
  | guami (g : Guami)
  | selectedPlmn (p : PlmnIdIe)
  | requestedNssai (n : FiveGLean.TS24501.IE.Mm2.Nssai)
  | establishmentCause (c : EstablishmentCause)
  | selectedNid (n : FiveGLean.TS23003.Nid)
  | ueIdentity (i : FiveGLean.TS24501.IE.Mm1.MobileIdentity)
  | onboardingIndication
  | guamiType (t : GuamiType)
  deriving DecidableEq, Repr

namespace AnParam

def toParam : AnParam → Param
  | guami g => ⟨1, g.encode⟩
  | selectedPlmn p => ⟨2, p.encode⟩
  | requestedNssai n => ⟨3, n.encode⟩
  | establishmentCause c => ⟨4, c.encode⟩
  | selectedNid n => ⟨5, NidIe.encode n⟩
  | ueIdentity i => ⟨6, i.encode⟩
  | onboardingIndication => ⟨7, []⟩
  | guamiType .native5gGuti => ⟨8, [1]⟩
  | guamiType .from4gGuti => ⟨8, [2]⟩

/-- A receiver ignores parameters of spare type and spare GUAMI type values
(`none`). -/
@[req "REQ-24502-9.3.2.2.2-003" "REQ-24502-9.3.2.2.2-004" "REQ-24502-9.3.2.2.2-005"]
def ofParam (p : Param) : Option AnParam :=
  match p.type.toNat with
  | 1 => (Guami.decode p.value).map guami
  | 2 => (FiveGLean.TS24501.IE.Mm2.PlmnId.decode p.value).map selectedPlmn
  | 3 => (FiveGLean.TS24501.IE.Mm2.Nssai.decode 8 p.value).map requestedNssai
  | 4 => (EstablishmentCause.decode p.value).map establishmentCause
  | 5 => (NidIe.decode p.value).map selectedNid
  | 6 => (FiveGLean.TS24501.IE.Mm1.MobileIdentity.decode p.value).map ueIdentity
  | 7 => if p.value = [] then some onboardingIndication else none
  | 8 =>
    match p.value with
    | [1] => some (guamiType .native5gGuti)
    | [2] => some (guamiType .from4gGuti)
    | _ => none
  | _ => none

/-- The sender only uses the specified, non spare, parameter types. -/
@[req "REQ-24502-9.3.2.2.2-002"]
theorem toParam_not_spare (a : AnParam) : 1 ≤ a.toParam.type.toNat ∧ a.toParam.type.toNat ≤ 8 := by
  cases a with
  | guamiType t => cases t <;> exact ⟨by decide, by decide⟩
  | _ => constructor <;> simp [toParam]

theorem spare_type_ignored (p : Param) (h : p.type.toNat = 0 ∨ 8 < p.type.toNat) :
    ofParam p = none := by
  unfold ofParam
  split <;> first | rfl | omega

/-- The received list of AN-parameters, spare ones dropped. -/
def ofList (ps : List Param) : List AnParam := ps.filterMap ofParam

/-- Well formed for transmission: the value part fits the one octet length. -/
def Wf (a : AnParam) : Prop :=
  match a with
  | requestedNssai n => n.items.length ≤ 8
  | ueIdentity i => i.wf ∧ i.encode.length < 256
  | _ => True

theorem ofParam_toParam (a : AnParam) (h : a.Wf) : ofParam a.toParam = some a := by
  cases a with
  | guami g => simp [toParam, ofParam, Guami.decode_encode]
  | selectedPlmn p => simp [toParam, ofParam, FiveGLean.TS24501.IE.Mm2.PlmnId.decode_encode]
  | requestedNssai n =>
    simp [toParam, ofParam, FiveGLean.TS24501.IE.Mm2.Nssai.decode_encode_of_le n h]
  | establishmentCause c => simp [toParam, ofParam, EstablishmentCause.decode_encode]
  | selectedNid n => simp [toParam, ofParam, NidIe.decode_encode]
  | ueIdentity i =>
    simp [toParam, ofParam, FiveGLean.TS24501.IE.Mm1.MobileIdentity.decode_encode i h.1]
  | onboardingIndication => rfl
  | guamiType t => cases t <;> rfl

end AnParam

/-- Extended-AN-parameters only carry the UE identity (type 6); other types are spare:
not sent, and ignored on reception. -/
@[req "REQ-24502-9.3.2.2.2-006" "REQ-24502-9.3.2.2.2-007"]
def extendedIdentity (p : Param) : Option FiveGLean.TS24501.IE.Mm1.MobileIdentity :=
  if p.type = 6 then FiveGLean.TS24501.IE.Mm1.MobileIdentity.decode p.value else none

/-! ## AN-parameters of EAP-Request/5G-Notification -/

/-- TNGF contact information: the address type follows the parameter type. -/
def toContact (a : IpAddr) : Param := ⟨if a.isV4 then 1 else 2, a.bytes⟩

/-- Spare parameter types are ignored. -/
@[req "REQ-24502-9.3.2.2.5-002" "REQ-24502-9.3.2.2.5-003"]
def ofContact (p : Param) : Option IpAddr :=
  match IpAddr.ofBytes p.value with
  | some a => if p.type = (if a.isV4 then 1 else 2) then some a else none
  | none => none

@[req "REQ-24502-9.3.2.2.5-001"]
theorem toContact_not_spare (a : IpAddr) : (toContact a).type = 1 ∨ (toContact a).type = 2 := by
  cases a <;> simp [toContact, IpAddr.isV4]

theorem ofContact_toContact (a : IpAddr) : ofContact (toContact a) = some a := by
  simp [ofContact, toContact, IpAddr.ofBytes_bytes]

/-! ## Messages -/

/-- An EAP-5G message body. -/
inductive Body where
  | start
  | requestNas (nas : Bytes)
  | responseNas (an : List Param) (nas : Bytes) (extended : List Param)
  | stop
  | notification (an : List Param)
  | notificationAck
  deriving DecidableEq, Repr

structure Msg where
  identifier : UInt8
  body : Body
  deriving DecidableEq, Repr

/-- EAP code: 1 request, 2 response. -/
def Body.code : Body → UInt8
  | .start | .requestNas _ | .notification _ => 1
  | .responseNas .. | .stop | .notificationAck => 2

/-- Message-Id: 5G-Start 1, 5G-NAS 2, 5G-Notification 3, 5G-Stop 4. -/
def Body.messageId : Body → UInt8
  | .start => 1
  | .requestNas _ | .responseNas .. => 2
  | .notification _ | .notificationAck => 3
  | .stop => 4

/-- A two octet length followed by the field. -/
def lv2 (b : Bytes) : Bytes := beEncode 2 b.length ++ b

def unlv2 (b : Bytes) : Option (Bytes × Bytes) :=
  if 2 ≤ b.length then
    let n := beDecode (b.take 2)
    let v := b.drop 2
    if n ≤ v.length then some (v.take n, v.drop n) else none
  else none

theorem unlv2_lv2 (b rest : Bytes) (h : b.length < 65536) :
    unlv2 (lv2 b ++ rest) = some (b, rest) := by
  unfold unlv2 lv2
  rw [List.append_assoc, ite_eq_left (by simp), List.take_left' (by simp), List.drop_left' (by simp),
    beDecode_beEncode_of_lt (by simpa using h), ite_eq_left (by simp), List.take_left, List.drop_left]

/-- The octets after the Spare octet. The optional Extensions field is never sent. -/
@[req "REQ-24502-9.3.2.2.2-001"]
def Body.payload : Body → Bytes
  | .start | .stop | .notificationAck => []
  | .requestNas nas => lv2 nas
  | .responseNas an nas ext =>
    lv2 (encodeParams 1 an) ++ lv2 nas ++ (if ext = [] then [] else lv2 (encodeParams 2 ext))
  | .notification an => lv2 (encodeParams 1 an)

/-- The fixed header: code, identifier, total length, type 254, Vendor-Id 10415,
Vendor-Type 3, Message-Id and a spare octet set to zero. -/
@[req "REQ-24502-9.3.2.1-001"]
def encode (m : Msg) : Bytes :=
  let p := m.body.payload
  [m.body.code, m.identifier] ++ beEncode 2 (14 + p.length) ++
    [254, 0x00, 0x28, 0xAF, 0, 0, 0, 3, m.body.messageId, 0] ++ p

def params (k : Nat) (b : Bytes) : Option (List Param) := decodeParams k b.length b

/-- Trailing Extensions octets are ignored. -/
def decodeBody (code mid : UInt8) (p : Bytes) : Option Body :=
  match code, mid with
  | 1, 1 => some .start
  | 2, 4 => some .stop
  | 2, 3 => some .notificationAck
  | 1, 2 => (unlv2 p).map fun (nas, _) => .requestNas nas
  | 1, 3 => (unlv2 p).bind fun (an, _) => (params 1 an).map .notification
  | 2, 2 =>
    (unlv2 p).bind fun (an, r) =>
      (unlv2 r).bind fun (nas, r') =>
        (params 1 an).bind fun an' =>
          if r' = [] then some (.responseNas an' nas [])
          else (unlv2 r').bind fun (ext, _) => (params 2 ext).map (.responseNas an' nas)
  | _, _ => none

/-- The spare octet is ignored by the receiver. -/
@[req "REQ-24502-9.3.2.1-002"]
def decode : Bytes → Option Msg
  | code :: ident :: l1 :: l2 :: 254 :: 0x00 :: 0x28 :: 0xAF :: 0 :: 0 :: 0 :: 3 :: mid ::
      _spare :: p =>
    if beDecode [l1, l2] = 14 + p.length then (decodeBody code mid p).map (⟨ident, ·⟩) else none
  | _ => none

def ParamsWf (k : Nat) (ps : List Param) : Prop :=
  (∀ p ∈ ps, p.value.length < 256 ^ k) ∧ (encodeParams k ps).length < 65536

def Body.Wf : Body → Prop
  | .requestNas nas => nas.length < 65536
  | .responseNas an nas ext => ParamsWf 1 an ∧ nas.length < 65536 ∧ ParamsWf 2 ext
  | .notification an => ParamsWf 1 an
  | _ => True

theorem length_le_encodeParams (k : Nat) (ps : List Param) :
    ps.length ≤ (encodeParams k ps).length := by
  induction ps with
  | nil => simp [encodeParams]
  | cons p ps ih =>
    simp only [encodeParams, List.flatMap_cons, List.length_append, List.length_cons] at *
    have : 1 ≤ (encodeParam k p).length := by simp [encodeParam]
    omega

theorem params_encode (k : Nat) (ps : List Param) (h : ParamsWf k ps) :
    params k (encodeParams k ps) = some ps :=
  decodeParams_encode k ps h.1 _ (length_le_encodeParams k ps)

theorem encodeParams_eq_nil (k : Nat) (ps : List Param) (h : encodeParams k ps = []) :
    ps = [] := by
  have := length_le_encodeParams k ps
  rw [h] at this
  exact List.length_eq_zero_iff.mp (by simpa using this)

theorem decodeBody_payload (b : Body) (h : b.Wf) :
    decodeBody b.code b.messageId b.payload = some b := by
  cases b with
  | start => rfl
  | stop => rfl
  | notificationAck => rfl
  | requestNas nas =>
    have := unlv2_lv2 nas [] h
    rw [List.append_nil] at this
    simp [decodeBody, Body.code, Body.messageId, Body.payload, this]
  | notification an =>
    have := unlv2_lv2 (encodeParams 1 an) [] h.2
    rw [List.append_nil] at this
    simp [decodeBody, Body.code, Body.messageId, Body.payload, this, params_encode 1 an h]
  | responseNas an nas ext =>
    obtain ⟨ha, hn, he⟩ := h
    by_cases hx : ext = []
    · subst hx
      have h2 := unlv2_lv2 nas [] hn
      rw [List.append_nil] at h2
      simp [decodeBody, Body.code, Body.messageId, Body.payload, unlv2_lv2 _ _ ha.2, h2,
        params_encode 1 an ha]
    · have h3 := unlv2_lv2 (encodeParams 2 ext) [] he.2
      rw [List.append_nil] at h3
      have hne : lv2 (encodeParams 2 ext) ≠ [] := by simp [lv2, beEncode]
      simp [decodeBody, Body.code, Body.messageId, Body.payload, hx, unlv2_lv2 _ _ ha.2,
        unlv2_lv2 _ _ hn, params_encode 1 an ha, hne, h3, params_encode 2 ext he]

theorem decode_encode (m : Msg) (hw : m.body.Wf) (hl : 14 + m.body.payload.length < 65536) :
    decode (encode m) = some m := by
  obtain ⟨i, b⟩ := m
  have hn : beDecode [octet ((14 + b.payload.length) / 256 % 256),
      octet ((14 + b.payload.length) % 256)] = 14 + b.payload.length := by
    have := beDecode_beEncode_of_lt (k := 2) (n := 14 + b.payload.length) (by simpa using hl)
    simpa [beEncode] using this
  simp [encode, decode, beEncode, hn, decodeBody_payload b hw]

end FiveGLean.TS24502.Eap5g
