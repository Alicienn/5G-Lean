/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.SmBase

/-!
# TS 24.501 clause 9.11.4.34: ECS address
-/

namespace FiveGLean.TS24501.IE.Sm

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Spatial validity condition -/

/-- A TAI as in clause 9.11.3.8 from octet 2: PLMN identity (3 octets) and TAC (3 octets). -/
structure Tai where
  plmn : PlmnId
  tac : Bytes
  deriving Repr, DecidableEq

namespace Tai

def wf (t : Tai) : Prop := t.tac.length = 3

def enc (t : Tai) : Bytes := t.plmn.encode ++ t.tac

def dec (bs : Bytes) : Option (Tai × Bytes) :=
  match split? 3 bs with
  | none => none
  | some (p, r) =>
    match PlmnId.decode p with
    | none => none
    | some pl =>
      match split? 3 r with
      | none => none
      | some (t, r') => some (⟨pl, t⟩, r')

theorem dec_enc (t : Tai) (rest : Bytes) (h : t.wf) : dec (enc t ++ rest) = some (t, rest) := by
  obtain ⟨pl, tac⟩ := t
  have hp : pl.encode.length = 3 := by simp [PlmnId.encode]
  have h' : tac.length = 3 := h
  simp only [enc, dec, List.append_assoc]
  rw [split?_append' _ _ _ hp]
  simp only [PlmnId.decode_encode]
  rw [split?_append' _ _ _ h']

end Tai

/-- An MCC of three digits as in a country-wide spatial validity condition: the first digit in
bits 4 to 1 of the first octet, the second in bits 8 to 5, the third in bits 4 to 1 of the
second octet; "bit 5 to bit 8 of the octet b+1 shall be padded with 1". -/
structure Mcc3 where
  d1 : Fin 10
  d2 : Fin 10
  d3 : Fin 10
  deriving Repr, DecidableEq

namespace Mcc3

@[req "REQ-24501-9.11.4.34-004" "REQ-24501-9.11.4.34-005"]
def enc (m : Mcc3) : Bytes :=
  [ofNibbles (PlmnId.fin16 m.d2) (PlmnId.fin16 m.d1), ofNibbles 15 (PlmnId.fin16 m.d3)]

def dec (bs : Bytes) : Option (Mcc3 × Bytes) :=
  match bs with
  | a :: b :: r =>
    match PlmnId.digitOf (lo a), PlmnId.digitOf (hi a), PlmnId.digitOf (lo b) with
    | some d1, some d2, some d3 => if hi b = 15 then some (⟨d1, d2, d3⟩, r) else none
    | _, _, _ => none
  | _ => none

theorem dec_enc (m : Mcc3) (rest : Bytes) : dec (enc m ++ rest) = some (m, rest) := by
  obtain ⟨a, b, c⟩ := m
  simp [enc, dec, PlmnId.digitOf_fin16]

end Mcc3

/-- The spatial validity condition contents, by the type of spatial validity condition (bits 8 to
5 of octet 4): none (0), geographical service area (1, geographical description of TS 23.032,
opaque), tracking areas (2), country-wide MCCs (3); the other values are spare and the receiving
entity ignores the condition (kept as `unknown`). -/
@[req "REQ-24501-9.11.4.34-002"]
inductive Spatial where
  | noCondition
  | geographic (b : Bytes)
  | trackingAreas (l : List Tai)
  | countries (l : List Mcc3)
  | unknown (t : Nat) (b : Bytes)
  deriving Repr, DecidableEq

namespace Spatial

def typeBits : Spatial → Nat
  | noCondition => 0 | geographic _ => 1 | trackingAreas _ => 2 | countries _ => 3
  | unknown t _ => t

def content : Spatial → Bytes
  | noCondition => []
  | geographic b => b
  | trackingAreas l => encodeItems Tai.enc l
  | countries l => encodeItems Mcc3.enc l
  | unknown _ b => b

def wf : Spatial → Prop
  | trackingAreas l => ∀ t ∈ l, t.wf
  | unknown t _ => 4 ≤ t ∧ t < 16
  | _ => True

/-- Decodes the contents for a type of spatial validity condition. -/
def decContent (t : Nat) (b : Bytes) : Option Spatial :=
  match t with
  | 0 => if b = [] then some noCondition else none
  | 1 => some (geographic b)
  | 2 => (decodeAll Tai.dec b).map trackingAreas
  | 3 => (decodeAll Mcc3.dec b).map countries
  | t => some (unknown t b)

theorem decContent_content (s : Spatial) (h : s.wf) : decContent s.typeBits s.content = some s := by
  cases s with
  | noCondition => rfl
  | geographic b => rfl
  | trackingAreas l =>
    have := decodeAll_encodeItems Tai.enc Tai.dec Tai.wf
      (fun t _ => by simp [Tai.enc, PlmnId.encode]) Tai.dec_enc l h
    simp [typeBits, content, decContent, this]
  | countries l =>
    have := decodeAll_encodeItems Mcc3.enc Mcc3.dec (fun _ => True)
      (fun t _ => by simp [Mcc3.enc]) (fun x r _ => Mcc3.dec_enc x r) l (fun _ _ => trivial)
    simp [typeBits, content, decContent, this]
  | unknown t b =>
    obtain ⟨h1, h2⟩ := h
    simp only [typeBits, content, decContent]
    split <;> first | omega | rfl

end Spatial


/-! ## ECS address, authentication methods and supported PLMNs -/

/-- The ECS address (type of ECS address in bits 4 to 1 of octet 4): IPv4 (0), IPv6 (1), FQDN (2;
length octet then the value of clause 19.4.2 of TS 23.003). -/
inductive EcsAddr where
  | ipv4 (a : Bytes)
  | ipv6 (a : Bytes)
  | fqdn (f : Bytes)
  deriving Repr, DecidableEq

namespace EcsAddr

def typeBits : EcsAddr → Nat
  | ipv4 _ => 0 | ipv6 _ => 1 | fqdn _ => 2

def wf : EcsAddr → Prop
  | ipv4 a => a.length = 4
  | ipv6 a => a.length = 16
  | fqdn f => f.length < 256

def enc : EcsAddr → Bytes
  | ipv4 a => a
  | ipv6 a => a
  | fqdn f => lp8 f

def dec (t : Nat) (bs : Bytes) : Option (EcsAddr × Bytes) :=
  match t with
  | 0 => (split? 4 bs).map (fun (a, r) => (ipv4 a, r))
  | 1 => (split? 16 bs).map (fun (a, r) => (ipv6 a, r))
  | 2 => (unlp8 bs).map (fun (f, r) => (fqdn f, r))
  | _ => Option.none

theorem dec_enc (a : EcsAddr) (rest : Bytes) (h : a.wf) : dec a.typeBits (enc a ++ rest) = some (a, rest) := by
  cases a with
  | ipv4 a => simp [typeBits, enc, dec, split?_append' _ _ _ (show a.length = 4 from h)]
  | ipv6 a => simp [typeBits, enc, dec, split?_append' _ _ _ (show a.length = 16 from h)]
  | fqdn f => simp [typeBits, enc, dec, unlp8_lp8 f rest h]

end EcsAddr

/-- ECS authentication methods (octet o): TLSCSCI (bit 1), TLSAI (bit 2), TLSGI (bit 3). -/
structure EcsAuthMethods where
  tlscsci : Bool
  tlsai : Bool
  tlsgi : Bool
  deriving Repr, DecidableEq

namespace EcsAuthMethods

def toByte (a : EcsAuthMethods) : UInt8 := octet (4 * bn a.tlsgi + 2 * bn a.tlsai + bn a.tlscsci)

def ofByte (b : UInt8) : EcsAuthMethods := ⟨flag b 0, flag b 1, flag b 2⟩

theorem ofByte_toByte (a : EcsAuthMethods) : ofByte a.toByte = a := by
  obtain ⟨x, y, z⟩ := a
  have := bn_le x; have := bn_le y; have := bn_le z
  simp only [toByte, ofByte, flag_octet_iff, EcsAuthMethods.mk.injEq]
  omega

end EcsAuthMethods

/-- Supported PLMN information (figure 9.11.4.34.5): PLMN identity and the ECSP identifiers
(UTF-8 strings), each with a two-octet length. -/
structure SupportedPlmn where
  plmn : PlmnId
  ecsps : List Bytes
  deriving Repr, DecidableEq

namespace SupportedPlmn

def ecspEnc (b : Bytes) : Bytes := lp16 b

def ecspDec (bs : Bytes) : Option (Bytes × Bytes) := unlp16 bs

def wf (s : SupportedPlmn) : Prop :=
  (∀ e ∈ s.ecsps, e.length < 65536) ∧ (s.plmn.encode ++ encodeItems ecspEnc s.ecsps).length < 65536

def enc (s : SupportedPlmn) : Bytes := lp16 (s.plmn.encode ++ encodeItems ecspEnc s.ecsps)

def dec (bs : Bytes) : Option (SupportedPlmn × Bytes) :=
  match unlp16 bs with
  | none => none
  | some (c, r) =>
    match split? 3 c with
    | none => none
    | some (p, items) =>
      match PlmnId.decode p with
      | none => none
      | some pl =>
        match decodeAll ecspDec items with
        | none => none
        | some es => some (⟨pl, es⟩, r)

theorem dec_enc (s : SupportedPlmn) (rest : Bytes) (h : s.wf) : dec (enc s ++ rest) = some (s, rest) := by
  obtain ⟨pl, es⟩ := s
  obtain ⟨h1, h2⟩ := h
  have hp : pl.encode.length = 3 := by simp [PlmnId.encode]
  simp only [enc, dec]
  rw [unlp16_lp16 _ _ h2]
  simp only []
  rw [split?_append' _ _ _ hp]
  simp only [PlmnId.decode_encode]
  rw [decodeAll_encodeItems ecspEnc ecspDec (fun e => e.length < 65536)
    (fun e _ => by simp [ecspEnc, lp16_ne]) (fun e r he => by simp [ecspEnc, ecspDec, unlp16_lp16 e r he])
    es h1]

end SupportedPlmn


/-- A typed ECS address IE. The spatial validity condition contents (two-octet length and
contents, octets a+1 to n) are optional, as are the octet m with the EAMI and ESPILI bits, the
ECS authentication methods (iff EAMI) and the ECS supported PLMNs information list (iff ESPILI);
octet m is present iff one of the two fields is. -/
structure EcsAddress where
  addr : EcsAddr
  spatial : Option Spatial
  auth : Option EcsAuthMethods
  plmns : Option (List SupportedPlmn)
  deriving Repr, DecidableEq

/-- The ECS address IE: either typed, or with the type of ECS address "unspecified" (1111), in
which case "the remaining fields of ECS address information element shall be passed to the upper
layers" (they are not interpreted: `rest`). -/
inductive EcsAddressIe where
  | typed (e : EcsAddress)
  | unspecified (spatialType : Fin 16) (rest : Bytes)
  deriving Repr, DecidableEq

namespace EcsAddress

def spatialBits (e : EcsAddress) : Nat := (e.spatial.map Spatial.typeBits).getD 0

def head (e : EcsAddress) : UInt8 := octet (16 * e.spatialBits + e.addr.typeBits)

def mPart (e : EcsAddress) : Bytes :=
  match e.auth, e.plmns with
  | Option.none, Option.none => []
  | _, _ =>
    octet (2 * bn e.plmns.isSome + bn e.auth.isSome) ::
      ((e.auth.map EcsAuthMethods.toByte).toList ++
        (e.plmns.map (fun l => lp16 (encodeItems SupportedPlmn.enc l))).getD [])

def enc (e : EcsAddress) : Bytes :=
  e.head :: (e.addr.enc ++ ((e.spatial.map (fun s => lp16 s.content)).getD [] ++ e.mPart))

/-- Well-formedness: field widths, the spatial type fits four bits, the octet m is only possible
after the spatial validity condition, and every length fits its indicator. -/
def wf (e : EcsAddress) : Prop :=
  e.addr.wf ∧ (∀ s, e.spatial = some s → s.wf ∧ s.typeBits < 16 ∧ s.content.length < 65536) ∧
  ((e.auth.isSome ∨ e.plmns.isSome) → e.spatial.isSome) ∧
  (∀ l, e.plmns = some l → (∀ p ∈ l, p.wf) ∧ (encodeItems SupportedPlmn.enc l).length < 65536)

def decTail (spT : Nat) (r1 : Bytes) :
    Option (Option Spatial × Option EcsAuthMethods × Option (List SupportedPlmn)) :=
  if r1 = [] then some (Option.none, Option.none, Option.none)
  else
    match unlp16 r1 with
    | Option.none => Option.none
    | some (c, r2) =>
      match Spatial.decContent spT c with
      | Option.none => Option.none
      | some s =>
        match r2 with
        | [] => some (some s, Option.none, Option.none)
        | m :: r3 =>
          match optByte (flag m 0) r3 with
          | Option.none => Option.none
          | some (a, r4) =>
            if flag m 1 then
              match unlp16 r4 with
              | Option.none => Option.none
              | some (pc, []) =>
                match decodeAll SupportedPlmn.dec pc with
                | Option.none => Option.none
                | some l => some (some s, a.map EcsAuthMethods.ofByte, some l)
              | _ => Option.none
            else if r4 = [] then some (some s, a.map EcsAuthMethods.ofByte, Option.none)
            else Option.none

theorem flag_m0 (p a : Bool) : flag (octet (2 * bn p + bn a)) 0 = a := by
  have := bn_le p; have := bn_le a
  rw [flag_octet_iff]; omega

theorem flag_m1 (p a : Bool) : flag (octet (2 * bn p + bn a)) 1 = p := by
  have := bn_le p; have := bn_le a
  rw [flag_octet_iff]; omega

theorem f_o2_0 : flag (octet 2) 0 = false := by decide
theorem f_o2_1 : flag (octet 2) 1 = true := by decide
theorem f_o1_0 : flag (octet 1) 0 = true := by decide
theorem f_o1_1 : flag (octet 1) 1 = false := by decide
theorem f_o3_0 : flag (octet 3) 0 = true := by decide
theorem f_o3_1 : flag (octet 3) 1 = true := by decide

theorem lp16_append_ne (b r : Bytes) : lp16 b ++ r ≠ [] := by simp [lp16, be16_eq]

theorem decTail_enc (e : EcsAddress) (h : e.wf) :
    decTail e.spatialBits ((e.spatial.map (fun s => lp16 s.content)).getD [] ++ e.mPart) =
      some (e.spatial, e.auth, e.plmns) := by
  obtain ⟨addr, sp, au, pl⟩ := e
  obtain ⟨_, h2, h3, h4⟩ := h
  dsimp only at h2 h3 h4
  rcases sp with _ | s
  · have ha : au = none := by
      cases au with
      | none => rfl
      | some _ => exact absurd (h3 (Or.inl rfl)) (by simp)
    have hp : pl = none := by
      cases pl with
      | none => rfl
      | some _ => exact absurd (h3 (Or.inr rfl)) (by simp)
    subst ha; subst hp
    simp [spatialBits, mPart, decTail]
  · obtain ⟨hs, hty, hlen⟩ := h2 s rfl
    have hd := Spatial.decContent_content s hs
    simp only [spatialBits, Option.map_some, Option.getD_some]
    rcases au with _ | a <;> rcases pl with _ | l
    · simp [mPart, decTail, lp16_append_ne, lp16_ne, unlp16_lp16' _ hlen, f_o2_0, f_o2_1, f_o1_0, f_o1_1, f_o3_0, f_o3_1, unlp16_lp16 _ _ hlen, hd]
    · obtain ⟨hl1, hl2⟩ := h4 l rfl
      have hd2 := decodeAll_encodeItems SupportedPlmn.enc SupportedPlmn.dec SupportedPlmn.wf
        (fun x _ => by simp [SupportedPlmn.enc, lp16_ne]) SupportedPlmn.dec_enc l hl1
      simp [mPart, decTail, lp16_append_ne, lp16_ne, unlp16_lp16' _ hlen, f_o2_0, f_o2_1, f_o1_0, f_o1_1, f_o3_0, f_o3_1, unlp16_lp16 _ _ hlen, hd, flag_m0, flag_m1, optByte_enc,
        unlp16_lp16' _ hl2, hd2, bn]
    · simp [mPart, decTail, lp16_append_ne, lp16_ne, unlp16_lp16' _ hlen, f_o2_0, f_o2_1, f_o1_0, f_o1_1, f_o3_0, f_o3_1, unlp16_lp16 _ _ hlen, hd, flag_m0, flag_m1, optByte_enc,
        EcsAuthMethods.ofByte_toByte, bn]
    · obtain ⟨hl1, hl2⟩ := h4 l rfl
      have hd2 := decodeAll_encodeItems SupportedPlmn.enc SupportedPlmn.dec SupportedPlmn.wf
        (fun x _ => by simp [SupportedPlmn.enc, lp16_ne]) SupportedPlmn.dec_enc l hl1
      simp [mPart, decTail, lp16_append_ne, lp16_ne, unlp16_lp16' _ hlen, f_o2_0, f_o2_1, f_o1_0, f_o1_1, f_o3_0, f_o3_1, unlp16_lp16 _ _ hlen, hd, flag_m0, flag_m1, optByte_enc,
        EcsAuthMethods.ofByte_toByte, unlp16_lp16' _ hl2, hd2, bn]

end EcsAddress

namespace EcsAddressIe

/-- Encoding. -/
def encode : EcsAddressIe → Bytes
  | typed e => e.enc
  | unspecified t rest => octet (16 * t.val + 15) :: rest

/-- "All other values are spare. The receiving entity shall ignore an ECS address IE with type of
ECS address containing a spare value" (the decoding fails). -/
@[req "REQ-24501-9.11.4.34-001"]
def decode : Bytes → Option EcsAddressIe
  | [] => Option.none
  | h :: rest =>
    if fld h 0 4 = 15 then some (unspecified (fin' h 4 4) rest)
    else
      match EcsAddr.dec (fld h 0 4) rest with
      | Option.none => Option.none
      | some (a, r1) =>
        match EcsAddress.decTail (fld h 4 4) r1 with
        | Option.none => Option.none
        | some (sp, au, pl) => some (typed ⟨a, sp, au, pl⟩)

/-- "If the type of ECS address indicates unspecified, then the remaining fields of ECS address
information element shall be passed to the upper layers." -/
@[req "REQ-24501-9.11.4.34-003"]
def passedToUpperLayers : EcsAddressIe → Option Bytes
  | unspecified _ rest => some rest
  | typed _ => Option.none

def wf : EcsAddressIe → Prop
  | typed e => e.wf
  | unspecified _ _ => True

theorem decode_encode (i : EcsAddressIe) (h : i.wf) : decode (encode i) = some i := by
  cases i with
  | unspecified t rest =>
    obtain ⟨t, ht⟩ := t
    simp only [encode, decode, fld_octet, fin']
    have e1 : (16 * t + 15) % 256 / 2 ^ 0 % 2 ^ 4 = 15 := by omega
    have e2 : (16 * t + 15) % 256 / 2 ^ 4 % 2 ^ 4 = t := by omega
    simp only [e1, ite_true]
    congr 3
  | typed e =>
    have hw := h
    obtain ⟨h1, h2, _, _⟩ := hw
    have hsb : e.spatialBits < 16 := by
      rcases hs : e.spatial with _ | s
      · simp [EcsAddress.spatialBits, hs]
      · have := (h2 s hs).2.1
        simp [EcsAddress.spatialBits, hs]; exact this
    have hab : e.addr.typeBits < 3 := by cases e.addr <;> simp [EcsAddr.typeBits]
    have f1 : fld e.head 0 4 = e.addr.typeBits := by
      rw [EcsAddress.head, fld_octet]; omega
    have f2 : fld e.head 4 4 = e.spatialBits := by
      rw [EcsAddress.head, fld_octet]; omega
    have f3 : fin' e.head 4 4 = ⟨e.spatialBits, hsb⟩ := by
      apply Fin.ext; simp only [fin', f2]
    simp only [encode, decode, EcsAddress.enc, f1, f2]
    have hne : e.addr.typeBits ≠ 15 := by omega
    simp only [hne, ite_false]
    rw [EcsAddr.dec_enc e.addr _ h1]
    simp only []
    rw [EcsAddress.decTail_enc e h]

end EcsAddressIe

-- ECS address 192.0.2.10 (IPv4), no spatial validity condition: octet 4 = 0000 0000.
#guard EcsAddressIe.encode (.typed ⟨.ipv4 [192, 0, 2, 10], none, none, none⟩) =
  [0x00, 192, 0, 2, 10]
#guard EcsAddressIe.decode [0x00, 192, 0, 2, 10] =
  some (.typed ⟨.ipv4 [192, 0, 2, 10], none, none, none⟩)
-- FQDN "ecs.example.com" with a country-wide validity (type 3): MCC 001 padded with 1,
-- TLS client/server certificate authentication supported.
#guard EcsAddressIe.encode
    (.typed ⟨.fqdn "ecs.example.com".toUTF8.toList, some (.countries [⟨0, 0, 1⟩]),
      some ⟨true, false, false⟩, none⟩) =
  ([0x32, 15] ++ "ecs.example.com".toUTF8.toList ++ [0x00, 0x02, 0x00, 0xF1, 0x01, 0x01])
-- Reserved type of ECS address (3) is ignored.
#guard EcsAddressIe.decode [0x03, 1, 2, 3, 4] = none
#guard EcsAddressIe.decode [0x1F, 9, 9] = some (.unspecified 1 [9, 9])

end FiveGLean.TS24501.IE.Sm
