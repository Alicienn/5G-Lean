/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Codec
import FiveGLean.TS23003.Nai
import FiveGLean.TS29561.DnAuth

/-!
# TS 29.561 clause 11.3: 3GPP RADIUS vendor specific sub-attributes

The sub-attributes that are added or changed for 5G, as octets: a type octet, a length octet
that counts the two header octets, then the value. Every encoder has a round trip theorem.

Two places of the clause contradict themselves; `ambiguities.md` records the reading used
(AMB-2956101 for 3GPP-VLAN-Handling, AMB-2956102 for 3GPP-UE-MAC-Address).
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec FiveGLean.Core FiveGLean.Core.Bytes

/-! ## The sub-attribute envelope -/

/-- A 3GPP sub-attribute. -/
structure Vsa where
  type : Nat
  value : Bytes
  deriving DecidableEq, Repr

/-- The type fits an octet and the value, with the two header octets, fits the length octet. -/
def Vsa.wf (v : Vsa) : Prop := v.type < 256 ∧ v.value.length + 2 < 256

def Vsa.encode (v : Vsa) : Bytes :=
  octet v.type :: octet (v.value.length + 2) :: v.value

def Vsa.decode : Bytes → Option (Vsa × Bytes)
  | t :: l :: rest =>
    if 2 ≤ l.toNat ∧ l.toNat - 2 ≤ rest.length then
      some (⟨t.toNat, rest.take (l.toNat - 2)⟩, rest.drop (l.toNat - 2))
    else none
  | _ => none

theorem Vsa.decode_encode (v : Vsa) (rest : Bytes) (h : v.wf) :
    Vsa.decode (v.encode ++ rest) = some (v, rest) := by
  obtain ⟨ht, hl⟩ := h
  have e1 : (octet v.type).toNat = v.type := toNat_octet ht
  have e2 : (octet (v.value.length + 2)).toNat = v.value.length + 2 := toNat_octet hl
  simp [Vsa.encode, Vsa.decode, e1, e2]

/-- The multiple instances of a sub-attribute. -/
def Vsa.decodeAll (n : Nat) (b : Bytes) : List Vsa :=
  match n, Vsa.decode b with
  | n + 1, some (v, rest) => v :: Vsa.decodeAll n rest
  | _, _ => []

/-! ## One octet values: PDU Session Id, RSN, pair id and Line-Type -/

/-- 3GPP-Session-Id (128), 3GPP-RSN (131) and 3GPP-Session-Pair-Id (132) are one octet. -/
def byteAttr (type n : Nat) : Vsa := ⟨type, [octet n]⟩

theorem byteAttr_length (t n : Nat) : (byteAttr t n).encode.length = 3 := rfl

theorem byteAttr_value (t n : Nat) (h : n < 256) :
    (byteAttr t n).value.map UInt8.toNat = [n] := by
  simp [byteAttr, toNat_octet h]

/-- The wireline type of 3GPP-Line-Type (123). -/
inductive LineType where
  | dsl
  | pon
  deriving DecidableEq, Repr

@[req "REQ-29561-11.3.1-035" "REQ-29561-11.3.1-036" "REQ-29561-11.3.1-037"
  "REQ-29561-11.3.1-038"]
def LineType.encode : LineType → Vsa
  | .dsl => byteAttr 123 0
  | .pon => byteAttr 123 1

def LineType.decode (v : Vsa) : Option LineType :=
  match v.type, v.value with
  | 123, [b] => if b.toNat = 0 then some .dsl else if b.toNat = 1 then some .pon else none
  | _, _ => none

theorem LineType.decode_encode (t : LineType) : LineType.decode t.encode = some t := by
  cases t <;> rfl

/-! ## S-NSSAI (125) -/

/-- SST, then the 3 octet Slice Differentiator when there is one. -/
structure SliceAttr where
  sst : UInt8
  sd : Option (UInt8 × UInt8 × UInt8)
  deriving DecidableEq, Repr

def SliceAttr.encode (s : SliceAttr) : Vsa :=
  ⟨125, s.sst :: (match s.sd with | some (a, b, c) => [a, b, c] | none => [])⟩

def SliceAttr.decode (v : Vsa) : Option SliceAttr :=
  match v.type, v.value with
  | 125, [sst] => some ⟨sst, none⟩
  | 125, [sst, a, b, c] => some ⟨sst, some (a, b, c)⟩
  | _, _ => none

/-- Round trip. The length is 3 without an SD and 6 with it. -/
theorem SliceAttr.decode_encode (s : SliceAttr) :
    SliceAttr.decode s.encode = some s ∧
      s.encode.encode.length = if s.sd.isSome then 6 else 3 := by
  obtain ⟨sst, sd⟩ := s
  cases sd <;> exact ⟨rfl, rfl⟩

/-! ## VLAN identifiers (119) and VLAN handling (134) -/

/-- A 12 bit VLAN id in the high nibble of octet 3 and in octet 4, the low nibble of octet 3
being zero. -/
@[req "REQ-29561-11.3.1-026"]
def vlanIdAttr (vid : Nat) : Vsa := ⟨119, [octet (vid / 256 * 16), octet (vid % 256)]⟩

def vlanIdDecode (v : Vsa) : Option Nat :=
  match v.type, v.value with
  | 119, [a, b] => if a.toNat % 16 = 0 then some (a.toNat / 16 * 256 + b.toNat) else none
  | _, _ => none

theorem vlanId_roundTrip (vid : Nat) (h : vid < 4096) :
    vlanIdDecode (vlanIdAttr vid) = some vid ∧ (vlanIdAttr vid).encode.length = 4 := by
  have h1 : (octet (vid / 256 * 16)).toNat = vid / 256 * 16 := toNat_octet (by omega)
  have h2 : (octet (vid % 256)).toNat = vid % 256 := toNat_octet (by omega)
  refine ⟨?_, rfl⟩
  simp only [vlanIdDecode, vlanIdAttr, h1, h2]
  rw [ite_eq_left (by omega)]
  congr 1; omega

/-- A VLAN tag (16 bits) in octets 3 and 4, its type (1 C-Tag, 2 S-Tag) in bits 8 and 7 of
octet 5. See AMB-2956101 for the layout. -/
@[req "REQ-29561-11.3.1-044" "REQ-29561-11.3.1-045" "REQ-29561-11.3.1-046"
  "REQ-29561-11.3.1-047"]
def vlanHandlingAttr (h : VlanHandling) : Vsa :=
  ⟨134, beEncode 2 h.tag ++ [octet ((if h.sTag then 2 else 1) * 64)]⟩

/-- Type values 0 and 3 are ignored. -/
@[req "REQ-29561-11.3.1-048"]
def vlanHandlingDecode (v : Vsa) : Option VlanHandling :=
  match v.type, v.value with
  | 134, [a, b, c] =>
    if c.toNat / 64 = 1 then some ⟨beDecode [a, b], false⟩
    else if c.toNat / 64 = 2 then some ⟨beDecode [a, b], true⟩
    else none
  | _, _ => none

theorem vlanHandling_roundTrip (h : VlanHandling) (ht : h.tag < 65536) :
    vlanHandlingDecode (vlanHandlingAttr h) = some h := by
  obtain ⟨tag, s⟩ := h
  have e : beEncode 2 tag = [octet (tag / 256 % 256), octet (tag % 256)] := by
    simp [beEncode]
  have d : beDecode [octet (tag / 256 % 256), octet (tag % 256)] = tag := by
    rw [← e, beDecode_beEncode_of_lt (k := 2) (by simpa using ht)]
  cases s <;>
    simp [vlanHandlingDecode, vlanHandlingAttr, e, d,
      toNat_octet (n := 64) (by decide), toNat_octet (n := 128) (by decide)]

theorem vlanHandling_type_ignored (a b : UInt8) (c : UInt8)
    (h : c.toNat / 64 = 0 ∨ c.toNat / 64 = 3) : vlanHandlingDecode ⟨134, [a, b, c]⟩ = none := by
  simp only [vlanHandlingDecode]
  rcases h with h | h <;> rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Replacing the earlier list with the received one, for MAC and VLAN lists (at most 16) and
VLAN handling (at most 2). -/
def replaceWith {α : Type} (max : Nat) (old received : List α) : List α :=
  if received.isEmpty || max < received.length then old else received

@[req "REQ-29561-11.3.1-015" "REQ-29561-11.3.1-028" "REQ-29561-11.3.1-051"]
theorem replaceWith_full_list {α : Type} (n : Nat) (old new : List α) (h : new ≠ [])
    (hl : new.length ≤ n) : replaceWith n old new = new := by
  unfold replaceWith
  rw [ite_eq_right (by cases new <;> simp_all)]

/-- At most 16 MAC or VLAN identifiers per CoA or Access-Accept, and at most 2 VLAN handling
attributes. -/
@[req "REQ-29561-11.3.1-014" "REQ-29561-11.3.1-027" "REQ-29561-11.3.1-050"
  "REQ-29561-11.3.1-049"]
def fitsMessage (macs vlans handling : Nat) : Bool :=
  decide (macs ≤ 16) && decide (vlans ≤ 16) && decide (handling ≤ 2)

/-- In a request or interim update the SMF may send several MAC addresses, those in use. -/
@[req "REQ-29561-11.3.1-016"]
def macAttrs (macs : List (List UInt8)) : List Vsa := macs.map (⟨111, ·⟩)

theorem macAttrs_length (m : List (List UInt8)) (h : ∀ x ∈ m, x.length = 6) :
    ∀ v ∈ macAttrs m, v.encode.length = 8 := by
  intro v hv
  simp only [macAttrs, List.mem_map] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  simp [Vsa.encode, h x hx]

/-! ## Session AMBR (114 and 116) -/

/-- The DN-AAA sends the v2 attribute when `eSessionAMBR` is supported and applicable,
otherwise the older one that gives the same value to both directions. -/
@[req "REQ-29561-11.3.1-020"]
def ambrAttrType (eSessionAmbr applicable : Bool) : Nat :=
  if eSessionAmbr && applicable then 116 else 114

/-- Octet 3 of the v2 attribute: bit 1 says that the UL AMBR is present, bit 2 the DL one. -/
structure AmbrV2 where
  ul : Option Bytes
  dl : Option Bytes
  deriving DecidableEq, Repr

/-- A present field is a two octet length then the value; an absent one is absent. -/
def AmbrV2.field : Option Bytes → Bytes
  | some v => beEncode 2 v.length ++ v
  | none => []

@[req "REQ-29561-11.3.1-018" "REQ-29561-11.3.1-019"]
def AmbrV2.encode (a : AmbrV2) : Vsa :=
  ⟨116, octet ((if a.ul.isSome then 1 else 0) + (if a.dl.isSome then 2 else 0)) ::
    (AmbrV2.field a.ul ++ AmbrV2.field a.dl)⟩

/-- Read a field when the flag says so. -/
def AmbrV2.readField (present : Bool) (b : Bytes) : Option (Option Bytes × Bytes) :=
  if present then
    let n := beDecode (b.take 2)
    if 2 ≤ b.length ∧ n ≤ (b.drop 2).length then
      some (some ((b.drop 2).take n), (b.drop 2).drop n)
    else none
  else some (none, b)

def AmbrV2.decode (v : Vsa) : Option AmbrV2 :=
  match v.type, v.value with
  | 116, f :: rest => do
    let (ul, r) ← AmbrV2.readField (f.toNat % 2 == 1) rest
    let (dl, _) ← AmbrV2.readField (f.toNat / 2 % 2 == 1) r
    pure ⟨ul, dl⟩
  | _, _ => none

theorem AmbrV2.readField_field (o : Option Bytes) (rest : Bytes)
    (h : ∀ v ∈ o, v.length < 65536) :
    AmbrV2.readField o.isSome (AmbrV2.field o ++ rest) = some (o, rest) := by
  cases o with
  | none => rfl
  | some v =>
    have hv : v.length < 65536 := h v rfl
    have hb : (beEncode 2 v.length).length = 2 := length_beEncode _ _
    have hd : beDecode (beEncode 2 v.length) = v.length :=
      beDecode_beEncode_of_lt (k := 2) (by simpa using hv)
    simp [AmbrV2.readField, AmbrV2.field, List.append_assoc, hb, hd]

theorem AmbrV2.decode_encode (a : AmbrV2) (hu : ∀ v ∈ a.ul, v.length < 65536)
    (hd : ∀ v ∈ a.dl, v.length < 65536) : AmbrV2.decode a.encode = some a := by
  obtain ⟨ul, dl⟩ := a
  have key1 := AmbrV2.readField_field ul (AmbrV2.field dl) hu
  have key2 := AmbrV2.readField_field dl [] hd
  rw [List.append_nil] at key2
  have flags : (octet ((if ul.isSome then 1 else 0) + (if dl.isSome then 2 else 0))).toNat =
      (if ul.isSome then 1 else 0) + (if dl.isSome then 2 else 0) :=
    toNat_octet (by split <;> split <;> omega)
  have f1 : (((if ul.isSome then 1 else 0) + (if dl.isSome then 2 else 0)) % 2 == 1) =
      ul.isSome := by cases ul <;> cases dl <;> simp
  have f2 : (((if ul.isSome then 1 else 0) + (if dl.isSome then 2 else 0)) / 2 % 2 == 1) =
      dl.isSome := by cases ul <;> cases dl <;> simp
  simp only [AmbrV2.decode, AmbrV2.encode, flags, f1, f2, key1]
  rw [show (some (ul, AmbrV2.field dl) >>= fun x =>
      AmbrV2.readField dl.isSome x.2 >>= fun y => pure (⟨x.1, y.1⟩ : AmbrV2)) =
      (AmbrV2.readField dl.isSome (AmbrV2.field dl) >>= fun y => pure (⟨ul, y.1⟩ : AmbrV2))
      from rfl, key2]
  rfl

/-! ## Supported features (117) and IP address pool (118) -/

/-- Vendor ID, Feature-List-ID and Feature List, four octets each. -/
structure FeatureAttr where
  vendor : Nat
  listId : Nat
  features : Nat
  deriving DecidableEq, Repr

def FeatureAttr.encode (a : FeatureAttr) : Vsa :=
  ⟨117, beEncode 4 a.vendor ++ beEncode 4 a.listId ++ beEncode 4 a.features⟩

def FeatureAttr.decode (v : Vsa) : Option FeatureAttr :=
  if v.type = 117 ∧ v.value.length = 12 then
    some ⟨beDecode (v.value.take 4), beDecode ((v.value.drop 4).take 4),
      beDecode (v.value.drop 8)⟩
  else none

theorem FeatureAttr.decode_encode (a : FeatureAttr) (h1 : a.vendor < 256 ^ 4)
    (h2 : a.listId < 256 ^ 4) (h3 : a.features < 256 ^ 4) :
    FeatureAttr.decode a.encode = some a := by
  obtain ⟨v, l, f⟩ := a
  have e1 := length_beEncode 4 v
  have e2 := length_beEncode 4 l
  have e3 := length_beEncode 4 f
  have t1 : (beEncode 4 v ++ beEncode 4 l ++ beEncode 4 f).take 4 = beEncode 4 v := by
    rw [List.append_assoc, List.take_left' e1]
  have t2 : ((beEncode 4 v ++ beEncode 4 l ++ beEncode 4 f).drop 4).take 4 = beEncode 4 l := by
    rw [List.append_assoc, List.drop_left' e1, List.take_left' e2]
  have t3 : (beEncode 4 v ++ beEncode 4 l ++ beEncode 4 f).drop 8 = beEncode 4 f := by
    rw [List.drop_left' (by simp [e1, e2])]
  unfold FeatureAttr.encode FeatureAttr.decode
  rw [ite_eq_left ⟨rfl, by simp [e1, e2, e3]⟩, t1, t2, t3, beDecode_beEncode_of_lt h1,
    beDecode_beEncode_of_lt h2, beDecode_beEncode_of_lt h3]

/-- The attribute may be in the initial Access-Request and in the initial Access-Challenge or
Access-Accept. -/
inductive RadiusMessage where
  | accessRequest
  | accessChallenge
  | accessAccept
  | other
  deriving DecidableEq, Repr

@[req "REQ-29561-11.3.1-021"]
def featuresAllowedIn (m : RadiusMessage) (initial : Bool) : Bool :=
  initial && (m == .accessRequest || m == .accessChallenge || m == .accessAccept)

/-- The IP version of a pool id: both, IPv4 or IPv6; 3 is reserved. -/
inductive PoolVersion where
  | both
  | v4
  | v6
  deriving DecidableEq, Repr

def PoolVersion.value : PoolVersion → Nat
  | .both => 0
  | .v4 => 1
  | .v6 => 2

structure PoolAttr where
  version : PoolVersion
  id : Bytes
  deriving DecidableEq, Repr

def PoolAttr.encode (p : PoolAttr) : Vsa :=
  ⟨118, octet p.version.value :: (beEncode 2 p.id.length ++ p.id)⟩

def PoolAttr.decode (v : Vsa) : Option PoolAttr :=
  match v.type, v.value with
  | 118, f :: rest =>
    let n := beDecode (rest.take 2)
    let id := (rest.drop 2).take n
    let ver := match f.toNat % 4 with
      | 0 => some PoolVersion.both
      | 1 => some PoolVersion.v4
      | 2 => some PoolVersion.v6
      | _ => none
    if id.length = n then ver.map (fun x => ⟨x, id⟩) else none
  | _, _ => none

theorem PoolAttr.decode_encode (p : PoolAttr) (h : p.id.length < 65536) :
    PoolAttr.decode p.encode = some p := by
  obtain ⟨ver, id⟩ := p
  have hb : (beEncode 2 id.length).length = 2 := length_beEncode _ _
  have hd : beDecode (beEncode 2 id.length) = id.length :=
    beDecode_beEncode_of_lt (k := 2) (by simpa using h)
  have hv : (octet ver.value).toNat = ver.value := toNat_octet (by cases ver <;> decide)
  simp only [PoolAttr.encode, PoolAttr.decode, hv, List.take_left' hb, List.drop_left' hb, hd,
    List.take_length]
  cases ver <;> rfl

/-- The SMF asks the DN-AAA for addresses from the pools it determined; the answer says which
one it used. -/
@[req "REQ-29561-11.3.1-022" "REQ-29561-11.3.1-023" "REQ-29561-11.3.1-024"]
def poolChosen (requested : List PoolAttr) (assignedFrom : Bytes) : Option PoolAttr :=
  requested.find? (·.id == assignedFrom)

theorem poolChosen_requested (r : List PoolAttr) (i : Bytes) (p : PoolAttr)
    (h : poolChosen r i = some p) : p ∈ r := List.mem_of_find?_eq_some h

/-- Accounting messages that carry a Framed-IP-Address or Framed-IPv6-Prefix carry the pool
too. -/
@[req "REQ-29561-11.3.1-025"]
def poolInAccounting (hasFramedAddress : Bool) (pool : PoolAttr) : List Vsa :=
  if hasFramedAddress then [pool.encode] else []

/-! ## Identifiers of the access line and place -/

/-- 3GPP-NAI carries an NAI, `username@realm` (TS 23.003 clause 14.3). -/
@[req "REQ-29561-11.3.1-017"]
def naiAttr (n : FiveGLean.TS23003.Nai.Nai) : List Char := n.toChars

theorem naiAttr_parses (n : FiveGLean.TS23003.Nai.Nai) (h : '@' ∉ n.username) :
    FiveGLean.TS23003.Nai.Nai.parse? (naiAttr n) = some n :=
  FiveGLean.TS23003.Nai.Nai.parse?_toChars n h

/-- The HFC node identifier has at most 6 characters; the GLI at most 150 bytes, base64
encoded; the GCI is an opaque string in the syntax of a NAI username. -/
@[req "REQ-29561-11.3.1-031"]
def hfcValid (id : List Char) : Bool := decide (id.length ≤ 6)

@[req "REQ-29561-11.3.1-054"]
def gliValid (gli : Bytes) : Bool := decide (gli.length ≤ 150)

@[req "REQ-29561-11.3.1-040" "REQ-29561-11.3.1-041"]
def gciValid (gci : List Char) : Bool := gci.all (FiveGLean.TS23003.Nai.isAtext ·) && !gci.isEmpty

/-- The TNAP identifier is coded like the GTP TWAN Identifier from its octet 5 on, with the
LAII, OPNAI and PLMNI flags of that octet set to zero. -/
@[req "REQ-29561-11.3.1-029"]
def tnapFlags (octet5 : UInt8) : UInt8 := octet5 &&& 0xC7

theorem tnapFlags_clear (b : UInt8) : tnapFlags b &&& 0x38 = 0 := by
  unfold tnapFlags
  rw [UInt8.and_assoc, show (0xC7 : UInt8) &&& 0x38 = 0 by decide]
  exact UInt8.and_zero

/-- Which wireline location attributes an accessing residential gateway type yields. -/
inductive Gateway where
  | crg5g
  | crgFn
  | brg5g
  | brgFn
  | trustedNon3gpp
  | other
  deriving DecidableEq, Repr

/-- The accounting messages, and the Access-Request for 5G gateways, may carry the location:
HFC node id and GCI for cable gateways, GLI and Line-Type for broadband ones, the TNAP
identifier in a trusted non-3GPP network. -/
@[req "REQ-29561-11.3.1-030" "REQ-29561-11.3.1-032" "REQ-29561-11.3.1-033"
  "REQ-29561-11.3.1-039"]
def locationAttrs : Gateway → List Nat
  | .crg5g | .crgFn => [121, 129]
  | .brg5g | .brgFn => [122, 123]
  | .trustedNon3gpp => [120]
  | .other => []

@[req "REQ-29561-11.3.1-034" "REQ-29561-11.3.1-042"]
theorem location_of_gateway :
    (123 : Nat) ∈ locationAttrs .brg5g ∧ (129 : Nat) ∈ locationAttrs .crg5g ∧
      (123 : Nat) ∉ locationAttrs .crg5g := by decide

/-- FN gateways do not put the location in the Access-Request. -/
def inAccessRequest : Gateway → Bool
  | .crg5g | .brg5g | .trustedNon3gpp => true
  | _ => false

/-- The network identifier of an SNPN is only sent together with 3GPP-SGSN-MCC-MNC. -/
@[req "REQ-29561-11.3.1-052"]
def snpnAttrs (mccMnc : Option (List Char)) (nid : Option (List Char)) : List (Nat × List Char) :=
  match mccMnc with
  | some m => (18, m) :: (nid.toList.map (fun n => (124, n)))
  | none => []

theorem nid_only_with_plmn (m n : Option (List Char)) (x : List Char) (h : (124, x) ∈ snpnAttrs m n) :
    ∃ p, (18, p) ∈ snpnAttrs m n := by
  cases m with
  | none => simp [snpnAttrs] at h
  | some v => exact ⟨v, by simp [snpnAttrs]⟩

/-! ## Other attributes (clauses 11.3.2 and 11.3.3) -/

/-- The attributes of a CoA or Disconnect Request are not closed: RFC 5176 and RFC 2865 ones
may be used. -/
@[req "REQ-29561-11.3.2-001" "REQ-29561-11.3.3-001"]
def allowedAttribute (inTable inRfc : Bool) : Bool := inTable || inRfc

/-- User-Name: the one sent in the Access-Accept is preferred, then the one from the UE (PCO),
then a generic one configured per DNN. -/
@[req "REQ-29561-11.3.2-002" "REQ-29561-11.3.2-003"]
def userName (fromAccept fromPco : Option String) (generic : String) : String :=
  (fromAccept.or fromPco).getD generic

theorem userName_accept (a : String) (p : Option String) (g : String) :
    userName (some a) p g = a := rfl

/-- The Calling-Station-Id identifies the UE; what it holds is configurable per DNN. -/
inductive CallingId where
  | msisdn
  | externalId
  deriving DecidableEq, Repr

@[req "REQ-29561-11.3.2-004"]
def callingStationId (configured : CallingId) (msisdn externalId : Option String) :
    Option String :=
  match configured with
  | .msisdn => msisdn
  | .externalId => externalId

end FiveGLean.TS29561
