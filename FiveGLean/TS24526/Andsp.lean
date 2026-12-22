/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24526.Frames
import FiveGLean.TS24501.IE.Mm2D

/-!
# TS 24.526 clause 5.3: encoding of the ANDSP

The ANDSP information, the WLAN selection policy (WLANSP) and the N3AN node configuration
information, with round-trip theorems. Fields with a reserved type that have their own length
are kept as raw octets; spare bits are written as zero and ignored.

PLMN identities are the three BCD octets of the field. Readings chosen where the figures are
silent are recorded as AMB-2462 and AMB-2463.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS24526

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec
open FiveGLean.TS24501.IE.Mm2 (Nssai)

/-! ## Common fields -/

/-- Fixed-size octet strings. -/
abbrev octets (n : Nat) : Codec Bytes := Codec.fixed n

theorem octets_rt (n : Nat) : (octets n).RoundTrip := Codec.fixed_roundTrip n

/-- A string with a one-octet length and at most `m` octets. -/
def bounded (m : Nat) : Codec Bytes where
  encode v := (lp 1).encode v
  decode := (lp 1).decode
  wf v := v.length ≤ m ∧ v.length < 256

theorem bounded_rt (m : Nat) : (bounded m).RoundTrip := fun v rest h =>
  lp_roundTrip 1 v rest (by simpa [lp] using h.2)

/-- A MAC address, a HESSID or a BSSID: six octets. -/
@[req "REQ-24526-5.3.2-014"]
def bssid : Codec Bytes := octets 6

/-- An SSID: at most 32 octets. -/
@[req "REQ-24526-5.3.2-007" "REQ-24526-5.3.2-009" "REQ-24526-5.3.2-013"]
def ssid : Codec Bytes := bounded 32

/-- An S-NSSAI list coded as the NSSAI IE of TS 24.501 from its second octet. -/
def nssaiList : Codec Nssai where
  encode n := (lp 1).encode n.encode
  decode := do
    let bs ← (lp 1).decode
    match Nssai.decode 16 bs with
    | some n => pure n
    | none => Decoder.fail (.invalid "S-NSSAI list")
  wf n := n.items.length ≤ 16 ∧ n.encode.length < 256

theorem nssaiList_rt : nssaiList.RoundTrip := by
  intro n rest ⟨h, hl⟩
  simp only [nssaiList]
  rw [Decoder.bind_ok (lp_roundTrip 1 n.encode rest (by simpa [lp] using hl))]
  simp only [Nssai.decode_encode_of_le n h]
  rfl

/-- An octet holding a value of bit fields. -/
def bitsOctet {α : Type} (toByte : α → UInt8) (ofByte : UInt8 → α) : Codec α where
  encode x := [toByte x]
  decode := do
    let b ← Decoder.byte
    pure (ofByte b)
  wf x := ofByte (toByte x) = x

theorem bitsOctet_rt {α : Type} (toByte : α → UInt8) (ofByte : UInt8 → α) :
    (bitsOctet toByte ofByte).RoundTrip := by
  intro x rest h
  show Except.ok (ofByte (toByte x), rest) = _
  rw [h]

/-! ## Selection criteria sub entries (figures 5.3.2.4c to 5.3.2.4h) -/

/-- Preferred SSID list sub entry. -/
structure SsidEntry where
  priority : UInt8
  ssid : Option Bytes
  hessid : Option Bytes
  deriving Repr, DecidableEq

/-- WLAN priority, indicator bits (1: SSID, 2: HESSID), then the fields present. -/
def ssidEntryBody : Codec SsidEntry where
  encode e := e.priority :: UInt8.ofNat (e.ssid.isSome.toNat + 2 * e.hessid.isSome.toNat) ::
    (optEncode ssid e.ssid ++ optEncode bssid e.hessid)
  decode := do
    let p ← Decoder.byte
    let f ← Decoder.byte
    let s ← optDecode ssid (f.toNat % 2 == 1)
    let h ← optDecode bssid (f.toNat / 2 % 2 == 1)
    pure ⟨p, s, h⟩
  wf e := optWf ssid e.ssid ∧ optWf bssid e.hessid

theorem ssidEntryBody_rt : ssidEntryBody.RoundTrip := by
  intro e rest ⟨hs, hh⟩
  have f1 : (UInt8.ofNat (e.ssid.isSome.toNat + 2 * e.hessid.isSome.toNat)).toNat % 2 == 1
      ↔ e.ssid.isSome = true := by
    cases e.ssid <;> cases e.hessid <;> simp
  have f2 : (UInt8.ofNat (e.ssid.isSome.toNat + 2 * e.hessid.isSome.toNat)).toNat / 2 % 2 == 1
      ↔ e.hessid.isSome = true := by
    cases e.ssid <;> cases e.hessid <;> simp
  have g1 := Bool.eq_iff_iff.mpr f1
  have g2 := Bool.eq_iff_iff.mpr f2
  simp only [ssidEntryBody, List.cons_append, List.append_assoc]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _), g1, g2,
    Decoder.bind_ok (optDecode_encode (c := ssid) (bounded_rt 32) _ _ hs),
    Decoder.bind_ok (optDecode_encode (c := bssid) (octets_rt 6) _ _ hh)]
  rfl

def ssidEntry : Codec SsidEntry := framed 1 ssidEntryBody

theorem ssidEntry_rt : ssidEntry.RoundTrip := framed_roundTrip ssidEntryBody_rt

/-- Preferred roaming partner: priority, FQDN_Match and country (Hotspot 2.0 nodes). -/
def partner : Codec (UInt8 × Bytes × Bytes) := framed 1 (Codec.octet.seq ((lp 1).seq (lp 1)))

theorem partner_rt : partner.RoundTrip :=
  framed_roundTrip (Codec.seq_roundTrip Codec.octet_roundTrip
    (Codec.seq_roundTrip (lp_roundTrip 1) (lp_roundTrip 1)))

/-- Required protocol and port: the IP protocol (or next header) is always present, then the
port number field with its length. -/
@[req "REQ-24526-5.3.2-008"]
def protoPort : Codec (UInt8 × Bytes) := framed 1 (Codec.octet.seq (lp 1))

theorem protoPort_rt : protoPort.RoundTrip :=
  framed_roundTrip (Codec.seq_roundTrip Codec.octet_roundTrip (lp_roundTrip 1))

/-- Network type of a backhaul threshold; values 2 and 3 are reserved. -/
structure Backhaul where
  networkType : Fin 4
  downlink : Option Bytes
  uplink : Option Bytes
  deriving Repr, DecidableEq

/-- Octet 20 (network type, DLBI in bit 3, ULBI in bit 4) then the bandwidths present; this
sub entry has no length octet (AMB-2462). -/
def backhaul : Codec Backhaul where
  encode e := UInt8.ofNat (e.networkType.val + 4 * e.downlink.isSome.toNat
      + 8 * e.uplink.isSome.toNat) :: (optEncode (octets 4) e.downlink ++ optEncode (octets 4) e.uplink)
  decode := do
    let f ← Decoder.byte
    let d ← optDecode (octets 4) (f.toNat / 4 % 2 == 1)
    let u ← optDecode (octets 4) (f.toNat / 8 % 2 == 1)
    pure ⟨⟨f.toNat % 4, Nat.mod_lt _ (by decide)⟩, d, u⟩
  wf e := optWf (octets 4) e.downlink ∧ optWf (octets 4) e.uplink

theorem backhaul_rt : backhaul.RoundTrip := by
  intro e rest ⟨hd, hu⟩
  obtain ⟨n, d, u⟩ := e
  have key : ∀ (n : Fin 4) (a b : Bool),
      let f := UInt8.ofNat (n.val + 4 * a.toNat + 8 * b.toNat)
      (f.toNat / 4 % 2 == 1) = a ∧ (f.toNat / 8 % 2 == 1) = b ∧ f.toNat % 4 = n.val := by
    intro n a b
    revert n; cases a <;> cases b <;> decide
  obtain ⟨k1, k2, k3⟩ := key n d.isSome u.isSome
  simp only [backhaul, List.cons_append, List.append_assoc]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), k1, k2,
    Decoder.bind_ok (optDecode_encode (octets_rt 4) _ _ hd),
    Decoder.bind_ok (optDecode_encode (octets_rt 4) _ _ hu)]
  simp only [k3]
  rfl

/-- Slice-based TNAN list sub entry. -/
structure Tnan where
  tngfId : Bytes
  slices : Nssai
  ssids : List Bytes
  deriving Repr, DecidableEq

def tnanBody : Codec Tnan where
  encode e := (lp 1).encode e.tngfId ++ (nssaiList.encode e.slices ++ (counted ssid).encode e.ssids)
  decode := do
    let i ← (lp 1).decode
    let s ← nssaiList.decode
    let l ← (counted ssid).decode
    pure ⟨i, s, l⟩
  wf e := (lp 1).wf e.tngfId ∧ nssaiList.wf e.slices ∧ (counted ssid).wf e.ssids

theorem tnanBody_rt : tnanBody.RoundTrip := by
  intro e rest ⟨h1, h2, h3⟩
  simp only [tnanBody, List.append_assoc]
  rw [Decoder.bind_ok (lp_roundTrip 1 _ _ h1), Decoder.bind_ok (nssaiList_rt _ _ h2),
    Decoder.bind_ok (counted_roundTrip (c := ssid) (bounded_rt 32) _ _ h3)]
  rfl

def tnan : Codec Tnan := framed 1 tnanBody

theorem tnan_rt : tnan.RoundTrip := framed_roundTrip tnanBody_rt

/-! ## Selection criteria -/

/-- A selection criteria set (figure 5.3.2.4b). -/
inductive SelSet where
  | ssids (l : List SsidEntry)
  | partners (l : List (UInt8 × Bytes × Bytes))
  | protoPorts (l : List (UInt8 × Bytes))
  | spExclusion (l : List Bytes)
  | backhaul (l : List Backhaul)
  | tnan (l : List Tnan)
  /-- A reserved set type, with its count of sub entries and its octets. -/
  | reserved (type count : Fin 16) (rest : Bytes)
  deriving Repr, DecidableEq

namespace SelSet

/-- Bits 8 to 5: the set type. -/
def typ : SelSet → Nat
  | .ssids _ => 1 | partners _ => 2 | protoPorts _ => 3 | spExclusion _ => 4
  | .backhaul _ => 5 | .tnan _ => 6 | reserved t _ _ => t.val

def count : SelSet → Nat
  | .ssids l => l.length | partners l => l.length | protoPorts l => l.length
  | spExclusion l => l.length | .backhaul l => l.length | .tnan l => l.length
  | reserved _ n _ => n.val

/-- The sub entries. -/
def items : SelSet → Bytes
  | .ssids l => l.flatMap ssidEntry.encode
  | partners l => l.flatMap partner.encode
  | protoPorts l => l.flatMap protoPort.encode
  | spExclusion l => l.flatMap ssid.encode
  | .backhaul l => l.flatMap TS24526.backhaul.encode
  | .tnan l => l.flatMap TS24526.tnan.encode
  | reserved _ _ r => r

def wfItems : SelSet → Prop
  | .ssids l => ∀ x ∈ l, ssidEntry.wf x
  | partners l => ∀ x ∈ l, partner.wf x
  | protoPorts l => ∀ x ∈ l, protoPort.wf x
  | spExclusion l => ∀ x ∈ l, ssid.wf x
  | .backhaul l => ∀ x ∈ l, TS24526.backhaul.wf x
  | .tnan l => ∀ x ∈ l, TS24526.tnan.wf x
  | reserved t _ _ => t.val = 0 ∨ 7 ≤ t.val

/-- The set type and the number of sub entries share octet 19, then the sub entries. -/
def body : Codec SelSet where
  encode s := UInt8.ofNat (16 * s.typ + s.count) :: s.items
  decode := fun bs =>
    match bs with
    | [] => .error (.truncated 1 0)
    | h :: r =>
      let n := h.toNat % 16
      match h.toNat / 16 with
      | 1 => (times ssidEntry.decode n r).map fun p => (.ssids p.1, p.2)
      | 2 => (times partner.decode n r).map fun p => (.partners p.1, p.2)
      | 3 => (times protoPort.decode n r).map fun p => (.protoPorts p.1, p.2)
      | 4 => (times ssid.decode n r).map fun p => (.spExclusion p.1, p.2)
      | 5 => (times TS24526.backhaul.decode n r).map fun p => (.backhaul p.1, p.2)
      | 6 => (times TS24526.tnan.decode n r).map fun p => (.tnan p.1, p.2)
      | _ => .ok (.reserved ⟨h.toNat / 16, by have := h.toNat_lt; omega⟩
          ⟨n, Nat.mod_lt _ (by decide)⟩ r, [])
  wf s := s.wfItems ∧ s.count < 16

theorem header (t n : Nat) (ht : t < 16) (hn : n < 16) :
    (UInt8.ofNat (16 * t + n)).toNat / 16 = t ∧ (UInt8.ofNat (16 * t + n)).toNat % 16 = n := by
  rw [UInt8.toNat_ofNat_of_lt' (by change 16 * t + n < 256; omega)]
  omega

theorem body_endsFrame : Codec.EndsFrame body := by
  intro s ⟨w, hc⟩
  have ht : s.typ < 16 := by
    cases s <;> simp [typ]
  obtain ⟨h1, h2⟩ := header s.typ s.count ht hc
  have run : ∀ {α : Type} {c : Codec α}, c.RoundTrip → ∀ (l : List α), (∀ x ∈ l, c.wf x) →
      times c.decode l.length (l.flatMap c.encode) = .ok (l, []) := by
    intro α c h l wl
    simpa using times_encode h [] l wl
  simp only [body, h1, h2]
  cases s with
  | ssids l => simp only [typ, count, items, run ssidEntry_rt l w]; rfl
  | partners l => simp only [typ, count, items, run partner_rt l w]; rfl
  | protoPorts l => simp only [typ, count, items, run protoPort_rt l w]; rfl
  | spExclusion l => simp only [typ, count, items, run (c := ssid) (bounded_rt 32) l w]; rfl
  | backhaul l => simp only [typ, count, items, run backhaul_rt l w]; rfl
  | tnan l => simp only [typ, count, items, run tnan_rt l w]; rfl
  | reserved t n r =>
    obtain ⟨t, ht'⟩ := t
    obtain ⟨n, hn⟩ := n
    have h : t = 0 ∨ 7 ≤ t := w
    simp only [typ, count, items]
    split <;> first | omega | rfl

def codec : Codec SelSet := framed 2 body

theorem codec_rt : codec.RoundTrip := framed_roundTrip' body_endsFrame

end SelSet

/-- A selection criteria entry (figure 5.3.2.4a). -/
structure Criteria where
  /-- Bits 1 to 5: the lower value is the higher priority. -/
  priority : Fin 32
  /-- Only WLANs of the home operator can match. -/
  homeOnly : Bool
  maxBssLoad : Option Bytes
  sets : List SelSet
  deriving Repr, DecidableEq

def criteriaBody : Codec Criteria where
  encode c := UInt8.ofNat (c.priority.val + 32 * c.homeOnly.toNat + 64 * c.maxBssLoad.isSome.toNat)
    :: (optEncode (octets 2) c.maxBssLoad ++ (many SelSet.codec).encode c.sets)
  decode := do
    let f ← Decoder.byte
    let m ← optDecode (octets 2) (f.toNat / 64 % 2 == 1)
    let s ← (many SelSet.codec).decode
    pure ⟨⟨f.toNat % 32, Nat.mod_lt _ (by decide)⟩, f.toNat / 32 % 2 == 1, m, s⟩
  wf c := optWf (octets 2) c.maxBssLoad ∧ (many SelSet.codec).wf c.sets

theorem criteriaBody_endsFrame : Codec.EndsFrame criteriaBody := by
  intro c ⟨hm, hs⟩
  obtain ⟨p, h, m, s⟩ := c
  have key : ∀ (p : Fin 32) (a b : Bool),
      let f := UInt8.ofNat (p.val + 32 * a.toNat + 64 * b.toNat)
      (f.toNat / 64 % 2 == 1) = b ∧ (f.toNat / 32 % 2 == 1) = a ∧ f.toNat % 32 = p.val := by
    intro p a b
    revert p; cases a <;> cases b <;> decide
  obtain ⟨k1, k2, k3⟩ := key p h m.isSome
  simp only [criteriaBody]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), k1,
    Decoder.bind_ok (optDecode_encode (octets_rt 2) _ _ hm),
    Decoder.bind_ok (many_endsFrame SelSet.codec_rt s hs)]
  simp only [k2, k3]
  rfl

def criteria : Codec Criteria := framed 2 criteriaBody

theorem criteria_rt : criteria.RoundTrip := framed_roundTrip' criteriaBody_endsFrame

/-! ## Validity area (figures 5.3.2.5 to 5.3.2.14c) -/

/-- A field of a 3GPP or WLAN location sub entry: its type and contents. -/
structure LocField where
  type : UInt8
  contents : Bytes
  deriving Repr, DecidableEq

def locField : Codec LocField :=
  framed 1
    { encode := fun f => f.type :: f.contents
      decode := fun bs => match bs with
        | [] => .error (.truncated 1 0)
        | t :: r => .ok (⟨t, r⟩, [])
      wf := fun _ => True }

theorem locField_rt : locField.RoundTrip := by
  refine framed_roundTrip' fun f _ => ?_
  rfl

/-- The contents lengths of the location field types: TAC 3, EUTRA CI 4, NR CI 5 octets,
HESSID and BSSID 6, an SSID at most 32; other types are reserved. -/
def LocField.sizeOk (f : LocField) : Bool :=
  match f.type.toNat with
  | 0x01 => f.contents.length == 3
  | 0x02 => f.contents.length == 4
  | 0x04 => f.contents.length == 5
  | 0x81 | 0x84 => f.contents.length == 6
  | 0x82 => f.contents.length ≤ 32
  | _ => true

/-- A 3GPP location sub entry: PLMN identity and location fields. MNC digit 3 is "1111" for
a two-digit MNC (BCD coding). -/
@[req "REQ-24526-5.3.2-010" "REQ-24526-5.3.2-011" "REQ-24526-5.3.2-012"]
def gppEntry : Codec (Bytes × List LocField) := framed 2 ((octets 3).seq (counted locField))

theorem gppEntry_rt : gppEntry.RoundTrip :=
  framed_roundTrip (Codec.seq_roundTrip (octets_rt 3) (counted_roundTrip locField_rt))

/-- A WLAN location sub entry: location fields. -/
def wlanEntry : Codec (List LocField) := framed 2 (counted locField)

theorem wlanEntry_rt : wlanEntry.RoundTrip := framed_roundTrip (counted_roundTrip locField_rt)

/-- A geographical location field: anchor latitude, longitude (TS 23.032) and radius. -/
def geoField : Codec (Bytes × Bytes × Bytes) := (octets 4).seq ((octets 4).seq (octets 2))

def geoEntry : Codec (List (Bytes × Bytes × Bytes)) := framed 2 (counted geoField)

theorem geoEntry_rt : geoEntry.RoundTrip :=
  framed_roundTrip (counted_roundTrip (Codec.seq_roundTrip (octets_rt 4)
    (Codec.seq_roundTrip (octets_rt 4) (octets_rt 2))))

/-- A location entry (figure 5.3.2.6). -/
inductive LocEntry where
  | gpp (l : List (Bytes × List LocField))
  | wlan (l : List (List LocField))
  | geo (l : List (List (Bytes × Bytes × Bytes)))
  | reserved (count : Fin 64) (rest : Bytes)
  deriving Repr, DecidableEq

namespace LocEntry

/-- Bits 8 and 7: the entry type. -/
def typ : LocEntry → Nat
  | gpp _ => 1 | wlan _ => 2 | geo _ => 3 | reserved _ _ => 0

def count : LocEntry → Nat
  | gpp l => l.length | wlan l => l.length | geo l => l.length | reserved n _ => n.val

def items : LocEntry → Bytes
  | gpp l => l.flatMap gppEntry.encode
  | wlan l => l.flatMap wlanEntry.encode
  | geo l => l.flatMap geoEntry.encode
  | reserved _ r => r

def wfItems : LocEntry → Prop
  | gpp l => ∀ x ∈ l, gppEntry.wf x
  | wlan l => ∀ x ∈ l, wlanEntry.wf x
  | geo l => ∀ x ∈ l, geoEntry.wf x
  | reserved _ _ => True

def body : Codec LocEntry where
  encode e := UInt8.ofNat (64 * e.typ + e.count) :: e.items
  decode := fun bs =>
    match bs with
    | [] => .error (.truncated 1 0)
    | h :: r =>
      let n := h.toNat % 64
      match h.toNat / 64 with
      | 1 => (times gppEntry.decode n r).map fun p => (.gpp p.1, p.2)
      | 2 => (times wlanEntry.decode n r).map fun p => (.wlan p.1, p.2)
      | 3 => (times geoEntry.decode n r).map fun p => (.geo p.1, p.2)
      | _ => .ok (.reserved ⟨n, Nat.mod_lt _ (by decide)⟩ r, [])
  wf e := e.wfItems ∧ e.count < 64

theorem body_endsFrame : Codec.EndsFrame body := by
  intro e ⟨w, hc⟩
  have ht : e.typ < 4 := by cases e <;> simp [typ]
  have hb : 64 * e.typ + e.count < 256 := by omega
  have h1 : (UInt8.ofNat (64 * e.typ + e.count)).toNat / 64 = e.typ := by
    rw [UInt8.toNat_ofNat_of_lt' (by simpa using hb)]; omega
  have h2 : (UInt8.ofNat (64 * e.typ + e.count)).toNat % 64 = e.count := by
    rw [UInt8.toNat_ofNat_of_lt' (by simpa using hb)]; omega
  have run : ∀ {α : Type} {c : Codec α}, c.RoundTrip → ∀ (l : List α), (∀ x ∈ l, c.wf x) →
      times c.decode l.length (l.flatMap c.encode) = .ok (l, []) := by
    intro α c h l wl
    simpa using times_encode h [] l wl
  simp only [body, h1, h2]
  cases e with
  | gpp l => simp only [typ, count, items, run gppEntry_rt l w]; rfl
  | wlan l => simp only [typ, count, items, run wlanEntry_rt l w]; rfl
  | geo l => simp only [typ, count, items, run geoEntry_rt l w]; rfl
  | reserved n r => rfl

def codec : Codec LocEntry := framed 2 body

theorem codec_rt : codec.RoundTrip := framed_roundTrip' body_endsFrame

end LocEntry

/-! ## Time of day (figures 5.3.2.15 to 5.3.2.20) -/

/-- A time of day sub field: time start (1) and stop (2), date start (4) and stop (8) as ISO
8601 strings, day of week (16) as a bitmap with the most significant bit one. -/
abbrev TodField := LocField

/-- A time of day entry: its sub fields. -/
def todEntry : Codec (List TodField) := framed 2 (counted locField)

theorem todEntry_rt : todEntry.RoundTrip := framed_roundTrip (counted_roundTrip locField_rt)

/-! ## WLANSP rules (figure 5.3.2.3) -/

/-- A WLANSP rule. The indicators of octet 8 other than roaming are derived from the fields. -/
structure WlanRule where
  id : UInt8
  priority : UInt8
  roaming : Bool
  criteria : List Criteria
  validity : Option (List LocEntry)
  timeOfDay : Option (List (List TodField))
  deriving Repr, DecidableEq

def criteriaList : Codec (List Criteria) := framed 2 (counted criteria)

theorem criteriaList_rt : criteriaList.RoundTrip := framed_roundTrip (counted_roundTrip criteria_rt)

def validityArea : Codec (List LocEntry) := framed 2 (counted LocEntry.codec)

theorem validityArea_rt : validityArea.RoundTrip :=
  framed_roundTrip (counted_roundTrip LocEntry.codec_rt)

def timeOfDay : Codec (List (List TodField)) := framed 2 (counted todEntry)

theorem timeOfDay_rt : timeOfDay.RoundTrip := framed_roundTrip (counted_roundTrip todEntry_rt)

/-- Whether the validity area has an entry of a given type. -/
def hasType (v : Option (List LocEntry)) (t : Nat) : Bool := v.any fun l => l.any (·.typ == t)

/-- Octet 8: roaming (bit 8), validity area (7), 3GPP (6), WLAN (5) and Geo (4) location, time
of day (3); bits 1 and 2 are spare. A location indicator is set exactly when the validity area
has an entry of that type. -/
@[req "REQ-24526-5.3.2-003" "REQ-24526-5.3.2-004" "REQ-24526-5.3.2-005" "REQ-24526-5.3.2-006"]
def indicators (roaming validity gpp wlan geo tod : Bool) : UInt8 :=
  UInt8.ofNat (128 * roaming.toNat + 64 * validity.toNat + 32 * gpp.toNat + 16 * wlan.toNat
    + 8 * geo.toNat + 4 * tod.toNat)

theorem indicators_spare (r v g w q t : Bool) : (indicators r v g w q t).toNat % 4 = 0 := by
  revert r v g w q t; decide

theorem indicators_read (r v g w q t : Bool) :
    ((indicators r v g w q t).toNat / 128 % 2 == 1) = r ∧
    ((indicators r v g w q t).toNat / 64 % 2 == 1) = v ∧
    ((indicators r v g w q t).toNat / 4 % 2 == 1) = t := by
  revert r v g w q t; decide

def wlanRuleBody : Codec WlanRule where
  encode r := r.id :: r.priority :: indicators r.roaming r.validity.isSome (hasType r.validity 1)
      (hasType r.validity 2) (hasType r.validity 3) r.timeOfDay.isSome ::
    (criteriaList.encode r.criteria ++ (optEncode validityArea r.validity ++
      optEncode timeOfDay r.timeOfDay))
  decode := do
    let i ← Decoder.byte
    let p ← Decoder.byte
    let f ← Decoder.byte
    let c ← criteriaList.decode
    let v ← optDecode validityArea (f.toNat / 64 % 2 == 1)
    let t ← optDecode timeOfDay (f.toNat / 4 % 2 == 1)
    pure ⟨i, p, f.toNat / 128 % 2 == 1, c, v, t⟩
  wf r := criteriaList.wf r.criteria ∧ optWf validityArea r.validity ∧
    optWf timeOfDay r.timeOfDay

theorem wlanRuleBody_rt : wlanRuleBody.RoundTrip := by
  intro r rest ⟨hc, hv, ht⟩
  obtain ⟨k1, k2, k3⟩ := indicators_read r.roaming r.validity.isSome (hasType r.validity 1)
      (hasType r.validity 2) (hasType r.validity 3) r.timeOfDay.isSome
  simp only [wlanRuleBody, List.cons_append, List.append_assoc]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _),
    Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (criteriaList_rt _ _ hc), k2, k3,
    Decoder.bind_ok (optDecode_encode validityArea_rt _ _ hv),
    Decoder.bind_ok (optDecode_encode timeOfDay_rt _ _ ht)]
  simp only [k1]
  rfl

def wlanRule : Codec WlanRule := framed 2 wlanRuleBody

theorem wlanRule_rt : wlanRule.RoundTrip := framed_roundTrip wlanRuleBody_rt

/-! ## N3AN node configuration information (clause 5.3.3) -/

/-- An entry of the N3AN node selection information (figure 5.3.3.2.2). -/
structure SelectionEntry where
  /-- Three BCD octets; all zero means "any_PLMN". -/
  plmn : Bytes
  /-- Bits 5 to 1; lower is higher priority. -/
  priority : Fin 32
  /-- Bit 6: ePDG preferred (otherwise N3IWF). -/
  preferEpdg : Bool
  /-- Bits 8 and 7: 0 operator identifier, 1 tracking or location area identity. -/
  format : Fin 4
  deriving Repr, DecidableEq

/-- PLMN ID then the FQDN format, preference and priority octet. -/
@[req "REQ-24526-5.3.3.2-002" "REQ-24526-5.3.3.2-003" "REQ-24526-5.3.3.2-004"]
def selectionBody : Codec SelectionEntry where
  encode e := e.plmn ++ [UInt8.ofNat (e.priority.val + 32 * e.preferEpdg.toNat + 64 * e.format.val)]
  decode := do
    let p ← (octets 3).decode
    let f ← Decoder.byte
    pure ⟨p, ⟨f.toNat % 32, Nat.mod_lt _ (by decide)⟩, f.toNat / 32 % 2 == 1,
      ⟨f.toNat / 64 % 4, Nat.mod_lt _ (by decide)⟩⟩
  wf e := (octets 3).wf e.plmn

theorem selectionBody_rt : selectionBody.RoundTrip := by
  intro e rest h
  obtain ⟨p, a, b, c⟩ := e
  have key : ∀ (a : Fin 32) (b : Bool) (c : Fin 4),
      let f := UInt8.ofNat (a.val + 32 * b.toNat + 64 * c.val)
      f.toNat % 32 = a.val ∧ (f.toNat / 32 % 2 == 1) = b ∧ f.toNat / 64 % 4 = c.val := by
    intro a b c
    have : a.val + 32 * b.toNat + 64 * c.val < 256 := by
      have := a.isLt; have := c.isLt; cases b <;> simp <;> omega
    simp only [UInt8.toNat_ofNat_of_lt' (show a.val + 32 * b.toNat + 64 * c.val < UInt8.size from this)]
    have := a.isLt; have := c.isLt
    cases b <;> simp <;> omega
  obtain ⟨k1, k2, k3⟩ := key a b c
  simp only [selectionBody, List.append_assoc, List.cons_append, List.nil_append]
  have hp := octets_rt 3 p (UInt8.ofNat (a.val + 32 * b.toNat + 64 * c.val) :: rest) h
  change (octets 3).decode (p ++ _) = _ at hp
  rw [Decoder.bind_ok hp, Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp only [k1, k2, k3]
  rfl

def selectionEntry : Codec SelectionEntry := framed 1 selectionBody

theorem selectionEntry_rt : selectionEntry.RoundTrip := framed_roundTrip selectionBody_rt

/-- A home N3IWF or home ePDG identifier entry (figures 5.3.3.3.2 to 5.3.3.3.4); the SNPN
FQDN form exists for N3IWF only. -/
inductive NodeId where
  | ipv4 (a : Bytes)
  | ipv6 (a : Bytes)
  | ipv4v6 (a b : Bytes)
  | fqdn (n : Bytes)
  | snpnFqdn (mcc fqdn : Bytes)
  | reserved (type : UInt8) (rest : Bytes)
  deriving Repr, DecidableEq

namespace NodeId

def typ : NodeId → UInt8
  | ipv4 _ => 1 | ipv6 _ => 2 | ipv4v6 .. => 3 | fqdn _ => 4 | snpnFqdn .. => 5
  | reserved t _ => t

/-- The SNPN FQDN form carries a length, the MCC on two octets and the FQDN. -/
def snpnBody : Codec (Bytes × Bytes) :=
  framed 1
    { encode := fun p => p.1 ++ p.2
      decode := fun bs => if 2 ≤ bs.length then .ok ((bs.take 2, bs.drop 2), []) else
        .error (.truncated 2 bs.length)
      wf := fun p => p.1.length = 2 }

theorem snpnBody_rt : snpnBody.RoundTrip := by
  refine framed_roundTrip' fun p h => ?_
  obtain ⟨a, b⟩ := p
  change a.length = 2 at h
  simp [h]

def value : NodeId → Bytes
  | ipv4 a => a
  | ipv6 a => a
  | ipv4v6 a b => a ++ b
  | fqdn n => (lp 1).encode n
  | snpnFqdn m f => snpnBody.encode (m, f)
  | reserved _ r => r

def wf : NodeId → Prop
  | ipv4 a => a.length = 4
  | ipv6 a => a.length = 16
  | ipv4v6 a b => a.length = 4 ∧ b.length = 16
  | fqdn n => (lp 1).wf n
  | snpnFqdn m f => snpnBody.wf (m, f)
  | reserved _ _ => False

/-- Reserved identifier types carry no length, so they cannot be skipped. -/
def decodeValue (t : UInt8) : Decoder NodeId :=
  match t.toNat with
  | 1 => do pure (ipv4 (← (octets 4).decode))
  | 2 => do pure (ipv6 (← (octets 16).decode))
  | 3 => do
    let a ← (octets 4).decode
    let b ← (octets 16).decode
    pure (ipv4v6 a b)
  | 4 => do pure (fqdn (← (lp 1).decode))
  | 5 => do
    let p ← snpnBody.decode
    pure (snpnFqdn p.1 p.2)
  | _ => Decoder.fail (.invalid "reserved node identifier type")

def codec : Codec NodeId where
  encode n := n.typ :: n.value
  decode := do
    let t ← Decoder.byte
    decodeValue t
  wf n := n.wf

theorem codec_rt : codec.RoundTrip := by
  intro n rest h
  simp only [codec, List.cons_append]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
  cases n with
  | ipv4 a => exact Decoder.bind_ok (octets_rt 4 a rest h)
  | ipv6 a => exact Decoder.bind_ok (octets_rt 16 a rest h)
  | ipv4v6 a b =>
    show decodeValue 3 ((a ++ b) ++ rest) = _
    rw [List.append_assoc]
    exact (Decoder.bind_ok (octets_rt 4 a _ h.1)).trans (Decoder.bind_ok (octets_rt 16 b rest h.2))
  | fqdn m => exact Decoder.bind_ok (lp_roundTrip 1 m rest h)
  | snpnFqdn m f => exact Decoder.bind_ok (snpnBody_rt (m, f) rest h)
  | reserved t r => exact h.elim

end NodeId

/-- An extended home N3IWF entry: an identifier and the S-NSSAIs it supports. -/
def extEntry : Codec (NodeId × Nssai) := NodeId.codec.seq nssaiList

theorem extEntry_rt : extEntry.RoundTrip := Codec.seq_roundTrip NodeId.codec_rt nssaiList_rt

/-- A slice-specific N3IWF prefix (an FQDN label with its length) and its S-NSSAIs. -/
def prefixEntry : Codec (Bytes × Nssai) := (lp 1).seq nssaiList

theorem prefixEntry_rt : prefixEntry.RoundTrip :=
  Codec.seq_roundTrip (lp_roundTrip 1) nssaiList_rt

/-- A typed field of the N3AN node configuration information after the selection
information (table 5.3.3.1.2). -/
inductive N3anField where
  | homeN3iwf (l : List NodeId)
  | homeEpdg (l : List NodeId)
  | extendedN3iwf (l : List (NodeId × Nssai))
  | slicePrefix (l : List (Bytes × Nssai))
  | reserved (type : UInt8) (contents : Bytes)
  deriving Repr, DecidableEq

namespace N3anField

def typ : N3anField → UInt8
  | homeN3iwf _ => 1 | homeEpdg _ => 2 | extendedN3iwf _ => 3 | slicePrefix _ => 4
  | reserved t _ => t

def contents : N3anField → Bytes
  | homeN3iwf l => (many NodeId.codec).encode l
  | homeEpdg l => (many NodeId.codec).encode l
  | extendedN3iwf l => (many extEntry).encode l
  | slicePrefix l => (many prefixEntry).encode l
  | reserved _ c => c

def wf (f : N3anField) : Prop :=
  f.contents.length < 65536 ∧
  match f with
  | homeN3iwf l => (many NodeId.codec).wf l
  | homeEpdg l => (many NodeId.codec).wf l
  | extendedN3iwf l => (many extEntry).wf l
  | slicePrefix l => (many prefixEntry).wf l
  | reserved t _ => t.toNat = 0 ∨ 5 ≤ t.toNat

def ofContents (t : UInt8) (c : Bytes) : Except DecodeError N3anField :=
  match t.toNat with
  | 1 => ((many NodeId.codec).decode c).map fun p => homeN3iwf p.1
  | 2 => ((many NodeId.codec).decode c).map fun p => homeEpdg p.1
  | 3 => ((many extEntry).decode c).map fun p => extendedN3iwf p.1
  | 4 => ((many prefixEntry).decode c).map fun p => slicePrefix p.1
  | _ => .ok (reserved t c)

/-- The home N3IWF, home ePDG, extended home N3IWF and slice-specific prefix configurations
are optional fields, each with a type and a two-octet length. -/
@[req "REQ-24526-5.3.3.1-004" "REQ-24526-5.3.3.1-005" "REQ-24526-5.3.3.1-006"
  "REQ-24526-5.3.3.1-007"]
def codec : Codec N3anField where
  encode f := f.typ :: (lp 2).encode f.contents
  decode := do
    let t ← Decoder.byte
    let c ← (lp 2).decode
    match ofContents t c with
    | .ok f => pure f
    | .error e => Decoder.fail e
  wf := wf

theorem ofContents_contents (f : N3anField) (h : f.wf) : ofContents f.typ f.contents = .ok f := by
  obtain ⟨_, h⟩ := h
  cases f with
  | homeN3iwf l =>
    show ((many NodeId.codec).decode ((many NodeId.codec).encode l)).map _ = _
    rw [many_endsFrame NodeId.codec_rt l h]; rfl
  | homeEpdg l =>
    show ((many NodeId.codec).decode ((many NodeId.codec).encode l)).map _ = _
    rw [many_endsFrame NodeId.codec_rt l h]; rfl
  | extendedN3iwf l =>
    show ((many extEntry).decode ((many extEntry).encode l)).map _ = _
    rw [many_endsFrame extEntry_rt l h]; rfl
  | slicePrefix l =>
    show ((many prefixEntry).decode ((many prefixEntry).encode l)).map _ = _
    rw [many_endsFrame prefixEntry_rt l h]; rfl
  | reserved t c =>
    change t.toNat = 0 ∨ 5 ≤ t.toNat at h
    simp only [typ, contents, ofContents]
    split <;> first | omega | rfl

theorem codec_rt : codec.RoundTrip := by
  intro f rest h
  simp only [codec, List.cons_append]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _),
    Decoder.bind_ok (lp_roundTrip 2 f.contents rest h.1)]
  simp only [ofContents_contents f h]
  rfl

end N3anField

/-- N3AN node configuration information: the selection information field, always present
(of length zero from a VPLMN), then the optional fields. -/
structure N3anConfig where
  selection : List SelectionEntry
  fields : List N3anField
  deriving Repr, DecidableEq

def selectionInfo : Codec (List SelectionEntry) := framed 2 (many selectionEntry)

theorem selectionInfo_rt : selectionInfo.RoundTrip :=
  framed_roundTrip' (many_endsFrame selectionEntry_rt)

@[req "REQ-24526-5.3.3.1-003"]
def n3anContents : Codec N3anConfig where
  encode c := selectionInfo.encode c.selection ++ (many N3anField.codec).encode c.fields
  decode := do
    let s ← selectionInfo.decode
    let f ← (many N3anField.codec).decode
    pure ⟨s, f⟩
  wf c := selectionInfo.wf c.selection ∧ (many N3anField.codec).wf c.fields

theorem n3anContents_endsFrame : Codec.EndsFrame n3anContents := by
  intro c ⟨h1, h2⟩
  simp only [n3anContents]
  rw [Decoder.bind_ok (selectionInfo_rt _ _ h1),
    Decoder.bind_ok (many_endsFrame N3anField.codec_rt _ h2)]
  rfl

/-! ## ANDSP information (clause 5.3.1) -/

/-- One ANDSP info. -/
inductive AndspInfo where
  | wlansp (rules : List WlanRule)
  | n3an (cfg : N3anConfig)
  | reserved (type : Fin 16) (contents : Bytes)
  deriving Repr, DecidableEq

namespace AndspInfo

/-- ANDSP Info type: "0001" WLANSP, "0010" N3AN node configuration information. -/
@[req "REQ-24526-5.3.1-001" "REQ-24526-5.3.2-001" "REQ-24526-5.3.3.1-001"]
def typ : AndspInfo → Nat
  | wlansp _ => 1 | n3an _ => 2 | reserved t _ => t.val

def contents : AndspInfo → Bytes
  | wlansp l => (many wlanRule).encode l
  | n3an c => n3anContents.encode c
  | reserved _ c => c

/-- The type octet: bits 8 to 5 are spare and zero. -/
@[req "REQ-24526-5.3.1-002" "REQ-24526-5.3.2-002" "REQ-24526-5.3.3.1-002"]
def typeOctet (i : AndspInfo) : UInt8 := UInt8.ofNat i.typ

def wf (i : AndspInfo) : Prop :=
  i.contents.length < 65536 ∧
  match i with
  | wlansp l => (many wlanRule).wf l
  | n3an c => n3anContents.wf c
  | reserved t _ => t.val = 0 ∨ 3 ≤ t.val

def ofContents (t : Nat) (c : Bytes) : Except DecodeError AndspInfo :=
  match t with
  | 1 => ((many wlanRule).decode c).map fun p => wlansp p.1
  | 2 => match n3anContents.decode c with
    | .ok (x, []) => .ok (n3an x)
    | .ok _ => .error (DecodeError.invalid "octets after the N3AN node configuration information")
    | .error e => .error e
  | _ => .ok (reserved ⟨t % 16, Nat.mod_lt _ (by decide)⟩ c)

def codec : Codec AndspInfo where
  encode i := i.typeOctet :: (lp 2).encode i.contents
  decode := do
    let t ← Decoder.byte
    let c ← (lp 2).decode
    match ofContents (t.toNat % 16) c with
    | .ok i => pure i
    | .error e => Decoder.fail e
  wf := wf

theorem ofContents_contents (i : AndspInfo) (h : i.wf) : ofContents i.typ i.contents = .ok i := by
  obtain ⟨_, h⟩ := h
  cases i with
  | wlansp l =>
    show ((many wlanRule).decode ((many wlanRule).encode l)).map _ = _
    rw [many_endsFrame wlanRule_rt l h]; rfl
  | n3an c =>
    show (match n3anContents.decode (n3anContents.encode c) with
      | .ok (x, []) => Except.ok (n3an x)
      | .ok _ => .error (DecodeError.invalid "octets after the N3AN node configuration information")
      | .error e => .error e) = _
    rw [n3anContents_endsFrame c h]
  | reserved t c =>
    change t.val = 0 ∨ 3 ≤ t.val at h
    obtain ⟨t, ht⟩ := t
    change t = 0 ∨ 3 ≤ t at h
    simp only [typ, contents, ofContents]
    split
    · omega
    · omega
    · simp [Nat.mod_eq_of_lt ht]

theorem codec_rt : codec.RoundTrip := by
  intro i rest h
  have ht : i.typ < 16 := by
    cases i with
    | reserved t c => exact t.isLt
    | _ => simp [typ]
  have e : i.typeOctet.toNat % 16 = i.typ := by
    rw [typeOctet, UInt8.toNat_ofNat_of_lt' (by change i.typ < 256; omega)]
    exact Nat.mod_eq_of_lt ht
  simp only [codec, List.cons_append]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _),
    Decoder.bind_ok (lp_roundTrip 2 i.contents rest h.1), e]
  simp only [ofContents_contents i h]
  rfl

end AndspInfo

/-- ANDSP contents: one or more ANDSP info one after the other. -/
def andspContents : Codec (List AndspInfo) := many AndspInfo.codec

theorem andsp_roundTrip : Codec.EndsFrame andspContents := many_endsFrame AndspInfo.codec_rt

end FiveGLean.TS24526
