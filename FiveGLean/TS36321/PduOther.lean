/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36321.Pdu

/-!
# TS 36.321 clauses 6.1.4 to 6.1.7 and 6.2.2 to 6.2.6: the other MAC PDUs

In plain words: besides the normal data PDU there are a few special formats.
The **Random Access Response** answers a random access preamble: a list of
short subheaders (which preamble is answered, or a backoff indicator telling
everyone to wait) followed by fixed-size answers with a timing advance, an
uplink grant and a temporary identity. The **SL-SCH PDU** carries phone to
phone (sidelink) data. The **CB-Msg4** answers the contention-based early data
transmission used over satellites. Broadcast and paging use the raw data with
no header (the "transparent" MAC).

The octet layouts are those of figures 6.1.5-1 to 6.1.5-3c, 6.1.6-1 to
6.1.6-3a and 6.1.7-1 to 6.1.7-4b, checked against the rendered document.
-/

namespace FiveGLean.TS36321

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## Transparent MAC (6.1.4) -/

/-- A transparent MAC PDU is the SDU itself. -/
def transparentPdu (sdu : Bytes) : Bytes := sdu

/-! ## Random Access Response (6.1.5, 6.2.2, 6.2.3) -/

/-- A RAR subheader: `E/T/R/R/BI` (T = 0) or `E/T/RAPID` (T = 1). -/
inductive RarSubheader where
  | backoff (bi : Fin 16)
  | rapid (id : Fin 64)
  deriving Repr, DecidableEq

def RarSubheader.encode (h : RarSubheader) (more : Bool) : UInt8 :=
  let e := if more then 128 else 0
  match h with
  | .backoff bi => octet (e + bi.val)
  | .rapid id => octet (e + 64 + id.val)

def RarSubheader.decode (b : UInt8) : RarSubheader × Bool :=
  let more := b.toNat / 128 == 1
  if b.toNat / 64 % 2 = 1 then (.rapid ⟨b.toNat % 64, by omega⟩, more)
  else (.backoff ⟨b.toNat % 16, by omega⟩, more)

theorem RarSubheader.decode_encode (h : RarSubheader) (more : Bool) :
    RarSubheader.decode (h.encode more) = (h, more) := by
  cases h with
  | backoff bi =>
    have hb := bi.isLt
    have e : (octet ((if more then 128 else 0) + bi.val)).toNat
        = (if more then 128 else 0) + bi.val := toNat_octet (by split <;> omega)
    have h1 : ¬ ((if more then 128 else 0) + bi.val) / 64 % 2 = 1 := by split <;> omega
    have h2 : (((if more then 128 else 0) + bi.val) / 128 == 1) = more := by
      cases more <;> simp <;> omega
    have h3 : (⟨((if more then 128 else 0) + bi.val) % 16, by omega⟩ : Fin 16) = bi := by
      ext; cases more <;> simp <;> omega
    simp only [RarSubheader.encode, RarSubheader.decode, e, h1, h2, h3, ite_false]
  | rapid id =>
    have hb := id.isLt
    have e : (octet ((if more then 128 else 0) + 64 + id.val)).toNat
        = (if more then 128 else 0) + 64 + id.val := toNat_octet (by split <;> omega)
    have h1 : ((if more then 128 else 0) + 64 + id.val) / 64 % 2 = 1 := by split <;> omega
    have h2 : (((if more then 128 else 0) + 64 + id.val) / 128 == 1) = more := by
      cases more <;> simp <;> omega
    have h3 : (⟨((if more then 128 else 0) + 64 + id.val) % 64, by omega⟩ : Fin 64) = id := by
      ext; cases more <;> simp <;> omega
    simp only [RarSubheader.encode, RarSubheader.decode, e, h1, h2, h3, ite_true]

/-- Which MAC RAR layout is used (6.1.5). -/
inductive RarFormat where
  /-- Figure 6.1.5-3: 6 octets, 20-bit UL grant. -/
  | normal
  /-- Figure 6.1.5-3a: PRACH enhanced coverage level 2 or 3, 12-bit grant. -/
  | ce
  /-- Figure 6.1.5-3b: NB-IoT, 15-bit grant. -/
  | nbIot
  /-- Figure 6.1.5-3c: NB-IoT preamble format 2, with extended RAPID bits. -/
  | nbIotFormat2
  deriving Repr, DecidableEq

def rarFormat (nbIot preambleFormat2 blOrCe : Bool) (ceLevel : Nat) : RarFormat :=
  if nbIot then (if preambleFormat2 then .nbIotFormat2 else .nbIot)
  else if blOrCe && decide (2 ≤ ceLevel) then .ce else .normal

/-- Bits of the UL grant of each format. -/
def RarFormat.grantBits : RarFormat → Nat
  | .normal => 20
  | .ce => 12
  | .nbIot => 15
  | .nbIotFormat2 => 15

/-- Octets of each format. -/
def RarFormat.size : RarFormat → Nat
  | .ce => 5
  | _ => 6

/-- A MAC RAR: the R bit (1 on a BL/CE UE: the grant is for EDT), the 11-bit
Timing Advance Command, the UL grant, the extended RAPID bits (format 2
only) and the Temporary C-RNTI. -/
structure MacRar where
  r : Bool
  ta : Fin 2048
  grant : Nat
  er : Fin 4
  tcRnti : Fin 65536
  deriving Repr, DecidableEq

def MacRar.Wf (f : RarFormat) (m : MacRar) : Prop :=
  m.grant < 2 ^ f.grantBits ∧ (f ≠ .nbIotFormat2 → m.er = 0)

/-- The bits before the Temporary C-RNTI: `R TA grant [R] [R ER]`. -/
def MacRar.prefixValue (f : RarFormat) (m : MacRar) : Nat :=
  let head := (if m.r then 2048 else 0) + m.ta.val
  match f with
  | .normal => head * 2 ^ 20 + m.grant
  | .ce => head * 2 ^ 12 + m.grant
  | .nbIot => (head * 2 ^ 15 + m.grant) * 2 ^ 5
  | .nbIotFormat2 => (head * 2 ^ 15 + m.grant) * 2 ^ 5 + m.er.val

def MacRar.encode (f : RarFormat) (m : MacRar) : Bytes :=
  beEncode (f.size - 2) (m.prefixValue f) ++ beEncode 2 m.tcRnti.val

def MacRar.ofValue (f : RarFormat) (v rnti : Nat) : MacRar :=
  match f with
  | .normal => ⟨v / 2 ^ 31 % 2 == 1, ⟨v / 2 ^ 20 % 2048, by omega⟩, v % 2 ^ 20, 0,
      ⟨rnti % 65536, by omega⟩⟩
  | .ce => ⟨v / 2 ^ 23 % 2 == 1, ⟨v / 2 ^ 12 % 2048, by omega⟩, v % 2 ^ 12, 0,
      ⟨rnti % 65536, by omega⟩⟩
  | .nbIot => ⟨v / 2 ^ 31 % 2 == 1, ⟨v / 2 ^ 20 % 2048, by omega⟩, v / 2 ^ 5 % 2 ^ 15, 0,
      ⟨rnti % 65536, by omega⟩⟩
  | .nbIotFormat2 => ⟨v / 2 ^ 31 % 2 == 1, ⟨v / 2 ^ 20 % 2048, by omega⟩, v / 2 ^ 5 % 2 ^ 15,
      ⟨v % 4, by omega⟩, ⟨rnti % 65536, by omega⟩⟩

def MacRar.decode (f : RarFormat) (bs : Bytes) : Option MacRar :=
  if bs.length = f.size then
    some (MacRar.ofValue f (beDecode (bs.take (f.size - 2))) (beDecode (bs.drop (f.size - 2))))
  else none

theorem length_beEncode (k n : Nat) : (beEncode k n).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [beEncode, ih]

theorem MacRar.length_encode (f : RarFormat) (m : MacRar) : (m.encode f).length = f.size := by
  simp [MacRar.encode]
  cases f <;> rfl

theorem MacRar.decode_encode (f : RarFormat) (m : MacRar) (h : m.Wf f) :
    MacRar.decode f (m.encode f) = some m := by
  obtain ⟨hg, he⟩ := h
  have hta := m.ta.isLt
  have her := m.er.isLt
  have hr : m.tcRnti.val < 256 ^ 2 := by omega
  have hv : m.prefixValue f < 256 ^ (f.size - 2) := by
    unfold MacRar.prefixValue
    cases f <;> simp only [RarFormat.size, RarFormat.grantBits] at hg ⊢ <;> split <;> omega
  have ht : (m.encode f).take (f.size - 2) = beEncode (f.size - 2) (m.prefixValue f) := by
    rw [MacRar.encode, List.take_left' (length_beEncode _ _)]
  have hd : (m.encode f).drop (f.size - 2) = beEncode 2 m.tcRnti.val := by
    rw [MacRar.encode, List.drop_left' (length_beEncode _ _)]
  rw [MacRar.decode, ite_eq_left (m.length_encode f), ht, hd, beDecode_beEncode_of_lt hv,
    beDecode_beEncode_of_lt hr, Option.some.injEq]
  cases m with
  | mk r ta g er tc =>
    have htc := tc.isLt
    cases f <;>
      simp only [MacRar.ofValue, MacRar.prefixValue, RarFormat.grantBits, MacRar.mk.injEq]
        at hg he hta her ⊢ <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (ext; cases r <;> simp <;> omega)
      | (cases r <;> simp <;> omega)
      | (rw [he (by decide)]; done)
      | (exact (he (by decide)).symm)

/-- A Random Access Response PDU: the backoff subheader (at most one, first),
the RAPID subheaders with their RARs, and padding. -/
structure RarPdu where
  backoff : Option (Fin 16)
  rars : List (Fin 64 × MacRar)
  padding : Bytes := []
  deriving Repr, DecidableEq

def RarPdu.subheaders (p : RarPdu) : List RarSubheader :=
  (p.backoff.map RarSubheader.backoff).toList ++ p.rars.map (fun x => .rapid x.1)

/-- Encode the subheaders with their `E` bits. -/
def encodeRarHeader : List RarSubheader → Bytes
  | [] => []
  | [h] => [h.encode false]
  | h :: k :: l => h.encode true :: encodeRarHeader (k :: l)

def encodeRarPayload (f : RarFormat) : List (Fin 64 × MacRar) → Bytes
  | [] => []
  | x :: l => x.2.encode f ++ encodeRarPayload f l

/-- Padding may follow the last MAC RAR. -/
@[req "REQ-36321-6.1.5-001"]
def RarPdu.encode (f : RarFormat) (p : RarPdu) : Bytes :=
  encodeRarHeader p.subheaders ++ encodeRarPayload f p.rars ++ p.padding

/-- Parse subheaders until `E = 0`. -/
def decodeRarHeader : Bytes → Option (List RarSubheader × Bytes)
  | [] => none
  | b :: rest =>
    let (h, more) := RarSubheader.decode b
    if more then
      match decodeRarHeader rest with
      | some (l, r) => some (h :: l, r)
      | none => none
    else some ([h], rest)

/-- The RARs of the RAPID subheaders, then padding (ignored). -/
def decodeRarPayload (f : RarFormat) : List (Fin 64) → Bytes → Option (List (Fin 64 × MacRar) × Bytes)
  | [], bs => some ([], bs)
  | id :: ids, bs =>
    match MacRar.decode f (bs.take f.size) with
    | some m =>
      match decodeRarPayload f ids (bs.drop f.size) with
      | some (l, r) => some ((id, m) :: l, r)
      | none => none
    | none => none

def RarPdu.decode (f : RarFormat) (bs : Bytes) : Option RarPdu :=
  match decodeRarHeader bs with
  | none => none
  | some (hs, body) =>
    let (bi, ids) : Option (Fin 16) × List RarSubheader := match hs with
      | .backoff b :: t => (some b, t)
      | t => (none, t)
    match ids.mapM (fun h => match h with | .rapid i => some i | .backoff _ => none) with
    | none => none
    | some ids =>
      match decodeRarPayload f ids body with
      | some (rars, pad) => some ⟨bi, rars, pad⟩
      | none => none

theorem decodeRarHeader_encode (l : List RarSubheader) (hl : l ≠ []) (rest : Bytes) :
    decodeRarHeader (encodeRarHeader l ++ rest) = some (l, rest) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons h l ih =>
    cases l with
    | nil => simp [encodeRarHeader, decodeRarHeader, RarSubheader.decode_encode]
    | cons k l =>
      have := ih (by simp)
      simp only [encodeRarHeader, List.cons_append, decodeRarHeader, RarSubheader.decode_encode,
        ite_true, this]

theorem decodeRarPayload_encode (f : RarFormat) (l : List (Fin 64 × MacRar))
    (h : ∀ x ∈ l, x.2.Wf f) (pad : Bytes) :
    decodeRarPayload f (l.map Prod.fst) (encodeRarPayload f l ++ pad) = some (l, pad) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x (by simp)
    have hlen := x.2.length_encode f
    simp only [List.map_cons, encodeRarPayload, List.append_assoc, decodeRarPayload,
      List.take_left' hlen, List.drop_left' hlen, MacRar.decode_encode f x.2 hx,
      ih (fun y hy => h y (by simp [hy]))]

theorem mapM_rapid (l : List (Fin 64)) :
    (l.map RarSubheader.rapid).mapM
      (fun h => match h with | .rapid i => some i | .backoff _ => none) = some l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.mapM_cons, ih]

/-- A Random Access Response decodes back, whatever the padding. -/
theorem RarPdu.decode_encode (f : RarFormat) (p : RarPdu) (hne : p.backoff ≠ none ∨ p.rars ≠ [])
    (h : ∀ x ∈ p.rars, x.2.Wf f) : RarPdu.decode f (p.encode f) = some p := by
  cases p with
  | mk bi rars pad =>
    have hs : (RarPdu.mk bi rars pad).subheaders ≠ [] := by
      unfold RarPdu.subheaders
      cases bi with
      | some b => simp
      | none =>
        simp only [Option.map_none, Option.toList_none, List.nil_append]
        intro hc
        rcases hne with hne | hne
        · exact hne rfl
        · exact hne (List.map_eq_nil_iff.mp hc)
    have hmap : rars.map (fun x => RarSubheader.rapid x.1)
        = (rars.map Prod.fst).map RarSubheader.rapid := by
      rw [List.map_map]; rfl
    unfold RarPdu.decode RarPdu.encode
    rw [List.append_assoc, decodeRarHeader_encode _ hs]
    have hp := decodeRarPayload_encode f rars h pad
    cases bi with
    | some b =>
      simp only [RarPdu.subheaders, Option.map_some, Option.toList_some, List.cons_append,
        List.nil_append, hmap, mapM_rapid, hp]
    | none =>
      cases rars with
      | nil => exact absurd hne (by simp)
      | cons x l =>
        simp only [RarPdu.subheaders, Option.map_none, Option.toList_none, List.nil_append, hmap,
          List.map_cons]
        have := mapM_rapid (x.1 :: l.map Prod.fst)
        simp only [List.map_cons] at this hp
        simp only [this, hp]

/-! ## SL-SCH (6.1.6, 6.2.4) -/

/-- SL-SCH subheader format version `0001`, `0010` or `0011`. -/
inductive SlVersion where
  | v1
  | v2
  | v3
  deriving Repr, DecidableEq

def SlVersion.code : SlVersion → Nat
  | .v1 => 1
  | .v2 => 2
  | .v3 => 3

/-- Octets of the DST field: 2 (16 bits) for V = 0001 and 0010, 3 for
V = 0011, which is used when the DST is 24 bits. -/
def SlVersion.dstOctets : SlVersion → Nat
  | .v3 => 3
  | _ => 2

/-- The version written: a 24-bit DST forces `0011`. -/
@[req "REQ-36321-6.2.4-001" "REQ-36321-6.2.4-002"]
def slVersion (dst24 : Bool) (unicast : Bool) : SlVersion :=
  if dst24 then .v3 else if unicast then .v2 else .v1

theorem slVersion_dst24 (u : Bool) : slVersion true u = .v3 := rfl

/-- The SL-SCH subheader: `V R R R R`, SRC (24 bits), DST. -/
structure SlSchHeader where
  version : SlVersion
  src : Nat
  dst : Nat
  deriving Repr, DecidableEq

def SlSchHeader.Wf (h : SlSchHeader) : Prop :=
  h.src < 256 ^ 3 ∧ h.dst < 256 ^ h.version.dstOctets

def SlSchHeader.encode (h : SlSchHeader) : Bytes :=
  octet (h.version.code * 16) :: beEncode 3 h.src ++ beEncode h.version.dstOctets h.dst

def SlSchHeader.decode : Bytes → Option (SlSchHeader × Bytes)
  | [] => none
  | b :: rest =>
    let v : Option SlVersion :=
      if b.toNat / 16 = 1 then some .v1 else if b.toNat / 16 = 2 then some .v2
      else if b.toNat / 16 = 3 then some .v3 else none
    match v with
    | none => none
    | some v =>
      if 3 + v.dstOctets ≤ rest.length then
        some (⟨v, beDecode (rest.take 3), beDecode ((rest.drop 3).take v.dstOctets)⟩,
          rest.drop (3 + v.dstOctets))
      else none

theorem SlSchHeader.decode_encode (h : SlSchHeader) (hw : h.Wf) (rest : Bytes) :
    SlSchHeader.decode (h.encode ++ rest) = some (h, rest) := by
  cases h with
  | mk v s d =>
    obtain ⟨hs, hd⟩ := hw
    have e : (octet (v.code * 16)).toNat = v.code * 16 :=
      toNat_octet (by cases v <;> simp [SlVersion.code])
    have hv : (if v.code * 16 / 16 = 1 then some SlVersion.v1
        else if v.code * 16 / 16 = 2 then some SlVersion.v2
        else if v.code * 16 / 16 = 3 then some SlVersion.v3 else none) = some v := by
      cases v <;> rfl
    have h1 := length_beEncode 3 s
    have h2 := length_beEncode v.dstOctets d
    simp only [SlSchHeader.encode, List.cons_append, List.append_assoc, SlSchHeader.decode, e, hv]
    have hl : 3 + v.dstOctets ≤
        (beEncode 3 s ++ (beEncode v.dstOctets d ++ rest)).length := by
      simp [h1, h2]
    have t1 : (beEncode 3 s ++ (beEncode v.dstOctets d ++ rest)).take 3 = beEncode 3 s :=
      List.take_left' h1
    have d1 : (beEncode 3 s ++ (beEncode v.dstOctets d ++ rest)).drop 3
        = beEncode v.dstOctets d ++ rest := List.drop_left' h1
    have d2 : (beEncode 3 s ++ (beEncode v.dstOctets d ++ rest)).drop (3 + v.dstOctets)
        = rest := by
      rw [← List.drop_drop, d1, List.drop_left' h2]
    rw [ite_eq_left hl, t1, d1, List.take_left' h2, d2, beDecode_beEncode_of_lt hs,
      beDecode_beEncode_of_lt hd]

/-! ## CB-Msg4 (6.1.7, 6.2.5, 6.2.6) -/

/-- The presence flags `H`, `TA` and `C` of a CMR subheader. -/
structure CmrFlags where
  harq : Bool
  ta : Bool
  crnti : Bool
  deriving Repr, DecidableEq

/-- Octets of a MAC CMR (table 6.2.6-1): the 6-octet identity, one shared
octet for HARQ resource and TA (BL/CE) or one each (NB-IoT), two for the
C-RNTI. -/
def cmrSize (nbIot : Bool) (f : CmrFlags) : Nat :=
  6 + (if nbIot then (if f.harq then 1 else 0) + (if f.ta then 1 else 0)
       else (if f.harq || f.ta then 1 else 0))
    + (if f.crnti then 2 else 0)

theorem cmrSize_bl_table : ∀ h t c : Bool, cmrSize false ⟨h, t, c⟩
    = 6 + (if h || t then 1 else 0) + (if c then 2 else 0) := by decide

/-- The rows of table 6.2.6-1. -/
theorem cmrSize_table :
    cmrSize false ⟨false, false, false⟩ = 6 ∧ cmrSize false ⟨false, false, true⟩ = 8 ∧
    cmrSize false ⟨false, true, false⟩ = 7 ∧ cmrSize false ⟨false, true, true⟩ = 9 ∧
    cmrSize false ⟨true, false, false⟩ = 7 ∧ cmrSize false ⟨true, false, true⟩ = 9 ∧
    cmrSize false ⟨true, true, false⟩ = 7 ∧ cmrSize false ⟨true, true, true⟩ = 9 ∧
    cmrSize true ⟨true, true, false⟩ = 8 ∧ cmrSize true ⟨true, true, true⟩ = 10 := by decide

/-- One CB-Msg4 subheader. -/
inductive Msg4Subheader where
  /-- `E/T=00/R/BI`; the R bit marks the last CB-Msg4. -/
  | backoff (lastMsg4 : Bool) (bi : Fin 16)
  /-- `E/T=01/R/R/H/TA/C`. -/
  | cmr (flags : CmrFlags)
  /-- `E/T=10/LCID` with an optional `F/L`. -/
  | lcid (lcid : Fin 32)
  deriving Repr, DecidableEq

def Msg4Subheader.encode (h : Msg4Subheader) (more : Bool) : UInt8 :=
  let e := if more then 128 else 0
  match h with
  | .backoff last bi => octet (e + (if last then 16 else 0) + bi.val)
  | .cmr f => octet (e + 32 + (if f.harq then 4 else 0) + (if f.ta then 2 else 0)
      + (if f.crnti then 1 else 0))
  | .lcid l => octet (e + 64 + l.val)

/-- `T = 11` is reserved. -/
def Msg4Subheader.decode (b : UInt8) : Option (Msg4Subheader × Bool) :=
  let more := b.toNat / 128 == 1
  let t := b.toNat / 32 % 4
  if t = 0 then some (.backoff (b.toNat / 16 % 2 == 1) ⟨b.toNat % 16, by omega⟩, more)
  else if t = 1 then
    some (.cmr ⟨b.toNat / 4 % 2 == 1, b.toNat / 2 % 2 == 1, b.toNat % 2 == 1⟩, more)
  else if t = 2 then some (.lcid ⟨b.toNat % 32, by omega⟩, more)
  else none

theorem Msg4Subheader.decode_encode (h : Msg4Subheader) (more : Bool) :
    Msg4Subheader.decode (h.encode more) = some (h, more) := by
  cases h with
  | backoff last bi =>
    revert last bi more; decide
  | cmr f =>
    obtain ⟨a, b, c⟩ := f
    revert a b c more; decide
  | lcid l =>
    revert l more; decide

/-- A MAC CMR: identity, and the optional fields announced by the flags. -/
structure MacCmr where
  crId : Bytes
  harqResource : Option Nat
  ta : Option (Fin 64)
  crnti : Option (Fin 65536)
  deriving Repr, DecidableEq

def MacCmr.flags (m : MacCmr) : CmrFlags :=
  ⟨m.harqResource.isSome, m.ta.isSome, m.crnti.isSome⟩

/-- BL/CE: one octet `TA(6) HARQ(2)` when either is present, the absent part
being all zeros. -/
def MacCmr.sharedOctet (m : MacCmr) : UInt8 :=
  octet ((m.ta.map Fin.val).getD 0 * 4 + m.harqResource.getD 0)

def MacCmr.encode (nbIot : Bool) (m : MacCmr) : Bytes :=
  let middle : Bytes :=
    if nbIot then
      (m.harqResource.map (fun h => [octet h])).getD [] ++
        (m.ta.map (fun t => [octet t.val])).getD []
    else if m.harqResource.isSome || m.ta.isSome then [m.sharedOctet] else []
  m.crId ++ middle ++ (m.crnti.map (fun r => beEncode 2 r.val)).getD []

/-- The CMR has the size of table 6.2.6-1. -/
theorem MacCmr.length_encode (nbIot : Bool) (m : MacCmr) (h : m.crId.length = 6) :
    (m.encode nbIot).length = cmrSize nbIot m.flags := by
  cases m with
  | mk i hq ta c =>
    cases nbIot <;> cases hq <;> cases ta <;> cases c <;>
      simp_all [MacCmr.encode, MacCmr.flags, cmrSize]

/-- Reserved values in a PDU received for the C-RNTI, the SPS C-RNTI or on a
configured assignment discard the whole PDU; on MCH, G-RNTI, SC-RNTI or
SL-SCH only the offending subheaders and their SDUs are ignored (5.11). -/
inductive ReservedAction where
  | discardPdu
  | ignoreSubheaders
  deriving Repr, DecidableEq

/-- The reception channels of clause 5.11. -/
inductive PduOrigin where
  | cRnti
  | spsCRnti
  | configuredAssignment
  | mch
  | gRnti
  | scRnti
  | slSch
  deriving Repr, DecidableEq

@[req "REQ-36321-5.11-001" "REQ-36321-5.11-002" "REQ-36321-5.11-003" "REQ-36321-5.11-004"]
def reservedAction : PduOrigin → ReservedAction
  | .cRnti | .spsCRnti | .configuredAssignment => .discardPdu
  | .mch | .gRnti | .scRnti | .slSch => .ignoreSubheaders

/-- In a control element, a field with a reserved value is ignored together
with the fields that depend on it (`dependsOn f g`: `f` is associated with
`g`). -/
@[req "REQ-36321-5.11-005"]
def ignoreReserved {α : Type} (reserved : α → Bool) (dependsOn : α → α → Bool)
    (fields : List α) : List α :=
  fields.filter (fun f => !reserved f && !fields.any (fun g => reserved g && dependsOn f g))

theorem ignoreReserved_noReserved {α : Type} (dep : α → α → Bool) (fields : List α) :
    ignoreReserved (fun _ => false) dep fields = fields := by
  simp [ignoreReserved]

end FiveGLean.TS36321
