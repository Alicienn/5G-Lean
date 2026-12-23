/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS31102.Network
import FiveGLean.TS33501.Privacy

/-!
# TS 31.102: security files of EPS and 5GS

The EPS and 5GS NAS security context files and when they are invalid, the 5G authentication
keys, the SUCI calculation information (read into the `SuciInfo` of TS 33.501), the SUPI in NAI
format, the routing indicator and the 5G NSWO configuration.
-/

namespace FiveGLean.TS31102

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS33501 FiveGLean.TS23003.Subscriber

/-! ## NAS security context (clauses 4.2.92, 4.4.11.4, 4.4.11.5) -/

/-- The fields of a stored NAS security context: key set identifier (ngKSI or KSI ASME, '07'
means no key), key, NAS counts and selected algorithms. -/
structure NasContext where
  ksi : UInt8
  key : Bytes
  ulCount : Fin (2 ^ 32)
  dlCount : Fin (2 ^ 32)
  algs : Bytes
  epsAlgs : Option Bytes := none
  plmn : Option Plmn := none

/-- The data objects '80' to '86' of the context. -/
def nscTlvs (c : NasContext) : List Tlv :=
  [⟨0x80, [c.ksi]⟩, ⟨0x81, c.key⟩, ⟨0x82, beEncode 4 c.ulCount.val⟩,
    ⟨0x83, beEncode 4 c.dlCount.val⟩, ⟨0x84, c.algs⟩] ++
  c.epsAlgs.toList.map (⟨0x85, ·⟩) ++ c.plmn.toList.map (⟨0x86, ·.encode⟩)

/-- A record: the context inside the data object 'A0', unused bytes 'FF'. -/
@[req "REQ-31102-4.2.92-004" "REQ-31102-4.4.11.4-006"]
def encodeNsc (size : Nat) (c : NasContext) : Bytes :=
  tlvFile size [⟨0xA0, encodeTlvs (nscTlvs c)⟩]

structure NasContext.Wf (c : NasContext) : Prop where
  inner : ∀ t ∈ nscTlvs c, t.Wf
  outer : (encodeTlvs (nscTlvs c)).length < 65536

/-- The key of a record the ME may use. The context is invalid when the record is all 'FF', the
key set identifier is '07' or the key length is '00'. -/
@[req "REQ-31102-4.2.92-003" "REQ-31102-4.2.92-005" "REQ-31102-4.4.11.4-005"
  "REQ-31102-4.4.11.4-007"]
def usableKey (record : Bytes) : Option Bytes :=
  match decodeTlvs record with
  | some (o :: _) =>
    if o.tag = 0xA0 then
      match decodeTlvs o.value with
      | some ts =>
        match lookupTag ts 0x80, lookupTag ts 0x81 with
        | some [k], some key => if k = 0x07 ∨ key = [] then none else some key
        | _, _ => none
      | none => none
    else none
  | _ => none

theorem usableKey_blank (n : Nat) : usableKey (List.replicate n 0xFF) = none := by
  have h : decodeTlvs (List.replicate n 0xFF) = some [] :=
    decodeTlvsFuel_pad _ _ (by cases n <;> simp)
  simp [usableKey, h]

theorem usableKey_encode (size : Nat) (c : NasContext) (h : c.Wf) :
    usableKey (encodeNsc size c) = if c.ksi = 0x07 ∨ c.key = [] then none else some c.key := by
  have h1 : decodeTlvs (encodeNsc size c) = some [⟨0xA0, encodeTlvs (nscTlvs c)⟩] := by
    refine decodeTlvs_tlvFile _ _ fun t ht => ?_
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨show (0xA0 : UInt8) ≠ 0xFF by decide, h.outer⟩
  have h2 : decodeTlvs (encodeTlvs (nscTlvs c)) = some (nscTlvs c) := by
    simpa using decodeTlvs_encode (nscTlvs c) h.inner 0
  unfold usableKey
  rw [h1]
  simp only [ite_true, h2]
  rfl

theorem usableKey_no_key (size : Nat) (c : NasContext) (h : c.Wf) (e : c.ksi = 0x07) :
    usableKey (encodeNsc size c) = none := by
  rw [usableKey_encode size c h]; simp [e]

theorem usableKey_valid (size : Nat) (c : NasContext) (h : c.Wf) (e : c.ksi ≠ 0x07)
    (k : c.key ≠ []) : usableKey (encodeNsc size c) = some c.key := by
  rw [usableKey_encode size c h]; simp [e, k]

/-- A NAS count field. -/
def readCount (b : Bytes) : Option (Fin (2 ^ 32)) :=
  if h : beDecode b < 2 ^ 32 then some ⟨beDecode b, h⟩ else none

theorem readCount_beEncode (c : Fin (2 ^ 32)) : readCount (beEncode 4 c.val) = some c := by
  have e : beDecode (beEncode 4 c.val) = c.val :=
    beDecode_beEncode_of_lt (Nat.lt_of_lt_of_eq c.isLt (by decide))
  simp only [readCount, e, c.isLt, dite_true, Fin.eta]

/-- The context read from the data objects '80' to '86'. -/
def nscFields (ts : List Tlv) : Option NasContext :=
  match lookupTag ts 0x80, lookupTag ts 0x81, (lookupTag ts 0x82).bind readCount,
      (lookupTag ts 0x83).bind readCount, lookupTag ts 0x84 with
  | some [k], some key, some ul, some dl, some algs =>
    some { ksi := k, key := key, ulCount := ul, dlCount := dl, algs := algs,
           epsAlgs := lookupTag ts 0x85,
           plmn := (lookupTag ts 0x86).bind FiveGLean.TS24501.IE.Mm2.PlmnId.decode }
  | _, _, _, _, _ => none

/-- What `nscFields` returns, for any list whose look ups succeed. Stated on abstract values so
that no proof evaluates the bound `2 ^ 32`. -/
theorem nscFields_of (ts : List Tlv) (k : UInt8) (key algs : Bytes) (ul dl : Fin (2 ^ 32))
    (h0 : lookupTag ts 0x80 = some [k]) (h1 : lookupTag ts 0x81 = some key)
    (h2 : (lookupTag ts 0x82).bind readCount = some ul)
    (h3 : (lookupTag ts 0x83).bind readCount = some dl) (h4 : lookupTag ts 0x84 = some algs) :
    nscFields ts = some
      { ksi := k, key := key, ulCount := ul, dlCount := dl, algs := algs,
        epsAlgs := lookupTag ts 0x85,
        plmn := (lookupTag ts 0x86).bind FiveGLean.TS24501.IE.Mm2.PlmnId.decode } := by
  unfold nscFields
  rw [h0, h1, h2, h3, h4]

theorem readCount_lookup (ts : List Tlv) (tag : UInt8) (n : Fin (2 ^ 32))
    (h : lookupTag ts tag = some (beEncode 4 n.val)) :
    (lookupTag ts tag).bind readCount = some n := by
  rw [h, Option.bind_some, readCount_beEncode]

theorem nscFields_nscTlvs (c : NasContext) : nscFields (nscTlvs c) = some c := by
  have l5 : lookupTag (nscTlvs c) 0x85 = c.epsAlgs := by
    obtain ⟨_, _, _, _, _, eps, plmn⟩ := c
    cases eps <;> cases plmn <;> rfl
  have l6 : lookupTag (nscTlvs c) 0x86 = c.plmn.map (·.encode) := by
    obtain ⟨_, _, _, _, _, eps, plmn⟩ := c
    cases eps <;> cases plmn <;> rfl
  have back : (c.plmn.map (·.encode)).bind FiveGLean.TS24501.IE.Mm2.PlmnId.decode = c.plmn := by
    cases c.plmn with
    | none => rfl
    | some q => exact FiveGLean.TS24501.IE.Mm2.PlmnId.decode_encode q
  rw [nscFields_of (nscTlvs c) c.ksi c.key c.algs c.ulCount c.dlCount rfl rfl
    (readCount_lookup _ _ _ rfl) (readCount_lookup _ _ _ rfl) rfl, l5, l6, back]

/-- Reads a whole stored context back. -/
def decodeNsc (record : Bytes) : Option NasContext :=
  match decodeTlvs record with
  | some (o :: _) => if o.tag = 0xA0 then (decodeTlvs o.value).bind nscFields else none
  | _ => none

theorem decodeNsc_of (record v : Bytes) (ts : List Tlv)
    (h1 : decodeTlvs record = some [⟨0xA0, v⟩]) (h2 : decodeTlvs v = some ts) :
    decodeNsc record = nscFields ts := by
  unfold decodeNsc
  rw [h1]
  simp only [ite_true, h2, Option.bind_some]

/-- The stored context is found again in full: keys, both NAS counts, algorithms and PLMN. -/
theorem decodeNsc_encodeNsc (size : Nat) (c : NasContext) (h : c.Wf) :
    decodeNsc (encodeNsc size c) = some c := by
  have h1 : decodeTlvs (encodeNsc size c) = some [⟨0xA0, encodeTlvs (nscTlvs c)⟩] := by
    refine decodeTlvs_tlvFile _ _ fun t ht => ?_
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨show (0xA0 : UInt8) ≠ 0xFF by decide, h.outer⟩
  have h2 : decodeTlvs (encodeTlvs (nscTlvs c)) = some (nscTlvs c) := by
    simpa using decodeTlvs_encode (nscTlvs c) h.inner 0
  rw [decodeNsc_of _ _ _ h1 h2, nscFields_nscTlvs]

/-- EF_EPSNSC holds one record, whatever the service table says. -/
@[req "REQ-31102-4.2.92-002"]
def epsNscRecords (_ust : ServiceTable) : Nat := 1

/-- The 5GS files hold two records when service n°136 (multiple NAS security contexts) is
available, one otherwise. -/
@[req "REQ-31102-4.4.11.4-002" "REQ-31102-4.4.11.4-003"]
def nsc3gppRecords (ust : ServiceTable) : Nat := if avail ust 136 then 2 else 1

@[req "REQ-31102-4.4.11.5-002" "REQ-31102-4.4.11.5-003"]
def nscNon3gppRecords (ust : ServiceTable) : Nat := nsc3gppRecords ust

theorem nsc3gppRecords_bounds (ust : ServiceTable) :
    1 ≤ nsc3gppRecords ust ∧ nsc3gppRecords ust ≤ 2 := by
  unfold nsc3gppRecords; split <;> omega

/-- The two records of the multiple registration case: the PLMN each context belongs to. -/
abbrev NscPair (α : Type) := Option (Plmn × α) × Option (Plmn × α)

def NscPair.holds {α : Type} (s : Option (Plmn × α)) (p : Plmn) : Bool :=
  match s with
  | some e => e.1.encode == p.encode
  | none => false

/-- A new context of PLMN `p` replaces the record of `p`, else fills an empty record, else
replaces the first one, so that each record stores the context of a different PLMN. -/
@[req "REQ-31102-4.4.11.4-004" "REQ-31102-4.4.11.5-004"]
def NscPair.store {α : Type} (s : NscPair α) (p : Plmn) (c : α) : NscPair α :=
  if NscPair.holds s.1 p then (some (p, c), s.2)
  else if NscPair.holds s.2 p then (s.1, some (p, c))
  else if s.1.isNone then (some (p, c), s.2)
  else if s.2.isNone then (s.1, some (p, c))
  else (some (p, c), s.2)

/-- No two records carry the same PLMN. -/
def NscPair.Distinct {α : Type} (s : NscPair α) : Prop :=
  ∀ a b, s.1 = some a → s.2 = some b → a.1.encode ≠ b.1.encode

theorem NscPair.distinct_store {α : Type} (s : NscPair α) (p : Plmn) (c : α) (h : s.Distinct) :
    (s.store p c).Distinct := by
  obtain ⟨x, y⟩ := s
  unfold NscPair.store
  by_cases h1 : NscPair.holds x p = true
  · rw [ite_eq_left h1]
    cases x with
    | none => simp [NscPair.holds] at h1
    | some a =>
      intro u v hu hv
      cases hu
      have e : a.1.encode = p.encode := by simpa [NscPair.holds] using h1
      simpa [e] using h a v rfl hv
  · rw [ite_eq_right h1]
    by_cases h2 : NscPair.holds y p = true
    · rw [ite_eq_left h2]
      cases y with
      | none => simp [NscPair.holds] at h2
      | some b =>
        intro u v hu hv
        cases hv
        cases x with
        | none => cases hu
        | some a =>
          cases hu
          simpa [NscPair.holds] using h1
    · rw [ite_eq_right h2]
      have new1 : ∀ z : Option (Plmn × α), NscPair.holds z p = false →
          NscPair.Distinct (some (p, c), z) := by
        intro z hz u v hu hv
        cases hu
        subst hv
        intro e
        simp [NscPair.holds, ← e] at hz
      have new2 : ∀ z : Option (Plmn × α), NscPair.holds z p = false →
          NscPair.Distinct (z, some (p, c)) := by
        intro z hz u v hu hv
        cases hv
        subst hu
        intro e
        simp [NscPair.holds, e] at hz
      have f1 : NscPair.holds x p = false := by simpa using h1
      have f2 : NscPair.holds y p = false := by simpa using h2
      cases x with
      | none => exact new1 y f2
      | some a =>
        cases y with
        | none => exact new2 _ f1
        | some b => exact new1 _ f2

/-! ## 5G authentication keys (clause 4.4.11.6) -/

/-- A 32 byte key which is not the "no valid key" value. -/
abbrev Key32 := { k : Bytes // k.length = 32 ∧ k ≠ List.replicate 32 0xFF }

structure AuthKeys where
  kausf : Key32
  kseaf3gpp : Option Key32
  kseafNon3gpp : Option Key32
  sorCounter : Option (Fin 65535)
  upuCounter : Option (Fin 65535)

def keyField (k : Option Key32) : Bytes :=
  match k with
  | some v => v.val
  | none => List.replicate 32 0xFF

def counterField (c : Option (Fin 65535)) : Bytes :=
  match c with
  | some v => beEncode 2 v.val
  | none => [0xFF, 0xFF]

def readKeyField (b : Bytes) : Option (Option Key32) :=
  if b = List.replicate 32 0xFF then some none
  else if h : b.length = 32 ∧ b ≠ List.replicate 32 0xFF then some (some ⟨b, h⟩)
  else none

def readCounterField (b : Bytes) : Option (Option (Fin 65535)) :=
  if b.length = 2 then
    if h : beDecode b < 65535 then some (some ⟨beDecode b, h⟩) else some none
  else none

theorem keyField_length (k : Option Key32) : (keyField k).length = 32 := by
  cases k with
  | none => simp [keyField]
  | some v => exact v.property.1

theorem counterField_length (c : Option (Fin 65535)) : (counterField c).length = 2 := by
  cases c <;> simp [counterField]

theorem readKeyField_keyField (k : Option Key32) : readKeyField (keyField k) = some k := by
  cases k with
  | none => simp [keyField, readKeyField]
  | some v =>
    simp only [keyField, readKeyField, v.property.2, ite_false]
    exact dite_eq_left (show v.val.length = 32 ∧ v.val ≠ List.replicate 32 0xFF from v.property)

theorem readCounterField_counterField (c : Option (Fin 65535)) :
    readCounterField (counterField c) = some c := by
  cases c with
  | none =>
    have : beDecode [0xFF, 0xFF] = 65535 := by rfl
    simp [counterField, readCounterField, this]
  | some v =>
    have h : beDecode (beEncode 2 v.val) = v.val :=
      beDecode_beEncode_of_lt (by have := v.isLt; omega)
    simp [counterField, readCounterField, h, v.isLt]

/-- The five data objects '80' to '84' with fixed lengths, 110 bytes in all. A key that is not
valid is 'FF...FF', a counter that is not valid is 'FFFF'. -/
@[req "REQ-31102-4.4.11.6-003" "REQ-31102-4.4.11.6-004" "REQ-31102-4.4.11.6-005"
  "REQ-31102-4.4.11.6-006"]
def encodeAuthKeys (a : AuthKeys) : Bytes :=
  0x80 :: 32 :: (a.kausf.val ++ 0x81 :: 32 :: (keyField a.kseaf3gpp ++
    0x82 :: 32 :: (keyField a.kseafNon3gpp ++ 0x83 :: 2 :: (counterField a.sorCounter ++
      0x84 :: 2 :: counterField a.upuCounter))))

@[req "REQ-31102-4.4.11.6-001"]
theorem encodeAuthKeys_length (a : AuthKeys) : (encodeAuthKeys a).length = 110 := by
  simp [encodeAuthKeys, a.kausf.property.1, keyField_length, counterField_length]

/-- The five data objects of the file. -/
def authKeyTlvs (a : AuthKeys) : List Tlv :=
  [⟨0x80, a.kausf.val⟩, ⟨0x81, keyField a.kseaf3gpp⟩, ⟨0x82, keyField a.kseafNon3gpp⟩,
    ⟨0x83, counterField a.sorCounter⟩, ⟨0x84, counterField a.upuCounter⟩]

theorem encodeAuthKeys_tlvs (a : AuthKeys) : encodeAuthKeys a = encodeTlvs (authKeyTlvs a) := by
  simp [encodeAuthKeys, authKeyTlvs, encodeTlvs, Tlv.encode, berLength, a.kausf.property.1,
    keyField_length, counterField_length]

def decodeAuthKeys (b : Bytes) : Option AuthKeys :=
  (decodeTlvs b).bind fun
    | [k, s, n, sor, upu] =>
      if h : k.value.length = 32 ∧ k.value ≠ List.replicate 32 0xFF then
        (readKeyField s.value).bind fun s' => (readKeyField n.value).bind fun n' =>
          (readCounterField sor.value).bind fun sor' =>
            (readCounterField upu.value).map fun upu' => ⟨⟨k.value, h⟩, s', n', sor', upu'⟩
      else none
    | _ => none

/-- Every key and counter, valid or not, is read back from EF_5GAUTHKEYS. -/
theorem decodeAuthKeys_encode (a : AuthKeys) : decodeAuthKeys (encodeAuthKeys a) = some a := by
  have wf : ∀ t ∈ authKeyTlvs a, t.Wf := by
    intro t ht
    simp only [authKeyTlvs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by dsimp only; decide,
        by simp [a.kausf.property.1, keyField_length, counterField_length]⟩
  have d : decodeTlvs (encodeAuthKeys a) = some (authKeyTlvs a) := by
    rw [encodeAuthKeys_tlvs]
    simpa using decodeTlvs_encode (authKeyTlvs a) wf 0
  unfold decodeAuthKeys
  rw [d]
  simp only [authKeyTlvs, Option.bind_some]
  rw [dite_eq_left a.kausf.property]
  simp [readKeyField_keyField, readCounterField_counterField]
  rfl

/-- A USIM with service n°123 but not n°133 only stores KAUSF and KSEAF for 3GPP access, in
octets 0 to 67. -/
@[req "REQ-31102-4.4.11.6-002"]
def storedAuthKeys (ust : ServiceTable) (a : AuthKeys) : Bytes :=
  if avail ust 133 then encodeAuthKeys a else (encodeAuthKeys a).take 68

theorem storedAuthKeys_no133 (ust : ServiceTable) (a : AuthKeys) (h : avail ust 133 = false) :
    storedAuthKeys ust a =
      0x80 :: 32 :: (a.kausf.val ++ 0x81 :: 32 :: keyField a.kseaf3gpp) := by
  have l1 := a.kausf.property.1
  have l2 := keyField_length a.kseaf3gpp
  simp only [storedAuthKeys, h, Bool.false_eq_true, ite_false, encodeAuthKeys]
  have e : ∀ t : Bytes, (0x80 :: 32 :: (a.kausf.val ++ 0x81 :: 32 :: (keyField a.kseaf3gpp ++ t))) =
      (0x80 :: 32 :: (a.kausf.val ++ 0x81 :: 32 :: keyField a.kseaf3gpp)) ++ t := by
    intro t; simp
  rw [e, List.take_append_of_le_length (by simp [l1, l2]),
    List.take_of_length_le (by simp [l1, l2])]

/-! ## SUCI calculation information (clause 4.4.11.8) -/

/-- The protection scheme list (scheme and key index, highest priority first, index 0 for no key)
and the list of home network public keys with their identifiers (0 to 255). -/
structure SuciEf where
  schemes : List (SchemeId × Fin 256)
  keys : List (Fin 256 × Bytes)

def encodePairs (l : List (SchemeId × Fin 256)) : Bytes :=
  l.flatMap fun p => [UInt8.ofNat p.1.val, UInt8.ofNat p.2.val]

def decodePairs : Bytes → Option (List (SchemeId × Fin 256))
  | [] => some []
  | [_] => none
  | a :: b :: r =>
    if h : a.toNat < 16 then
      (decodePairs r).map ((⟨a.toNat, h⟩, ⟨b.toNat, b.toNat_lt⟩) :: ·)
    else none

theorem decodePairs_encodePairs (l : List (SchemeId × Fin 256)) :
    decodePairs (encodePairs l) = some l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have h1 : (UInt8.ofNat p.1.val).toNat = p.1.val :=
      UInt8.toNat_ofNat_of_lt' (by have := p.1.isLt; change _ < 256; omega)
    have h2 : (UInt8.ofNat p.2.val).toNat = p.2.val :=
      UInt8.toNat_ofNat_of_lt' (by have := p.2.isLt; change _ < 256; omega)
    have e : encodePairs (p :: l) =
        UInt8.ofNat p.1.val :: UInt8.ofNat p.2.val :: encodePairs l := by
      simp [encodePairs]
    rw [e, decodePairs]
    have h3 : (UInt8.ofNat p.1.val).toNat < 16 := by rw [h1]; exact p.1.isLt
    rw [dite_eq_left h3, ih]
    simp [h1]

/-- Key identifier tag '80', key tag '81', repeated. -/
@[req "REQ-31102-4.4.11.8-005" "REQ-31102-4.4.11.8-008"]
def keyTlvs (l : List (Fin 256 × Bytes)) : List Tlv :=
  l.flatMap fun k => [⟨0x80, [UInt8.ofNat k.1.val]⟩, ⟨0x81, k.2⟩]

def decodeKeys : List Tlv → Option (List (Fin 256 × Bytes))
  | [] => some []
  | [_] => none
  | i :: k :: r =>
    match i.value with
    | [n] =>
      if i.tag = 0x80 ∧ k.tag = 0x81 then
        (decodeKeys r).map ((⟨n.toNat, n.toNat_lt⟩, k.value) :: ·)
      else none
    | _ => none

theorem decodeKeys_keyTlvs (l : List (Fin 256 × Bytes)) : decodeKeys (keyTlvs l) = some l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have h : (UInt8.ofNat p.1.val).toNat = p.1.val :=
      UInt8.toNat_ofNat_of_lt' (by have := p.1.isLt; change _ < 256; omega)
    have e : keyTlvs (p :: l) = ⟨0x80, [UInt8.ofNat p.1.val]⟩ :: ⟨0x81, p.2⟩ :: keyTlvs l := by
      simp [keyTlvs]
    rw [e, decodeKeys]
    simp [ih]

/-- The protection scheme list object 'A0' is always present; the key list object 'A1' is
absent when there is no key, and holds at least one key when present. -/
@[req "REQ-31102-4.4.11.8-004" "REQ-31102-4.4.11.8-006" "REQ-31102-4.4.11.8-007"]
def suciTlvs (e : SuciEf) : List Tlv :=
  ⟨0xA0, encodePairs e.schemes⟩ ::
    (if e.keys = [] then [] else [⟨0xA1, encodeTlvs (keyTlvs e.keys)⟩])

def encodeSuciEf (size : Nat) (e : SuciEf) : Bytes := tlvFile size (suciTlvs e)

def decodeSuciEf (bs : Bytes) : Option SuciEf :=
  match decodeTlvs bs with
  | some [s] =>
    if s.tag = 0xA0 then (decodePairs s.value).map (⟨·, []⟩) else none
  | some [s, k] =>
    if s.tag = 0xA0 ∧ k.tag = 0xA1 ∧ k.value ≠ [] then
      (decodePairs s.value).bind fun ps =>
        ((decodeTlvs k.value).bind decodeKeys).map (⟨ps, ·⟩)
    else none
  | _ => none

structure SuciEf.Wf (e : SuciEf) : Prop where
  list : (encodePairs e.schemes).length < 65536
  keys : ∀ t ∈ keyTlvs e.keys, t.Wf
  keyList : (encodeTlvs (keyTlvs e.keys)).length < 65536

theorem encodeTlvs_keyTlvs_ne_nil (l : List (Fin 256 × Bytes)) (h : l ≠ []) :
    encodeTlvs (keyTlvs l) ≠ [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons a r => simp [keyTlvs, encodeTlvs, Tlv.encode]

theorem decodeSuciEf_encode (size : Nat) (e : SuciEf) (h : e.Wf) :
    decodeSuciEf (encodeSuciEf size e) = some e := by
  have w : ∀ t ∈ suciTlvs e, t.Wf := by
    intro t ht
    simp only [suciTlvs, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨show (0xA0 : UInt8) ≠ 0xFF by decide, h.list⟩
    · split at ht
      · cases ht
      · simp only [List.mem_singleton] at ht
        subst ht
        exact ⟨show (0xA1 : UInt8) ≠ 0xFF by decide, h.keyList⟩
  have h1 : decodeTlvs (encodeSuciEf size e) = some (suciTlvs e) := decodeTlvs_tlvFile _ _ w
  obtain ⟨s, k⟩ := e
  unfold decodeSuciEf
  rw [h1]
  by_cases hk : k = []
  · subst hk
    simp [suciTlvs, decodePairs_encodePairs]
  · have h2 : decodeTlvs (encodeTlvs (keyTlvs k)) = some (keyTlvs k) := by
      simpa using decodeTlvs_encode (keyTlvs k) h.keys 0
    simp [suciTlvs, hk, decodePairs_encodePairs, h2, decodeKeys_keyTlvs,
      encodeTlvs_keyTlvs_ne_nil k hk]

/-- The key a key index points to: its position in the key list from 1, 0 for none. -/
def SuciEf.keyAt (e : SuciEf) (index : Nat) : Option (Fin 256 × Bytes) :=
  if index = 0 then none else e.keys[index - 1]?

/-- The entry the ME uses: the highest priority scheme it supports, with its key. -/
def SuciEf.select (supported : List SchemeId) (e : SuciEf) :
    Option (SchemeId × Option (Fin 256 × Bytes)) :=
  (e.schemes.find? fun p => supported.contains p.1).map fun p => (p.1, e.keyAt p.2.val)

/-- What the ME of TS 33.501 receives from the file. -/
def SuciEf.toSuciInfo (supported : List SchemeId) (ri : RoutingIndicator) (e : SuciEf) :
    SuciInfo :=
  { homeNetworkPublicKey := (e.select supported).bind (·.2),
    priority := e.schemes.map (·.1),
    routingIndicator := ri }

/-- The ME of TS 33.501 picks the scheme the file selects when its key is provisioned. -/
theorem meScheme_toSuciInfo (supported : List SchemeId) (ri : RoutingIndicator) (e : SuciEf)
    (s : SchemeId) (k : Fin 256 × Bytes) (h : e.select supported = some (s, some k)) :
    meScheme supported (e.toSuciInfo supported ri) = some s := by
  have hp : (e.schemes.map (·.1)).find? (supported.contains ·) = some s := by
    rw [List.find?_map]
    simp only [SuciEf.select, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, he⟩ := h
    simp only [Prod.mk.injEq] at he
    rw [Option.map_eq_some_iff]
    exact ⟨p, hp, he.1⟩
  have hk : (e.toSuciInfo supported ri).homeNetworkPublicKey = some k := by
    simp [SuciEf.toSuciInfo, h]
  have hne : (e.toSuciInfo supported ri).priority.isEmpty = false := by
    simp only [SuciEf.toSuciInfo]
    cases hs : e.schemes.map (·.1) with
    | nil => rw [hs] at hp; cases hp
    | cons _ _ => rfl
  unfold meScheme
  rw [hk, hne]
  simpa [SuciEf.toSuciInfo] using hp

/-! ## SUPI in NAI format (clause 4.4.11.10) -/

/-- A network specific identifier ('80'), a global line identifier ('81') or a global cable
identifier ('82'), in UTF-8. There is no case for an IMSI. -/
@[req "REQ-31102-4.4.11.10-002"]
inductive SupiNai where
  | nsi (utf8 : Bytes)
  | gli (utf8 : Bytes)
  | gci (utf8 : Bytes)

def SupiNai.tlv : SupiNai → Tlv
  | .nsi v => ⟨0x80, v⟩
  | .gli v => ⟨0x81, v⟩
  | .gci v => ⟨0x82, v⟩

def SupiNai.ofTlv (t : Tlv) : Option SupiNai :=
  if t.tag = 0x80 then some (.nsi t.value)
  else if t.tag = 0x81 then some (.gli t.value)
  else if t.tag = 0x82 then some (.gci t.value)
  else none

theorem SupiNai.ofTlv_tlv (s : SupiNai) : SupiNai.ofTlv s.tlv = some s := by
  cases s <;> rfl

/-- The SUPI type that goes with the identifier. -/
def SupiNai.supiType : SupiNai → SupiType
  | .nsi _ => .nsi
  | .gli _ => .gli
  | .gci _ => .gci

theorem SupiNai.supiType_ne_imsi (s : SupiNai) : s.supiType ≠ .imsi := by
  cases s <;> exact fun h => SupiType.noConfusion h

/-- A realm that already carries the NID means that EF_NID is not provisioned, so service
n°146 is not available. -/
@[req "REQ-31102-4.4.11.10-003"]
def NidProvisioningOk (ust : ServiceTable) (realmHasNid : Bool) : Prop :=
  realmHasNid = true → avail ust 146 = false

theorem nidProvisioningOk_without_nid (ust : ServiceTable) : NidProvisioningOk ust false :=
  fun h => Bool.noConfusion h

/-! ## Routing indicator (clause 4.4.11.11) -/

/-- Two bytes of BCD digits coded as TS 24.501 defines, then two RFU bytes; there is at least
one digit. -/
@[req "REQ-31102-4.4.11.11-002"]
def encodeRoutingIndicator (r : RoutingIndicator) : Bytes := encodeDigits 2 r.val ++ [0xFF, 0xFF]

def decodeRoutingIndicator (b : Bytes) : Option RoutingIndicator :=
  (decodeDigits (b.take 2)).bind fun ds =>
    if h : 1 ≤ ds.length ∧ ds.length ≤ 4 then some ⟨ds, h⟩ else none

theorem encodeDigits_length_le4 (ds : List (Fin 10)) (h : ds.length ≤ 4) :
    (encodeDigits 2 ds).length = 2 := by
  refine padFF_length _ _ ?_
  rw [length_bcdEncode]; omega

theorem decodeRoutingIndicator_encode (r : RoutingIndicator) :
    decodeRoutingIndicator (encodeRoutingIndicator r) = some r := by
  obtain ⟨ds, h⟩ := r
  have l : (encodeDigits 2 ds).length = 2 := encodeDigits_length_le4 ds h.2
  have t : (encodeRoutingIndicator ⟨ds, h⟩).take 2 = encodeDigits 2 ds := by
    unfold encodeRoutingIndicator
    rw [List.take_append_of_le_length (by change _ ≤ (encodeDigits 2 ds).length; omega),
      List.take_of_length_le (by change (encodeDigits 2 ds).length ≤ _; omega)]
  simp [decodeRoutingIndicator, t, decodeDigits_encode, h]

theorem encodeRoutingIndicator_length (r : RoutingIndicator) :
    (encodeRoutingIndicator r).length = 4 := by
  have := encodeDigits_length_le4 r.val r.property.2
  simp [encodeRoutingIndicator, this]

/-! ## Trusted non-3GPP serving network names and 5G NSWO (clauses 4.4.11.13, 4.4.11.19) -/

/-- A serving network name of EF_TN3GPPSNN, encoded in UTF-8. -/
@[req "REQ-31102-4.4.11.13-002"]
def encodeSnName (name : String) : Bytes := name.toUTF8.toList

/-- The WLAN offload method: 5G NSWO when the indicator is '01'. -/
inductive NswoMethod where
  | fiveG
  | eps
  deriving DecidableEq

@[req "REQ-31102-4.4.11.19-002"]
def nswoMethod (indicator : UInt8) : NswoMethod := if indicator = 0x01 then .fiveG else .eps

theorem nswoMethod_enabled : nswoMethod 0x01 = .fiveG := rfl

end FiveGLean.TS31102
