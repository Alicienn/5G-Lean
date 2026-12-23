/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.Mm2D

/-!
# TS 24.501 clauses 9.11.3.38, 9.11.3.39 and 9.11.3.49 (part B)

Operator-defined access category definitions, payload container and service
area list (value parts only).
-/

namespace FiveGLean.TS24501.IE.Mm2

open FiveGLean.Core FiveGLean.Core.Bytes

variable {α : Type}

/-! ## Service area list (9.11.3.49) -/

/-- Header octet of a partial list: allowed type (bit 8), type of list (bits 7, 6) and
number of elements (bits 5 to 1). -/
def hdrOctet (a t c : Nat) : UInt8 := octet (a * 128 + t * 32 + c)

theorem field_hdrOctet (a t c : Nat) (ha : a < 2) (ht : t < 4) (hc : c < 32) :
    field (hdrOctet a t c) 8 1 = a ∧ field (hdrOctet a t c) 6 2 = t ∧
    field (hdrOctet a t c) 1 5 = c := by
  have h : (hdrOctet a t c).toNat = a * 128 + t * 32 + c := toNat_octet (by omega)
  simp only [field, h]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega

/-- The number of elements: values 1 to 16 are coded as 0 to 15; all other values are
unused and interpreted as 16 by the UE. -/
@[req "REQ-24501-9.11.3.49-004"]
def numElements (v : Nat) : Nat := if v < 16 then v + 1 else 16

/-- A partial service area list. `nonAllowed` is the allowed type bit: `true` means that
the TAIs are in the non-allowed area. -/
inductive PartialServiceAreaList where
  /-- Type "00": TACs of one PLMN, non-consecutive values. -/
  | tacs (nonAllowed : Bool) (plmn : PlmnId) (tacs : List Tac)
  /-- Type "01": `count` consecutive TACs starting at `first`. -/
  | consecutive (nonAllowed : Bool) (plmn : PlmnId) (first : Tac) (count : Nat)
  /-- Type "10": TAIs of different PLMNs. -/
  | tais (nonAllowed : Bool) (tais : List (PlmnId × Tac))
  /-- Type "11": all TAIs of the PLMNs in the registration area; allowed type is "0",
  the number of elements is ignored and the three MCC/MNC octets can be ignored (kept raw). -/
  | allPlmns (plmnOctets : UInt8 × UInt8 × UInt8)
  deriving Repr, DecidableEq

namespace PartialServiceAreaList

/-- The allowed type bit (`true`: non-allowed area). -/
def nonAllowed : PartialServiceAreaList → Bool
  | tacs n _ _ => n | consecutive n _ _ _ => n | tais n _ => n | allPlmns _ => false

/-- The TAIs of a partial list (type "11" contributes none, it stands for all TAIs
of the PLMNs). -/
def expand : PartialServiceAreaList → List (PlmnId × Nat)
  | tacs _ p ts => ts.map fun t => (p, t.val)
  | consecutive _ p f k => (List.range k).map fun j => (p, f.val + j)
  | tais _ l => l.map fun x => (x.1, x.2.val)
  | allPlmns _ => []

def Wf : PartialServiceAreaList → Prop
  | tacs _ _ ts => 1 ≤ ts.length ∧ ts.length ≤ 16
  | consecutive _ _ _ k => 1 ≤ k ∧ k ≤ 16
  | tais _ l => 1 ≤ l.length ∧ l.length ≤ 16
  | allPlmns _ => True

def tacParser : Parser Tac
  | a :: b :: c :: r => some (decodeTac a b c, r)
  | _ => none

def plmnParser : Parser PlmnId
  | a :: b :: c :: r => (PlmnId.decode [a, b, c]).map fun p => (p, r)
  | _ => none

def taiParser : Parser (PlmnId × Tac) := fun b =>
  match plmnParser b with
  | none => none
  | some (p, r) => (tacParser r).map fun (t, r') => ((p, t), r')

def encTai (x : PlmnId × Tac) : Bytes := x.1.encode ++ encodeTac x.2

theorem tacParser_enc (t : Tac) (r : Bytes) : tacParser (encodeTac t ++ r) = some (t, r) := by
  obtain ⟨a, b, c, h1, h2⟩ := decodeTac_encodeTac t
  simp [h1, tacParser, h2]

theorem plmnParser_enc (p : PlmnId) (r : Bytes) : plmnParser (p.encode ++ r) = some (p, r) := by
  have := PlmnId.decode_encode p
  simp only [PlmnId.encode] at this ⊢
  simp [plmnParser, this]

theorem taiParser_enc (x : PlmnId × Tac) (r : Bytes) :
    taiParser (encTai x ++ r) = some (x, r) := by
  obtain ⟨p, t⟩ := x
  simp [taiParser, encTai, plmnParser_enc, tacParser_enc]

theorem encTai_ne (x : PlmnId × Tac) : encTai x ≠ [] := by
  simp [encTai, PlmnId.encode]

theorem encodeTac_ne (t : Tac) : encodeTac t ≠ [] := by simp [encodeTac, beEncode]

/-- Coding of one partial list. -/
@[req "REQ-24501-9.11.3.49-007" "REQ-24501-9.11.3.49-008" "REQ-24501-9.11.3.49-009"]
def encode : PartialServiceAreaList → Bytes
  | tacs n p ts => hdrOctet (b2n n) 0 (ts.length - 1) :: (p.encode ++ ts.flatMap encodeTac)
  | consecutive n p f k => hdrOctet (b2n n) 1 (k - 1) :: (p.encode ++ encodeTac f)
  | tais n l => hdrOctet (b2n n) 2 (l.length - 1) :: l.flatMap encTai
  | allPlmns (a, b, c) => [hdrOctet 0 3 0, a, b, c]

/-- Type "11": allowed type "1" is interpreted as "0" and the number of elements is ignored. -/
@[req "REQ-24501-9.11.3.49-006"]
def parse : Parser PartialServiceAreaList
  | [] => none
  | o :: r =>
    let n := numElements (field o 1 5)
    let nonAllowed := field o 8 1 == 1
    match field o 6 2 with
    | 0 =>
      match plmnParser r with
      | none => none
      | some (p, r1) => (parseCount tacParser n r1).map fun (ts, r2) => (tacs nonAllowed p ts, r2)
    | 1 =>
      match plmnParser r with
      | none => none
      | some (p, r1) => (tacParser r1).map fun (t, r2) => (consecutive nonAllowed p t n, r2)
    | 2 => (parseCount taiParser n r).map fun (l, r2) => (tais nonAllowed l, r2)
    | _ =>
      match r with
      | a :: b :: c :: r' => some (allPlmns (a, b, c), r')
      | _ => none

theorem parse_encode (x : PartialServiceAreaList) (hx : x.Wf) (r : Bytes) :
    parse (x.encode ++ r) = some (x, r) := by
  cases x with
  | tacs n p ts =>
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨hf1, hf2, hf3⟩ := field_hdrOctet (b2n n) 0 (ts.length - 1) (by cases n <;> simp [b2n])
      (by omega) (by omega)
    have hn : numElements (ts.length - 1) = ts.length := by simp [numElements]; split <;> omega
    have := parseCount_flatMap (p := tacParser) tacParser_enc ts r
    simp only [encode, List.cons_append, List.append_assoc, parse, hf3, hf2, hf1, hn,
      plmnParser_enc, this]
    cases n <;> simp [b2n]
  | consecutive n p f k =>
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨hf1, hf2, hf3⟩ := field_hdrOctet (b2n n) 1 (k - 1) (by cases n <;> simp [b2n])
      (by omega) (by omega)
    have hn : numElements (k - 1) = k := by simp [numElements]; split <;> omega
    simp only [encode, List.cons_append, List.append_assoc, parse, hf3, hf2, hf1, hn,
      plmnParser_enc, tacParser_enc]
    cases n <;> simp [b2n]
  | tais n l =>
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨hf1, hf2, hf3⟩ := field_hdrOctet (b2n n) 2 (l.length - 1) (by cases n <;> simp [b2n])
      (by omega) (by omega)
    have hn : numElements (l.length - 1) = l.length := by simp [numElements]; split <;> omega
    have := parseCount_flatMap (p := taiParser) taiParser_enc l r
    simp only [encode, List.cons_append, parse, hf3, hf2, hf1, hn, this]
    cases n <;> simp [b2n]
  | allPlmns pl =>
    obtain ⟨a, b, c⟩ := pl
    obtain ⟨hf1, hf2, hf3⟩ := field_hdrOctet 0 3 0 (by omega) (by omega) (by omega)
    simp [encode, parse, hf2]

theorem encode_ne (x : PartialServiceAreaList) : x.encode ≠ [] := by
  cases x with
  | tacs n p ts => simp [encode]
  | consecutive n p f k => simp [encode]
  | tais n l => simp [encode]
  | allPlmns pl => obtain ⟨a, b, c⟩ := pl; simp [encode]

end PartialServiceAreaList

/-- Value part of the Service area list IE (4 to 112 octets, at most 16 TAIs). -/
structure ServiceAreaList where
  lists : List PartialServiceAreaList
  deriving Repr, DecidableEq

namespace ServiceAreaList

def encode (s : ServiceAreaList) : Bytes := s.lists.flatMap PartialServiceAreaList.encode

/-- Parses partial lists until the 16 TAIs are stored (`c` counts the TAIs parsed so far);
the remaining octets are ignored without being parsed. -/
def parseCapped : Nat → Nat → Bytes → Option (List PartialServiceAreaList)
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | n + 1, c, b@(_ :: _) =>
    if 16 ≤ c then some []
    else
      match PartialServiceAreaList.parse b with
      | none => none
      | some (x, r) => (parseCapped n (c + x.expand.length) r).map (x :: ·)

/-- "If more than 16 TAIs are included in this information element, the UE shall store the
first 16 TAIs and ignore the remaining octets": once 16 TAIs are parsed, the rest of the
octets is not parsed (a malformed tail does not reject the IE). The partial list that
contains the 16th TAI is kept whole; `storedTais` keeps the first 16 TAIs. -/
@[req "REQ-24501-9.11.3.49-003"]
def decode (b : Bytes) : Option ServiceAreaList :=
  (parseCapped b.length 0 b).map (⟨·⟩)

/-- Lists that a decoder parses completely: every list starts before 16 TAIs are stored. -/
def Capped : Nat → List PartialServiceAreaList → Prop
  | _, [] => True
  | c, x :: xs => c < 16 ∧ Capped (c + x.expand.length) xs

theorem parseCapped_flatMap :
    ∀ (xs : List PartialServiceAreaList) (n c : Nat), (∀ x ∈ xs, x.Wf) → Capped c xs →
      xs.length ≤ n → parseCapped n c (xs.flatMap PartialServiceAreaList.encode) = some xs
  | [], n, c, _, _, _ => by cases n <;> simp [parseCapped]
  | x :: xs, n, c, hw, hc, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    obtain ⟨h16, hc'⟩ := hc
    have ih := parseCapped_flatMap xs m (c + x.expand.length)
      (fun y hy => hw y (by simp [hy])) hc' (by simp at hn; omega)
    obtain ⟨a, as, hx⟩ := List.exists_cons_of_ne_nil (PartialServiceAreaList.encode_ne x)
    have key := PartialServiceAreaList.parse_encode x (hw x (by simp)) (xs.flatMap PartialServiceAreaList.encode)
    rw [List.flatMap_cons]
    rw [hx] at key ⊢
    rw [List.cons_append] at key ⊢
    simp only [parseCapped, key]
    simp [h16, ih]

/-- All the TAIs of the list, in order. -/
def tais (s : ServiceAreaList) : List (PlmnId × Nat) :=
  s.lists.flatMap PartialServiceAreaList.expand

/-- The UE stores the complete list, but at most the first 16 TAIs. -/
@[req "REQ-24501-9.11.3.49-002" "REQ-24501-9.11.3.49-003"]
def storedTais (s : ServiceAreaList) : List (PlmnId × Nat) := s.tais.take 16

/-- The allowed type is the same in all partial lists; every partial list is
well formed; at least one partial list and at most 16 TAIs. -/
@[req "REQ-24501-9.11.3.49-001"]
def Wf (s : ServiceAreaList) : Prop :=
  1 ≤ s.lists.length ∧ s.tais.length ≤ 16 ∧ (∀ l ∈ s.lists, l.Wf) ∧
  (∀ l ∈ s.lists, ∀ l' ∈ s.lists, l.nonAllowed = l'.nonAllowed) ∧ Capped 0 s.lists

theorem decode_encode (s : ServiceAreaList) (h : ∀ l ∈ s.lists, l.Wf) (hc : Capped 0 s.lists) :
    decode s.encode = some s := by
  obtain ⟨xs⟩ := s
  have := parseCapped_flatMap xs (xs.flatMap PartialServiceAreaList.encode).length 0 h hc
    (length_le_flatMap PartialServiceAreaList.encode_ne xs)
  show (parseCapped (xs.flatMap PartialServiceAreaList.encode).length 0
    (xs.flatMap PartialServiceAreaList.encode)).map (fun l => (⟨l⟩ : ServiceAreaList)) =
      some ⟨xs⟩
  rw [this]; rfl

/-- Strict round trip under the full well-formedness predicate. -/
theorem decode_encode_wf (s : ServiceAreaList) (h : s.Wf) : decode s.encode = some s :=
  decode_encode s h.2.2.1 h.2.2.2.2

/-- Mixed lists of the example: PLMN 001/01, TACs 1 and 2 (type "00"). -/
example :
    (PartialServiceAreaList.tacs false ⟨(0, 0, 1), 0, 1, none⟩ [1, 2]).encode =
      [0x01, 0x00, 0xF1, 0x10, 0, 0, 1, 0, 0, 2] := by decide

/-- Octets after the first 16 TAIs are ignored even when malformed. -/
example :
    decode ([0x0F, 0x00, 0xF1, 0x10] ++ (List.range 16).flatMap (fun i => [0, 0, i.toUInt8 + 1]) ++
      [0xFF, 0xFF]) ≠ none := by decide

end ServiceAreaList


/-! ## Operator-defined access category definitions (9.11.3.38) -/

/-- Criteria component of an operator-defined access category definition. The criteria type
octet is 0 for DNN, 1 for OS Id + OS App Id and 2 for S-NSSAI; other values are reserved. -/
inductive Criterion where
  /-- DNN type: one or more DNN values (APNs), each at most 255 octets. -/
  | dnn (names : List Bytes)
  /-- OS Id + OS App Id type: a 16-octet UUID and an OS specific application identifier. -/
  | osApp (apps : List (Bytes × Bytes))
  /-- S-NSSAI type: SST with optional SD. -/
  | snssai (items : List SstSd)
  deriving Repr, DecidableEq

namespace Criterion

def encOs (a : Bytes × Bytes) : Bytes := a.1 ++ lv1Enc (fun b => b) a.2

def osParser : Parser (Bytes × Bytes) := fun b =>
  if 16 ≤ b.length then
    (lv1Parser some (b.drop 16)).map fun (a, r) => ((b.take 16, a), r)
  else none

/-- Each criteria component is a one-octet criteria type followed by the criteria value;
the type is transmitted first. -/
@[req "REQ-24501-9.11.3.38-001" "REQ-24501-9.11.3.38-002" "REQ-24501-9.11.3.38-003"
  "REQ-24501-9.11.3.38-004" "REQ-24501-9.11.3.38-005"]
def encode : Criterion → Bytes
  | dnn ns => 0 :: encCounted (lv1Enc (fun b => b)) ns
  | osApp as => 1 :: encCounted encOs as
  | snssai xs => 2 :: encCounted (lv1Enc SstSd.encode) xs

/-- Reserved criteria types are rejected. -/
def parse : Parser Criterion
  | [] => none
  | t :: r =>
    if t = 0 then (parseCounted (lv1Parser some) r).map fun (ns, r') => (dnn ns, r')
    else if t = 1 then (parseCounted osParser r).map fun (as, r') => (osApp as, r')
    else if t = 2 then (parseCounted (lv1Parser SstSd.decode) r).map fun (xs, r') => (snssai xs, r')
    else none

/-- One to 255 values of the stated kinds. -/
def Wf : Criterion → Prop
  | dnn ns => 1 ≤ ns.length ∧ ns.length < 256 ∧ ∀ n ∈ ns, n.length < 256
  | osApp as => 1 ≤ as.length ∧ as.length < 256 ∧ ∀ a ∈ as, a.1.length = 16 ∧ a.2.length < 256
  | snssai xs => 1 ≤ xs.length ∧ xs.length < 256

theorem osParser_enc (a : Bytes × Bytes) (h1 : a.1.length = 16) (h2 : a.2.length < 256)
    (r : Bytes) : osParser (encOs a ++ r) = some (a, r) := by
  obtain ⟨u, v⟩ := a
  simp only at h1 h2
  have hl : 16 ≤ (encOs (u, v) ++ r).length := by simp [encOs, h1]
  have hd : (encOs (u, v) ++ r).drop 16 = lv1Enc (fun b => b) v ++ r := by
    simp only [encOs, List.append_assoc]; rw [List.drop_left' h1]
  have ht : (encOs (u, v) ++ r).take 16 = u := by
    simp only [encOs, List.append_assoc]; rw [List.take_left' h1]
  have := lv1Parser_enc (dec := (some : Bytes → Option Bytes)) (enc := fun b => b)
    (fun _ => rfl) (x := v) h2 r
  rw [osParser, ite_eq_left hl]
  simp [hd, ht, this]

theorem parse_encode (c : Criterion) (h : c.Wf) (r : Bytes) :
    parse (c.encode ++ r) = some (c, r) := by
  cases c with
  | dnn ns =>
    obtain ⟨_, h2, h3⟩ := h
    have hp : ∀ x ∈ ns, ∀ r, lv1Parser (some : Bytes → Option Bytes)
        (lv1Enc (fun b => b) x ++ r) = some (x, r) :=
      fun x hx r => lv1Parser_enc (fun _ => rfl) (h3 x hx) r
    simp [encode, parse, parseCounted_enc_mem hp h2]
  | osApp as =>
    obtain ⟨_, h2, h3⟩ := h
    have hp : ∀ x ∈ as, ∀ r, osParser (encOs x ++ r) = some (x, r) :=
      fun x hx r => osParser_enc x (h3 x hx).1 (h3 x hx).2 r
    simp [encode, parse, parseCounted_enc_mem hp h2]
  | snssai xs =>
    obtain ⟨_, h2⟩ := h
    have hp : ∀ x ∈ xs, ∀ r, lv1Parser SstSd.decode (lv1Enc SstSd.encode x ++ r) = some (x, r) :=
      fun x _ r => lv1Parser_enc SstSd.decode_encode
        (by have := SstSd.length_encode_le x; omega) r
    simp [encode, parse, parseCounted_enc_mem hp h2]

theorem encode_ne (c : Criterion) : c.encode ≠ [] := by cases c <;> simp [encode]

end Criterion

/-- Standardized access category numbers: 0 to 7, 9 and 10; other values are reserved. -/
def validStandardized (n : Nat) : Prop := n ≤ 7 ∨ n = 9 ∨ n = 10

instance (n : Nat) : Decidable (validStandardized n) := by unfold validStandardized; infer_instance

/-- One operator-defined access category definition (the contents after its length octet). -/
structure AccessCategoryDefinition where
  precedence : UInt8
  /-- Operator-defined access category number 32 + `number` (bits 5 to 1 of octet 6). -/
  number : Fin 32
  criteria : List Criterion
  /-- Standardized access category, present iff PSAC is set. -/
  standardized : Option (Fin 32)
  deriving Repr, DecidableEq

namespace AccessCategoryDefinition

def criteriaBytes (d : AccessCategoryDefinition) : Bytes := d.criteria.flatMap Criterion.encode

def encode (d : AccessCategoryDefinition) : Bytes :=
  d.precedence :: hdrOctet (b2n d.standardized.isSome) 0 d.number.val ::
    octet d.criteriaBytes.length :: (d.criteriaBytes ++
      (match d.standardized with | none => [] | some v => [hdrOctet 0 0 v.val]))

def decode : Bytes → Option AccessCategoryDefinition
  | prec :: o6 :: clen :: r =>
    if clen.toNat ≤ r.length then
      match decodeAll Criterion.parse (r.take clen.toNat) with
      | none => none
      | some cs =>
        if field o6 8 1 == 1 then
          match r.drop clen.toNat with
          | [s] =>
            if validStandardized (field s 1 5) then
              some ⟨prec, ⟨field o6 1 5, by have := field_lt o6 1 5; omega⟩, cs,
                some ⟨field s 1 5, by have := field_lt s 1 5; omega⟩⟩
            else none
          | _ => none
        else if r.drop clen.toNat = [] then
          some ⟨prec, ⟨field o6 1 5, by have := field_lt o6 1 5; omega⟩, cs, none⟩
        else none
    else none
  | _ => none

/-- The criteria are well formed and fit the one-octet length field, a present standardized
category is valid, and the contents fit the one-octet length of the definition. -/
def Wf (d : AccessCategoryDefinition) : Prop :=
  (∀ c ∈ d.criteria, c.Wf) ∧ d.criteriaBytes.length < 256 ∧
  (∀ v, d.standardized = some v → validStandardized v.val) ∧ d.encode.length < 256

theorem decode_encode (d : AccessCategoryDefinition) (h : d.Wf) : decode d.encode = some d := by
  obtain ⟨prec, num, cs, std⟩ := d
  obtain ⟨h1, h2, h3, _⟩ := h
  simp only [criteriaBytes] at h2
  have hcs : decodeAll Criterion.parse (cs.flatMap Criterion.encode) = some cs :=
    decodeAll_flatMap_mem Criterion.encode_ne cs (fun x hx r => Criterion.parse_encode x (h1 x hx) r)
  have hlen : (octet (cs.flatMap Criterion.encode).length).toNat = (cs.flatMap Criterion.encode).length :=
    toNat_octet h2
  cases std with
  | none =>
    obtain ⟨hf1, _, hf3⟩ := field_hdrOctet 0 0 num.val (by omega) (by omega) num.isLt
    simp only [encode, decode, criteriaBytes, Option.isSome_none, b2n]
    generalize cs.flatMap Criterion.encode = cb at *
    simp [hlen, hcs, hdrOctet] at hf1 hf3 ⊢
    simp [hf1, hf3]
  | some v =>
    obtain ⟨hf1, _, hf3⟩ := field_hdrOctet 1 0 num.val (by omega) (by omega) num.isLt
    obtain ⟨g1, _, g3⟩ := field_hdrOctet 0 0 v.val (by omega) (by omega) v.isLt
    have hv := h3 v rfl
    simp only [encode, decode, criteriaBytes, Option.isSome_some, b2n]
    generalize cs.flatMap Criterion.encode = cb at *
    simp [hlen, hcs, hdrOctet] at hf1 hf3 g3 ⊢
    simp [hf1, hf3, g3, hv]

end AccessCategoryDefinition

/-- Value part of the Operator-defined access category definitions IE: zero to 32
definitions, each with a one-octet length (IE 3 to 8323 octets). -/
structure OperatorDefinedAccessCategories where
  definitions : List AccessCategoryDefinition
  deriving Repr, DecidableEq

namespace OperatorDefinedAccessCategories
def encode (o : OperatorDefinedAccessCategories) : Bytes :=
  o.definitions.flatMap (lv1Enc AccessCategoryDefinition.encode)
def decode (b : Bytes) : Option OperatorDefinedAccessCategories :=
  (decodeAll (lv1Parser AccessCategoryDefinition.decode) b).map (⟨·⟩)
def Wf (o : OperatorDefinedAccessCategories) : Prop :=
  o.definitions.length ≤ 32 ∧ ∀ d ∈ o.definitions, d.Wf
theorem decode_encode (o : OperatorDefinedAccessCategories) (h : o.Wf) :
    decode o.encode = some o := by
  obtain ⟨xs⟩ := o
  have hp : ∀ x ∈ xs, ∀ r, lv1Parser AccessCategoryDefinition.decode
      (lv1Enc AccessCategoryDefinition.encode x ++ r) = some (x, r) :=
    fun x hx r => lv1Parser_enc' (AccessCategoryDefinition.decode_encode x (h.2 x hx))
      (h.2 x hx).2.2.2 r
  simp [decode, encode, decodeAll_flatMap_mem (lv1Enc_ne _) xs hp]
end OperatorDefinedAccessCategories


-- Precedence 1, access category 32, one DNN criterion "a", no standardized category.
example : (OperatorDefinedAccessCategories.mk
    [⟨1, 0, [Criterion.dnn [[0x61]]], none⟩]).encode = [7, 1, 0, 4, 0, 1, 1, 0x61] := by decide

/-! ## Payload container (9.11.3.39) -/

/-- Event notification indicator. Type 0 is "SRVCC handover cancelled, IMS session
re-establishment required" (no value included); other types are unused. -/
inductive EventIndicator where
  | srvccHandoverCancelled
  | unused (type : UInt8) (value : Bytes)
  deriving Repr, DecidableEq

namespace EventIndicator

@[req "REQ-24501-9.11.3.39-002"]
def encode : EventIndicator → Bytes
  | srvccHandoverCancelled => [0, 0]
  | unused t v => t :: lv1Enc (fun b => b) v

/-- Unused event notification types are ignored by the UE. -/
@[req "REQ-24501-9.11.3.39-001"]
def effective (xs : List EventIndicator) : List EventIndicator :=
  xs.filter fun | srvccHandoverCancelled => true | unused _ _ => false

/-- Type 0: the value is not included (a received value is ignored). -/
def parse : Parser EventIndicator
  | [] => none
  | t :: r =>
    match lv1Parser some r with
    | none => none
    | some (v, r') => some (if t = 0 then srvccHandoverCancelled else unused t v, r')

/-- Unused types are well formed only with a non-zero type. -/
def Wf : EventIndicator → Prop
  | srvccHandoverCancelled => True
  | unused t v => t ≠ 0 ∧ v.length < 256

theorem parse_encode (e : EventIndicator) (h : e.Wf) (r : Bytes) :
    parse (e.encode ++ r) = some (e, r) := by
  cases e with
  | srvccHandoverCancelled => simp [encode, parse, lv1Parser, parseLen1]
  | unused t v =>
    obtain ⟨h1, h2⟩ := h
    have := lv1Parser_enc (dec := (some : Bytes → Option Bytes)) (enc := fun b => b)
      (fun _ => rfl) (x := v) h2 r
    simp [encode, parse, this, h1]

theorem encode_ne (e : EventIndicator) : e.encode ≠ [] := by cases e <;> simp [encode]
end EventIndicator

/-- Optional IE of a payload container entry: IEI and value part. -/
structure OptionalIe where
  iei : UInt8
  value : Bytes
  deriving Repr, DecidableEq

namespace OptionalIe

/-- IEIs of the table of optional IEs: PDU session ID (12), additional information (24),
5GMM cause (58), back-off timer value (37), old PDU session ID (59), request type (80),
S-NSSAI (22), DNN (25), release assistance indication (F0), MA PDU session information (A0). -/
def known (iei : UInt8) : Bool :=
  [0x12, 0x24, 0x58, 0x37, 0x59, 0x80, 0x22, 0x25, 0xF0, 0xA0].contains iei

/-- Request type (80), release assistance indication (F0) and MA PDU session information
(A0) are type 1 IEs: the value part is in bits 1 to 4 and bits 5 to 8 are zero. -/
@[req "REQ-24501-9.11.3.39-005" "REQ-24501-9.11.3.39-006" "REQ-24501-9.11.3.39-007"]
def Wf (o : OptionalIe) : Prop :=
  o.value.length < 256 ∧
  (o.iei = 0x80 ∨ o.iei = 0xF0 ∨ o.iei = 0xA0 → ∃ n : UInt8, o.value = [n] ∧ n.toNat < 16)

def encode (o : OptionalIe) : Bytes := o.iei :: lv1Enc (fun b => b) o.value

def parse : Parser OptionalIe
  | [] => none
  | t :: r => (lv1Parser some r).map fun (v, r') => (⟨t, v⟩, r')

theorem parse_encode (o : OptionalIe) (h : o.value.length < 256) (r : Bytes) :
    parse (o.encode ++ r) = some (o, r) := by
  obtain ⟨t, v⟩ := o
  have := lv1Parser_enc (dec := (some : Bytes → Option Bytes)) (enc := fun b => b)
    (fun _ => rfl) (x := v) h r
  simp [encode, parse, this]
end OptionalIe

/-- Payload container entry (figure 9.11.3.39.3). -/
structure PayloadEntry where
  type : PayloadContainerType
  optionals : List OptionalIe
  contents : Bytes
  deriving Repr, DecidableEq

namespace PayloadEntry

/-- The receiving entity ignores optional IEs with an unknown IEI. -/
@[req "REQ-24501-9.11.3.39-004"]
def knownOptionals (e : PayloadEntry) : List OptionalIe := e.optionals.filter (OptionalIe.known ·.iei)

/-- Entry contents after the two-octet length: number of optional IEs (bits 8 to 5) and
payload container type (bits 4 to 1), the optional IEs and the contents. -/
def encodeBody (e : PayloadEntry) : Bytes :=
  ofNibbles ⟨min e.optionals.length 15, by omega⟩ e.type.toNibble ::
    (e.optionals.flatMap OptionalIe.encode ++ e.contents)

/-- Reserved payload container types are rejected. -/
@[req "REQ-24501-5.4.5.2.3-060" "REQ-24501-5.4.5.3.3-061"]
def decodeBody : Bytes → Option PayloadEntry
  | [] => none
  | o :: r =>
    match PayloadContainerType.ofNibble (lo o), parseCount OptionalIe.parse (hi o).val r with
    | some t, some (os, c) => some ⟨t, os, c⟩
    | _, _ => none

/-- At most 15 optional IEs (four bits), each well formed, and the entry fits the
two-octet length. -/
def Wf (e : PayloadEntry) : Prop :=
  e.optionals.length ≤ 15 ∧ (∀ o ∈ e.optionals, o.Wf) ∧ e.encodeBody.length < 65536

theorem decodeBody_encodeBody (e : PayloadEntry) (h : e.Wf) : decodeBody e.encodeBody = some e := by
  obtain ⟨t, os, c⟩ := e
  obtain ⟨h1, h2, _⟩ := h
  simp only at h1 h2
  have hm : min os.length 15 = os.length := by omega
  have hp : ∀ x ∈ os, ∀ r, OptionalIe.parse (OptionalIe.encode x ++ r) = some (x, r) :=
    fun x hx r => OptionalIe.parse_encode x (h2 x hx).1 r
  have := parseCount_flatMap_mem os c hp
  simp [encodeBody, decodeBody, hm, PayloadContainerType.ofNibble_toNibble, this]

end PayloadEntry

/-- Contents of a payload container. The coding depends on the payload container type
(IE 9.11.3.40, `PayloadContainerType`): "Event notification" and "Multiple payloads" have a
structure, all other types carry application specific octets (up to 65535). -/
inductive PayloadContainer where
  | plain (contents : Opaque 65535)
  | events (indicators : List EventIndicator)
  | multiple (entries : List PayloadEntry)
  deriving Repr, DecidableEq

namespace PayloadContainer

def encode : PayloadContainer → Bytes
  | plain c => c.bytes
  | events xs => encCounted EventIndicator.encode xs
  | multiple es => encCounted (lv2Enc PayloadEntry.encodeBody) es

/-- Decoding is driven by the payload container type of the companion IE. -/
@[req "REQ-24501-5.4.5.2.3-059"]
def decode (t : PayloadContainerType) (b : Bytes) : Option PayloadContainer :=
  match t with
  | .eventNotification =>
    match parseCounted EventIndicator.parse b with
    | some (xs, []) => some (events xs)
    | _ => none
  | .multiplePayloads =>
    match parseCounted (lv2Parser PayloadEntry.decodeBody) b with
    | some (es, []) => some (multiple es)
    | _ => none
  | _ => (Opaque.decode 65535 b).map plain

/-- The variant used with a payload container type. -/
def MatchesType (t : PayloadContainerType) : PayloadContainer → Prop
  | plain _ => t ≠ .eventNotification ∧ t ≠ .multiplePayloads
  | events _ => t = .eventNotification
  | multiple _ => t = .multiplePayloads

/-- Well-formedness: the contents are at most 65535 octets, counts fit one octet. -/
def Wf : PayloadContainer → Prop
  | plain c => c.Wf
  | events xs => xs.length < 256 ∧ (∀ x ∈ xs, x.Wf) ∧ (encode (events xs)).length ≤ 65535
  | multiple es => es.length < 256 ∧ (∀ e ∈ es, e.Wf) ∧ (encode (multiple es)).length ≤ 65535

theorem decode_encode (t : PayloadContainerType) (x : PayloadContainer) (hm : x.MatchesType t)
    (hw : x.Wf) : decode t x.encode = some x := by
  cases x with
  | plain c =>
    obtain ⟨h1, h2⟩ := hm
    have hc : c.bytes.length ≤ 65535 := hw
    cases t <;> simp_all [decode, encode, Opaque.decode]
  | events xs =>
    subst hm
    obtain ⟨h1, h2, _⟩ := hw
    have := parseCounted_enc_mem (p := EventIndicator.parse) (enc := EventIndicator.encode)
      (fun x hx r => EventIndicator.parse_encode x (h2 x hx) r) h1 []
    simp only [decode, encode]
    rw [List.append_nil] at this
    rw [this]
  | multiple es =>
    subst hm
    obtain ⟨h1, h2, _⟩ := hw
    have hp : ∀ x ∈ es, ∀ r, lv2Parser PayloadEntry.decodeBody (lv2Enc PayloadEntry.encodeBody x ++ r)
        = some (x, r) :=
      fun x hx r => lv2Parser_enc' (PayloadEntry.decodeBody_encodeBody x (h2 x hx))
        (h2 x hx).2.2 r
    have := parseCounted_enc_mem hp h1 []
    simp only [decode, encode]
    rw [List.append_nil] at this
    rw [this]

end PayloadContainer


-- Event notification with one SRVCC indicator: count 1, type 0, length 0.
example : (PayloadContainer.events [.srvccHandoverCancelled]).encode = [1, 0, 0] := by decide
example : PayloadContainer.decode .eventNotification [1, 0, 0] =
    some (.events [.srvccHandoverCancelled]) := by decide
-- Multiple payloads: one entry of type N1 SM information, one optional IE (PDU session ID 5),
-- contents 0xAA. Entry body length 1 + 3 + 1 = 5.
example : (PayloadContainer.multiple
    [⟨.n1SmInformation, [⟨0x12, [5]⟩], [0xAA]⟩]).encode =
    [1, 0, 5, 0x11, 0x12, 1, 5, 0xAA] := by decide

-- waived: REQ-24501-9.11.3.49-010 "may": the TAC is a free 3-octet value
-- waived: REQ-24501-9.11.3.39-003 refers to the error handling of clauses 7.6.3 and 7.7.1 (procedural)

end FiveGLean.TS24501.IE.Mm2
