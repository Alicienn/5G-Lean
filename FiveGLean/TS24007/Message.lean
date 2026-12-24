/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24007.IE

/-!
# TS 24.007 clauses 11.2.3.3 to 11.2.5 and 11.4: imperative part, non-imperative part,
presence requirements and handling of superfluous information

A standard L3 message is a header, an imperative part (mandatory IEs of format
V, LV or LV-E, in the order of the message description) and a non-imperative
part (IEs of format T, TV, TLV or TLV-E, each starting with an IEI).

* `ImperativePart`: half-octet IEs are packed by pair (the first in bits 4 to 1),
  an odd count leaves a spare half octet; a message too short for the
  imperative part is an "imperative message part error".
* `NonImperativePart`: the receiver reads a succession of IEs, each
  starting with an IEI. For an IEI it does not know, the IEI octet itself tells
  the format (bit 8 = 1: one octet; for 5GS 0x70 to 0x7F: TLV-E; otherwise
  TLV), so unknown IEs are skipped.
* Presence requirements M, C and O, the "comprehension required" scheme,
  out-of-sequence IEs and unnecessary IEs.
-/

namespace FiveGLean.TS24007

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Imperative part (clause 11.2.3.3) -/

/-- The value of one IE of the imperative part. -/
inductive ImpValue where
  /-- A type 1 value of format V. -/
  | half (v : Fin 16)
  /-- The value part of a type 3 (V), type 4 (LV) or type 6 (LV-E) IE. -/
  | octets (v : Bytes)
  deriving Repr, DecidableEq

/-- `Matches shapes values`: the values fit the shapes of an imperative part
(V, LV or LV-E only, lengths within the LI range). -/
inductive ImpMatches : List IEShape → List ImpValue → Prop where
  | nil : ImpMatches [] []
  | v1 {ss vs} (a : Fin 16) : ImpMatches ss vs → ImpMatches (.v1 :: ss) (.half a :: vs)
  | v3 {ss vs} {len : Nat} {v : Bytes} : v.length = len → 1 ≤ len → ImpMatches ss vs →
      ImpMatches (.v3 len :: ss) (.octets v :: vs)
  | lv {ss vs} {v : Bytes} : v.length ≤ 255 → ImpMatches ss vs →
      ImpMatches (.lv :: ss) (.octets v :: vs)
  | lve {ss vs} {v : Bytes} : v.length ≤ 65535 → ImpMatches ss vs →
      ImpMatches (.lve :: ss) (.octets v :: vs)

/-- Encodes the imperative part after the header. Consecutive half-octet IEs
share an octet: the first in bits 4 to 1, the second in bits 8 to 5; an odd one
out has a spare half octet `0000` in bits 8 to 5 (clause 11.2.3.3). -/
@[req "REQ-24007-11.2.3.3-001"]
def encodeImperative : List IEShape → List ImpValue → Bytes
  | .v1 :: .v1 :: ss, .half a :: .half b :: vs => ofNibbles b a :: encodeImperative ss vs
  | .v1 :: ss, .half a :: vs => ofNibbles 0 a :: encodeImperative ss vs
  | .v3 _ :: ss, .octets v :: vs => v ++ encodeImperative ss vs
  | .lv :: ss, .octets v :: vs => IE.lv.encode v ++ encodeImperative ss vs
  | .lve :: ss, .octets v :: vs => IE.lve.encode v ++ encodeImperative ss vs
  | _, _ => []

/-- Decodes the imperative part described by `shapes`. -/
@[req "REQ-24007-11.2.3.3-001"]
def decodeImperative : List IEShape → Decoder (List ImpValue)
  | [] => pure []
  | .v1 :: .v1 :: ss => do
    let b ← Decoder.byte
    let vs ← decodeImperative ss
    return .half (lo b) :: .half (hi b) :: vs
  | .v1 :: ss => do
    let b ← Decoder.byte
    let vs ← decodeImperative ss
    return .half (lo b) :: vs
  | .v3 len :: ss => do
    let v ← Decoder.take len
    let vs ← decodeImperative ss
    return .octets v :: vs
  | .lv :: ss => do
    let v ← IE.lv.decode
    let vs ← decodeImperative ss
    return .octets v :: vs
  | .lve :: ss => do
    let v ← IE.lve.decode
    let vs ← decodeImperative ss
    return .octets v :: vs
  | _ :: _ => Decoder.fail (.invalid "IE format not allowed in the imperative part")

theorem decodeImperative_encode (ss : List IEShape) (vs : List ImpValue) (h : ImpMatches ss vs)
    (rest : Bytes) : decodeImperative ss (encodeImperative ss vs ++ rest) = .ok (vs, rest) := by
  induction ss, vs using encodeImperative.induct generalizing rest with
  | case1 ss a b vs ih =>
    cases h with
    | v1 _ h' =>
      cases h' with
      | v1 _ h'' =>
        simp only [encodeImperative, decodeImperative, List.cons_append]
        rw [Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (ih h'' rest)]
        simp
  | case2 ss a vs hne ih =>
    cases h with
    | v1 _ h' =>
      have hd : decodeImperative (.v1 :: ss) = (do
          let b ← Decoder.byte
          let vs ← decodeImperative ss
          return .half (lo b) :: vs) := by
        cases ss with
        | nil => rfl
        | cons s ss =>
          cases s with
          | v1 =>
            cases vs with
            | nil => cases h'
            | cons v vs => cases v with
              | half b => exact (hne _ b vs rfl rfl).elim
              | octets _ => cases h'
          | _ => rfl
      simp only [encodeImperative, hd, List.cons_append]
      rw [Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (ih h' rest)]
      simp
  | case3 len ss v vs ih =>
    cases h with
    | v3 hl _ h' =>
      simp only [encodeImperative, decodeImperative, List.append_assoc]
      rw [Decoder.bind_ok (Decoder.take_append_of_length hl _), Decoder.bind_ok (ih h' rest)]
      rfl
  | case4 ss v vs ih =>
    cases h with
    | lv hl h' =>
      simp only [encodeImperative, decodeImperative, List.append_assoc]
      rw [Decoder.bind_ok (IE.lv_roundTrip v _ hl), Decoder.bind_ok (ih h' rest)]
      rfl
  | case5 ss v vs ih =>
    cases h with
    | lve hl h' =>
      simp only [encodeImperative, decodeImperative, List.append_assoc]
      rw [Decoder.bind_ok (IE.lve_roundTrip v _ hl), Decoder.bind_ok (ih h' rest)]
      rfl
  | case6 ss vs h1 h2 h3 h4 h5 =>
    cases h with
    | nil => rfl
    | v1 a h' => exact (h2 _ _ _ rfl rfl).elim
    | v3 hl hlen h' => exact (h3 _ _ _ _ rfl rfl).elim
    | lv hl h' => exact (h4 _ _ _ rfl rfl).elim
    | lve hl h' => exact (h5 _ _ _ rfl rfl).elim

/-- Result of the analysis of the imperative part. -/
inductive ImperativeError where
  /-- The message is too short to contain the complete imperative part, or its
  imperative part is otherwise not decodable. The treatment is defined by the
  protocol specification. -/
  | imperativePartError (e : DecodeError)
  deriving Repr, DecidableEq

/-- A message too short to contain the complete imperative part leads to an
"imperative message part error" (clause 11.2.3.3). -/
def analyseImperative (ss : List IEShape) (body : Bytes) :
    Except ImperativeError (List ImpValue × Bytes) :=
  match decodeImperative ss body with
  | .ok r => .ok r
  | .error e => .error (.imperativePartError e)

/-! ## Format of IEs with an unknown IEI (clause 11.2.4) -/

/-- What the IEI octet tells about the rest of the IE. -/
inductive IEKind where
  /-- Type 1, format TV: one octet (half-octet IEI). -/
  | type1
  /-- Type 2, format T: one octet. -/
  | type2
  /-- Type 3, format TV: IEI then `len` value octets. -/
  | type3 (len : Nat)
  /-- Type 4, format TLV: IEI, one-octet LI, value. -/
  | type4
  /-- Type 6, format TLV-E: IEI, two-octet LI, value. -/
  | type6
  /-- Unknown IEI with bit 8 = 1: type 1 or type 2, in either case one octet. -/
  | oneOctet
  deriving Repr, DecidableEq

/-- Which protocol family's unknown-IEI rule applies. -/
inductive IEIRule where
  /-- EPS protocols EMM and ESM. -/
  | eps
  /-- 5GS protocols 5GMM and 5GSM. -/
  | fiveGS
  /-- All other protocols. -/
  | other
  /-- The type 6 IEs inside a Type 6 IE container (TS 24.501 clause 9.11.3.98),
  whose IEIs can take any value from 00 to FF. -/
  | type6Container
  deriving Repr, DecidableEq

/-- Clause 11.2.4: the format a receiver assumes for an IE with unknown IEI.
Bit 8 = 1: the whole IE is one octet (type 1 or type 2). Otherwise: for 5GS,
IEI 0x70 to 0x7F is TLV-E and 0x00 to 0x6F TLV; for EPS, 0x78 to 0x7F is TLV-E
and 0x00 to 0x77 TLV; for other protocols TLV. -/
@[req "REQ-24007-11.2.4-004" "REQ-24007-11.2.4-005"]
def IEIRule.unknownKind : IEIRule → UInt8 → IEKind
  | .type6Container, _ => .type6
  | r, b =>
    if bit b 8 then .oneOctet
    else match r with
      | .fiveGS => if field b 5 3 = 7 then .type6 else .type4
      | .eps => if field b 4 4 = 15 then .type6 else .type4
      | _ => .type4

/-- The 5GS rule, as value ranges. -/
theorem unknownKind_fiveGS (b : UInt8) :
    IEIRule.fiveGS.unknownKind b =
      if 0x80 ≤ b.toNat then .oneOctet else if 0x70 ≤ b.toNat then .type6 else .type4 := by
  have := b.toNat_lt
  simp only [IEIRule.unknownKind, bit, field]
  by_cases h8 : 0x80 ≤ b.toNat
  · have : b.toNat / 2 ^ (8 - 1) % 2 ^ 1 = 1 := by simp; omega
    simp [this, h8]
  · have : b.toNat / 2 ^ (8 - 1) % 2 ^ 1 = 0 := by simp; omega
    simp only [this, h8]
    by_cases h7 : 0x70 ≤ b.toNat
    · have : b.toNat / 2 ^ (5 - 1) % 2 ^ 3 = 7 := by simp; omega
      simp [this, h7]
    · have : b.toNat / 2 ^ (5 - 1) % 2 ^ 3 ≠ 7 := by simp; omega
      simp [this, h7]

/-- The EPS rule, as value ranges. -/
theorem unknownKind_eps (b : UInt8) :
    IEIRule.eps.unknownKind b =
      if 0x80 ≤ b.toNat then .oneOctet else if 0x78 ≤ b.toNat then .type6 else .type4 := by
  have := b.toNat_lt
  simp only [IEIRule.unknownKind, bit, field]
  by_cases h8 : 0x80 ≤ b.toNat
  · have : b.toNat / 2 ^ (8 - 1) % 2 ^ 1 = 1 := by simp; omega
    simp [this, h8]
  · have : b.toNat / 2 ^ (8 - 1) % 2 ^ 1 = 0 := by simp; omega
    simp only [this, h8]
    by_cases h7 : 0x78 ≤ b.toNat
    · have : b.toNat / 2 ^ (4 - 1) % 2 ^ 4 = 15 := by simp; omega
      simp [this, h7]
    · have : b.toNat / 2 ^ (4 - 1) % 2 ^ 4 ≠ 15 := by simp; omega
      simp [this, h7]

/-- The kind of a known shape of the non-imperative part. -/
def IEShape.kind? : IEShape → Option IEKind
  | .tv1 _ => some .type1
  | .t2 _ => some .type2
  | .tv3 _ len => some (.type3 len)
  | .tlv _ => some .type4
  | .tlve _ => some .type6
  | _ => none

/-- Does the IEI octet `b` start an IE of this known shape? A half-octet IEI is
matched on bits 8 to 5 only. -/
def IEShape.matchesIEI (s : IEShape) (b : UInt8) : Bool :=
  match s with
  | .tv1 i => hi b == i
  | .t2 i | .tv3 i _ | .tlv i | .tlve i => b == i
  | _ => false

/-- Classification of an IEI octet in a message: the first known IE of the
message description it designates, otherwise the unknown-IEI rule of the
protocol family. The position of the IE plays no part, so an out-of-sequence
IE is decoded with the format defined for its IEI (clause 11.2.4). -/
@[req "REQ-24007-11.2.4-002" "REQ-24007-11.2.4-004"]
def classify (rule : IEIRule) (known : List IEShape) (b : UInt8) : IEKind :=
  match known.find? (·.matchesIEI b) |>.bind IEShape.kind? with
  | some k => k
  | none => rule.unknownKind b

/-! ## Non-imperative part (clause 11.2.4) -/

/-- One IE of the non-imperative part, as read from the wire. -/
inductive RawIE where
  /-- Type 1 TV: IEI in bits 8 to 5, value in bits 4 to 1. -/
  | t1 (iei v : Fin 16)
  /-- Type 2 T. -/
  | t2 (iei : UInt8)
  /-- Type 3 TV. -/
  | t3 (iei : UInt8) (v : Bytes)
  /-- Type 4 TLV. -/
  | t4 (iei : UInt8) (v : Bytes)
  /-- Type 6 TLV-E. -/
  | t6 (iei : UInt8) (v : Bytes)
  /-- An unknown one-octet IE (type 1 or type 2). -/
  | oneOctet (b : UInt8)
  deriving Repr, DecidableEq

namespace RawIE

/-- The first octet of the IE (the IEI, with the value for type 1). -/
def firstOctet : RawIE → UInt8
  | t1 i v => ofNibbles i v
  | t2 i | t3 i _ | t4 i _ | t6 i _ => i
  | oneOctet b => b

/-- Encoding (figures 11.3, 11.4, 11.6, 11.8 and 11.10). -/
def encode : RawIE → Bytes
  | t1 i v => [ofNibbles i v]
  | t2 i => [i]
  | t3 i v => i :: v
  | t4 i v => IE.tlv i |>.encode v
  | t6 i v => IE.tlve i |>.encode v
  | oneOctet b => [b]

/-- The IE is what `cls` says its first octet starts, with a length that fits. -/
def Consistent (cls : UInt8 → IEKind) : RawIE → Prop
  | t1 i v => cls (ofNibbles i v) = .type1
  | t2 i => cls i = .type2
  | t3 i v => cls i = .type3 v.length ∧ 1 ≤ v.length
  | t4 i v => cls i = .type4 ∧ v.length ≤ 255
  | t6 i v => cls i = .type6 ∧ v.length ≤ 65535
  | oneOctet b => cls b = .oneOctet

theorem length_encode_pos (ie : RawIE) : 1 ≤ ie.encode.length := by
  cases ie <;> simp [encode, IE.tlv, IE.tlve, IE.lv, IE.lve]

end RawIE

/-- Reads a succession of IEs, each starting with an IEI (`fuel` bounds the
number of IEs; `parseNonImperative` gives enough). -/
def parseIEs (cls : UInt8 → IEKind) : Nat → Bytes → Except DecodeError (List RawIE)
  | _, [] => .ok []
  | 0, _ :: _ => .error (.invalid "non-imperative part: out of fuel")
  | n + 1, b :: r =>
    let cont (ie : RawIE) (r' : Bytes) : Except DecodeError (List RawIE) :=
      match parseIEs cls n r' with
      | .ok ies => .ok (ie :: ies)
      | .error e => .error e
    match cls b with
    | .type1 => cont (.t1 (hi b) (lo b)) r
    | .type2 => cont (.t2 b) r
    | .oneOctet => cont (.oneOctet b) r
    | .type3 len =>
      if len ≤ r.length then cont (.t3 b (r.take len)) (r.drop len)
      else .error (.truncated len r.length)
    | .type4 =>
      match r with
      | l :: r' =>
        if l.toNat ≤ r'.length then cont (.t4 b (r'.take l.toNat)) (r'.drop l.toNat)
        else .error (.truncated l.toNat r'.length)
      | [] => .error (.truncated 1 0)
    | .type6 =>
      match r with
      | l₁ :: l₂ :: r' =>
        let l := beDecode [l₁, l₂]
        if l ≤ r'.length then cont (.t6 b (r'.take l)) (r'.drop l)
        else .error (.truncated l r'.length)
      | _ => .error (.truncated 2 r.length)

/-- Clause 11.2.4: the receiver analyses the non-imperative part as a
succession of IEs each containing an IEI, and is prepared for IEs not
specified in the protocol specification (they are read with the format given
by `cls`, normally `classify`, and returned for the caller to skip). -/
@[req "REQ-24007-11.2.4-001"]
def parseNonImperative (cls : UInt8 → IEKind) (bs : Bytes) : Except DecodeError (List RawIE) :=
  parseIEs cls bs.length bs

/-- Encodes a non-imperative part. -/
def encodeNonImperative (ies : List RawIE) : Bytes := (ies.map RawIE.encode).flatten

theorem beEncode_two (n : Nat) :
    ∃ l₁ l₂, beEncode 2 n = [l₁, l₂] ∧ (n < 65536 → beDecode [l₁, l₂] = n) := by
  refine ⟨_, _, rfl, fun h => ?_⟩
  have := beDecode_beEncode_of_lt (k := 2) (n := n) (by simpa using h)
  simpa [beEncode] using this

theorem parseIEs_encode (cls : UInt8 → IEKind) (ies : List RawIE)
    (h : ∀ ie ∈ ies, ie.Consistent cls) (n : Nat) (hn : (encodeNonImperative ies).length ≤ n) :
    parseIEs cls n (encodeNonImperative ies) = .ok ies := by
  induction ies generalizing n with
  | nil => cases n <;> rfl
  | cons ie ies ih =>
    have hc := h ie (List.mem_cons_self ..)
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hpos := RawIE.length_encode_pos ie
    simp only [encodeNonImperative, List.map_cons, List.flatten_cons, List.length_append]
      at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hrest : (encodeNonImperative ies).length ≤ n := by
      simp only [encodeNonImperative]; omega
    have ihn : parseIEs cls n (ies.map RawIE.encode).flatten = .ok ies := ih' n hrest
    cases ie with
    | t1 i v =>
      simp only [RawIE.Consistent] at hc
      simp [RawIE.encode, parseIEs, hc, ihn]
    | t2 i =>
      simp only [RawIE.Consistent] at hc
      simp [RawIE.encode, parseIEs, hc, ihn]
    | oneOctet b =>
      simp only [RawIE.Consistent] at hc
      simp [RawIE.encode, parseIEs, hc, ihn]
    | t3 i v =>
      obtain ⟨hc, _⟩ := hc
      simp [RawIE.encode, parseIEs, hc, ihn]
    | t4 i v =>
      obtain ⟨hc, hl⟩ := hc
      have ho : (octet v.length).toNat = v.length := toNat_octet (by omega)
      simp [RawIE.encode, IE.tlv, IE.lv, parseIEs, hc, ho, ihn]
    | t6 i v =>
      obtain ⟨hc, hl⟩ := hc
      obtain ⟨l₁, l₂, he, hd⟩ := beEncode_two v.length
      have hd := hd (by omega)
      simp [RawIE.encode, IE.tlve, IE.lve, he, parseIEs, hc, hd, ihn]

/-- Round trip of the non-imperative part. -/
theorem parseNonImperative_encode (cls : UInt8 → IEKind) (ies : List RawIE)
    (h : ∀ ie ∈ ies, ie.Consistent cls) :
    parseNonImperative cls (encodeNonImperative ies) = .ok ies :=
  parseIEs_encode cls ies h _ (Nat.le_refl _)

/-! ## Comprehension required (clause 11.2.5) -/

/-- The 'comprehension required' encoding: a type 4 IE whose IEI has bits 8
to 5 equal to zero, or a type 6 IE whose IEI has bit 8 = 0 and bits 7 to 2 = 1. -/
def comprehensionRequired : IEKind → UInt8 → Bool
  | .type4, b => field b 5 4 == 0
  | .type6, b => field b 8 1 == 0 && field b 2 6 == 63
  | _, _ => false

/-- The type 6 IEIs encoded as 'comprehension required' are 0x7E and 0x7F. -/
theorem comprehensionRequired_type6 (b : UInt8) :
    comprehensionRequired .type6 b = true ↔ (b.toNat = 0x7E ∨ b.toNat = 0x7F) := by
  have := b.toNat_lt
  simp only [comprehensionRequired, field, Bool.and_eq_true, beq_iff_eq]
  simp
  omega

/-- The type 4 IEIs encoded as 'comprehension required' are 0x00 to 0x0F. -/
theorem comprehensionRequired_type4 (b : UInt8) :
    comprehensionRequired .type4 b = true ↔ b.toNat < 0x10 := by
  have := b.toNat_lt
  simp only [comprehensionRequired, field, beq_iff_eq]
  simp
  omega

/-! ## Presence requirements (clause 11.2.5) -/

/-- Presence requirement of an IE in a message. -/
inductive Presence where
  | M | C | O
  deriving Repr, DecidableEq

/-- An IE in a message description. -/
structure IEDesc where
  /-- Name used in diagnoses. -/
  name : String
  /-- Shape: type, format and IEI. -/
  shape : IEShape
  /-- Presence requirement. -/
  presence : Presence
  deriving Repr, DecidableEq

/-- A message description: imperative part then non-imperative part. -/
structure MessageDesc where
  /-- Mandatory IEs after the header, in order. -/
  imperative : List IEDesc
  /-- IEs of the non-imperative part known in the message. -/
  nonImperative : List IEDesc
  deriving Repr

/-- Errors a receiver diagnoses from the presence or absence of an IE. -/
inductive PresenceError where
  | missingMandatory (name : String)
  | missingConditional (name : String)
  | unexpectedConditional (name : String)
  deriving Repr, DecidableEq

/-- Clause 11.2.5. `staticCondition` is the outcome of the static conditions of
a C IE: `some true` when sufficient conditions for its presence are fulfilled,
`some false` when sufficient conditions for its non-presence are fulfilled,
`none` otherwise. Static conditions depend only on the content of the message,
which is why their type only gives them the IEs of the message. -/
@[req "REQ-24007-11.2.5-005" "REQ-24007-11.2.5-006" "REQ-24007-11.2.5-008"]
def diagnosePresence (d : IEDesc) (present : Bool) (staticCondition : Option Bool) :
    Option PresenceError :=
  match d.presence with
  | .M => if present then none else some (.missingMandatory d.name)
  | .C =>
    match staticCondition, present with
    | some true, false => some (.missingConditional d.name)
    | some false, true => some (.unexpectedConditional d.name)
    | _, _ => none
  | .O => none

/-- An optional IE never causes a presence error. -/
theorem diagnosePresence_O (d : IEDesc) (hd : d.presence = .O) (p : Bool) (c : Option Bool) :
    diagnosePresence d p c = none := by
  simp [diagnosePresence, hd]

/-- Is an IE of the non-imperative part present in the received IEs? -/
def isPresent (d : IEDesc) (ies : List RawIE) : Bool :=
  ies.any fun ie => d.shape.matchesIEI ie.firstOctet

/-- Presence diagnoses for the non-imperative part of a received message.
IEs with an unknown IEI play no part: their presence does not by itself lead
to an error (clause 11.2.5). -/
@[req "REQ-24007-11.2.5-010"]
def diagnoseNonImperative (descs : List IEDesc)
    (staticCondition : IEDesc → List RawIE → Option Bool) (ies : List RawIE) :
    List PresenceError :=
  descs.filterMap fun d => diagnosePresence d (isPresent d ies) (staticCondition d ies)

/-- An IE of unknown IEI (no description matches it) is not by itself an error. -/
theorem unknown_IE_no_error (descs : List IEDesc)
    (staticCondition : IEDesc → List RawIE → Option Bool)
    (hsc : ∀ d ies ie, staticCondition d (ie :: ies) = staticCondition d ies)
    (ies : List RawIE) (ie : RawIE) (hu : ∀ d ∈ descs, d.shape.matchesIEI ie.firstOctet = false) :
    diagnoseNonImperative descs staticCondition (ie :: ies) =
      diagnoseNonImperative descs staticCondition ies := by
  unfold diagnoseNonImperative
  induction descs with
  | nil => rfl
  | cons d ds ih =>
    have hd := hu d (List.mem_cons_self ..)
    have ih' := ih (fun d' h' => hu d' (List.mem_cons_of_mem _ h'))
    simp only [List.filterMap_cons, isPresent, List.any_cons, hd, Bool.false_or, hsc] at ih' ⊢
    rw [ih']

/-! ## Well-formed message descriptions -/

/-- The IEI rule for 5GS (and EPS): IEIs of type 1, 2, 4 and 6 IEs are
assigned so that the unknown-IEI rule gives their real format (clause 11.2.4:
IEI assignment in TS 24.501 for UE policy delivery, TS 24.519, 24.587, 24.193,
24.554, 24.572, 24.514, 24.577, and for EPS TS 24.334, shall comply). -/
def IEIAssignmentComplies (rule : IEIRule) (s : IEShape) : Bool :=
  match s with
  | .tv1 i => rule.unknownKind (ofNibbles i 0) == .oneOctet
  | .t2 i => rule.unknownKind i == .oneOctet
  | .tlv i => rule.unknownKind i == .type4
  | .tlve i => rule.unknownKind i == .type6
  | _ => true

/-- Requirements of clauses 11.2.1.1.3, 11.2.3.3, 11.2.4 and 11.2.5 on a
message description:
* the imperative part has only V, LV and LV-E IEs, all with presence M;
* the non-imperative part has only T, TV, TLV and TLV-E IEs (each with an
  IEI), with presence M, C or O, so that every non-mandatory IE has an IEI;
* two IEs with the same IEI have the same format and, for type 3, the same
  length;
* type 3 values have at least one octet. -/
@[req "REQ-24007-11.2.3.3-001" "REQ-24007-11.2.5-003" "REQ-24007-11.2.5-007"
  "REQ-24007-11.2.5-009" "REQ-24007-11.2.1.1.3-001"]
def MessageDesc.WellFormed (m : MessageDesc) : Prop :=
  (∀ d ∈ m.imperative, d.presence = .M ∧ d.shape.format ∈ [.V, .LV, .LVE]) ∧
  (∀ d ∈ m.nonImperative, d.shape.format.hasIEI = true) ∧
  (∀ d ∈ m.imperative ++ m.nonImperative, d.shape.WellFormed) ∧
  (∀ d₁ ∈ m.nonImperative, ∀ d₂ ∈ m.nonImperative,
    d₁.shape.ieiOctet? = d₂.shape.ieiOctet? → d₁.shape.ieiOctet?.isSome →
      d₁.shape = d₂.shape)

/-- The IEI of a shape: the half octet of a type 1 TV IE, else the full IEI octet. -/
def IEShape.iei? : IEShape → Option (Fin 16 ⊕ UInt8)
  | .tv1 i => some (.inl i)
  | s => s.ieiOctet?.map .inr

/-- Recommended design rule (clause 11.2.4): a message contains a single IE of
a given IEI. Not part of `WellFormed`: a message may contain two or more IEs
with equal IEI. -/
@[req "REQ-24007-11.2.4-011"]
def MessageDesc.SingleIEIPerIE (m : MessageDesc) : Prop :=
  (m.nonImperative.filterMap (·.shape.iei?)).Nodup

/-- Clause 11.2.4: a message may contain two or more IEs with equal IEI: some
well-formed description has them. -/
@[req "REQ-24007-11.2.4-009"]
theorem MessageDesc.wellFormed_allows_equal_IEI :
    ∃ m : MessageDesc, m.WellFormed ∧ ¬ m.SingleIEIPerIE := by
  refine ⟨⟨[], [⟨"a", .tlv 0x15, .O⟩, ⟨"b", .tlv 0x15, .O⟩]⟩, ?_, ?_⟩
  · simp [MessageDesc.WellFormed, IEShape.WellFormed, IEShape.format, Format.hasIEI]
  · simp [MessageDesc.SingleIEIPerIE, IEShape.iei?, IEShape.ieiOctet?]

/-- Clause 11.2.5: an IE of the non-imperative part may have presence
requirement M: some well-formed description has one. -/
@[req "REQ-24007-11.2.5-004"]
theorem MessageDesc.wellFormed_allows_mandatory_nonImperative :
    ∃ m : MessageDesc, m.WellFormed ∧ ∃ d ∈ m.nonImperative, d.presence = .M := by
  refine ⟨⟨[], [⟨"a", .tlv 0x15, .M⟩]⟩, ?_, ⟨"a", .tlv 0x15, .M⟩, by simp, rfl⟩
  simp [MessageDesc.WellFormed, IEShape.WellFormed, IEShape.format, Format.hasIEI]

/-- In a well-formed description, a non-mandatory IE has an IEI
(clause 11.2.1.1.3). -/
theorem MessageDesc.nonMandatory_hasIEI (m : MessageDesc) (hm : m.WellFormed) (d : IEDesc)
    (hd : d ∈ m.imperative ++ m.nonImperative) (hp : d.presence ≠ .M) :
    d.shape.format.allowedForNonMandatory = true := by
  rcases List.mem_append.mp hd with h | h
  · exact absurd (hm.1 d h).1 hp
  · exact hm.2.1 d h

/-- For a known type 4 or type 6 IE whose IEI follows the rule, classifying it
as unknown gives its real format, so a receiver that does not know it skips it
correctly (type 1 and type 2 IEs are one octet long either way). -/
theorem complies_unknownKind (rule : IEIRule) (s : IEShape) (hs : IEIAssignmentComplies rule s)
    (k : IEKind) (hk : s.kind? = some k) (hk1 : k ≠ .type1) (hk2 : k ≠ .type2)
    (hk3 : ∀ len, k ≠ .type3 len) (b : UInt8)
    (hb : s.matchesIEI b = true) : rule.unknownKind b = k := by
  cases s with
  | tv3 i len => simp [IEShape.kind?] at hk; exact absurd hk.symm (hk3 len)
  | _ => simp_all [IEIAssignmentComplies, IEShape.kind?, IEShape.matchesIEI]

/-! ## Out-of-sequence and unnecessary IEs (clauses 11.2.4 and 11.4.1) -/

/-- IEs out of sequence with respect to the order rules of the protocol
(`rank` gives the position of a known IEI; IEs without a rank are not
ordered). An out-of-sequence IE is still decoded with the format of its IEI
and does not by itself lead to an error. -/
@[req "REQ-24007-11.2.4-012"]
def outOfSequence (rank : UInt8 → Option Nat) (ies : List RawIE) : List RawIE :=
  (ies.foldl (fun (acc : Nat × List RawIE) ie =>
    match rank ie.firstOctet with
    | some r => if r < acc.1 then (acc.1, acc.2 ++ [ie]) else (r, acc.2)
    | none => acc) (0, [])).2

/-- Clause 11.4.1: IEs the protocol declares unnecessary in the received
message are dropped before their contents are analysed, so their contents are
neither used nor checked. -/
@[req "REQ-24007-11.4.1-001" "REQ-24007-11.4.1-002" "REQ-24007-11.4-001"]
def dropUnnecessary (unnecessary : RawIE → Bool) (ies : List RawIE) : List RawIE :=
  ies.filter (!unnecessary ·)

/-- IEs of the non-imperative part not known in the message, skipped by the
receiver (clauses 11.2.4 and 11.4). -/
def unknownIEs (descs : List IEDesc) (ies : List RawIE) : List RawIE :=
  ies.filter fun ie => !descs.any (·.shape.matchesIEI ie.firstOctet)

/-- Unknown IEs encoded as 'comprehension required', when the protocol applies
that scheme; the reaction is defined by the protocol specification
(clause 11.2.5). -/
def unknownComprehensionRequired (applyScheme : Bool) (cls : UInt8 → IEKind)
    (descs : List IEDesc) (ies : List RawIE) : List RawIE :=
  if applyScheme then
    (unknownIEs descs ies).filter fun ie => comprehensionRequired (cls ie.firstOctet) ie.firstOctet
  else []

end FiveGLean.TS24007
