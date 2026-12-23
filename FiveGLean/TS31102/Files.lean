/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS31102.Coding

/-!
# TS 31.102 clause 4.1 and 4.2: the elementary files of the USIM application

File attributes (SFI, length), language selection files, IMSI, administrative data, the
forbidden PLMN list, PLMN selectors, cell broadcast identifiers and emergency codes. Each coding
has a round-trip theorem and each ME behaviour is a function with its theorem.
-/

namespace FiveGLean.TS31102

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## File attributes (clause 4) -/

/-- The terminal takes the length of a data item from the file information returned by the
card, not from the fixed value written in the specification. -/
@[req "REQ-31102-4-001"]
def itemLength (fileInfoSize _specifiedSize : Nat) : Nat := fileInfoSize

theorem itemLength_ignores_spec (i a b : Nat) : itemLength i a = itemLength i b := rfl

/-- The terminal reads the whole structure but uses only the elements it recognises. -/
@[req "REQ-31102-4-002"]
def usedElements {α : Type} (recognised : α → Bool) (read : List α) : List α :=
  read.filter recognised

theorem usedElements_subset {α : Type} (r : α → Bool) (read : List α) :
    ∀ x ∈ usedElements r read, x ∈ read ∧ r x = true := by
  intro x hx
  simpa [usedElements, List.mem_filter] using hx

/-- What the description of a file says about its short file identifier. -/
inductive SfiSpec where
  | value
  | optional
  | none
  deriving DecidableEq, Repr

/-- The SFI of a file: assigned by the card issuer, supported when the description gives a
value, permitted when the description says optional, absent otherwise. -/
@[req "REQ-31102-4-003" "REQ-31102-4-004" "REQ-31102-4-005"]
def SfiAllowed (spec : SfiSpec) (issuer : Option Nat) : Prop :=
  match spec with
  | .value => issuer.isSome = true
  | .optional => True
  | .none => issuer = Option.none

instance (spec : SfiSpec) (issuer : Option Nat) : Decidable (SfiAllowed spec issuer) := by
  unfold SfiAllowed; split <;> infer_instance

theorem sfiAllowed_value {issuer : Option Nat} (h : SfiAllowed .value issuer) :
    ∃ v, issuer = some v := by
  cases issuer with
  | none => simp [SfiAllowed] at h
  | some v => exact ⟨v, rfl⟩

/-! ## Language files EF_PL and EF_LI (clauses 4.1, 4.2.1) -/

/-- A preferred language entry: two SMS default alphabet characters, or unused. -/
abbrev LangEntry := Option (Sms7 × Sms7)

/-- One entry: two bytes with bit 8 set to 0; an unused entry is 'FF FF'. -/
@[req "REQ-31102-4.2.1-004" "REQ-31102-4.2.1-005"]
def encodeLang : LangEntry → Bytes
  | some (a, b) => [UInt8.ofNat a.val, UInt8.ofNat b.val]
  | none => [0xFF, 0xFF]

def decodeLang : Bytes → Option LangEntry
  | [a, b] =>
    if h : a.toNat < 128 ∧ b.toNat < 128 then some (some (⟨a.toNat, h.1⟩, ⟨b.toNat, h.2⟩))
    else if a = 0xFF ∧ b = 0xFF then some none else none
  | _ => none

theorem decodeLang_encode (e : LangEntry) : decodeLang (encodeLang e) = some e := by
  cases e with
  | none => rfl
  | some p =>
    obtain ⟨a, b⟩ := p
    have ha : (UInt8.ofNat a.val).toNat = a.val := UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
    have hb : (UInt8.ofNat b.val).toNat = b.val := UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
    simp [encodeLang, decodeLang, ha, hb]

/-- The ISO 639 code of the language indicated by a Cell Broadcast data coding scheme: the ME
is responsible for the translation. -/
abbrev Translate := Nat → Option (Sms7 × Sms7)

/-- A Cell Broadcast message passes the language screening when its language, translated by
the ME, is one of the preferred ones. -/
def screenByLanguage (translate : Translate) (preferred : List LangEntry) (dcsLang : Nat) :
    Bool :=
  match translate dcsLang with
  | some l => preferred.contains (some l)
  | none => false

/-- EF_PL (MF level): used for MMI and for screening Cell Broadcast messages; the ME
translates the coding scheme language to ISO 639. -/
@[req "REQ-31102-4.1-001" "REQ-31102-4.1-002" "REQ-31102-4.1-003"]
def screenWithPl (translate : Translate) (efPl : List LangEntry) (dcsLang : Nat) : Bool :=
  screenByLanguage translate efPl dcsLang

/-- EF_LI (USIM level): the same use and the same translation duty as EF_PL. -/
@[req "REQ-31102-4.2.1-001" "REQ-31102-4.2.1-002" "REQ-31102-4.2.1-003"]
def screenWithLi (translate : Translate) (efLi : List LangEntry) (dcsLang : Nat) : Bool :=
  screenByLanguage translate efLi dcsLang

theorem screen_needs_translation (t : Translate) (l : List LangEntry) (d : Nat)
    (h : t d = none) : screenByLanguage t l d = false := by
  simp [screenByLanguage, h]

/-! ## IMSI (clause 4.2.2) -/

/-- Coding of EF_IMSI: the number of significant bytes, then the identity digits with the
odd/even indicator in the first half octet (TS 24.008), unused half octets 'F'. -/
def imsiContent (first : Fin 10) (rest : List (Fin 10)) : Bytes :=
  ofNibbles (digitNibble first) (if rest.length % 2 = 0 then 9 else 1) :: bcdEncode rest

/-- EF_IMSI is nine bytes: the length, the identity, and 'FF' padding, so a digit string shorter
than 15 has its unused half octets set to 'F'. -/
@[req "REQ-31102-4.2.2-002"]
def encodeImsi (first : Fin 10) (rest : List (Fin 10)) : Bytes :=
  UInt8.ofNat (imsiContent first rest).length :: padFF 8 (imsiContent first rest)

def decodeImsi : Bytes → Option (Fin 10 × List (Fin 10))
  | n :: r =>
    match r.take n.toNat with
    | h :: t =>
      match nibbleDigit? (hi h), bcdDecode t with
      | some d, some ds => some (d, ds)
      | _, _ => none
    | [] => none
  | [] => none

theorem length_bcdEncode_le (ds : List (Fin 10)) : (bcdEncode ds).length ≤ (ds.length + 1) / 2 := by
  induction ds using bcdEncode.induct with
  | case1 => simp [bcdEncode]
  | case2 d => simp [bcdEncode]
  | case3 d e rest ih => simp [bcdEncode]; omega

theorem decodeImsi_encode (first : Fin 10) (rest : List (Fin 10)) (h : rest.length ≤ 14) :
    decodeImsi (encodeImsi first rest) = some (first, rest) := by
  have hl : (imsiContent first rest).length ≤ 8 := by
    have := length_bcdEncode_le rest
    simp [imsiContent]; omega
  have hn : (UInt8.ofNat (imsiContent first rest).length).toNat = (imsiContent first rest).length :=
    UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
  have ht : (padFF 8 (imsiContent first rest)).take (imsiContent first rest).length =
      imsiContent first rest := padFF_take _ _
  have hd : nibbleDigit? (digitNibble first) = some first := by
    simp [nibbleDigit?, digitNibble, first.isLt]
  have hh : (padFF 8 (imsiContent first rest)).take
        (UInt8.ofNat (imsiContent first rest).length).toNat =
      imsiContent first rest := by rw [hn]; exact ht
  unfold encodeImsi decodeImsi
  simp only [hh]
  simp [imsiContent, hi_ofNibbles, hd, bcdDecode_bcdEncode]

/-- The IMSI field has nine bytes, so the structure fits. -/
theorem encodeImsi_length (first : Fin 10) (rest : List (Fin 10)) (h : rest.length ≤ 14) :
    (encodeImsi first rest).length = 9 := by
  have hl : (imsiContent first rest).length ≤ 8 := by
    have := length_bcdEncode_le rest
    simp [imsiContent]; omega
  simp [encodeImsi, padFF_length 8 _ hl]

/-! ## Higher priority PLMN search period (clause 4.2.6) -/

/-- Period of the search for a higher priority PLMN, in the unit `n` of TS 23.122 for UEs not
using the NB-IoT family: '00' disables the search, otherwise the byte counts periods. -/
def hpplmnNormal (b : UInt8) : Nat := b.toNat

/-- For NB-IoT, EC-GSM-IoT and category M1 UEs: hours, in steps of 2 up to '28' then 4 up to
'50'; all other values are the default period. -/
@[req "REQ-31102-4.2.6-001"]
def hpplmnIot (default : Nat) (b : UInt8) : Option Nat :=
  if b.toNat = 0 then none
  else if b.toNat ≤ 0x28 then some (2 * b.toNat)
  else if b.toNat ≤ 0x50 then some (4 * b.toNat - 80)
  else some default

theorem hpplmnIot_other (default : Nat) (b : UInt8) (h : 0x50 < b.toNat) :
    hpplmnIot default b = some default := by
  unfold hpplmnIot
  split
  · omega
  · split
    · omega
    · split
      · omega
      · rfl

/-! ## Forbidden PLMNs (clause 4.2.16) -/

/-- EF_FPLMN: `n` entries, each a PLMN or unused. An unused entry may be anywhere. -/
abbrev Fplmn := List (Option Plmn)

/-- The list is analysed in all positions: 'FF FF FF' does not end the valid data. The UE does
not automatically try a PLMN of the list. -/
@[req "REQ-31102-4.2.16-001" "REQ-31102-4.2.16-006"]
def fplmnForbidden (l : Fplmn) (p : Plmn) : Bool := l.contains (some p)

theorem fplmnForbidden_after_hole (l₁ l₂ : Fplmn) (p : Plmn) (h : some p ∈ l₂) :
    fplmnForbidden (l₁ ++ none :: l₂) p = true := by
  simp [fplmnForbidden, h]

/-- The automatic selection skips forbidden PLMNs. -/
def automaticCandidates (l : Fplmn) (found : List Plmn) : List Plmn :=
  found.filter fun p => !fplmnForbidden l p

theorem no_automatic_forbidden (l : Fplmn) (found : List Plmn) (p : Plmn)
    (h : p ∈ automaticCandidates l found) : some p ∉ l := by
  simp [automaticCandidates, fplmnForbidden, List.mem_filter] at h
  exact h.2

/-- Puts a PLMN into the first unused entry. -/
def fillFirstFree (p : Plmn) : Fplmn → Fplmn
  | [] => []
  | none :: r => some p :: r
  | some q :: r => some q :: fillFirstFree p r

/-- The ME stores a newly rejected PLMN: into a free entry when one exists (nothing lost),
otherwise in the last position after shifting the list and dropping the first. -/
@[req "REQ-31102-4.2.16-002" "REQ-31102-4.2.16-003" "REQ-31102-4.2.16-004"
  "REQ-31102-4.2.16-005"]
def fplmnStore (l : Fplmn) (p : Plmn) : Fplmn :=
  if l.contains none then fillFirstFree p l else l.drop 1 ++ [some p]

theorem fplmnStore_length (l : Fplmn) (p : Plmn) (h : l ≠ []) :
    (fplmnStore l p).length = l.length := by
  unfold fplmnStore
  split
  · clear h
    induction l with
    | nil => rfl
    | cons a r ih =>
      cases a with
      | none => rfl
      | some q =>
        rename_i hc
        have : r.contains none = true := by simpa using hc
        simp [fillFirstFree, ih this]
  · cases l with
    | nil => exact absurd rfl h
    | cons _ _ => simp

theorem mem_fillFirstFree (p : Plmn) (l : Fplmn) (h : none ∈ l) : some p ∈ fillFirstFree p l := by
  induction l with
  | nil => simp at h
  | cons a r ih =>
    cases a with
    | none => simp [fillFirstFree]
    | some q =>
      have : none ∈ r := by simpa using h
      simp [fillFirstFree, ih this]

/-- A stored PLMN is forbidden from then on. -/
theorem fplmnStore_forbids (l : Fplmn) (p : Plmn) : fplmnForbidden (fplmnStore l p) p = true := by
  unfold fplmnStore fplmnForbidden
  split
  · rename_i h
    simpa using mem_fillFirstFree p l (by simpa using h)
  · simp

/-- With room left, no existing entry is lost. -/
theorem fplmnStore_keeps (l : Fplmn) (p q : Plmn) (hfree : none ∈ l) (hq : some q ∈ l) :
    some q ∈ fplmnStore l p := by
  have : l.contains none = true := by simpa using hfree
  unfold fplmnStore
  rw [ite_eq_left this]
  clear this
  induction l with
  | nil => simp at hq
  | cons a r ih =>
    cases a with
    | none =>
      simp [fillFirstFree]
      right
      simpa using hq
    | some x =>
      simp [fillFirstFree]
      simp at hq hfree
      rcases hq with hq | hq
      · left; exact hq
      · right; exact ih hfree hq

/-- With a full list, exactly the first entry is lost. -/
@[req "REQ-31102-4.2.16-004"]
theorem fplmnStore_full (first : Option Plmn) (r : Fplmn) (p : Plmn)
    (h : none ∉ first :: r) : fplmnStore (first :: r) p = r ++ [some p] := by
  have : (first :: r).contains none = false := by simpa using h
  unfold fplmnStore
  rw [this]
  rfl

/-- Unused entries are written as 'FF FF FF' and the file has three bytes per entry. -/
@[req "REQ-31102-4.2.16-007"]
def encodeFplmn (l : Fplmn) : Bytes := l.flatMap encodePlmnEntry

theorem encodePlmnEntry_length (p : Option Plmn) : (encodePlmnEntry p).length = 3 := by
  cases p with
  | none => rfl
  | some p => rfl

theorem encodeFplmn_length (l : Fplmn) : (encodeFplmn l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [encodeFplmn] at ih
    simp [encodeFplmn, encodePlmnEntry_length, ih]; omega

/-- Reads `k` entries of three bytes. -/
def decodeFplmn : Nat → Bytes → Option Fplmn
  | 0, _ => some []
  | k + 1, a :: b :: c :: r =>
    match decodePlmnEntry [a, b, c], decodeFplmn k r with
    | some e, some l => some (e :: l)
    | _, _ => none
  | _ + 1, _ => none

theorem decodeFplmn_encode (l : Fplmn) : decodeFplmn l.length (encodeFplmn l) = some l := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    have h3 := encodePlmnEntry_length a
    have hd := decodePlmnEntry_encode a
    match he : encodePlmnEntry a, h3 with
    | [x, y, z], _ =>
      rw [he] at hd
      have : encodeFplmn (a :: r) = x :: y :: z :: encodeFplmn r := by
        simp [encodeFplmn, he]
      rw [this]
      simp [decodeFplmn, hd, ih]

/-! ## Cell broadcast identifiers (clauses 4.2.14, 4.2.20, 4.2.22) -/

/-- A message identifier other than 'FFFF', which marks an unused entry. -/
abbrev MessageId := { i : Fin 65536 // i.val ≠ 65535 }

def idBytes (i : MessageId) : Bytes := [UInt8.ofNat (i.val.val / 256), UInt8.ofNat (i.val.val % 256)]

/-- Identifiers on two bytes each, unused entries 'FF FF'. -/
def encodeIds (entries : Nat) (l : List MessageId) : Bytes := padFF (2 * entries) (l.flatMap idBytes)

theorem readUcs2_ids (l : List MessageId) (k : Nat) :
    readUcs2 (l.flatMap idBytes ++ List.replicate k 0xFF) = l.map fun i => i := by
  have : l.flatMap idBytes = (l : List Ucs2).flatMap ucs2Bytes := rfl
  rw [this, readUcs2_encode]
  simp

/-- Reads the listed identifiers. -/
def decodeIds (bs : Bytes) : List MessageId := readUcs2 bs

theorem decodeIds_encode (entries : Nat) (l : List MessageId) :
    decodeIds (encodeIds entries l) = l := by
  unfold decodeIds encodeIds padFF
  rw [readUcs2_ids]
  simp

/-- EF_CBMI: any number of identifiers, the listed types are accepted by the UE, unused
entries 'FF FF'. -/
@[req "REQ-31102-4.2.14-002" "REQ-31102-4.2.14-003" "REQ-31102-4.2.14-004"]
def cbmiAccepts (file : Bytes) (msg : MessageId) : Bool := (decodeIds file).contains msg

/-- EF_CBMID: the listed messages are passed to the USIM. -/
@[req "REQ-31102-4.2.20-002" "REQ-31102-4.2.20-003" "REQ-31102-4.2.20-004"]
def cbmidPassesToUsim (file : Bytes) (msg : MessageId) : Bool := (decodeIds file).contains msg

theorem cbmiAccepts_encode (n : Nat) (l : List MessageId) (m : MessageId) :
    cbmiAccepts (encodeIds n l) m = l.contains m := by
  simp [cbmiAccepts, decodeIds_encode]

/-- A range of accepted message identifiers. -/
structure MessageRange where
  first : MessageId
  last : MessageId

/-- EF_CBMIR: four bytes per range, any number of ranges, the listed ranges are accepted by the
UE, unused entries 'FF FF FF FF'. -/
@[req "REQ-31102-4.2.22-002" "REQ-31102-4.2.22-003" "REQ-31102-4.2.22-004"]
def cbmirAccepts (ranges : List MessageRange) (msg : Nat) : Bool :=
  ranges.any fun r => r.first.val.val ≤ msg && msg ≤ r.last.val.val

def encodeRanges (entries : Nat) (l : List MessageRange) : Bytes :=
  padFF (4 * entries) (l.flatMap fun r => idBytes r.first ++ idBytes r.last)

theorem encodeRanges_length (n : Nat) (l : List MessageRange) (h : l.length ≤ n) :
    (encodeRanges n l).length = 4 * n := by
  have : (l.flatMap fun r => idBytes r.first ++ idBytes r.last).length = 4 * l.length := by
    induction l with
    | nil => rfl
    | cons a r ih =>
      have := ih (Nat.le_of_succ_le h)
      simp [idBytes] at this ⊢; omega
  unfold encodeRanges
  exact padFF_length _ _ (by omega)

/-! ## Emergency call codes (clause 4.2.21) -/

/-- An emergency call code of at most six digits on three bytes, unused half octets 'F'. -/
@[req "REQ-31102-4.2.21-001"]
def encodeEcc (digits : List (Fin 10)) : Bytes := encodeDigits 3 digits

theorem decodeEcc_encode (digits : List (Fin 10)) :
    decodeDigits (encodeEcc digits) = some digits := decodeDigits_encode 3 digits

theorem encodeEcc_length (digits : List (Fin 10)) (h : digits.length ≤ 6) :
    (encodeEcc digits).length = 3 := by
  have := length_bcdEncode_le digits
  exact padFF_length _ _ (by omega)

/-- The optional alpha identifier of an emergency code: SMS default alphabet or a UCS2
option, left justified, unused bytes 'FF'. -/
@[req "REQ-31102-4.2.21-002" "REQ-31102-4.2.21-003" "REQ-31102-4.2.21-004"]
def encodeEccAlpha (size : Nat) (t : AlphaText) : Bytes := encodeAlpha size t

end FiveGLean.TS31102
