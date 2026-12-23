/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.Udh

/-!
# TS 23.040: the SMS control information elements (clauses 9.2.3.24.1 to 9.2.3.24.17)

Concatenation, application ports, message waiting indication, SMSC control, UDH source,
national language tables, e-mail header, hyperlinks, directory numbers, filler and
enhanced voice mail. Every element has an encoder and a decoder that returns `none` when
the receiving entity shall ignore it, and a round-trip theorem.
-/

namespace FiveGLean.TS23040

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-- The two octets of a 16 bit field, most significant first. -/
theorem intEncode_two {n : Nat} (h : n < 65536) :
    intEncode 2 n = [UInt8.ofNat (n / 256), UInt8.ofNat (n % 256)] := by
  have h1 : n / 256 ^ 1 % 256 = n / 256 := by omega
  have h2 : n / 256 ^ 0 % 256 = n % 256 := by omega
  show [Bytes.octet (n / 256 ^ 1 % 256), Bytes.octet (n / 256 ^ 0 % 256)] = _
  rw [h1, h2]
  rfl

/-! ## Concatenated short messages (clauses 9.2.3.24.1 and 9.2.3.24.8) -/

/-- The concatenation data of a segment. `wide` selects the 16 bit reference number. -/
structure ConcatInfo where
  wide : Bool
  /-- Reference number, constant for all segments of one message. -/
  ref : Nat
  /-- Total number of segments. -/
  total : UInt8
  /-- Number of this segment, from 1. -/
  seq : UInt8
  deriving DecidableEq, Repr

namespace ConcatInfo

/-- A total of zero, or a sequence number of zero or above the total, voids the whole
element. -/
@[req "REQ-23040-9.2.3.24.1-012" "REQ-23040-9.2.3.24.1-015" "REQ-23040-9.2.3.24.8-012"
  "REQ-23040-9.2.3.24.8-015"]
def valid (c : ConcatInfo) : Bool := c.total != 0 && c.seq != 0 && c.seq ≤ c.total

/-- The reference number is a modulo 256 (modulo 65536) counter. -/
@[req "REQ-23040-9.2.3.24.1-008" "REQ-23040-9.2.3.24.8-008"]
def modulus (wide : Bool) : Nat := if wide then 65536 else 256

/-- The next reference number of an originator. -/
def nextRef (wide : Bool) (ref : Nat) : Nat := (ref + 1) % modulus wide

theorem nextRef_lt (wide : Bool) (r : Nat) : nextRef wide r < modulus wide := by
  unfold nextRef modulus; split <;> omega

def wf (c : ConcatInfo) : Prop := c.ref < modulus c.wide

/-- IEI `0x00` or `0x08`. -/
@[req "REQ-23040-9.2.3.24.1-007" "REQ-23040-9.2.3.24.8-007"]
def toIE (c : ConcatInfo) : IE :=
  if c.wide then ⟨0x08, intEncode 2 c.ref ++ [c.total, c.seq]⟩
  else ⟨0x00, [UInt8.ofNat c.ref, c.total, c.seq]⟩

/-- Reads either form; `none` for another element, a wrong length or invalid numbers. -/
def ofIE (i : IE) : Option ConcatInfo :=
  let c : Option ConcatInfo :=
    match i.iei.toNat, i.data with
    | 0x00, [r, t, s] => some ⟨false, r.toNat, t, s⟩
    | 0x08, [h, l, t, s] => some ⟨true, 256 * h.toNat + l.toNat, t, s⟩
    | _, _ => none
  c.filter valid

theorem ofIE_toIE {c : ConcatInfo} (h : c.wf) (hv : c.valid = true) :
    ofIE c.toIE = some c := by
  obtain ⟨w, r, t, s⟩ := c
  unfold wf modulus at h
  cases w
  · simp only [Bool.false_eq_true, ite_false] at h
    have : (UInt8.ofNat r).toNat = r := by rw [UInt8.toNat_ofNat']; omega
    simp [ofIE, toIE, this, hv]
  · simp only [ite_true] at h
    have e := intEncode_two h
    have h1 : (UInt8.ofNat (r / 256)).toNat = r / 256 := by rw [UInt8.toNat_ofNat']; omega
    have h2 : (UInt8.ofNat (r % 256)).toNat = r % 256 := by rw [UInt8.toNat_ofNat']; omega
    have h3 : 256 * (r / 256) + r % 256 = r := by omega
    simp [ofIE, toIE, e, h1, h2, h3, hv]

/-- The total number of segments is between 1 and 255, and the sequence numbers start at
1: a decoded element always satisfies it. -/
@[req "REQ-23040-9.2.3.24.1-010" "REQ-23040-9.2.3.24.1-013" "REQ-23040-9.2.3.24.8-010"
  "REQ-23040-9.2.3.24.8-013"]
theorem valid_ofIE {i : IE} {c : ConcatInfo} (h : ofIE i = some c) :
    1 ≤ c.total.toNat ∧ c.total.toNat ≤ 255 ∧ 1 ≤ c.seq.toNat ∧ c.seq.toNat ≤ c.total.toNat := by
  simp only [ofIE, Option.filter_eq_some_iff] at h
  obtain ⟨_, hv⟩ := h
  simp only [valid, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hv
  obtain ⟨⟨ht, hs⟩, hle⟩ := hv
  have := c.total.toNat_lt
  refine ⟨?_, by omega, ?_, UInt8.le_iff_toNat_le.mp hle⟩
  · exact Nat.pos_of_ne_zero fun e => ht (UInt8.toNat_inj.mp e)
  · exact Nat.pos_of_ne_zero fun e => hs (UInt8.toNat_inj.mp e)

/-- The concatenation data of a header: the last occurrence of either form. -/
def ofHeader (ies : List IE) : Option ConcatInfo := (effective ies).findSome? ofIE

end ConcatInfo

/-! ## Application port addressing (clauses 9.2.3.24.3 and 9.2.3.24.4) -/

/-- Destination and originator ports. `wide` selects 16 bit ports. -/
structure Ports where
  wide : Bool
  destination : Nat
  originator : Nat
  deriving DecidableEq, Repr

namespace Ports

/-- A port that a receiver shall not use: below 240 in the 8 bit space, above 49152 in
the 16 bit space. -/
def reserved (wide : Bool) (p : Nat) : Bool := if wide then 49152 < p else p < 240

/-- The 8 bit ports are the pairs of values above 239; other ports of the 16 bit space are
assigned by IANA or for SMS applications. -/
def valid (p : Ports) : Bool :=
  !reserved p.wide p.destination && !reserved p.wide p.originator

def modulus (wide : Bool) : Nat := if wide then 65536 else 256

def wf (p : Ports) : Prop := p.destination < modulus p.wide ∧ p.originator < modulus p.wide

def toIE (p : Ports) : IE :=
  if p.wide then ⟨0x05, intEncode 2 p.destination ++ intEncode 2 p.originator⟩
  else ⟨0x04, [UInt8.ofNat p.destination, UInt8.ofNat p.originator]⟩

/-- A receiver skips an element with a reserved port value. -/
@[req "REQ-23040-9.2.3.24.3-001" "REQ-23040-9.2.3.24.4-001"]
def ofIE (i : IE) : Option Ports :=
  let p : Option Ports :=
    match i.iei.toNat, i.data with
    | 0x04, [d, o] => some ⟨false, d.toNat, o.toNat⟩
    | 0x05, [a, b, c, d] => some ⟨true, 256 * a.toNat + b.toNat, 256 * c.toNat + d.toNat⟩
    | _, _ => none
  p.filter valid

/-- The device triggering port `49152` opens a non-IP PDN connection. -/
def isTriggerPort (p : Ports) : Bool := p.wide && p.destination == 49152

theorem ofIE_toIE {p : Ports} (h : p.wf) (hv : p.valid = true) : ofIE p.toIE = some p := by
  obtain ⟨w, d, o⟩ := p
  unfold wf modulus at h
  cases w
  · simp only [Bool.false_eq_true, ite_false] at h
    have h1 : (UInt8.ofNat d).toNat = d := by rw [UInt8.toNat_ofNat']; omega
    have h2 : (UInt8.ofNat o).toNat = o := by rw [UInt8.toNat_ofNat']; omega
    simp [ofIE, toIE, h1, h2, hv]
  · simp only [ite_true] at h
    have t : ∀ n, n < 256 → (UInt8.ofNat n).toNat = n := by
      intro n hn; rw [UInt8.toNat_ofNat']; omega
    have hd : 256 * (d / 256) + d % 256 = d := by omega
    have ho : 256 * (o / 256) + o % 256 = o := by omega
    simp [ofIE, toIE, intEncode_two h.1, intEncode_two h.2, t (d / 256) (by omega), t (d % 256) (by omega),
      t (o / 256) (by omega), t (o % 256) (by omega), hd, ho, hv]

end Ports

/-! ## Special SMS message indication (clause 9.2.3.24.2) -/

/-- Basic indication type (bits 1 and 0). -/
inductive WaitingKind where
  | voice
  | fax
  | email
  | other
  deriving DecidableEq, Repr

/-- The two octets of a message waiting indication. -/
structure Indication where
  /-- Bit 7: keep the message after updating the indication. -/
  store : Bool
  /-- Bits 6 and 5: profile of a multiple subscriber profile. -/
  profile : Fin 4
  /-- Bits 4 to 2. -/
  extended : Fin 8
  basic : WaitingKind
  /-- Number of waiting messages; 255 means 255 or more. -/
  count : UInt8
  deriving DecidableEq, Repr

namespace Indication

def kindNumber : WaitingKind → Nat
  | .voice => 0
  | .fax => 1
  | .email => 2
  | .other => 3

def kindOf : Fin 4 → WaitingKind
  | 0 => .voice
  | 1 => .fax
  | 2 => .email
  | 3 => .other

/-- Octet 1 and the message count. -/
@[req "REQ-23040-9.2.3.24.2-006" "REQ-23040-9.2.3.24.2-011"]
def toIE (i : Indication) : IE :=
  ⟨0x01, [UInt8.ofNat (128 * i.store.toNat + 32 * i.profile.val + 4 * i.extended.val
    + kindNumber i.basic), i.count]⟩

/-- A terminal accepts every value of octet 1, reserved ones included. -/
@[req "REQ-23040-9.2.3.24.2-009"]
def ofIE (i : IE) : Option Indication :=
  match i.iei.toNat, i.data with
  | 0x01, [a, c] =>
    let v := a.toNat
    some ⟨128 ≤ v, ⟨v / 32 % 4, Nat.mod_lt _ (by decide)⟩, ⟨v / 4 % 8, Nat.mod_lt _ (by decide)⟩,
      kindOf ⟨v % 4, Nat.mod_lt _ (by decide)⟩, c⟩
  | _, _ => none

theorem ofIE_toIE (i : Indication) : ofIE i.toIE = some i := by
  obtain ⟨s, p, e, k, c⟩ := i
  have hp := p.isLt
  have he := e.isLt
  have hk : kindNumber k < 4 := by cases k <;> decide
  have hs : s.toNat ≤ 1 := by cases s <;> decide
  generalize hv : 128 * s.toNat + 32 * p.val + 4 * e.val + kindNumber k = v
  have h : (UInt8.ofNat v).toNat = v := by rw [UInt8.toNat_ofNat']; omega
  have d1 : decide (128 ≤ v) = s := by
    cases s <;> simp only [Bool.toNat_false, Bool.toNat_true] at hv <;> simp <;> omega
  have d2 : v / 32 % 4 = p.val := by omega
  have d3 : v / 4 % 8 = e.val := by omega
  have d4 : (⟨v % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨kindNumber k, hk⟩ :=
    Fin.ext (by simp only; omega)
  have d5 : kindOf ⟨kindNumber k, hk⟩ = k := by cases k <;> rfl
  simp only [ofIE, toIE, hv]
  simp only [show (1 : UInt8).toNat = 1 from rfl, h, d1, d2, d3, d4, d5, Fin.eta]

/-- Whether the combination of basic and extended type is reserved. -/
def isReserved (i : Indication) : Bool :=
  match i.basic with
  | .other => 2 ≤ i.extended.val
  | _ => i.extended.val != 0

/-- Count of the messages of the unknown (reserved) types of one header, saturating. -/
@[req "REQ-23040-9.2.3.24.2-010" "REQ-23040-9.2.3.24.2-012"]
def unknownCount (l : List Indication) : Nat :=
  min 255 ((l.filter isReserved).map (·.count.toNat)).sum

end Indication

/-- What the mobile keeps: the number of waiting messages per kind (TP-UDH and TP-DCS). -/
structure Waiting where
  counts : WaitingKind → Nat

/-- The message waiting indication status after an indication: the count replaces the one
of its kind, 255 standing for 255 or more. -/
@[req "REQ-23040-9.2.3.24.2-001" "REQ-23040-9.2.3.24.2-003"]
def Waiting.update (w : Waiting) (i : Indication) : Waiting :=
  ⟨fun k => if k = i.basic then i.count.toNat else w.counts k⟩

/-- An indicator is shown while the number of messages is not zero. -/
def Waiting.shown (w : Waiting) (k : WaitingKind) : Bool := w.counts k != 0

theorem Waiting.shown_update (w : Waiting) (i : Indication) :
    (w.update i).shown i.basic = (i.count != 0) := by
  simp only [Waiting.shown, Waiting.update, ite_true]
  have : (i.count.toNat != 0) = (i.count != 0) := by
    by_cases h : i.count = 0
    · rw [h]; rfl
    · have : i.count.toNat ≠ 0 := fun e => h (UInt8.toNat_inj.mp e)
      rw [bne_iff_ne.mpr this, bne_iff_ne.mpr h]
  exact this

/-- The record of EFMWIS used: the one of the profile when there are several records,
otherwise the first one. -/
@[req "REQ-23040-9.2.3.24.2-002"]
def mwisRecord (records : Nat) (profile : Fin 4) : Nat :=
  if profile.val < records then profile.val else 0

/-- The message is stored if either the data coding scheme or bit 7 says so. -/
@[req "REQ-23040-9.2.3.24.2-007" "REQ-23040-9.2.3.24.2-008"]
def storeMessage (dcsSaysStore : Bool) (i : Indication) : Bool := dcsSaysStore || i.store

/-- The count of the header overrides the indication of the data coding scheme. -/
@[req "REQ-23040-9.2.3.24.2-013"]
def indicationCount (udh : Option Nat) (dcsActive : Option Bool) : Option Nat :=
  udh.orElse fun _ => dcsActive.map fun a => if a then 1 else 0

/-! ## SMSC control parameters (clause 9.2.3.24.5) -/

/-- The selective status report octet. -/
structure SmscControl where
  completed : Bool
  permanentError : Bool
  temporaryGivenUp : Bool
  stillTrying : Bool
  cancelRest : Bool
  includeUdh : Bool
  deriving DecidableEq, Repr

namespace SmscControl

/-- The element passes transparently to the receiving mobile. -/
@[req "REQ-23040-9.2.3.24.5-001" "REQ-23040-9.2.3.24.5-002"]
def toIE (c : SmscControl) : IE :=
  ⟨0x06, [UInt8.ofNat (c.completed.toNat + 2 * c.permanentError.toNat
    + 4 * c.temporaryGivenUp.toNat + 8 * c.stillTrying.toNat + 64 * c.cancelRest.toNat
    + 128 * c.includeUdh.toNat)]⟩

def ofIE (i : IE) : Option SmscControl :=
  match i.iei.toNat, i.data with
  | 0x06, [a] =>
    let v := a.toNat
    some ⟨v % 2 == 1, v / 2 % 2 == 1, v / 4 % 2 == 1, v / 8 % 2 == 1, v / 64 % 2 == 1,
      128 ≤ v⟩
  | _, _ => none

theorem ofIE_toIE (c : SmscControl) : ofIE c.toIE = some c := by
  obtain ⟨a, b, d, e, f, g⟩ := c
  revert a b d e f g
  decide

/-- The reserved bits 4 and 5 are ignored. -/
@[req "REQ-23040-9.2.3.24-010"]
theorem ofIE_ignores_reserved (a : UInt8) :
    ofIE ⟨0x06, [a]⟩ = ofIE ⟨0x06, [a &&& 0xCF]⟩ := by
  have h : ∀ n : Fin 256, ofIE ⟨0x06, [UInt8.ofNat n.val]⟩ =
      ofIE ⟨0x06, [UInt8.ofNat n.val &&& 0xCF]⟩ := by decide +kernel
  have := h ⟨a.toNat, a.toNat_lt⟩
  rwa [UInt8.ofNat_toNat] at this

end SmscControl

/-! ## UDH source indicator (clause 9.2.3.24.6) -/

/-- Who created the part of the header that follows. -/
inductive UdhSource where
  | sender
  | receiver
  | smsc
  deriving DecidableEq, Repr

namespace UdhSource

def toIE : UdhSource → IE
  | .sender => ⟨0x07, [1]⟩
  | .receiver => ⟨0x07, [2]⟩
  | .smsc => ⟨0x07, [3]⟩

def ofIE (i : IE) : Option UdhSource :=
  match i.iei.toNat, i.data with
  | 0x07, [a] =>
    match a.toNat with
    | 1 => some .sender
    | 2 => some .receiver
    | 3 => some .smsc
    | _ => none
  | _, _ => none

theorem ofIE_toIE (s : UdhSource) : ofIE s.toIE = some s := by cases s <;> rfl

/-- The elements of a header with the source that created them: the default is the
sender in an SMS-DELIVER and the headers copied from the delivery report in a status
report. -/
def attributeSources (default_ : UdhSource) : List IE → List (UdhSource × IE)
  | [] => []
  | i :: l =>
    match ofIE i with
    | some s => attributeSources s l
    | none => (default_, i) :: attributeSources default_ l

end UdhSource

/-! ## National language tables (clauses 9.2.3.24.15 and 9.2.3.24.16) -/

/-- The single shift (IEI `0x24`) or locking shift (IEI `0x25`) table identifier. -/
def languageIE (locking : Bool) (language : UInt8) : IE :=
  ⟨if locking then 0x25 else 0x24, [language]⟩

/-- The table to use in a segment: the last occurrence of the element; ignored when the
language is not defined in TS 23.038 or the segment is coded in UCS2; the default
table otherwise. Each segment is processed on its own. -/
@[req "REQ-23040-9.2.3.24.15-001" "REQ-23040-9.2.3.24.15-004" "REQ-23040-9.2.3.24.15-005"]
def segmentLanguage (locking : Bool) (defined : UInt8 → Bool) (ucs2 : Bool)
    (segment : List IE) : Option UInt8 :=
  if ucs2 then none
  else
    ((effective segment).findSome? fun i =>
      if i.iei == (if locking then 0x25 else 0x24) then i.data.head? else none).filter defined

/-- A segment without the element uses the default table; the choice of one segment
does not carry over to another. -/
@[req "REQ-23040-9.2.3.24.15-002" "REQ-23040-9.2.3.24.15-003" "REQ-23040-9.2.3.24.16-002"
  "REQ-23040-9.2.3.24.16-003"]
def messageLanguages (locking : Bool) (defined : UInt8 → Bool) (ucs2 : Bool)
    (segments : List (List IE)) : List (Option UInt8) :=
  segments.map (segmentLanguage locking defined ucs2)

/-- The locking shift element follows the rules of the single shift one. -/
@[req "REQ-23040-9.2.3.24.16-001" "REQ-23040-9.2.3.24.16-004" "REQ-23040-9.2.3.24.16-005"]
def lockingLanguage := segmentLanguage true

theorem segmentLanguage_ucs2 (l : Bool) (d : UInt8 → Bool) (s : List IE) :
    segmentLanguage l d true s = none := rfl

theorem segmentLanguage_missing (locking : Bool) (d : UInt8 → Bool) (s : List IE)
    (h : ∀ i ∈ s, i.iei ≠ (if locking then 0x25 else 0x24)) :
    segmentLanguage locking d false s = none := by
  unfold segmentLanguage
  have : (effective s).findSome? (fun i =>
      if i.iei == (if locking then 0x25 else 0x24) then i.data.head? else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro i hi
    have := h i ((effective_sublist s).subset hi)
    rw [ite_eq_right]
    simpa using this
  simp only [Bool.false_eq_true, ite_false, this, Option.filter_none]

/-! ## E-mail header and hyperlink (clauses 9.2.3.24.11 and 9.2.3.24.12) -/

/-- The e-mail header element gives the number of characters of the header fraction at the
start of this segment: septets in GSM 7 bit data, octets in 8 bit data, UCS2 characters
of two octets in UCS2. -/
@[req "REQ-23040-9.2.3.24.11-011" "REQ-23040-9.2.3.24.11-014" "REQ-23040-9.2.3.24.11-015"
  "REQ-23040-9.2.3.24.11-016"]
def emailHeaderLength (a : Alphabet) (fraction : Bytes) : Nat :=
  match a with
  | .gsm7 => fraction.length
  | .data8 => fraction.length
  | .ucs2 => fraction.length / 2

def emailIE (length : UInt8) : IE := ⟨0x20, [length]⟩

/-- The e-mail header starts the data part; its body follows it at once, possibly in
later segments. The value announces the header fraction of this segment. -/
@[req "REQ-23040-9.2.3.24.11-012" "REQ-23040-9.2.3.24.11-013"]
def emailSplit (length : UInt8) (data : Bytes) : Bytes × Bytes :=
  (data.take length.toNat, data.drop length.toNat)

theorem emailSplit_append (length : UInt8) (data : Bytes) :
    (emailSplit length data).1 ++ (emailSplit length data).2 = data :=
  List.take_append_drop _ _

/-- A hyperlink format element. -/
structure Hyperlink where
  position : Nat
  titleLength : UInt8
  urlLength : UInt8
  deriving DecidableEq, Repr

namespace Hyperlink

/-- Position (two octets), title length and URL length. -/
@[req "REQ-23040-9.2.3.24.12-001"]
def toIE (h : Hyperlink) : IE := ⟨0x21, intEncode 2 h.position ++ [h.titleLength, h.urlLength]⟩

def ofIE (i : IE) : Option Hyperlink :=
  match i.iei.toNat, i.data with
  | 0x21, [a, b, t, u] => some ⟨256 * a.toNat + b.toNat, t, u⟩
  | _, _ => none

theorem ofIE_toIE {h : Hyperlink} (hp : h.position < 65536) : ofIE h.toIE = some h := by
  have e := intEncode_two hp
  have a : (UInt8.ofNat (h.position / 256)).toNat = h.position / 256 := by
    rw [UInt8.toNat_ofNat']; omega
  have b : (UInt8.ofNat (h.position % 256)).toNat = h.position % 256 := by
    rw [UInt8.toNat_ofNat']; omega
  have c : 256 * (h.position / 256) + h.position % 256 = h.position := by omega
  simp [ofIE, toIE, e, a, b, c]

/-- The title and the URL of a text, characters numbered from 1: the title covers
`position` to `position + titleLength`, then a space, then the URL. -/
@[req "REQ-23040-9.2.3.24.12-002"]
def split (h : Hyperlink) (text : List Char) : List Char × List Char :=
  let start := h.position - 1
  let title := (text.drop start).take h.titleLength.toNat
  let url := (text.drop (start + h.titleLength.toNat + 1)).take h.urlLength.toNat
  (title, url)

/-- A title followed by a space and a URL is split back into both. -/
theorem split_at (before title url after : List Char) (ht : title.length < 256)
    (hu : url.length < 256) :
    split ⟨before.length + 1, UInt8.ofNat title.length, UInt8.ofNat url.length⟩
      (before ++ title ++ [' '] ++ url ++ after) = (title, url) := by
  have a : (UInt8.ofNat title.length).toNat = title.length := by
    rw [UInt8.toNat_ofNat']; omega
  have b : (UInt8.ofNat url.length).toNat = url.length := by rw [UInt8.toNat_ofNat']; omega
  have t1 : (before ++ title ++ [' '] ++ url ++ after).drop before.length
      = title ++ ([' '] ++ url ++ after) := by
    have e : before ++ title ++ [' '] ++ url ++ after
        = before ++ (title ++ ([' '] ++ url ++ after)) := by simp
    rw [e, List.drop_left]
  have t2 : (before ++ title ++ [' '] ++ url ++ after).drop (before.length + title.length + 1)
      = url ++ after := by
    have e : before ++ title ++ [' '] ++ url ++ after
        = (before ++ title ++ [' ']) ++ (url ++ after) := by simp
    rw [e]
    exact List.drop_left' (by simp; omega)
  simp only [split, a, b, Nat.add_sub_cancel, t1, t2, List.take_left]

end Hyperlink

/-! ## Directory numbers in the text (clause 9.2.3.24.14) -/

/-- Directory numbers are enclosed in inverted commas (character `"`); spaces inside are
allowed and a text may hold several numbers, the user selecting one. -/
@[req "REQ-23040-9.2.3.24.14-001" "REQ-23040-9.2.3.24.14-002" "REQ-23040-9.2.3.24.14-004"
  "REQ-23040-9.2.3.24.14-005"]
def directoryNumbers (text : List Char) : List (List Char) :=
  let parts := text.splitOn '"'
  (parts.zipIdx.filter fun p => p.2 % 2 == 1 && p.2 + 1 < parts.length).map (·.1)

/-- The number formats are unspecified or international (with `+`): digits, `+` and
spaces. -/
@[req "REQ-23040-9.2.3.24.14-003"]
def isDirectoryNumber (l : List Char) : Bool :=
  l.all fun c => c.isDigit || c == '+' || c == ' '

/-! ## Filler (clause 9.2.3.24.17) -/

/-- The filler replacing an element: same length, data octets zero, so that UDHL and
TP-UDL are unchanged. -/
@[req "REQ-23040-9.2.3.24.17-001" "REQ-23040-9.2.3.24.17-002" "REQ-23040-9.2.3.24.17-003"]
def filler26 (i : IE) : IE := ⟨0x26, List.replicate i.data.length 0⟩

/-- A receiver skips the content of a filler element, any number of times. -/
@[req "REQ-23040-9.2.3.24.17-004" "REQ-23040-9.2.3.24.17-005"]
def dropFiller (l : List IE) : List IE := l.filter fun i => i.iei != 0x26

theorem ieSize_filler (l : List IE) (p : IE → Bool) :
    ieSize (l.map fun i => if p i then filler26 i else i) = ieSize l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have : (if p i then filler26 i else i).size = i.size := by
      split <;> simp [filler26, IE.size]
    simp only [List.map_cons, ieSize, List.sum_cons] at ih ⊢
    rw [this, ih]

/-! ## Security headers and WCMP (clauses 9.2.3.24.7 and 9.2.3.24.9) -/

/-- The SIM toolkit security headers carry no data: the security header follows the user
data header. With compression, the compression header precedes it. -/
@[req "REQ-23040-9.2.3.24.7-001"]
def securityData (compressionHeader securityHeader rest : Bytes) (compressed : Bool) :
    Bytes := (if compressed then compressionHeader else []) ++ securityHeader ++ rest

/-- The data of a WCMP element is a WCMP protocol data unit. -/
@[req "REQ-23040-9.2.3.24.9-001" "REQ-23040-9.2.3.24.9-002"]
def wcmpIE (pdu : Bytes) : IE := ⟨0x09, pdu⟩

end FiveGLean.TS23040
