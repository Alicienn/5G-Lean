/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn

/-!
# TS 23.003 clauses 19.6A, 28.4, 28.6, 28.9 to 28.14: slicing, area and group identities

* S-NSSAI (SST + optional SD), standardized and operator-specific SST, the
  reserved SD value, SD ranges and wildcard, NSSAI, NSI ID, NSAC SAI (28.4).
* 5GS TAI = PLMN-Id + 24-bit TAC (28.6).
* NR Cell Global Identity = PLMN-Id + 36-bit NCI (19.6A).
* Internal-Group Identifier (28.9), PRA ID (28.10), CAG-Identifier (28.11).
* NF Set Identifier (28.12), NF Service Set Identifier (28.13), DNAI (28.14).

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Slicing

open FiveGLean.Spec

/-! ## Text helpers -/

/-- Reads exactly `w` hexadecimal digits at the front, returning the number and
the rest of the input. -/
def takeHex (w : Nat) (cs : List Char) : Option (Nat × List Char) :=
  if w ≤ cs.length then (parseHexFixed w (cs.take w)).map (fun n => (n, cs.drop w)) else none

theorem takeHex_hexFixed (w n : Nat) (h : n < 16 ^ w) (rest : List Char) :
    takeHex w (hexFixed w n ++ rest) = some (n, rest) := by
  have hl := hexFixed_length w n
  simp [takeHex, List.take_left' hl, List.drop_left' hl, parseHexFixed_hexFixed w n h]

theorem takeHex_hexFixed' (w n : Nat) (h : n < 16 ^ w) :
    takeHex w (hexFixed w n) = some (n, []) := by
  simpa using takeHex_hexFixed w n h []

/-- Splits at the first dot: the text before it and the text after it. The dot
must be present. -/
def splitDot? (cs : List Char) : Option (List Char × List Char) :=
  match cs.drop (cs.takeWhile (fun c => c != '.')).length with
  | '.' :: r => some (cs.takeWhile (fun c => c != '.'), r)
  | _ => none

theorem takeWhile_ne_dot (a r : List Char) (h : ∀ c ∈ a, c ≠ '.') :
    (a ++ '.' :: r).takeWhile (fun c => c != '.') = a := by
  induction a with
  | nil => simp
  | cons c a ih =>
    have hc : c ≠ '.' := h c (by simp)
    simp [hc, ih (fun x hx => h x (by simp [hx]))]

theorem splitDot?_append (a r : List Char) (h : ∀ c ∈ a, c ≠ '.') :
    splitDot? (a ++ '.' :: r) = some (a, r) := by
  simp [splitDot?, takeWhile_ne_dot a r h]

@[simp] theorem stripPrefix?_nil (l : List Char) : stripPrefix? [] l = some l := by
  simp [stripPrefix?]

@[simp] theorem stripPrefix?_cons_cons (c : Char) (cs rest : List Char) :
    stripPrefix? (c :: cs) (c :: rest) = stripPrefix? cs rest := by
  simp [stripPrefix?, List.isPrefixOf_iff_prefix]

/-- Does `suf` end `l`? If so, return the beginning. -/
def stripSuffix? (suf l : List Char) : Option (List Char) :=
  (stripPrefix? suf.reverse l.reverse).map List.reverse

theorem stripSuffix?_append (suf pre : List Char) :
    stripSuffix? suf (pre ++ suf) = some pre := by
  simp [stripSuffix?, stripPrefix?_append]


/-- The PLMN-Id printed as its digit string MCC || MNC (5 or 6 digits). -/
def plmnToChars (p : PlmnId) : List Char := p.mcc.toChars ++ p.mnc.toChars

theorem plmnToChars_length (p : PlmnId) : (plmnToChars p).length = 3 + p.mnc.length := by
  simp [plmnToChars, Mcc.toChars, Mnc.toChars, Mnc.length, digitsToChars_length, Mcc.digits]

theorem mnc_length_cases (m : Mnc) : m.length = 2 ∨ m.length = 3 := by
  cases m <;> simp [Mnc.length, Mnc.digits]

/-- Reads a PLMN-Id digit string that is followed by exactly `tailLen`
further characters: the MNC length (2 or 3) is deduced from the total length. -/
def parsePlmnPrefix? (tailLen : Nat) (cs : List Char) : Option (PlmnId × List Char) :=
  let k := cs.length - tailLen
  if k = 5 ∨ k = 6 then do
    let mcc ← Mcc.parse? (cs.take 3)
    let mnc ← Mnc.parse? ((cs.drop 3).take (k - 3))
    some (⟨mcc, mnc⟩, cs.drop k)
  else none

theorem parsePlmnPrefix?_plmnToChars (p : PlmnId) (tl : List Char) :
    parsePlmnPrefix? tl.length (plmnToChars p ++ tl) = some (p, tl) := by
  obtain ⟨mcc, mnc⟩ := p
  have hm : (Mcc.toChars mcc).length = 3 := by
    simp [Mcc.toChars, Mcc.digits, digitsToChars_length]
  have hn : (Mnc.toChars mnc).length = mnc.length := by
    simp [Mnc.toChars, Mnc.length, digitsToChars_length]
  have hc := mnc_length_cases mnc
  have hk : (plmnToChars ⟨mcc, mnc⟩ ++ tl).length - tl.length = 3 + mnc.length := by
    have := plmnToChars_length ⟨mcc, mnc⟩
    simp only at this
    simp only [List.length_append, this]; omega
  simp only [parsePlmnPrefix?, hk]
  simp only [show (3 + mnc.length = 5 ∨ 3 + mnc.length = 6) from by omega, ↓reduceIte]
  have e1 : plmnToChars ⟨mcc, mnc⟩ ++ tl = Mcc.toChars mcc ++ (Mnc.toChars mnc ++ tl) := by
    simp [plmnToChars]
  have e2 : (3 + mnc.length - 3) = mnc.length := by omega
  have d3 : (Mcc.toChars mcc ++ (Mnc.toChars mnc ++ tl)).drop 3 = Mnc.toChars mnc ++ tl :=
    List.drop_left' hm
  have e3 : (Mcc.toChars mcc ++ (Mnc.toChars mnc ++ tl)).drop (3 + mnc.length) = tl := by
    rw [← List.drop_drop, d3, List.drop_left' hn]
  rw [e1, List.take_left' hm, Mcc.parse?_toChars, e2, d3, List.take_left' hn,
    Mnc.parse?_toChars, e3]
  rfl

/-! ## Many-to-many associations (clauses 28.4.4 and 28.14) -/

/-- A many-to-many association between two kinds of identifiers, as a list of
pairs. -/
structure Assoc (α β : Type) where
  pairs : List (α × β)

namespace Assoc
variable {α β : Type}

/-- Are `a` and `b` associated? -/
def rel (m : Assoc α β) (a : α) (b : β) : Prop := (a, b) ∈ m.pairs

/-- The right-hand identifiers associated with `a`. -/
def rightOf [DecidableEq α] (m : Assoc α β) (a : α) : List β :=
  (m.pairs.filter (fun p => p.1 = a)).map Prod.snd

/-- The left-hand identifiers associated with `b`. -/
def leftOf [DecidableEq β] (m : Assoc α β) (b : β) : List α :=
  (m.pairs.filter (fun p => p.2 = b)).map Prod.fst

theorem mem_rightOf [DecidableEq α] (m : Assoc α β) (a : α) (b : β) : b ∈ m.rightOf a ↔ m.rel a b := by
  simp [rightOf, rel]

theorem mem_leftOf [DecidableEq β] (m : Assoc α β) (a : α) (b : β) : a ∈ m.leftOf b ↔ m.rel a b := by
  simp [leftOf, rel]

/-- Neither side is functional: one left identifier may be associated with two
different right identifiers, and one right identifier with two different left
identifiers. The association is thus a general relation. -/
theorem not_functional (a : α) (b₁ b₂ : β) :
    ∃ m : Assoc α β, m.rel a b₁ ∧ m.rel a b₂ :=
  ⟨⟨[(a, b₁), (a, b₂)]⟩, by simp [rel], by simp [rel]⟩

theorem not_cofunctional (a₁ a₂ : α) (b : β) :
    ∃ m : Assoc α β, m.rel a₁ b ∧ m.rel a₂ b :=
  ⟨⟨[(a₁, b), (a₂, b)]⟩, by simp [rel], by simp [rel]⟩

end Assoc

/-! ## Clause 28.4: S-NSSAI, NSSAI, NSI ID, NSAC SAI -/

/-- Slice/Service Type: 8 bits. -/
abbrev Sst := Fin 256

/-- Standardized SST range `0..127` (values defined in TS 23.501). -/
def Sst.IsStandardized (s : Sst) : Prop := s.val < 128

/-- Operator-specific SST range `128..255`. -/
def Sst.IsOperatorSpecific (s : Sst) : Prop := 128 ≤ s.val

instance (s : Sst) : Decidable s.IsStandardized := inferInstanceAs (Decidable (s.val < 128))
instance (s : Sst) : Decidable s.IsOperatorSpecific := inferInstanceAs (Decidable (128 ≤ s.val))

/-- Every SST is standardized or operator-specific, never both. -/
theorem Sst.standardized_xor (s : Sst) : s.IsStandardized ↔ ¬ s.IsOperatorSpecific := by
  simp [Sst.IsStandardized, Sst.IsOperatorSpecific]

/-- The SST field has both standardized and non-standardized values. -/
@[req "REQ-23003-28.4.2-002"]
theorem Sst.both_kinds :
    (∃ s : Sst, s.IsStandardized) ∧ ∃ s : Sst, ¬ s.IsStandardized :=
  ⟨⟨(0 : Fin 256), by decide⟩, ⟨(128 : Fin 256), by decide⟩⟩

/-- Slice Differentiator: 24 bits. -/
abbrev Sd := Fin (2 ^ 24)

/-- The reserved SD value "no SD value associated with the SST": `FFFFFF`. -/
def Sd.noSd : Sd := ⟨0xFFFFFF, by decide⟩

/-- Single Network Slice Selection Assistance Information: an SST and an
optional SD. -/
structure Snssai where
  sst : Sst
  sd : Option Sd
  deriving DecidableEq, Repr

namespace Snssai

/-- Length in bits: 8 with the SST only, 32 with the SST and the SD. -/
@[req "REQ-23003-28.4.2-001"]
def bitLength (s : Snssai) : Nat := if s.sd.isSome then 32 else 8

theorem bitLength_cases (s : Snssai) : s.bitLength = 8 ∨ s.bitLength = 32 := by
  unfold bitLength; split <;> simp

/-- The SD value of the S-NSSAI, with `FFFFFF` standing for "no SD". -/
def sdValue (s : Snssai) : Sd := s.sd.getD Sd.noSd

/-- Does the S-NSSAI carry a real SD (neither absent nor the reserved value)? -/
def hasSd (s : Snssai) : Prop := s.sdValue ≠ Sd.noSd

/-- Canonical form: the reserved SD value is represented by an absent SD. -/
def normalize (s : Snssai) : Snssai :=
  if s.sdValue = Sd.noSd then ⟨s.sst, none⟩ else ⟨s.sst, some s.sdValue⟩

/-- Two S-NSSAIs are equivalent when they have the same SST and the same SD
value, where an absent SD and `FFFFFF` coincide. -/
def Equiv (a b : Snssai) : Prop := a.sst = b.sst ∧ a.sdValue = b.sdValue

instance (a b : Snssai) : Decidable (a.Equiv b) := inferInstanceAs (Decidable (_ ∧ _))

theorem normalize_equiv (s : Snssai) : s.Equiv s.normalize := by
  unfold normalize Equiv sdValue
  split <;> simp_all

theorem normalize_idem (s : Snssai) : s.normalize.normalize = s.normalize := by
  unfold normalize sdValue
  split <;> split <;> simp_all

theorem equiv_iff_normalize_eq (a b : Snssai) : a.Equiv b ↔ a.normalize = b.normalize := by
  unfold normalize Equiv
  by_cases h : a.sdValue = Sd.noSd <;> by_cases h' : b.sdValue = Sd.noSd <;> simp [h, h'] <;>
    intro _ hh <;> simp_all

/-- Octet encoding: the SST octet, followed by three SD octets when present. -/
def toOctets (s : Snssai) : List (Fin 256) :=
  match s.sd with
  | none => [s.sst]
  | some d => [s.sst, ⟨d.val / 65536, by have := d.isLt; omega⟩,
      ⟨d.val / 256 % 256, by omega⟩, ⟨d.val % 256, by omega⟩]

/-- Reads one octet (SST only) or four octets (SST and SD). -/
def ofOctets? : List (Fin 256) → Option Snssai
  | [t] => some ⟨t, none⟩
  | [t, a, b, c] => some ⟨t, some ⟨a.val * 65536 + b.val * 256 + c.val, by omega⟩⟩
  | _ => none

theorem ofOctets?_toOctets (s : Snssai) : ofOctets? s.toOctets = some s := by
  obtain ⟨t, sd⟩ := s
  cases sd with
  | none => rfl
  | some d =>
    simp only [toOctets, ofOctets?, Option.some.injEq, Snssai.mk.injEq, true_and]
    congr 1
    omega

theorem toOctets_length (s : Snssai) : s.toOctets.length * 8 = s.bitLength := by
  obtain ⟨t, sd⟩ := s
  cases sd <;> simp [toOctets, bitLength]

theorem toOctets_injective : Function.Injective toOctets := by
  intro a b h
  have := ofOctets?_toOctets a
  rw [h, ofOctets?_toOctets] at this
  exact (Option.some.inj this).symm

end Snssai

/-- Which Slice Differentiators a supported-slice entry stands for. -/
inductive SdSelector where
  /-- One SD value. -/
  | single (sd : Sd)
  /-- A range of SD values, both bounds included. -/
  | range (lo hi : Sd)
  /-- The "wildcard" flag: all SD values of the SST. -/
  | wildcard
  deriving DecidableEq, Repr

/-- The SDs included with a common SST value: a list of ranges of SDs, or the wildcard
flag that stands for all SD values. -/
inductive SdSupport where
  | ranges (l : List (Sd × Sd))
  | wildcard

/-- The support an NF instance indicates for several S-NSSAIs with a common SST value and
different SDs. -/
structure SnssaiSupport where
  sst : Sst
  sds : SdSupport

/-- The support is indicated by the common SST value and either a list of ranges of SDs or
the wildcard flag standing for all SD values. -/
@[req "REQ-23003-28.4.3-001"]
theorem SnssaiSupport.ranges_or_wildcard (x : SnssaiSupport) :
    (∃ (sst : Sst) (l : List (Sd × Sd)), x = ⟨sst, .ranges l⟩) ∨
    (∃ sst : Sst, x = ⟨sst, .wildcard⟩) := by
  obtain ⟨sst, sds⟩ := x
  cases sds with
  | ranges l => exact Or.inl ⟨sst, l, rfl⟩
  | wildcard => exact Or.inr ⟨sst, rfl⟩

/-- A common SST value together with a list-free description of SDs: the form
in which an NF instance registers support for several S-NSSAIs. -/
structure SnssaiSet where
  sst : Sst
  sel : SdSelector
  deriving DecidableEq, Repr

namespace SnssaiSet

/-- Does the set stand for the S-NSSAI `n`? An S-NSSAI without SD has the SD
value `FFFFFF`, and a wildcard covers every SD value. -/
def covers (x : SnssaiSet) (n : Snssai) : Bool :=
  x.sst == n.sst &&
    match x.sel with
    | .single sd => n.sdValue == sd
    | .range lo hi => decide (lo.val ≤ n.sdValue.val ∧ n.sdValue.val ≤ hi.val)
    | .wildcard => true

theorem covers_single (sst : Sst) (sd : Sd) (n : Snssai) :
    (SnssaiSet.mk sst (.single sd)).covers n = true ↔ sst = n.sst ∧ n.sdValue = sd := by
  simp [covers]

theorem covers_range (sst : Sst) (lo hi : Sd) (n : Snssai) :
    (SnssaiSet.mk sst (.range lo hi)).covers n = true ↔
      sst = n.sst ∧ lo.val ≤ n.sdValue.val ∧ n.sdValue.val ≤ hi.val := by
  simp [covers]

theorem covers_wildcard (sst : Sst) (n : Snssai) :
    (SnssaiSet.mk sst .wildcard).covers n = true ↔ sst = n.sst := by
  simp [covers]

/-- A single SD is the range with equal bounds. -/
theorem single_eq_range (sst : Sst) (sd : Sd) (n : Snssai) :
    (SnssaiSet.mk sst (.single sd)).covers n = (SnssaiSet.mk sst (.range sd sd)).covers n := by
  rw [Bool.eq_iff_iff, covers_single, covers_range]
  constructor
  · rintro ⟨h1, h2⟩; rw [h2]; exact ⟨h1, Nat.le_refl _, Nat.le_refl _⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, Fin.ext (by omega)⟩

/-- The wildcard covers every range of the same SST. -/
theorem wildcard_covers_of_range {sst : Sst} {lo hi : Sd} {n : Snssai}
    (h : (SnssaiSet.mk sst (.range lo hi)).covers n = true) :
    (SnssaiSet.mk sst .wildcard).covers n = true := by
  rw [covers_range] at h; rw [covers_wildcard]; exact h.1

end SnssaiSet

/-- The supported S-NSSAIs of an NF instance registered as sets (SST with SD
ranges or wildcard), each with a common network slicing policy (for instance
the DNN an AMF assigns). -/
structure SliceSupport (Policy : Type) where
  entries : List (SnssaiSet × Policy)

namespace SliceSupport
variable {Policy : Type}

/-- The policy of the first entry that covers the S-NSSAI. -/
def policyFor (t : SliceSupport Policy) (n : Snssai) : Option Policy :=
  (t.entries.find? (fun e => e.1.covers n)).map Prod.snd

/-- All S-NSSAIs derived from one SD range (or wildcard) entry get the same
policy: the policy of the entry. -/
@[req "REQ-23003-28.4.3-002"]
theorem policyFor_common (x : SnssaiSet) (p : Policy) (rest : List (SnssaiSet × Policy))
    (n : Snssai) (h : x.covers n = true) :
    policyFor ⟨(x, p) :: rest⟩ n = some p := by
  simp [policyFor, List.find?, h]

end SliceSupport

/-- NSSAI: a list of S-NSSAIs. -/
abbrev Nssai := List Snssai

/-- Does the NSSAI contain an S-NSSAI equivalent to `n`? -/
def Nssai.contains (l : Nssai) (n : Snssai) : Bool := l.any (fun m => m.normalize == n.normalize)

/-- Network Slice Instance Identifier: an operator-specific string. -/
structure NsiId where
  val : List Char
  deriving DecidableEq, Repr

/-- NSAC Service Area Identifier: an operator-specific string. -/
structure NsacSai where
  val : List Char
  deriving DecidableEq, Repr

/-- An NSI may be associated with one or more S-NSSAIs, and an S-NSSAI with one
or more NSIs: the association between them is a general relation. -/
@[req "REQ-23003-28.4.4-001"]
abbrev NsiAssociation := Assoc Snssai NsiId

example : ∃ m : NsiAssociation, m.rel ⟨1, none⟩ ⟨"nsi-a".toList⟩ ∧ m.rel ⟨1, none⟩ ⟨"nsi-b".toList⟩ :=
  Assoc.not_functional _ _ _

example : ∃ m : NsiAssociation, m.rel ⟨1, none⟩ ⟨"nsi-a".toList⟩ ∧ m.rel ⟨2, none⟩ ⟨"nsi-a".toList⟩ :=
  Assoc.not_cofunctional _ _ _

/-- Examples of clause 28.4.2: eMBB without SD and with SD. -/
example : (Snssai.mk 1 none).bitLength = 8 := rfl
example : (Snssai.mk 1 (some 0x112233)).bitLength = 32 := rfl
example : Snssai.ofOctets? (Snssai.mk 1 (some 0x112233)).toOctets = some ⟨1, some 0x112233⟩ := by
  decide
example : (Snssai.mk 1 (some Sd.noSd)).Equiv ⟨1, none⟩ := by decide
example : (SnssaiSet.mk 1 (.range 5 10)).covers ⟨1, some 7⟩ = true := by decide
example : (SnssaiSet.mk 1 (.range 5 10)).covers ⟨1, some 11⟩ = false := by decide
example : (SnssaiSet.mk 1 .wildcard).covers ⟨1, none⟩ = true := by decide
example : (200 : Sst).IsOperatorSpecific := by decide
example : (1 : Sst).IsStandardized := by decide

/-! ## Clause 28.6: 5GS Tracking Area Identity -/

/-- 5GS Tracking Area Identity: PLMN-Id (MCC, MNC) and a 3-octet TAC. -/
structure Tai where
  plmn : PlmnId
  tac : Fin (2 ^ 24)
  deriving DecidableEq, Repr

namespace Tai

/-- The reserved TAC values `000000` and `FFFFFE` (used when no valid TAI exists
in the UE). -/
def reservedTacs : List (Fin (2 ^ 24)) := [0, ⟨0xFFFFFE, by decide⟩]

/-- Is the TAC one of the reserved values? -/
def tacReserved (t : Fin (2 ^ 24)) : Bool := reservedTacs.contains t

/-- A TAI is assignable when its TAC is not reserved. -/
def Assignable (t : Tai) : Prop := tacReserved t.tac = false

instance (t : Tai) : Decidable t.Assignable := inferInstanceAs (Decidable (_ = _))

/-- The TAC part, coded using full hexadecimal representation (6 digits). -/
@[req "REQ-23003-28.6-001"]
def tacToChars (t : Fin (2 ^ 24)) : List Char := hexFixed 6 t.val

/-- The TAI as MCC || MNC || TAC (digits, then 6 hexadecimal digits). -/
def toChars (t : Tai) : List Char := plmnToChars t.plmn ++ tacToChars t.tac

/-- Reads a TAI printed by `toChars`. -/
def parse? (cs : List Char) : Option Tai := do
  let (p, r) ← parsePlmnPrefix? 6 cs
  let (n, _) ← takeHex 6 r
  if h : n < 2 ^ 24 then some ⟨p, ⟨n, h⟩⟩ else none

theorem tacToChars_length (t : Fin (2 ^ 24)) : (tacToChars t).length = 6 := by
  simp [tacToChars]

theorem parse?_toChars (t : Tai) : parse? t.toChars = some t := by
  obtain ⟨p, ⟨n, hn⟩⟩ := t
  have h6 : (tacToChars ⟨n, hn⟩).length = 6 := tacToChars_length _
  simp only [parse?, toChars]
  have hp := parsePlmnPrefix?_plmnToChars p (tacToChars ⟨n, hn⟩)
  rw [h6] at hp
  rw [hp]
  have h16 : n < 16 ^ 6 := by simpa using hn
  simp only [tacToChars]
  simp [takeHex_hexFixed' 6 n h16, hn]

theorem toChars_injective : Function.Injective toChars := by
  intro a b h
  have := parse?_toChars a
  rw [h, parse?_toChars] at this
  exact (Option.some.inj this).symm

end Tai

example : String.ofList (Tai.toChars ⟨⟨⟨2, 0, 8⟩, .two 9 3⟩, ⟨0x1a2b3c, by decide⟩⟩) =
    "208931a2b3c" := by decide
example : Tai.parse? "20893001001".toList = some ⟨⟨⟨2, 0, 8⟩, .two 9 3⟩, ⟨0x001001, by decide⟩⟩ := by
  decide
example : ¬ Tai.Assignable ⟨⟨⟨2, 0, 8⟩, .two 9 3⟩, 0⟩ := by decide
example : ¬ Tai.Assignable ⟨⟨⟨2, 0, 8⟩, .two 9 3⟩, ⟨0xFFFFFE, by decide⟩⟩ := by decide

/-! ## Clause 19.6A: NR Cell Global Identity -/

/-- NR Cell Identity: 36 bits, coded in full hexadecimal representation (9
digits). The clause leaves the exact coding of the NCI to each PLMN operator
(it does not define a gNB ID split), so the NCI is kept opaque here. -/
abbrev Nci := Fin (2 ^ 36)

/-- NR Cell Global Identity: the concatenation of PLMN-Id and NCI. -/
structure Ncgi where
  plmn : PlmnId
  nci : Nci
  deriving DecidableEq, Repr

namespace Ncgi

/-- The NCI as 9 hexadecimal digits (36 bits). -/
@[req "REQ-23003-19.6A-002"]
def nciToChars (n : Nci) : List Char := hexFixed 9 n.val

/-- PLMN-Id digits followed by the 9 NCI digits. -/
def toChars (g : Ncgi) : List Char := plmnToChars g.plmn ++ nciToChars g.nci

/-- Reads an NCGI printed by `toChars`. -/
def parse? (cs : List Char) : Option Ncgi := do
  let (p, r) ← parsePlmnPrefix? 9 cs
  let (n, _) ← takeHex 9 r
  if h : n < 2 ^ 36 then some ⟨p, ⟨n, h⟩⟩ else none

theorem parse?_toChars (g : Ncgi) : parse? g.toChars = some g := by
  obtain ⟨p, ⟨n, hn⟩⟩ := g
  have h9 : (nciToChars ⟨n, hn⟩).length = 9 := by simp [nciToChars]
  simp only [parse?, toChars]
  have hp := parsePlmnPrefix?_plmnToChars p (nciToChars ⟨n, hn⟩)
  rw [h9] at hp
  rw [hp]
  have h16 : n < 16 ^ 9 := by simpa using hn
  simp only [nciToChars]
  simp [takeHex_hexFixed' 9 n h16, hn]

/-- The NCGI is globally unique: distinct cells have distinct printed forms. -/
theorem toChars_injective : Function.Injective toChars := by
  intro a b h
  have := parse?_toChars a
  rw [h, parse?_toChars] at this
  exact (Option.some.inj this).symm

/-- The NCI has a fixed length of 36 bits, i.e. 9 hexadecimal digits. -/
theorem nciToChars_length (n : Nci) : (nciToChars n).length = 9 := by simp [nciToChars]

/-- The NCGI is globally unique: `ncgi` gives the NCGI of each NR cell of all
networks, and two cells with the same NCGI are the same cell. -/
def GloballyUnique {Cell : Type} (cells : List Cell) (ncgi : Cell → Ncgi) : Prop :=
  ∀ c ∈ cells, ∀ d ∈ cells, ncgi c = ncgi d → c = d

/-- The NCGI is composed of the PLMN Identifier and the NCI, and it is globally
unique: two NR cells with both in common are the same cell. -/
@[req "REQ-23003-19.6A-001"]
theorem globallyUnique_iff {Cell : Type} (cells : List Cell) (ncgi : Cell → Ncgi) :
    GloballyUnique cells ncgi ↔ ∀ c ∈ cells, ∀ d ∈ cells,
      (ncgi c).plmn = (ncgi d).plmn → (ncgi c).nci = (ncgi d).nci → c = d := by
  refine ⟨fun h c hc d hd hp hn => h c hc d hd ?_, fun h c hc d hd e =>
    h c hc d hd (congrArg Ncgi.plmn e) (congrArg Ncgi.nci e)⟩
  generalize ncgi c = a at hp hn ⊢
  generalize ncgi d = b at hp hn ⊢
  cases a; cases b; simp at hp hn; simp [hp, hn]

end Ncgi

example : String.ofList (Ncgi.toChars ⟨⟨⟨2, 0, 8⟩, .two 9 3⟩, ⟨0x123456789, by decide⟩⟩) =
    "20893123456789" := by decide

/-! ## Clause 28.9: Internal-Group Identifier -/

/-- IMSI-Group Identifier (clause 19.9): a 4-octet Group Service Identifier,
MCC, MNC, and a Local Group Id of up to 10 octets assigned by the operator. -/
structure ImsiGroupId where
  groupService : Fin (2 ^ 32)
  plmn : PlmnId
  localGroup : List (Fin 256)
  localGroup_len : localGroup.length ≤ 10
  deriving DecidableEq

/-- An Internal-Group Identifier is composed in the same way as an IMSI-Group
Identifier. -/
@[req "REQ-23003-28.9-001"]
abbrev InternalGroupId := ImsiGroupId

/-- A 5G subscriber whose IMSI belongs to the IMSI-Group `X` also belongs to
the Internal-Group `X`: the membership relation of the Internal-Groups contains
the one of the IMSI-Groups. `Imsi` is the type of IMSIs (clause 2.2). -/
@[req "REQ-23003-28.9-002"]
def InternalGroupConsistent {Imsi : Type} (imsiGroup : Imsi → ImsiGroupId → Prop)
    (internalGroup : Imsi → InternalGroupId → Prop) : Prop :=
  ∀ i x, imsiGroup i x → internalGroup i x

theorem internalGroupConsistent_self {Imsi : Type} (m : Imsi → ImsiGroupId → Prop) :
    InternalGroupConsistent m m := fun _ _ h => h

/-! ## Clause 28.10: Presence Reporting Area Identifier -/

/-- PRA ID: an integer of at most 24 bits (`0 .. 16 777 215`). -/
abbrev PraId := Fin (2 ^ 24)

/-- The two kinds of Presence Reporting Area. -/
inductive PraKind where
  | ueDedicated
  | cnPredefined
  deriving DecidableEq, Repr

/-- The kind of PRA a PRA ID may identify: `0 .. 8 388 607` for UE-dedicated
PRAs and `8 388 608 .. 16 777 215` for Core Network predefined PRAs. -/
def PraId.kind (p : PraId) : PraKind :=
  if p.val < 8388608 then .ueDedicated else .cnPredefined

/-- Every PRA ID identifies exactly one kind of PRA: the ranges partition the
24-bit space. -/
theorem PraId.kind_unique (p : PraId) (k : PraKind) :
    PraId.kind p = k ↔ (k = .ueDedicated ∧ p.val < 8388608) ∨ (k = .cnPredefined ∧ 8388608 ≤ p.val) := by
  unfold kind; cases k <;> split <;> simp <;> omega

/-- A PRA configuration: Core Network predefined PRAs (pre-configured in the
AMF) and UE-dedicated PRAs (in the subscriber profile of each UE). `Area` is a
short list of TAs, NG-RAN nodes or cells. -/
structure PraConfig (Ue Area : Type) where
  cn : PraId → Option Area
  ue : Ue → PraId → Option Area

/-- PRA IDs of Core Network predefined PRAs are never used for UE-dedicated
PRAs. -/
@[req "REQ-23003-28.10-001"]
def PraConfig.NoMixing {Ue Area : Type} (c : PraConfig Ue Area) : Prop :=
  ∀ (u : Ue) (p : PraId), (c.cn p).isSome → c.ue u p = none

/-- A configuration respects the numbering ranges: Core Network predefined PRAs
use IDs of the upper range and UE-dedicated PRAs of the lower range. -/
def PraConfig.RangesRespected {Ue Area : Type} (c : PraConfig Ue Area) : Prop :=
  (∀ p, (c.cn p).isSome → PraId.kind p = .cnPredefined) ∧
  (∀ u p, (c.ue u p).isSome → PraId.kind p = .ueDedicated)

/-- Respecting the ranges keeps the two kinds of PRA IDs apart. -/
theorem PraConfig.noMixing_of_ranges {Ue Area : Type} (c : PraConfig Ue Area)
    (h : c.RangesRespected) : c.NoMixing := by
  intro u p hp
  by_cases hu : (c.ue u p).isSome
  · have h1 := h.1 p hp
    have h2 := h.2 u p hu
    rw [h1] at h2; cases h2
  · simpa using hu

/-- The same PRA ID may identify different UE-dedicated PRAs of different UEs
(PRA IDs may overlap between UEs): such a configuration exists and respects
the ranges. -/
@[req "REQ-23003-28.10-002"]
theorem PraConfig.overlap_possible {Ue Area : Type} (u₁ u₂ : Ue) (hu : u₁ ≠ u₂)
    (a₁ a₂ : Area) (p : PraId) (hp : PraId.kind p = .ueDedicated) :
    ∃ c : PraConfig Ue Area, c.RangesRespected ∧ c.ue u₁ p = some a₁ ∧ c.ue u₂ p = some a₂ := by
  classical
  refine ⟨⟨fun _ => none, fun u q => if q = p then (if u = u₁ then some a₁ else some a₂) else none⟩,
    ⟨by simp, ?_⟩, by simp, by simp [hu.symm]⟩
  intro u q hq
  by_cases hqp : q = p
  · subst hqp; exact hp
  · simp [hqp] at hq

example : PraId.kind ⟨8388607, by decide⟩ = .ueDedicated := by decide
example : PraId.kind ⟨8388608, by decide⟩ = .cnPredefined := by decide
example : PraId.kind ⟨16777215, by decide⟩ = .cnPredefined := by decide

/-! ## Clause 28.11: CAG-Identifier -/

/-- CAG-Identifier: a fixed length 32 bit value. -/
@[req "REQ-23003-28.11-001"]
structure CagId where
  val : Fin (2 ^ 32)
  deriving DecidableEq, Repr

namespace CagId

/-- 8 hexadecimal digits. -/
def toChars (c : CagId) : List Char := hexFixed 8 c.val.val

def parse? (cs : List Char) : Option CagId :=
  match parseHexFixed 8 cs with
  | some n => if h : n < 2 ^ 32 then some ⟨⟨n, h⟩⟩ else none
  | none => none

theorem parse?_toChars (c : CagId) : parse? c.toChars = some c := by
  obtain ⟨⟨n, hn⟩⟩ := c
  have h16 : n < 16 ^ 8 := by simpa using hn
  simp [parse?, toChars, parseHexFixed_hexFixed 8 n h16, hn]

end CagId

/-! ## Clause 28.14: Data Network Access Identifier -/

/-- DNAI: an operator-specific string (the format is not standardized). -/
structure Dnai where
  val : List Char
  deriving DecidableEq, Repr

/-- A Data Network Name (operator string). -/
structure DnName where
  val : List Char
  deriving DecidableEq, Repr

/-- Which DNAIs give access to which DNs: a general relation. -/
abbrev DnaiAssociation := Assoc DnName Dnai

/-- The same DN may be referred to by multiple DNAIs: some association does. -/
@[req "REQ-23003-28.14-001"]
theorem DnaiAssociation.dn_with_several_dnais : ∃ m : DnaiAssociation, m.rel ⟨"internet".toList⟩ ⟨"edge-1".toList⟩ ∧
    m.rel ⟨"internet".toList⟩ ⟨"edge-2".toList⟩ :=
  Assoc.not_functional _ _ _

/-! ## Clauses 28.12 and 28.13: NF Set and NF Service Set identifiers -/

theorem hexDigit_toChar_alnum : ∀ d : HexDigit, d.toChar.isAlphanum = true := by decide

theorem hexDigit_toChar_not_upper : ∀ d : HexDigit, d.toChar.isUpper = false := by decide

theorem hexDigit_toChar_ne_dot : ∀ d : HexDigit, d.toChar ≠ '.' := by decide

theorem mem_hexFixed (w n : Nat) {c : Char} (h : c ∈ hexFixed w n) :
    c.isAlphanum = true ∧ c.isUpper = false ∧ c ≠ '.' := by
  simp only [hexFixed, hexToChars, List.mem_map] at h
  obtain ⟨d, _, rfl⟩ := h
  exact ⟨hexDigit_toChar_alnum d, hexDigit_toChar_not_upper d, hexDigit_toChar_ne_dot d⟩

/-- The characters allowed in a Set ID: letters, digits and hyphens, ending with
a letter or a digit (and at least one character). -/
def isSetIdChars (l : List Char) : Bool :=
  !l.isEmpty && l.all (fun c => c.isAlphanum || c == '-') && (l.getLast?.map Char.isAlphanum).getD false

/-- A Set ID chosen by the operator: alphabetic characters, digits and/or
hyphens, ending with an alphabetic character or a digit. -/
structure SetId where
  val : List Char
  valid : isSetIdChars val = true
  deriving DecidableEq

namespace SetId

/-- The case of alphabetic characters is not significant. -/
def Equiv (a b : SetId) : Prop := a.val.map Char.toLower = b.val.map Char.toLower

theorem Equiv.refl (a : SetId) : a.Equiv a := rfl
theorem Equiv.symm {a b : SetId} (h : a.Equiv b) : b.Equiv a := Eq.symm h
theorem Equiv.trans {a b c : SetId} (h : a.Equiv b) (h' : b.Equiv c) : a.Equiv c := Eq.trans h h'

theorem ne_dot (s : SetId) : ∀ c ∈ s.val, c ≠ '.' := by
  have h := s.valid
  simp only [isSetIdChars, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  intro c hc hdot
  subst hdot
  have := h.1.2 '.' hc
  revert this; decide

end SetId

/-- The characters allowed in an NF type: the value of Table 6.1.6.3.3-1 of
TS 29.510 in lower case (lower-case letters, digits and the underscore). -/
def isNfTypeChars (l : List Char) : Bool :=
  !l.isEmpty && l.all (fun c => (c.isAlphanum && !c.isUpper) || c == '_')

/-- An NF type in its lower-case form. -/
structure NfType where
  val : List Char
  valid : isNfTypeChars val = true
  deriving DecidableEq

namespace NfType

/-- Builds the NF type from the NF type value of TS 29.510 (e.g. `SMF`): the
characters are put in lower case. -/
def ofValue? (s : List Char) : Option NfType :=
  if h : isNfTypeChars (s.map Char.toLower) then some ⟨s.map Char.toLower, h⟩ else none

theorem ne_dot (t : NfType) : ∀ c ∈ t.val, c ≠ '.' := by
  have h := t.valid
  simp only [isNfTypeChars, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  intro c hc hdot
  subst hdot
  have := h.2 '.' hc
  revert this; decide

end NfType

/-- The `nid<NID>.` part of a SNPN name. -/
def nidPart : Option Nid → List Char
  | none => []
  | some n => "nid".toList ++ n.toChars ++ ['.']

theorem Nid.toChars_length' (n : Nid) : n.toChars.length = 11 := by
  simp [Nid.toChars]

/-- Reads the optional `nid<NID>.` part. -/
def parseNidPart (cs : List Char) : Option (Option Nid × List Char) :=
  match stripPrefix? "nid".toList cs with
  | some r => do
    let n ← Nid.parse? (r.take 11)
    let r' ← stripPrefix? ".".toList (r.drop 11)
    some (some n, r')
  | none => some (none, cs)

theorem parseNidPart_nidPart (o : Option Nid) (p : PlmnId) :
    parseNidPart (nidPart o ++ p.labels) = some (o, p.labels) := by
  cases o with
  | none =>
    simp [nidPart, parseNidPart, stripPrefix?, PlmnId.labels, List.isPrefixOf]
  | some n =>
    have hl := Nid.toChars_length' n
    have e : nidPart (some n) ++ p.labels = "nid".toList ++ (n.toChars ++ ('.' :: p.labels)) := by
      simp [nidPart]
    rw [e]
    simp only [parseNidPart, stripPrefix?_append]
    rw [List.take_left' hl, Nid.parse?_toChars, List.drop_left' hl]
    simp

/-- The Set ID of an AMF set is `<AMF Set ID>-region<AMF Region ID>` (clause
28.12, from Release 17; the AMF Set ID has 10 bits, the AMF Region ID 8 bits,
both in hexadecimal as in TS 29.571). -/
@[req "REQ-23003-28.12-010"]
def amfSetIdChars (region : Fin 256) (set : Fin 1024) : List Char :=
  hexFixed 3 set.val ++ "-region".toList ++ hexFixed 2 region.val

/-- The former encoding `<AMF Set ID>.region<AMF Region ID>` of earlier
versions of the specification. -/
def amfSetIdLegacyChars (region : Fin 256) (set : Fin 1024) : List Char :=
  hexFixed 3 set.val ++ ".region".toList ++ hexFixed 2 region.val

theorem amfSetIdChars_valid (region : Fin 256) (set : Fin 1024) :
    isSetIdChars (amfSetIdChars region set) = true := by
  have hne : hexFixed 2 region.val ≠ [] := by
    intro h; have := hexFixed_length 2 region.val; rw [h] at this; simp at this
  have hlast : (hexFixed 2 region.val).getLast? ≠ none := by
    simpa using hne
  unfold isSetIdChars amfSetIdChars
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp
  · simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.mem_append]
    intro c hc
    rcases hc with (hc | hc) | hc
    · exact Or.inl (mem_hexFixed _ _ hc).1
    · simp only [show "-region".toList = ['-','r','e','g','i','o','n'] from rfl] at hc
      simp at hc
      rcases hc with h | h | h | h | h | h | h <;> subst h <;> decide
    · exact Or.inl (mem_hexFixed _ _ hc).1
  · rw [List.getLast?_append, List.getLast?_append]
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hlast
    simp only [hc]
    simp only [Option.some_or, Option.map_some, Option.getD_some]
    exact (mem_hexFixed _ _ (List.mem_of_getLast? hc)).1

/-- The Set ID of an AMF set. -/
def amfSetId (region : Fin 256) (set : Fin 1024) : SetId :=
  ⟨amfSetIdChars region set, amfSetIdChars_valid region set⟩

/-- Reads the Set ID of an AMF set in the current encoding. -/
def parseAmfSetIdChars? (cs : List Char) : Option (Fin 256 × Fin 1024) := do
  let (s, r) ← takeHex 3 cs
  let r ← stripPrefix? "-region".toList r
  let (g, r) ← takeHex 2 r
  if h : g < 256 ∧ s < 1024 ∧ r = [] then some (⟨g, h.1⟩, ⟨s, h.2.1⟩) else none

/-- Reads the Set ID of an AMF set in the former encoding. -/
def parseAmfSetIdLegacy? (cs : List Char) : Option (Fin 256 × Fin 1024) := do
  let (s, r) ← takeHex 3 cs
  let r ← stripPrefix? ".region".toList r
  let (g, r) ← takeHex 2 r
  if h : g < 256 ∧ s < 1024 ∧ r = [] then some (⟨g, h.1⟩, ⟨s, h.2.1⟩) else none

theorem parseAmfSetIdChars?_amfSetIdChars (region : Fin 256) (set : Fin 1024) :
    parseAmfSetIdChars? (amfSetIdChars region set) = some (region, set) := by
  obtain ⟨g, hg⟩ := region
  obtain ⟨s, hs⟩ := set
  have hs' : s < 16 ^ 3 := by omega
  have hg' : g < 16 ^ 2 := by omega
  have e : amfSetIdChars ⟨g, hg⟩ ⟨s, hs⟩ =
      hexFixed 3 s ++ ("-region".toList ++ hexFixed 2 g) := by simp [amfSetIdChars]
  rw [e]
  simp [parseAmfSetIdChars?, takeHex_hexFixed 3 s hs',
    takeHex_hexFixed' 2 g hg', hg, hs]

theorem parseAmfSetIdLegacy?_legacy (region : Fin 256) (set : Fin 1024) :
    parseAmfSetIdLegacy? (amfSetIdLegacyChars region set) = some (region, set) := by
  obtain ⟨g, hg⟩ := region
  obtain ⟨s, hs⟩ := set
  have hs' : s < 16 ^ 3 := by omega
  have hg' : g < 16 ^ 2 := by omega
  have e : amfSetIdLegacyChars ⟨g, hg⟩ ⟨s, hs⟩ =
      hexFixed 3 s ++ (".region".toList ++ hexFixed 2 g) := by simp [amfSetIdLegacyChars]
  rw [e]
  simp [parseAmfSetIdLegacy?, takeHex_hexFixed 3 s hs',
    takeHex_hexFixed' 2 g hg', hg, hs]

/-- AMF peers receiving a Set ID in either encoding interpret it the same way:
the AMF Region ID and the AMF Set ID it denotes. -/
@[req "REQ-23003-28.12-011" "REQ-23003-28.12-012"]
def interpretAmfSetId? (cs : List Char) : Option (Fin 256 × Fin 1024) :=
  match parseAmfSetIdChars? cs with
  | some r => some r
  | none => parseAmfSetIdLegacy? cs

/-- A former encoding is interpreted as the current encoding of the same
AMF set: both read as its AMF Region ID and AMF Set ID. -/
@[req "REQ-23003-28.12-012"]
theorem interpret_legacy_eq_current (region : Fin 256) (set : Fin 1024) :
    interpretAmfSetId? (amfSetIdLegacyChars region set) = some (region, set) ∧
      interpretAmfSetId? (amfSetIdChars region set) = some (region, set) := by
  have h1 : parseAmfSetIdChars? (amfSetIdLegacyChars region set) = none := by
    obtain ⟨g, hg⟩ := region
    obtain ⟨s, hs⟩ := set
    have hs' : s < 16 ^ 3 := by omega
    have e : amfSetIdLegacyChars ⟨g, hg⟩ ⟨s, hs⟩ =
        hexFixed 3 s ++ (".region".toList ++ hexFixed 2 g) := by simp [amfSetIdLegacyChars]
    rw [e]
    simp [parseAmfSetIdChars?, takeHex_hexFixed 3 s hs', stripPrefix?]
  simp [interpretAmfSetId?, h1, parseAmfSetIdLegacy?_legacy, parseAmfSetIdChars?_amfSetIdChars]

/-- The NRF query parameters (`amf-region-id`, `amf-set-id`) used to discover
the AMF profiles of an AMF set. -/
def amfDiscoveryParams (region : Fin 256) (set : Fin 1024) : List (List Char × List Char) :=
  [("amf-region-id".toList, hexFixed 2 region.val), ("amf-set-id".toList, hexFixed 3 set.val)]

/-- On receiving a binding header with the former encoding of the AMF Set ID,
an AMF peer discovers the AMF set with the `amf-region-id` and `amf-set-id`
query parameters. -/
def discoveryFromFormerBinding? (cs : List Char) : Option (List (List Char × List Char)) :=
  (parseAmfSetIdLegacy? cs).map (fun p => amfDiscoveryParams p.1 p.2)

theorem discoveryFromFormerBinding?_legacy (region : Fin 256) (set : Fin 1024) :
    discoveryFromFormerBinding? (amfSetIdLegacyChars region set) =
      some (amfDiscoveryParams region set) := by
  simp [discoveryFromFormerBinding?, parseAmfSetIdLegacy?_legacy]

/-! ### The identifiers -/

/-- NF Set Identifier: built from the MCC, MNC, NID (for an SNPN), NF type and
Set ID. -/
@[req "REQ-23003-28.12-001"]
structure NfSetId where
  plmn : PlmnId
  nid : Option Nid
  nfType : NfType
  setId : SetId
  deriving DecidableEq

namespace NfSetId

/-- `set<SetId>.<nftype>set.5gc.mnc<MNC>.mcc<MCC>` for a PLMN, or
`set<SetId>.<nftype>set.5gc.nid<NID>.mnc<MNC>.mcc<MCC>` for an SNPN. -/
@[req "REQ-23003-28.12-003"]
def toChars (x : NfSetId) : List Char :=
  "set".toList ++ x.setId.val ++ '.' :: (x.nfType.val ++ "set".toList) ++
    '.' :: ("5gc.".toList ++ (nidPart x.nid ++ x.plmn.labels))

/-- Reads an NF Set Identifier (the MNC length is given, see
`PlmnId.parseLabels?`). -/
def parse? (isTwoDigit : Bool) (cs : List Char) : Option NfSetId := do
  let (seg1, r) ← splitDot? cs
  let sid ← stripPrefix? "set".toList seg1
  let (seg2, r) ← splitDot? r
  let nft ← stripSuffix? "set".toList seg2
  let r ← stripPrefix? "5gc.".toList r
  let (nid, r) ← parseNidPart r
  let plmn ← PlmnId.parseLabels? isTwoDigit r
  if h : isSetIdChars sid = true ∧ isNfTypeChars nft = true then
    some ⟨plmn, nid, ⟨nft, h.2⟩, ⟨sid, h.1⟩⟩
  else none

theorem parse?_toChars (x : NfSetId) :
    parse? (decide (x.plmn.mnc.length = 2)) x.toChars = some x := by
  obtain ⟨plmn, nid, nft, sid⟩ := x
  have e : toChars ⟨plmn, nid, nft, sid⟩ =
      ("set".toList ++ sid.val) ++ '.' :: ((nft.val ++ "set".toList) ++
        '.' :: ("5gc.".toList ++ (nidPart nid ++ plmn.labels))) := by
    simp [toChars]
  rw [e]
  simp only [parse?]
  rw [splitDot?_append _ _ (by
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with hc | hc
    · simp [show "set".toList = ['s','e','t'] from rfl] at hc
      rcases hc with h | h | h <;> subst h <;> decide
    · exact sid.ne_dot c hc)]
  simp only [Option.bind_eq_bind, Option.bind_some, stripPrefix?_append]
  rw [splitDot?_append _ _ (by
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with hc | hc
    · exact nft.ne_dot c hc
    · simp [show "set".toList = ['s','e','t'] from rfl] at hc
      rcases hc with h | h | h <;> subst h <;> decide)]
  simp only [Option.bind_some, stripSuffix?_append, stripPrefix?_append,
    parseNidPart_nidPart, PlmnId.parseLabels?_labels]
  simp [sid.valid, nft.valid]

theorem toChars_injective_of_mnc {x y : NfSetId} (hl : x.plmn.mnc.length = y.plmn.mnc.length)
    (h : x.toChars = y.toChars) : x = y := by
  have hx := parse?_toChars x
  have hy := parse?_toChars y
  rw [h, hl] at hx
  exact Option.some.inj (hx.symm.trans hy)

/-- NF Instances of an NF Set are equivalent: they share the MCC, MNC, NID, NF
type and NF Set ID (the case of the Set ID is not significant). -/
def Equiv (a b : NfSetId) : Prop :=
  a.plmn = b.plmn ∧ a.nid = b.nid ∧ a.nfType = b.nfType ∧ a.setId.Equiv b.setId

end NfSetId

/-- The MCC and the MNC of the PLMN part are coded with three digits each. -/
theorem plmn_label_digits (p : PlmnId) :
    p.mcc.toChars.length = 3 ∧ p.mnc.toChars3.length = 3 := by
  refine ⟨?_, ?_⟩
  · simp [Mcc.toChars, Mcc.digits, digitsToChars_length]
  · simp [Mnc.toChars3, digitsToChars_length, Mnc.length_padded]

/-- With only two significant digits in the MNC, one `0` digit is inserted at
the left side. -/
theorem mnc_two_digit_padded (a b : Digit) :
    (Mnc.two a b).toChars3 = Digit.toChar 0 :: digitsToChars [a, b] := by
  simp [Mnc.toChars3, Mnc.padded, digitsToChars]

/-- The NID of an SNPN name is 11 hexadecimal digits (clause 12.7). -/
theorem nid_chars_hex (n : Nid) :
    n.toChars.length = 11 ∧ ∀ c ∈ n.toChars, c.isAlphanum = true := by
  refine ⟨Nid.toChars_length' n, ?_⟩
  intro c hc
  simp only [Nid.toChars, List.mem_append] at hc
  rcases hc with hc | hc <;> exact (mem_hexFixed _ _ hc).1

/-! ### UUID and the NF service set identifier -/

/-- A Universally Unique Identifier in its five fields. -/
structure Uuid where
  timeLow : Fin (2 ^ 32)
  timeMid : Fin (2 ^ 16)
  timeHiAndVersion : Fin (2 ^ 16)
  clockSeq : Fin (2 ^ 16)
  node : Fin (2 ^ 48)
  deriving DecidableEq, Repr

namespace Uuid

/-- The canonical text `8-4-4-4-12` in lower-case hexadecimal. -/
def toChars (u : Uuid) : List Char :=
  hexFixed 8 u.timeLow.val ++ '-' :: (hexFixed 4 u.timeMid.val ++ '-' ::
    (hexFixed 4 u.timeHiAndVersion.val ++ '-' :: (hexFixed 4 u.clockSeq.val ++ '-' ::
      hexFixed 12 u.node.val)))

/-- Reads the canonical text of a UUID. -/
def parse? (cs : List Char) : Option Uuid := do
  let (a, r) ← takeHex 8 cs
  let r ← stripPrefix? "-".toList r
  let (b, r) ← takeHex 4 r
  let r ← stripPrefix? "-".toList r
  let (c, r) ← takeHex 4 r
  let r ← stripPrefix? "-".toList r
  let (d, r) ← takeHex 4 r
  let r ← stripPrefix? "-".toList r
  let (e, r) ← takeHex 12 r
  if h : a < 2 ^ 32 ∧ b < 2 ^ 16 ∧ c < 2 ^ 16 ∧ d < 2 ^ 16 ∧ e < 2 ^ 48 ∧ r = [] then
    some ⟨⟨a, h.1⟩, ⟨b, h.2.1⟩, ⟨c, h.2.2.1⟩, ⟨d, h.2.2.2.1⟩, ⟨e, h.2.2.2.2.1⟩⟩
  else none

theorem parse?_toChars (u : Uuid) : parse? u.toChars = some u := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩⟩ := u
  have ha' : a < 16 ^ 8 := by simpa using ha
  have hb' : b < 16 ^ 4 := by simpa using hb
  have hc' : c < 16 ^ 4 := by simpa using hc
  have hd' : d < 16 ^ 4 := by simpa using hd
  have he' : e < 16 ^ 12 := by simpa using he
  simp [parse?, toChars, takeHex_hexFixed _ _ ha', takeHex_hexFixed _ _ hb',
    takeHex_hexFixed _ _ hc', takeHex_hexFixed _ _ hd', takeHex_hexFixed' _ _ he',
    ha, hb, hc, hd, he]

theorem ne_dot (u : Uuid) : ∀ c ∈ u.toChars, c ≠ '.' := by
  intro c hc
  simp only [toChars, List.mem_append, List.mem_cons] at hc
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc
  · exact (mem_hexFixed _ _ hc).2.2
  · subst hc; decide
  · exact (mem_hexFixed _ _ hc).2.2
  · subst hc; decide
  · exact (mem_hexFixed _ _ hc).2.2
  · subst hc; decide
  · exact (mem_hexFixed _ _ hc).2.2
  · subst hc; decide
  · exact (mem_hexFixed _ _ hc).2.2

/-- A version 4 UUID (RFC 9562): the version field is 4 and the variant bits
are `10`. -/
def IsV4 (u : Uuid) : Prop :=
  u.timeHiAndVersion.val / 4096 = 4 ∧ u.clockSeq.val / 16384 = 2

instance (u : Uuid) : Decidable u.IsV4 := inferInstanceAs (Decidable (_ ∧ _))

end Uuid

/-- The characters allowed in a service name: lower-case letters, digits and
hyphens. -/
def isServiceNameChars (l : List Char) : Bool :=
  !l.isEmpty && l.all (fun c => (c.isAlphanum && !c.isUpper) || c == '-')

/-- The name of an NF service (TS 29.510). -/
structure ServiceName where
  val : List Char
  valid : isServiceNameChars val = true
  deriving DecidableEq

theorem ServiceName.ne_dot (s : ServiceName) : ∀ c ∈ s.val, c ≠ '.' := by
  have h := s.valid
  simp only [isServiceNameChars, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  intro c hc hdot
  subst hdot
  have := h.2 '.' hc
  revert this; decide

/-- NF Service Set Identifier: built from the MCC, MNC, NID (for an SNPN), NF
instance identifier, service name and Set ID. -/
@[req "REQ-23003-28.13-001" "REQ-23003-28.13-008" "REQ-23003-28.13-009"]
structure NfServiceSetId where
  plmn : PlmnId
  nid : Option Nid
  nfInstance : Uuid
  serviceName : ServiceName
  setId : SetId
  deriving DecidableEq

namespace NfServiceSetId

/-- `set<SetId>.sn<ServiceName>.nfi<NFInstanceID>.5gc.mnc<MNC>.mcc<MCC>` for a
PLMN, with `nid<NID>.` before the MNC for an SNPN. -/
@[req "REQ-23003-28.13-003"]
def toChars (x : NfServiceSetId) : List Char :=
  "set".toList ++ x.setId.val ++ '.' :: ("sn".toList ++ x.serviceName.val) ++
    '.' :: ("nfi".toList ++ x.nfInstance.toChars) ++
    '.' :: ("5gc.".toList ++ (nidPart x.nid ++ x.plmn.labels))

/-- Reads an NF Service Set Identifier. -/
def parse? (isTwoDigit : Bool) (cs : List Char) : Option NfServiceSetId := do
  let (seg1, r) ← splitDot? cs
  let sid ← stripPrefix? "set".toList seg1
  let (seg2, r) ← splitDot? r
  let sn ← stripPrefix? "sn".toList seg2
  let (seg3, r) ← splitDot? r
  let ni ← stripPrefix? "nfi".toList seg3
  let u ← Uuid.parse? ni
  let r ← stripPrefix? "5gc.".toList r
  let (nid, r) ← parseNidPart r
  let plmn ← PlmnId.parseLabels? isTwoDigit r
  if h : isSetIdChars sid = true ∧ isServiceNameChars sn = true then
    some ⟨plmn, nid, u, ⟨sn, h.2⟩, ⟨sid, h.1⟩⟩
  else none

theorem parse?_toChars (x : NfServiceSetId) :
    parse? (decide (x.plmn.mnc.length = 2)) x.toChars = some x := by
  obtain ⟨plmn, nid, u, sn, sid⟩ := x
  have e : toChars ⟨plmn, nid, u, sn, sid⟩ =
      ("set".toList ++ sid.val) ++ '.' :: (("sn".toList ++ sn.val) ++
        '.' :: (("nfi".toList ++ u.toChars) ++
          '.' :: ("5gc.".toList ++ (nidPart nid ++ plmn.labels)))) := by
    simp [toChars]
  rw [e]
  simp only [parse?]
  rw [splitDot?_append _ _ (by
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with hc | hc
    · simp [show "set".toList = ['s','e','t'] from rfl] at hc
      rcases hc with h | h | h <;> subst h <;> decide
    · exact sid.ne_dot c hc)]
  simp only [Option.bind_eq_bind, Option.bind_some, stripPrefix?_append]
  rw [splitDot?_append _ _ (by
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with hc | hc
    · simp [show "sn".toList = ['s','n'] from rfl] at hc
      rcases hc with h | h <;> subst h <;> decide
    · exact sn.ne_dot c hc)]
  simp only [Option.bind_some, stripPrefix?_append]
  rw [splitDot?_append _ _ (by
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with hc | hc
    · simp [show "nfi".toList = ['n','f','i'] from rfl] at hc
      rcases hc with h | h | h <;> subst h <;> decide
    · exact u.ne_dot c hc)]
  simp only [Option.bind_some, stripPrefix?_append, Uuid.parse?_toChars,
    parseNidPart_nidPart, PlmnId.parseLabels?_labels]
  simp [sid.valid, sn.valid]

/-- NF Service Sets of different NF Instances are equivalent when they share
the MCC, MNC, NID, service name and Set ID (the NF instance is not compared). -/
def Equiv (a b : NfServiceSetId) : Prop :=
  a.plmn = b.plmn ∧ a.nid = b.nid ∧ a.serviceName = b.serviceName ∧ a.setId.Equiv b.setId

end NfServiceSetId

/-! ### Examples of clauses 28.12 and 28.13 -/

private def exSetXyz : SetId := ⟨"xyz".toList, by decide⟩
private def exPlmn : PlmnId := ⟨⟨3, 4, 5⟩, .three 0 1 2⟩
private def exNid : Nid := Nid.ofPen ⟨32473, by decide⟩ ⟨0xd5, by decide⟩

example : String.ofList (NfSetId.toChars ⟨exPlmn, none, ⟨"smf".toList, by decide⟩, exSetXyz⟩) =
    "setxyz.smfset.5gc.mnc012.mcc345" := by decide

example : String.ofList (NfSetId.toChars
    ⟨exPlmn, none, ⟨"pcf".toList, by decide⟩, ⟨"12".toList, by decide⟩⟩) =
    "set12.pcfset.5gc.mnc012.mcc345" := by decide

example : String.ofList (NfSetId.toChars
    ⟨exPlmn, none, ⟨"amf".toList, by decide⟩, amfSetId ⟨0x48, by decide⟩ ⟨1, by decide⟩⟩) =
    "set001-region48.amfset.5gc.mnc012.mcc345" := by decide

example : String.ofList (NfSetId.toChars ⟨exPlmn, some exNid, ⟨"smf".toList, by decide⟩, exSetXyz⟩) =
    "setxyz.smfset.5gc.nid000007ed9d5.mnc012.mcc345" := by decide

example : NfSetId.parse? false "setxyz.smfset.5gc.mnc012.mcc345".toList =
    some ⟨exPlmn, none, ⟨"smf".toList, by decide⟩, exSetXyz⟩ := by decide

private def exUuid : Uuid :=
  ⟨⟨0x54804518, by decide⟩, ⟨0x4191, by decide⟩, ⟨0x46b3, by decide⟩, ⟨0x955c, by decide⟩,
    ⟨0xac631f953ed8, by decide⟩⟩

example : String.ofList exUuid.toChars = "54804518-4191-46b3-955c-ac631f953ed8" := by decide

example : exUuid.IsV4 := by decide

example : String.ofList (NfServiceSetId.toChars
    ⟨exPlmn, none, exUuid, ⟨"nsmf-pdusession".toList, by decide⟩, exSetXyz⟩) =
    "setxyz.snnsmf-pdusession.nfi54804518-4191-46b3-955c-ac631f953ed8.5gc.mnc012.mcc345" := by
  decide

example : String.ofList (NfServiceSetId.toChars
    ⟨exPlmn, some exNid, exUuid, ⟨"nsmf-pdusession".toList, by decide⟩, exSetXyz⟩) =
    "setxyz.snnsmf-pdusession.nfi54804518-4191-46b3-955c-ac631f953ed8.5gc.nid000007ed9d5.mnc012.mcc345" := by
  decide

example : amfSetIdLegacyChars ⟨0x48, by decide⟩ ⟨1, by decide⟩ = "001.region48".toList := by decide

example : interpretAmfSetId? "001.region48".toList = some (⟨0x48, by decide⟩, ⟨1, by decide⟩) := by
  decide

example : NfType.ofValue? "SMF".toList = some ⟨"smf".toList, by decide⟩ := by decide

/-! ### Executable tests -/

#guard (NfSetId.parse? false "setxyz.smfset.5gc.mnc012.mcc345".toList).map
  (fun x => String.ofList x.toChars) == some "setxyz.smfset.5gc.mnc012.mcc345"
#guard (NfSetId.parse? false "setxyz.smfset.5gc.nid000007ed9d5.mnc012.mcc345".toList).isSome
#guard (NfSetId.parse? false "setxyz.smfset.5gc.mnc012".toList).isNone
#guard (NfServiceSetId.parse? false
  "set2.snnpcf-smpolicycontrol.nfi54804518-4191-46b3-955c-ac631f953ed8.5gc.mnc012.mcc345".toList).isSome
#guard (Tai.parse? "208931a2b3c".toList).isSome
#guard (Tai.parse? "208931a2b3".toList).isNone
#guard (Ncgi.parse? "20893123456789".toList).isSome
#guard (Snssai.ofOctets? [1, 0x11, 0x22, 0x33]).map Snssai.toOctets == some [1, 0x11, 0x22, 0x33]
#guard (Snssai.ofOctets? [1, 2]).isNone

/-! ## Written-out ranges and NF Set ID forms (clauses 28.10 and 28.12) -/

/-- A PRA ID is an integer of `0 .. 16 777 215`: `0 .. 8 388 607` for UE-dedicated PRAs and
`8 388 608 .. 16 777 215` for Core Network predefined PRAs. -/
@[req "REQ-23003-28.10-003"]
theorem PraId.kind_ranges (p : PraId) :
    p.val ≤ 16777215 ∧ (PraId.kind p = .ueDedicated ↔ p.val ≤ 8388607) ∧
    (PraId.kind p = .cnPredefined ↔ 8388608 ≤ p.val ∧ p.val ≤ 16777215) := by
  have h : p.val < 16777216 := p.isLt
  refine ⟨by omega, ?_, ?_⟩ <;> unfold PraId.kind <;> split <;> simp <;> omega

/-- A NF Set ID is `set<Set ID>.<nftype>set.5gc.mnc<MNC>.mcc<MCC>` in a PLMN and
`set<Set ID>.<nftype>set.5gc.nid<NID>.mnc<MNC>.mcc<MCC>` in an SNPN. -/
@[req "REQ-23003-28.12-002"]
theorem NfSetId.toChars_form (x : NfSetId) :
    (x.nid = none → x.toChars = "set".toList ++ x.setId.val ++ ".".toList ++ x.nfType.val ++
      "set.5gc.".toList ++ x.plmn.labels) ∧
    (∀ n, x.nid = some n → x.toChars = "set".toList ++ x.setId.val ++ ".".toList ++
      x.nfType.val ++ "set.5gc.nid".toList ++ n.toChars ++ ".".toList ++ x.plmn.labels) := by
  refine ⟨fun h => ?_, fun n h => ?_⟩ <;> simp [NfSetId.toChars, nidPart, h]

/-- The MCC of a NF Set ID is coded on 3 digits. -/
@[req "REQ-23003-28.12-004"]
theorem NfSetId.mcc_three_digits (x : NfSetId) :
    (∃ pre, x.toChars = pre ++ ".mcc".toList ++ x.plmn.mcc.toChars) ∧
    x.plmn.mcc.toChars.length = 3 := by
  refine ⟨⟨"set".toList ++ x.setId.val ++ '.' :: (x.nfType.val ++ "set".toList) ++
    '.' :: ("5gc.".toList ++ (nidPart x.nid ++ ("mnc".toList ++ x.plmn.mnc.toChars3))), ?_⟩, ?_⟩
  · simp [NfSetId.toChars, PlmnId.labels]
  · simp [Mcc.toChars, Mcc.digits, digitsToChars]

/-- The MNC of a NF Set ID is coded on 3 digits. -/
@[req "REQ-23003-28.12-005"]
theorem NfSetId.mnc_three_digits (x : NfSetId) :
    (∃ pre, x.toChars = pre ++ "mnc".toList ++ x.plmn.mnc.toChars3 ++ ".mcc".toList ++
      x.plmn.mcc.toChars) ∧ x.plmn.mnc.toChars3.length = 3 := by
  refine ⟨⟨"set".toList ++ x.setId.val ++ '.' :: (x.nfType.val ++ "set".toList) ++
    '.' :: ("5gc.".toList ++ nidPart x.nid), ?_⟩, ?_⟩
  · simp [NfSetId.toChars, PlmnId.labels]
  · simp [Mnc.toChars3, digitsToChars_length, Mnc.length_padded]

/-- A 2 digit MNC gets one `0` digit inserted at the left side in a NF Set ID. -/
@[req "REQ-23003-28.12-006"]
theorem NfSetId.pads_mnc (x : NfSetId) (d e : Digit) (h : x.plmn.mnc = .two d e) :
    ∃ pre, x.toChars = pre ++ "mnc".toList ++ ['0', d.toChar, e.toChar] ++ ".mcc".toList ++
      x.plmn.mcc.toChars := by
  refine ⟨"set".toList ++ x.setId.val ++ '.' :: (x.nfType.val ++ "set".toList) ++
    '.' :: ("5gc.".toList ++ nidPart x.nid), ?_⟩
  simp [NfSetId.toChars, PlmnId.labels, h, Mnc.toChars3, Mnc.padded, digitsToChars,
    show Digit.toChar 0 = '0' from rfl]

/-- The NID of a SNPN NF Set ID is written as hexadecimal digits: one digit for the assignment
mode and ten for the NID value (clause 12.7). -/
@[req "REQ-23003-28.12-007"]
theorem NfSetId.nid_hex (x : NfSetId) (n : Nid) (h : x.nid = some n) :
    (∃ pre, x.toChars = pre ++ "nid".toList ++ n.toChars ++ ".".toList ++ x.plmn.labels) ∧
    n.toChars = hexFixed 1 n.mode.val ++ hexFixed 10 n.value.val := by
  refine ⟨⟨"set".toList ++ x.setId.val ++ '.' :: (x.nfType.val ++ "set".toList) ++
    '.' :: "5gc.".toList, ?_⟩, rfl⟩
  simp [NfSetId.toChars, nidPart, h]

/-- A Set ID is made of alphabetic characters, digits and/or hyphens, and ends with an
alphabetic character or a digit. -/
@[req "REQ-23003-28.12-009"]
theorem SetId.allowed_chars (s : SetId) :
    (∀ c ∈ s.val, c.isAlphanum = true ∨ c = '-') ∧
    ∃ c, s.val.getLast? = some c ∧ c.isAlphanum = true := by
  have h := s.valid
  simp only [isSetIdChars, Bool.and_eq_true] at h
  refine ⟨fun c hc => by simpa using List.all_eq_true.mp h.1.2 c hc, ?_⟩
  cases hl : s.val.getLast? with
  | none => simp [hl] at h
  | some c => exact ⟨c, rfl, by simpa [hl] using h.2⟩

/-- A binding header with the former encoding of the AMF Set ID leads to a discovery with the
`amf-region-id` and `amf-set-id` query parameters. -/
@[req "REQ-23003-28.12-013"]
theorem discoveryFromFormerBinding?_params (cs : List Char) (region : Fin 256) (set : Fin 1024)
    (h : parseAmfSetIdLegacy? cs = some (region, set)) :
    discoveryFromFormerBinding? cs = some [("amf-region-id".toList, hexFixed 2 region.val),
      ("amf-set-id".toList, hexFixed 3 set.val)] := by
  simp [discoveryFromFormerBinding?, h, amfDiscoveryParams]

/-! ## Written-out NF Service Set ID forms (clause 28.13) -/

/-- A NF Service Set ID is `set<Set ID>.sn<Service Name>.nfi<NF Instance ID>.5gc.mnc<MNC>.mcc<MCC>`
in a PLMN, with `nid<NID>.` before the MNC in an SNPN. -/
@[req "REQ-23003-28.13-002"]
theorem NfServiceSetId.toChars_form (x : NfServiceSetId) :
    (x.nid = none → x.toChars = "set".toList ++ x.setId.val ++ ".sn".toList ++
      x.serviceName.val ++ ".nfi".toList ++ x.nfInstance.toChars ++ ".5gc.".toList ++
      x.plmn.labels) ∧
    (∀ n, x.nid = some n → x.toChars = "set".toList ++ x.setId.val ++ ".sn".toList ++
      x.serviceName.val ++ ".nfi".toList ++ x.nfInstance.toChars ++ ".5gc.nid".toList ++
      n.toChars ++ ".".toList ++ x.plmn.labels) := by
  refine ⟨fun h => ?_, fun n h => ?_⟩ <;> simp [NfServiceSetId.toChars, nidPart, h]

/-- The MCC of a NF Service Set ID is coded on 3 digits. -/
@[req "REQ-23003-28.13-004"]
theorem NfServiceSetId.mcc_three_digits (x : NfServiceSetId) :
    (∃ pre, x.toChars = pre ++ ".mcc".toList ++ x.plmn.mcc.toChars) ∧
    x.plmn.mcc.toChars.length = 3 := by
  refine ⟨⟨"set".toList ++ x.setId.val ++ '.' :: ("sn".toList ++ x.serviceName.val) ++
    '.' :: ("nfi".toList ++ x.nfInstance.toChars) ++
    '.' :: ("5gc.".toList ++ (nidPart x.nid ++ ("mnc".toList ++ x.plmn.mnc.toChars3))), ?_⟩, ?_⟩
  · simp [NfServiceSetId.toChars, PlmnId.labels]
  · simp [Mcc.toChars, Mcc.digits, digitsToChars]

/-- The MNC of a NF Service Set ID is coded on 3 digits. -/
@[req "REQ-23003-28.13-005"]
theorem NfServiceSetId.mnc_three_digits (x : NfServiceSetId) :
    (∃ pre, x.toChars = pre ++ "mnc".toList ++ x.plmn.mnc.toChars3 ++ ".mcc".toList ++
      x.plmn.mcc.toChars) ∧ x.plmn.mnc.toChars3.length = 3 := by
  refine ⟨⟨"set".toList ++ x.setId.val ++ '.' :: ("sn".toList ++ x.serviceName.val) ++
    '.' :: ("nfi".toList ++ x.nfInstance.toChars) ++
    '.' :: ("5gc.".toList ++ nidPart x.nid), ?_⟩, ?_⟩
  · simp [NfServiceSetId.toChars, PlmnId.labels]
  · simp [Mnc.toChars3, digitsToChars_length, Mnc.length_padded]

/-- A 2 digit MNC gets one `0` digit inserted at the left side in a NF Service Set ID. -/
@[req "REQ-23003-28.13-006"]
theorem NfServiceSetId.pads_mnc (x : NfServiceSetId) (d e : Digit) (h : x.plmn.mnc = .two d e) :
    ∃ pre, x.toChars = pre ++ "mnc".toList ++ ['0', d.toChar, e.toChar] ++ ".mcc".toList ++
      x.plmn.mcc.toChars := by
  refine ⟨"set".toList ++ x.setId.val ++ '.' :: ("sn".toList ++ x.serviceName.val) ++
    '.' :: ("nfi".toList ++ x.nfInstance.toChars) ++
    '.' :: ("5gc.".toList ++ nidPart x.nid), ?_⟩
  simp [NfServiceSetId.toChars, PlmnId.labels, h, Mnc.toChars3, Mnc.padded, digitsToChars,
    show Digit.toChar 0 = '0' from rfl]

/-- The NID of a SNPN NF Service Set ID is written as hexadecimal digits: one digit for the
assignment mode and ten for the NID value (clause 12.7). -/
@[req "REQ-23003-28.13-007"]
theorem NfServiceSetId.nid_hex (x : NfServiceSetId) (n : Nid) (h : x.nid = some n) :
    (∃ pre, x.toChars = pre ++ "nid".toList ++ n.toChars ++ ".".toList ++ x.plmn.labels) ∧
    n.toChars = hexFixed 1 n.mode.val ++ hexFixed 10 n.value.val := by
  refine ⟨⟨"set".toList ++ x.setId.val ++ '.' :: ("sn".toList ++ x.serviceName.val) ++
    '.' :: ("nfi".toList ++ x.nfInstance.toChars) ++ '.' :: "5gc.".toList, ?_⟩, rfl⟩
  simp [NfServiceSetId.toChars, nidPart, h]

/-- The Set ID of a NF Service Set is made of alphabetic characters, digits and/or hyphens, and
ends with an alphabetic character or a digit. -/
@[req "REQ-23003-28.13-010"]
theorem NfServiceSetId.setId_chars (x : NfServiceSetId) :
    (∀ c ∈ x.setId.val, c.isAlphanum = true ∨ c = '-') ∧
    ∃ c, x.setId.val.getLast? = some c ∧ c.isAlphanum = true :=
  SetId.allowed_chars x.setId

end FiveGLean.TS23003.Slicing
