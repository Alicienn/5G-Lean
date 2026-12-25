/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn
import FiveGLean.TS23003.NaiWireline

/-!
# TS 23.003 clause 14: WLAN interworking (I-WLAN)

Clause 14 (and subclauses 14.1 to 14.8) defines the identities used for
interworking with a WLAN: the home network realm derived from the IMSI,
the Root, Decorated, Fast Re-authentication and Alternative NAIs, the
temporary identities (pseudonyms), the W-APN with its Network and Operator
Identifiers, and the emergency realm and emergency NAIs.

Besides the clause itself, this module provides the shared machinery that
`FiveGLean.TS23003.Legacy14to18` reuses for the other `3gppnetwork.org` realms
(MBMS, GAA, GAN):

* `realmChars pfx pub p`: `<pfx>.mnc<MNC>.mcc<MCC>[.pub].3gppnetwork.org`, its
  parser and round trip;
* the dot-separated label model (`splitDots`, `joinDots`) with the one octet
  length coding of RFC 1035;
* the IMSI split into PLMN and MSIN, and NAI building blocks.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Wlan

open FiveGLean.Spec

/-! ## Text helpers -/

/-- Splits at the first occurrence of `c`: `some (before, after)`. -/
def splitAt? (c : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | x :: xs =>
    if x = c then some ([], xs)
    else (splitAt? c xs).map (fun r => (x :: r.1, r.2))

theorem splitAt?_append {c : Char} {a b : List Char} (h : ∀ x ∈ a, x ≠ c) :
    splitAt? c (a ++ c :: b) = some (a, b) := by
  induction a with
  | nil => simp [splitAt?]
  | cons x xs ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    simp [splitAt?, hx, this]

/-- Characters allowed in a domain name text: letters, digits, `.` and `-`. -/
def NameChars (l : List Char) : Prop :=
  ∀ c ∈ l, c.isAlphanum = true ∨ c = '.' ∨ c = '-'

instance : DecidablePred NameChars := fun l =>
  inferInstanceAs (Decidable (∀ c ∈ l, c.isAlphanum = true ∨ c = '.' ∨ c = '-'))

theorem NameChars.append {a b : List Char} (ha : NameChars a) (hb : NameChars b) :
    NameChars (a ++ b) := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact ha c h
  · exact hb c h

theorem NameChars.cons {c : Char} {l : List Char} (hc : c.isAlphanum = true ∨ c = '.' ∨ c = '-')
    (hl : NameChars l) : NameChars (c :: l) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | h
  · exact hc
  · exact hl x h

theorem NameChars.ne_at {l : List Char} (h : NameChars l) : ∀ x ∈ l, x ≠ '@' := by
  intro x hx rfl
  rcases h '@' hx with h | h | h <;> revert h <;> decide

theorem NameChars.ne_bang {l : List Char} (h : NameChars l) : ∀ x ∈ l, x ≠ '!' := by
  intro x hx rfl
  rcases h '!' hx with h | h | h <;> revert h <;> decide

theorem Digit.toChar_isAlphanum : ∀ d : Digit, d.toChar.isAlphanum = true := by decide

theorem nameChars_digits (ds : List Digit) : NameChars (digitsToChars ds) := by
  intro c hc
  simp only [digitsToChars, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  exact Or.inl (Digit.toChar_isAlphanum d)

theorem digit_ne_dot : ∀ d : Digit, d.toChar ≠ '.' := by decide

theorem digits_ne_dot (ds : List Digit) : ∀ x ∈ digitsToChars ds, x ≠ '.' := by
  intro x hx
  simp only [digitsToChars, List.mem_map] at hx
  obtain ⟨d, _, rfl⟩ := hx
  exact digit_ne_dot d

theorem digit_ne_at : ∀ d : Digit, d.toChar ≠ '@' := by decide

theorem digits_ne_at (ds : List Digit) : ∀ x ∈ digitsToChars ds, x ≠ '@' :=
  (nameChars_digits ds).ne_at

/-! ## Dot separated labels -/

/-- Splits a domain name text at every dot. -/
def splitDots : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = '.' then [] :: splitDots cs
    else match splitDots cs with
      | h :: t => (c :: h) :: t
      | [] => [[c]]

theorem splitDots_ne_nil : ∀ s : List Char, splitDots s ≠ [] := by
  intro s
  induction s with
  | nil => simp [splitDots]
  | cons c cs ih =>
    unfold splitDots
    split
    · simp
    · split
      · simp
      · rename_i h; exact absurd h ih

theorem splitDots_noDot {l : List Char} (h : ∀ x ∈ l, x ≠ '.') : splitDots l = [l] := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    simp [splitDots, hc, this]

theorem splitDots_append_dot (a b : List Char) :
    splitDots (a ++ '.' :: b) = splitDots a ++ splitDots b := by
  induction a with
  | nil => simp [splitDots]
  | cons x xs ih =>
    by_cases hx : x = '.'
    · simp [splitDots, hx, ih]
    · have hne := splitDots_ne_nil xs
      simp only [List.cons_append, splitDots, hx, ite_false, ih]
      cases h : splitDots xs with
      | nil => exact absurd h hne
      | cons h t => simp

theorem joinDots_splitDots : ∀ s : List Char, joinDots (splitDots s) = s := by
  intro s
  induction s with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c = '.'
    · subst hc
      have hne := splitDots_ne_nil cs
      simp only [splitDots, ite_true]
      cases h : splitDots cs with
      | nil => exact absurd h hne
      | cons h t => rw [h] at ih; simp [joinDots, ih]
    · have hne := splitDots_ne_nil cs
      simp only [splitDots, hc, ite_false]
      cases h : splitDots cs with
      | nil => exact absurd h hne
      | cons h t =>
        rw [h] at ih
        cases t with
        | nil => simp [joinDots] at ih ⊢; simp [ih]
        | cons h2 t2 => simp [joinDots] at ih ⊢; simp [ih]

theorem splitDots_joinDots : ∀ ls : List (List Char), ls ≠ [] →
    (∀ l ∈ ls, ∀ x ∈ l, x ≠ '.') → splitDots (joinDots ls) = ls := by
  intro ls
  induction ls with
  | nil => intro h; exact absurd rfl h
  | cons l t ih =>
    intro _ hd
    have hl := hd l (by simp)
    cases t with
    | nil => simpa [joinDots] using splitDots_noDot hl
    | cons l2 t2 =>
      have := ih (by simp) (fun y hy => hd y (by simp [hy]))
      simp only [joinDots]
      rw [splitDots_append_dot, splitDots_noDot hl, this]
      rfl

/-- `d` with the label `l` added at the beginning. -/
def addLabel (l d : List Char) : List Char := l ++ '.' :: d

/-- RFC 1035 / RFC 1123 domain name: at most 255 octets, every label
`isDnsLabel` (letters, digits, hyphen; begins and ends with a letter or digit). -/
def IsDomain (s : List Char) : Prop :=
  s.length ≤ 255 ∧ ∀ l ∈ splitDots s, isDnsLabel l = true

instance : DecidablePred IsDomain := fun s =>
  inferInstanceAs (Decidable (s.length ≤ 255 ∧ ∀ l ∈ splitDots s, isDnsLabel l = true))

/-! ## The one octet length coding of a name (RFC 1035 clause 3.1) -/

/-- Each label as a length octet followed by its characters; no terminating
zero length octet (clause 14.7: "The W-APN is not terminated by a length byte
of zero"). -/
def encodeLabels : List (List Char) → List Nat
  | [] => []
  | l :: ls => l.length :: (l.map Char.toNat ++ encodeLabels ls)

/-- Decodes the label coding; the fuel bounds the number of labels. -/
def decodeLabels : Nat → List Nat → Option (List (List Char))
  | _, [] => some []
  | 0, _ :: _ => none
  | f + 1, n :: rest =>
    if n ≤ rest.length then
      (decodeLabels f (rest.drop n)).map (fun ls => (rest.take n).map Char.ofNat :: ls)
    else none

theorem encodeLabels_length_ge : ∀ ls : List (List Char), ls.length ≤ (encodeLabels ls).length := by
  intro ls
  induction ls with
  | nil => simp [encodeLabels]
  | cons l t ih => simp [encodeLabels]; omega

theorem map_ofNat_toNat : ∀ l : List Char, l.map (Char.ofNat ∘ Char.toNat) = l := by
  intro l
  induction l with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, Function.comp, Char.ofNat_toNat] at ih ⊢; rw [ih]

theorem decodeLabels_encodeLabels : ∀ (ls : List (List Char)) (f : Nat), ls.length ≤ f →
    decodeLabels f (encodeLabels ls) = some ls := by
  intro ls
  induction ls with
  | nil => intro f _; simp [encodeLabels, decodeLabels]
  | cons l t ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hlen : (l.map Char.toNat).length = l.length := by simp
    simp only [encodeLabels, decodeLabels]
    have hle : l.length ≤ (List.map Char.toNat l ++ encodeLabels t).length := by simp
    have hid := map_ofNat_toNat l
    simp only [hle, ite_true]
    rw [List.drop_left' hlen, List.take_left' hlen, ih g (by simp at hf; omega)]
    simp [hid]

/-- Octet coding of a name text. -/
def encodeName (s : List Char) : List Nat := encodeLabels (splitDots s)

/-- Reads an octet coded name back to its text. -/
def decodeName (bs : List Nat) : Option (List Char) :=
  (decodeLabels bs.length bs).map joinDots

theorem decodeName_encodeName (s : List Char) : decodeName (encodeName s) = some s := by
  unfold decodeName encodeName
  rw [decodeLabels_encodeLabels _ _ (encodeLabels_length_ge _)]
  simp [joinDots_splitDots]

theorem joinDots_length : ∀ ls : List (List Char), ls ≠ [] →
    (joinDots ls).length + 1 = (encodeLabels ls).length := by
  intro ls
  induction ls with
  | nil => intro h; exact absurd rfl h
  | cons l t ih =>
    intro _
    cases t with
    | nil => simp [joinDots, encodeLabels]
    | cons l2 t2 =>
      have := ih (by simp)
      simp only [joinDots, encodeLabels, List.length_append, List.length_cons, List.length_map] at this ⊢
      omega

/-- The octet coding of a name is one octet longer than its text: one length
octet per label and no terminator. -/
theorem encodeName_length (s : List Char) : (encodeName s).length = s.length + 1 := by
  have := joinDots_length (splitDots s) (splitDots_ne_nil s)
  rw [joinDots_splitDots] at this
  unfold encodeName
  omega

/-! ## `3gppnetwork.org` realms derived from a PLMN -/

/-- The suffix of the realm: `.3gppnetwork.org`, or `.pub.3gppnetwork.org` for
the names of the Interoperator IP backbone (GRX) DNS. -/
def suffix (pub : Bool) : List Char :=
  if pub then ".pub.3gppnetwork.org".toList else ".3gppnetwork.org".toList

/-- Step 2 of the derivation: `mnc<MNC>.mcc<MCC>[.pub].3gppnetwork.org`, with
the MNC coded on three digits (a two digit MNC gets a leading `0`). -/
def mncMccDomain (pub : Bool) (p : PlmnId) : List Char := p.labels ++ suffix pub

/-- A realm: `<pfx>.mnc<MNC>.mcc<MCC>[.pub].3gppnetwork.org`. The prefix is the
label (or labels) added at the beginning in step 3 of the derivation. -/
def realmChars (pfx : List Char) (pub : Bool) (p : PlmnId) : List Char :=
  addLabel pfx (mncMccDomain pub p)

/-- The `mnc<MNC>` label (three digit MNC). -/
def mncLabel (p : PlmnId) : List Char := "mnc".toList ++ p.mnc.toChars3

/-- The `mcc<MCC>` label. -/
def mccLabel (p : PlmnId) : List Char := "mcc".toList ++ p.mcc.toChars

theorem labels_eq (p : PlmnId) : p.labels = mncLabel p ++ '.' :: mccLabel p := by
  have : ".mcc".toList = '.' :: "mcc".toList := by decide
  simp [PlmnId.labels, mncLabel, mccLabel, this]

theorem mncLabel_length (p : PlmnId) : (mncLabel p).length = 6 := by
  simp [mncLabel, Mnc.toChars3, digitsToChars_length, Mnc.length_padded]

theorem mccLabel_length (p : PlmnId) : (mccLabel p).length = 6 := by
  simp [mccLabel, Mcc.toChars, digitsToChars_length, Mcc.digits]

theorem labels_length (p : PlmnId) : p.labels.length = 13 := by
  rw [labels_eq]; simp [mncLabel_length, mccLabel_length]

theorem suffix_length (pub : Bool) : (suffix pub).length = if pub then 20 else 16 := by
  cases pub <;> decide

theorem realmChars_length (pfx : List Char) (pub : Bool) (p : PlmnId) :
    (realmChars pfx pub p).length = pfx.length + 14 + (suffix pub).length := by
  simp [realmChars, addLabel, mncMccDomain, labels_length]; omega

/-- Reads a realm `<pfx>.mnc<MNC>.mcc<MCC>[.pub].3gppnetwork.org`. The flag says
whether the MNC has two digits (not recoverable from the three digit coding). -/
def parseRealm? (pfx : List Char) (pub : Bool) (isTwo : Bool) (cs : List Char) :
    Option PlmnId := do
  let r ← stripPrefix? (pfx ++ ['.']) cs
  let p ← PlmnId.parseLabels? isTwo (r.take 13)
  if r.drop 13 = suffix pub then some p else none

theorem parseRealm?_realmChars (pfx : List Char) (pub : Bool) (p : PlmnId) :
    parseRealm? pfx pub (decide (p.mnc.length = 2)) (realmChars pfx pub p) = some p := by
  have h : realmChars pfx pub p = (pfx ++ ['.']) ++ (p.labels ++ suffix pub) := by
    simp [realmChars, addLabel, mncMccDomain]
  rw [parseRealm?, h, stripPrefix?_append]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [List.take_left' (labels_length p), List.drop_left' (labels_length p),
    PlmnId.parseLabels?_labels]
  simp

/-- The realm of a PLMN is determined by the PLMN once the MNC length is fixed
(clause 2.2 forbids the remaining overlaps): the second and third labels
together identify the PLMN. -/
theorem realmChars_injective {pfx : List Char} {pub : Bool} {p q : PlmnId}
    (hl : p.mnc.length = q.mnc.length) (h : realmChars pfx pub p = realmChars pfx pub q) :
    p = q := by
  have h1 := parseRealm?_realmChars pfx pub p
  have h2 := parseRealm?_realmChars pfx pub q
  rw [h, hl] at h1
  rw [h1] at h2
  exact Option.some.inj h2

theorem realmChars_nameChars {pfx : List Char} (hp : NameChars pfx) (pub : Bool) (p : PlmnId) :
    NameChars (realmChars pfx pub p) := by
  have hl : NameChars p.labels := by
    simp only [PlmnId.labels, Mnc.toChars3, Mcc.toChars]
    refine NameChars.append (NameChars.append (NameChars.append ?_ (nameChars_digits _)) ?_)
      (nameChars_digits _)
    · decide
    · decide
  have hs : NameChars (suffix pub) := by cases pub <;> decide
  exact NameChars.append hp (NameChars.cons (Or.inr (Or.inl rfl)) (NameChars.append hl hs))

theorem mncLabel_noDot (p : PlmnId) : ∀ x ∈ mncLabel p, x ≠ '.' := by
  intro x hx
  simp only [mncLabel, Mnc.toChars3, List.mem_append] at hx
  rcases hx with h | h
  · revert x; decide
  · exact digits_ne_dot _ x h

theorem mccLabel_noDot (p : PlmnId) : ∀ x ∈ mccLabel p, x ≠ '.' := by
  intro x hx
  simp only [mccLabel, Mcc.toChars, List.mem_append] at hx
  rcases hx with h | h
  · revert x; decide
  · exact digits_ne_dot _ x h

/-- The labels after `mcc<MCC>`. -/
def tailLabels (pub : Bool) : List (List Char) :=
  if pub then ["pub".toList, "3gppnetwork".toList, "org".toList]
  else ["3gppnetwork".toList, "org".toList]

theorem suffix_eq (pub : Bool) : suffix pub = '.' :: joinDots (tailLabels pub) := by
  cases pub <;> decide

/-- The labels of a realm: the labels of the prefix, `mnc<MNC>`, `mcc<MCC>`
and `[pub.]3gppnetwork.org`. -/
theorem realmChars_labels (pfx : List Char) (pub : Bool) (p : PlmnId) :
    splitDots (realmChars pfx pub p) =
      splitDots pfx ++ ([mncLabel p, mccLabel p] ++ tailLabels pub) := by
  have h : realmChars pfx pub p =
      pfx ++ '.' :: (mncLabel p ++ '.' :: (mccLabel p ++ '.' :: joinDots (tailLabels pub))) := by
    simp [realmChars, addLabel, mncMccDomain, labels_eq, suffix_eq]
  rw [h, splitDots_append_dot, splitDots_append_dot, splitDots_noDot (mncLabel_noDot p),
    splitDots_append_dot, splitDots_noDot (mccLabel_noDot p)]
  have : splitDots (joinDots (tailLabels pub)) = tailLabels pub := by
    cases pub <;> decide
  rw [this]
  simp

theorem isDnsLabel_pre_digits (a : Char) (pre : List Char) (ha : a.isAlphanum = true)
    (hall : ∀ c ∈ pre, c.isAlphanum = true) (ds : List Digit) (hds : ds ≠ [])
    (hlen : pre.length + ds.length + 1 ≤ 63) :
    isDnsLabel (a :: pre ++ digitsToChars ds) = true := by
  obtain ⟨d, hd⟩ : ∃ d, (digitsToChars ds).getLast? = some d := by
    cases h : (digitsToChars ds).getLast? with
    | none =>
      exfalso
      have : digitsToChars ds = [] := List.getLast?_eq_none_iff.1 h
      apply hds
      simpa [digitsToChars] using this
    | some d => exact ⟨d, rfl⟩
  have hd' : d.isAlphanum = true := by
    have := List.mem_of_getLast? hd
    simp only [digitsToChars, List.mem_map] at this
    obtain ⟨e, _, rfl⟩ := this
    exact Digit.toChar_isAlphanum e
  unfold isDnsLabel
  simp only [List.cons_append, List.head?_cons, List.getLast?_append, List.getLast?_cons, hd]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨⟨⟨?_, ?_⟩, ha⟩, hd'⟩
  · simp [digitsToChars_length]; omega
  · intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | h | h
    · exact Or.inl ha
    · exact Or.inl (hall c h)
    · simp only [digitsToChars, List.mem_map] at h
      obtain ⟨e, _, rfl⟩ := h
      exact Or.inl (Digit.toChar_isAlphanum e)

theorem isDnsLabel_mncLabel (p : PlmnId) : isDnsLabel (mncLabel p) = true := by
  have := isDnsLabel_pre_digits 'm' ['n', 'c'] (by decide) (by decide) p.mnc.padded
    (by cases p.mnc <;> simp [Mnc.padded]) (by simp [Mnc.length_padded])
  simpa [mncLabel, Mnc.toChars3] using this

theorem isDnsLabel_mccLabel (p : PlmnId) : isDnsLabel (mccLabel p) = true := by
  have := isDnsLabel_pre_digits 'm' ['c', 'c'] (by decide) (by decide) p.mcc.digits
    (by simp [Mcc.digits]) (by simp [Mcc.digits])
  simpa [mccLabel, Mcc.toChars] using this

/-- The labels of `mnc<MNC>.mcc<MCC>[.pub].3gppnetwork.org`. -/
theorem mncMccDomain_labels (pub : Bool) (p : PlmnId) :
    splitDots (mncMccDomain pub p) = [mncLabel p, mccLabel p] ++ tailLabels pub := by
  have h : mncMccDomain pub p =
      mncLabel p ++ '.' :: (mccLabel p ++ '.' :: joinDots (tailLabels pub)) := by
    simp [mncMccDomain, labels_eq, suffix_eq]
  rw [h, splitDots_append_dot, splitDots_noDot (mncLabel_noDot p), splitDots_append_dot,
    splitDots_noDot (mccLabel_noDot p)]
  have : splitDots (joinDots (tailLabels pub)) = tailLabels pub := by
    cases pub <;> decide
  rw [this]
  simp

/-- Every realm built from a valid domain name prefix is a valid domain name
(RFC 1035: labels of letters, digits and hyphens; RFC 1123: each label begins
and ends with a letter or a digit). -/
theorem realmChars_isDomain {pfx : List Char} (hp : IsDomain pfx) (hlen : pfx.length + 40 ≤ 255)
    (pub : Bool) (p : PlmnId) : IsDomain (realmChars pfx pub p) := by
  refine ⟨?_, ?_⟩
  · rw [realmChars_length]
    have := suffix_length pub
    split at this <;> omega
  · rw [realmChars_labels]
    intro l hl
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | (h | h) | h
    · exact hp.2 l h
    · subst h; exact isDnsLabel_mncLabel p
    · subst h; exact isDnsLabel_mccLabel p
    · cases pub <;> simp [tailLabels] at h <;> rcases h with rfl | rfl | rfl <;> decide

/-! ## IMSI and the derivation of the home network realm (clause 14.2) -/

/-- An IMSI: PLMN-Id (MCC and MNC) followed by the MSIN. Local model with the
fields needed by the realm derivations of clauses 14 to 18. -/
structure Imsi where
  plmn : PlmnId
  msin : List Digit
  deriving DecidableEq, Repr

namespace Imsi

/-- The digits of the IMSI. -/
def digits (i : Imsi) : List Digit := i.plmn.digits ++ i.msin

/-- The IMSI is at most 15 digits long and has a non-empty MSIN. -/
def Valid (i : Imsi) : Prop := 1 ≤ i.msin.length ∧ i.digits.length ≤ 15

/-- The IMSI printed as digits. -/
def chars (i : Imsi) : List Char := digitsToChars i.digits

/-- Splits IMSI digits into MCC, MNC and MSIN. The flag says whether the MNC
has two digits (SIM administrative data, TS 31.102). -/
def ofDigits? (isTwo : Bool) : List Digit → Option Imsi
  | a :: b :: c :: rest =>
    match isTwo, rest with
    | true, d :: e :: m => some ⟨⟨⟨a, b, c⟩, .two d e⟩, m⟩
    | false, d :: e :: f :: m => some ⟨⟨⟨a, b, c⟩, .three d e f⟩, m⟩
    | _, _ => none
  | _ => none

theorem ofDigits?_digits (i : Imsi) :
    ofDigits? (decide (i.plmn.mnc.length = 2)) i.digits = some i := by
  obtain ⟨⟨⟨a, b, c⟩, mnc⟩, msin⟩ := i
  cases mnc <;> simp [ofDigits?, digits, PlmnId.digits, Mcc.digits, Mnc.digits, Mnc.length]

/-- Reads an IMSI from its digit characters. -/
def parse? (isTwo : Bool) (cs : List Char) : Option Imsi :=
  (parseDigits cs).bind (ofDigits? isTwo)

theorem parse?_chars (i : Imsi) :
    parse? (decide (i.plmn.mnc.length = 2)) i.chars = some i := by
  simp [parse?, chars, parseDigits_digitsToChars, ofDigits?_digits]

end Imsi

/-- Clause 14.2, step 1: the first 5 or 6 digits of the IMSI separated into MCC
and MNC; a two digit MNC gets a zero at the beginning. -/
@[req "REQ-23003-14.2-003"]
def derivStep1 (i : Imsi) : List Digit × List Digit := (i.plmn.mcc.digits, i.plmn.mnc.padded)

/-- Clause 14.2, step 2: `mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def derivStep2 (p : PlmnId) : List Char := mncMccDomain false p

/-- Clause 14.2, step 3: the label `wlan.` is added at the beginning. -/
@[req "REQ-23003-14.2-006"]
def derivStep3 (d : List Char) : List Char := addLabel "wlan".toList d

/-- Step 2 gives the domain name `mnc<MNC>.mcc<MCC>.3gppnetwork.org`, with the
MCC and the three-digit MNC of step 1. -/
@[req "REQ-23003-14.2-004" "REQ-23003-14.2-005"]
theorem derivStep2_form (p : PlmnId) :
    derivStep2 p = "mnc".toList ++ p.mnc.toChars3 ++ ".mcc".toList ++ p.mcc.toChars ++
      ".3gppnetwork.org".toList := rfl

/-- The home network realm of the WLAN UE, derived from the IMSI. -/
@[req "REQ-23003-14.2-002"]
def homeRealm (i : Imsi) : List Char := derivStep3 (derivStep2 i.plmn)

theorem homeRealm_eq (i : Imsi) : homeRealm i = realmChars "wlan".toList false i.plmn := rfl

/-- The home network realm is an Internet domain name (RFC 1035, RFC 1123). -/
@[req "REQ-23003-14.2-001"]
theorem homeRealm_isDomain (i : Imsi) : IsDomain (homeRealm i) :=
  realmChars_isDomain (by decide) (by decide) false i.plmn

/-- The step 1 digits give back the PLMN: the padded MNC is a three digit
string, so the zero insertion is lossless once the MNC length is known. -/
theorem derivStep1_length (i : Imsi) :
    (derivStep1 i).1.length = 3 ∧ (derivStep1 i).2.length = 3 :=
  ⟨rfl, Mnc.length_padded _⟩

/-- Home network realm of the official example. -/
def exampleImsi : Imsi := ⟨⟨⟨2, 3, 4⟩, .two 1 5⟩, [0, 9, 9, 9, 9, 9, 9, 9, 9, 9]⟩

example : String.ofList exampleImsi.chars = "234150999999999" := by decide

/-- Clause 14.2 example: `wlan.mnc015.mcc234.3gppnetwork.org`. -/
example : String.ofList (homeRealm exampleImsi) = "wlan.mnc015.mcc234.3gppnetwork.org" := by
  decide

/-! ## EAP method and the username of the NAIs -/

/-- EAP method: AKA or SIM. -/
inductive EapMethod where
  | aka
  | sim
  deriving DecidableEq, Repr

/-- The single digit that precedes the IMSI in the permanent username: `0` for
EAP-AKA (RFC 4187) and `1` for EAP-SIM (RFC 4186). -/
def EapMethod.rootPrefix : EapMethod → Char
  | .aka => '0'
  | .sim => '1'

/-- Reads the permanent username prefix digit. -/
def EapMethod.ofRootPrefix? : Char → Option EapMethod
  | '0' => some .aka
  | '1' => some .sim
  | _ => none

theorem EapMethod.ofRootPrefix?_rootPrefix (m : EapMethod) :
    EapMethod.ofRootPrefix? m.rootPrefix = some m := by cases m <;> rfl

/-- The username part of the Root NAI built from the IMSI: the method digit
followed by the IMSI (clause 14.3 step 1, EAP-SIM / EAP-AKA identity). -/
@[req "REQ-23003-14.3-002" "REQ-23003-14.3-004" "REQ-23003-14.4-002"]
def imsiUser (m : EapMethod) (i : Imsi) : List Char := m.rootPrefix :: i.chars

/-- Reads the username part built from an IMSI. -/
def parseImsiUser? (isTwo : Bool) : List Char → Option (EapMethod × Imsi)
  | c :: ds => do
    let m ← EapMethod.ofRootPrefix? c
    let i ← Imsi.parse? isTwo ds
    pure (m, i)
  | [] => none

theorem parseImsiUser?_imsiUser (m : EapMethod) (i : Imsi) :
    parseImsiUser? (decide (i.plmn.mnc.length = 2)) (imsiUser m i) = some (m, i) := by
  simp [parseImsiUser?, imsiUser, EapMethod.ofRootPrefix?_rootPrefix, Imsi.parse?_chars]

theorem imsiUser_nameChars_tail (m : EapMethod) (i : Imsi) :
    ∀ x ∈ (imsiUser m i).tail, x ≠ '@' ∧ x ≠ '!' := by
  intro x hx
  simp only [imsiUser, List.tail_cons] at hx
  exact ⟨(nameChars_digits _).ne_at x hx, (nameChars_digits _).ne_bang x hx⟩

theorem imsiUser_ne_at (m : EapMethod) (i : Imsi) : ∀ x ∈ imsiUser m i, x ≠ '@' := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | h
  · cases m <;> decide
  · exact (nameChars_digits _).ne_at x h

theorem imsiUser_ne_bang (m : EapMethod) (i : Imsi) : ∀ x ∈ imsiUser m i, x ≠ '!' := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | h
  · cases m <;> decide
  · exact (nameChars_digits _).ne_bang x h

/-! ## Clause 14.3: Root NAI -/

/-- Method and IMSI of a full authentication identity. -/
structure FullAuth where
  method : EapMethod
  imsi : Imsi
  deriving DecidableEq, Repr

/-- `username@realm` with the realm `<pfx>.mnc<MNC>.mcc<MCC>.3gppnetwork.org`
of the IMSI (shared with the Full Authentication NAI of clause 17.2.2). -/
def fullAuthNai (pfx : List Char) (n : FullAuth) : List Char :=
  imsiUser n.method n.imsi ++ '@' :: realmChars pfx false n.imsi.plmn

/-- Reads a full authentication NAI. -/
def parseFullAuthNai? (pfx : List Char) (isTwo : Bool) (cs : List Char) : Option FullAuth := do
  let (u, r) ← splitAt? '@' cs
  let (m, i) ← parseImsiUser? isTwo u
  let p ← parseRealm? pfx false isTwo r
  if p = i.plmn then some ⟨m, i⟩ else none

theorem parseFullAuthNai?_fullAuthNai (pfx : List Char) (n : FullAuth) :
    parseFullAuthNai? pfx (decide (n.imsi.plmn.mnc.length = 2)) (fullAuthNai pfx n) = some n := by
  obtain ⟨m, i⟩ := n
  simp [parseFullAuthNai?, fullAuthNai, splitAt?_append (imsiUser_ne_at m i),
    parseImsiUser?_imsiUser, parseRealm?_realmChars]

/-- The Root NAI `0<IMSI>@wlan.mnc<MNC>.mcc<MCC>.3gppnetwork.org` (EAP-AKA) or
`1<IMSI>@wlan...` (EAP-SIM). -/
def rootNai (n : FullAuth) : List Char := fullAuthNai "wlan".toList n

/-- Reads a Root NAI. -/
def parseRootNai? (isTwo : Bool) (cs : List Char) : Option FullAuth :=
  parseFullAuthNai? "wlan".toList isTwo cs

theorem parseRootNai?_rootNai (n : FullAuth) :
    parseRootNai? (decide (n.imsi.plmn.mnc.length = 2)) (rootNai n) = some n :=
  parseFullAuthNai?_fullAuthNai _ n

/-- The Root NAI has the form `username@realm` (RFC 4282 clause 2.1): it splits
at its single `@` into the username and the home network realm of 14.2. -/
@[req "REQ-23003-14.3-001" "REQ-23003-14.3-003" "REQ-23003-14.3-005"]
theorem rootNai_form (n : FullAuth) :
    splitAt? '@' (rootNai n) = some (imsiUser n.method n.imsi, homeRealm n.imsi) :=
  splitAt?_append (imsiUser_ne_at n.method n.imsi)

example : String.ofList (rootNai ⟨.aka, exampleImsi⟩) =
    "0234150999999999@wlan.mnc015.mcc234.3gppnetwork.org" := by decide

example : String.ofList (rootNai ⟨.sim, exampleImsi⟩) =
    "1234150999999999@wlan.mnc015.mcc234.3gppnetwork.org" := by decide

example : parseRootNai? true "0234150999999999@wlan.mnc015.mcc234.3gppnetwork.org".toList =
    some ⟨.aka, exampleImsi⟩ := by decide

/-! ## Clause 14.4: Decorated NAI -/

/-- A decorated NAI: the permanent identity of the IMSI, and the PLMN selected
by WLAN PLMN selection whose realm is `otherrealm`. -/
structure Decorated where
  method : EapMethod
  imsi : Imsi
  visited : PlmnId
  deriving DecidableEq, Repr

/-- `homerealm!username@otherrealm`. `homerealm` is the realm of 14.2 built from
the HPLMN, `otherrealm` is built from the selected PLMN with the prefix
`otherPfx` (`wlan` in clause 14.4, `sos.wlan` for the emergency realm of 14.8). -/
def decoratedNaiWith (otherPfx : List Char) (n : Decorated) : List Char :=
  homeRealm n.imsi ++ '!' :: (imsiUser n.method n.imsi ++ '@' :: realmChars otherPfx false n.visited)

/-- Reads a decorated NAI; the flags tell the MNC length of the HPLMN and of the
selected PLMN. -/
def parseDecoratedNaiWith? (otherPfx : List Char) (isTwoH isTwoV : Bool) (cs : List Char) :
    Option Decorated := do
  let (h, rest) ← splitAt? '!' cs
  let (u, r) ← splitAt? '@' rest
  let hp ← parseRealm? "wlan".toList false isTwoH h
  let vp ← parseRealm? otherPfx false isTwoV r
  let (m, i) ← parseImsiUser? isTwoH u
  if i.plmn = hp then some ⟨m, i, vp⟩ else none

theorem parseDecoratedNaiWith?_decoratedNaiWith (otherPfx : List Char) (hp : NameChars otherPfx)
    (n : Decorated) :
    parseDecoratedNaiWith? otherPfx (decide (n.imsi.plmn.mnc.length = 2))
      (decide (n.visited.mnc.length = 2)) (decoratedNaiWith otherPfx n) = some n := by
  obtain ⟨m, i, v⟩ := n
  have hh : NameChars (homeRealm i) := realmChars_nameChars (by decide) false i.plmn
  have hv : NameChars (realmChars otherPfx false v) := realmChars_nameChars hp false v
  unfold parseDecoratedNaiWith? decoratedNaiWith
  rw [splitAt?_append hh.ne_bang]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [splitAt?_append (imsiUser_ne_at m i)]
  simp only [Option.bind_some]
  rw [homeRealm_eq, parseRealm?_realmChars, parseRealm?_realmChars, parseImsiUser?_imsiUser]
  simp

/-- The Decorated NAI of clause 14.4. -/
def decoratedNai (n : Decorated) : List Char := decoratedNaiWith "wlan".toList n

/-- Reads a Decorated NAI. -/
def parseDecoratedNai? (isTwoH isTwoV : Bool) (cs : List Char) : Option Decorated :=
  parseDecoratedNaiWith? "wlan".toList isTwoH isTwoV cs

theorem parseDecoratedNai?_decoratedNai (n : Decorated) :
    parseDecoratedNai? (decide (n.imsi.plmn.mnc.length = 2))
      (decide (n.visited.mnc.length = 2)) (decoratedNai n) = some n :=
  parseDecoratedNaiWith?_decoratedNaiWith _ (by decide) n

/-- The username part of the decorated NAI is the one of the Root NAI
(clause 14.4: same steps as clause 14.3). -/
@[req "REQ-23003-14.4-003"]
theorem decoratedNai_user (n : Decorated) :
    ∃ rest, decoratedNai n = homeRealm n.imsi ++ '!' :: (imsiUser n.method n.imsi ++ '@' :: rest) :=
  ⟨_, rfl⟩

/-- The Decorated NAI has the form `homerealm!username@otherrealm`: `homerealm`
is the realm of 14.2, `otherrealm` the WLAN realm of the selected PLMN. -/
@[req "REQ-23003-14.4-001"]
theorem decoratedNai_form (n : Decorated) :
    decoratedNai n = homeRealm n.imsi ++ '!' ::
      (imsiUser n.method n.imsi ++ '@' :: realmChars "wlan".toList false n.visited) := rfl

/-- Example of clause 14.4. -/
example : String.ofList (decoratedNai ⟨.aka, exampleImsi, ⟨⟨6, 1, 0⟩, .two 7 1⟩⟩) =
    "wlan.mnc015.mcc234.3gppnetwork.org!0234150999999999@wlan.mnc071.mcc610.3gppnetwork.org" := by
  decide

/-! ## Label rules of RFC 1035 and RFC 1123 -/

/-- RFC 1035: a label consists of letters, digits and hyphens only. -/
def LabelAlphabet (l : List Char) : Prop := ∀ c ∈ l, c.isAlphanum = true ∨ c = '-'

/-- RFC 1123: a label begins and ends with a letter or a digit. -/
def LabelBounds (l : List Char) : Prop :=
  (∃ a, l.head? = some a ∧ a.isAlphanum = true) ∧ (∃ z, l.getLast? = some z ∧ z.isAlphanum = true)

theorem isDnsLabel_spec {l : List Char} (h : isDnsLabel l = true) :
    LabelAlphabet l ∧ LabelBounds l ∧ l.length ≤ 63 := by
  unfold isDnsLabel at h
  split at h
  · rename_i a z ha hz
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h
    obtain ⟨⟨⟨hlen, hall⟩, ha'⟩, hz'⟩ := h
    exact ⟨hall, ⟨⟨a, ha, ha'⟩, ⟨z, hz, hz'⟩⟩, hlen⟩
  · cases h

theorem IsDomain.alphabet {s : List Char} (h : IsDomain s) : ∀ l ∈ splitDots s, LabelAlphabet l :=
  fun l hl => (isDnsLabel_spec (h.2 l hl)).1

theorem IsDomain.bounds {s : List Char} (h : IsDomain s) : ∀ l ∈ splitDots s, LabelBounds l :=
  fun l hl => (isDnsLabel_spec (h.2 l hl)).2.1

theorem IsDomain.append_dot {a b : List Char} (ha : IsDomain a) (hb : IsDomain b)
    (hlen : a.length + 1 + b.length ≤ 255) : IsDomain (a ++ '.' :: b) := by
  refine ⟨by simp; omega, ?_⟩
  rw [splitDots_append_dot]
  intro l hl
  rcases List.mem_append.1 hl with h | h
  · exact ha.2 l h
  · exact hb.2 l h

/-! ## Clause 14.4A: Fast Re-authentication NAI -/

/-- The fast re-authentication identity returned by the 3GPP AAA server: either
only the username part, or a complete NAI. -/
inductive ReauthId where
  | usernameOnly (u : List Char)
  | completeNai (u r : List Char)
  deriving DecidableEq, Repr

/-- The Fast Re-authentication NAI. A complete NAI is used as it is; otherwise
the username is combined with the realm of the permanent identity, decorated
as in 14.4 when the Selected PLMN is not the HPLMN. -/
def fastReauthNai (id : ReauthId) (imsi : Imsi) (selected : PlmnId) : List Char :=
  match id with
  | .completeNai u r => u ++ '@' :: r
  | .usernameOnly u =>
    if selected = imsi.plmn then u ++ '@' :: homeRealm imsi
    else homeRealm imsi ++ '!' :: (u ++ '@' :: realmChars "wlan".toList false selected)

/-- The NAI form of RFC 4282 clause 2.1: `username@realm`, the username a `dot-string` of `atext`
characters and the realm a domain name of at least two labels. -/
def IsNaiForm (nai : List Char) : Prop :=
  ∃ username realm, nai = username ++ '@' :: realm ∧ username ≠ [] ∧
    username.all FiveGLean.TS23003.Nai.isAtext = true ∧
    FiveGLean.TS23003.Nai.isDotString username = true ∧ '.' ∈ realm ∧ IsDomain realm

/-- The Fast Re-authentication NAI, built from the identity the 3GPP AAA server returned, takes
the form of a NAI. -/
@[req "REQ-23003-14.4A-001"]
def FastReauthNaiConforms (id : ReauthId) (imsi : Imsi) (selected : PlmnId) : Prop :=
  IsNaiForm (fastReauthNai id imsi selected)

/-- A complete NAI returned by the AAA server is used as it is. -/
@[req "REQ-23003-14.4A-003"]
theorem fastReauthNai_complete (u r : List Char) (imsi : Imsi) (sel : PlmnId) :
    fastReauthNai (.completeNai u r) imsi sel = u ++ '@' :: r := rfl

/-- Without a complete NAI: username part as returned and the same realm as the
permanent identity (not decorated, the Selected PLMN is the HPLMN). -/
@[req "REQ-23003-14.4A-002"]
theorem fastReauthNai_home (u : List Char) (imsi : Imsi) :
    fastReauthNai (.usernameOnly u) imsi imsi.plmn = u ++ '@' :: homeRealm imsi := by
  simp [fastReauthNai]

/-- The username is decorated when the Selected PLMN differs from the HPLMN. -/
@[req "REQ-23003-14.4A-004"]
theorem fastReauthNai_decorated (u : List Char) (imsi : Imsi) (sel : PlmnId)
    (h : sel ≠ imsi.plmn) :
    fastReauthNai (.usernameOnly u) imsi sel =
      homeRealm imsi ++ '!' :: (u ++ '@' :: realmChars "wlan".toList false sel) := by
  simp [fastReauthNai, h]

/-- The Fast Re-authentication NAI takes the form of a NAI `username@realm`
(RFC 4282 clause 2.1) when it is not decorated. -/
theorem fastReauthNai_form (u : List Char) (hu : ∀ c ∈ u, c ≠ '@') (imsi : Imsi) :
    splitAt? '@' (fastReauthNai (.usernameOnly u) imsi imsi.plmn) = some (u, homeRealm imsi) := by
  rw [fastReauthNai_home]
  exact splitAt?_append hu

/-- Example 1 of clause 14.4A. -/
example : String.ofList (fastReauthNai (.usernameOnly "458405627015".toList) exampleImsi
    exampleImsi.plmn) = "458405627015@wlan.mnc015.mcc234.3gppnetwork.org" := by decide

/-- Example 2 of clause 14.4A. -/
example : String.ofList (fastReauthNai
    (.completeNai "458405627015".toList "aaa1.wlan.mnc015.mcc234.3gppnetwork.org".toList)
    exampleImsi exampleImsi.plmn) =
    "458405627015@aaa1.wlan.mnc015.mcc234.3gppnetwork.org" := by decide

/-- Example 3 of clause 14.4A (decorated). -/
example : String.ofList (fastReauthNai (.usernameOnly "458405627015".toList) exampleImsi
    ⟨⟨6, 1, 0⟩, .two 7 1⟩) =
    "wlan.mnc015.mcc234.3gppnetwork.org!458405627015@wlan.mnc071.mcc610.3gppnetwork.org" := by
  decide

/-! ## Clause 14.5: temporary identities -/

/-- An octet. -/
abbrev Octet := Fin 256

/-- Kind of temporary identity. -/
inductive TempKind where
  | pseudonym
  | fastReauth
  deriving DecidableEq, Repr

/-- The single digit prepended to the username of a temporary identity:
AKA pseudonym `2`, AKA fast re-authentication `4`, SIM pseudonym `3`, SIM fast
re-authentication `5`. -/
@[req "REQ-23003-14.5-005" "REQ-23003-14.5-006"]
def tempPrefix : EapMethod → TempKind → Char
  | .aka, .pseudonym => '2'
  | .aka, .fastReauth => '4'
  | .sim, .pseudonym => '3'
  | .sim, .fastReauth => '5'

/-- Recognizes the prefix digit of a temporary identity. -/
def classifyTempPrefix? : Char → Option (EapMethod × TempKind)
  | '2' => some (.aka, .pseudonym)
  | '4' => some (.aka, .fastReauth)
  | '3' => some (.sim, .pseudonym)
  | '5' => some (.sim, .fastReauth)
  | _ => none

theorem classifyTempPrefix?_tempPrefix (m : EapMethod) (k : TempKind) :
    classifyTempPrefix? (tempPrefix m k) = some (m, k) := by
  cases m <;> cases k <;> rfl

theorem tempPrefix_injective : ∀ a b : EapMethod × TempKind,
    tempPrefix a.1 a.2 = tempPrefix b.1 b.2 → a = b := by
  rintro ⟨m, k⟩ ⟨n, l⟩ h
  cases m <;> cases k <;> cases n <;> cases l <;> simp [tempPrefix] at h ⊢

/-- A temporary prefix is never a permanent (IMSI) prefix `0` or `1`. -/
theorem tempPrefix_ne_rootPrefix (m n : EapMethod) (k : TempKind) :
    tempPrefix m k ≠ n.rootPrefix := by
  cases m <;> cases n <;> cases k <;> decide

/-- A temporary identity: the method, the kind and the generated part, a
sequence of octets (UTF-8 except for the reserved octet `FF`). -/
structure TempIdentity where
  method : EapMethod
  kind : TempKind
  body : List Octet
  deriving DecidableEq, Repr

/-- The reserved username: the single octet `FF`, which indicates that no valid
temporary identity exists in the WLAN UE. -/
def reservedNoTempIdentity : List Octet := [255]

/-- The username of a temporary identity as octets: the prefix digit (ASCII)
followed by the generated part. -/
def TempIdentity.usernameOctets (t : TempIdentity) : List Nat :=
  (tempPrefix t.method t.kind).toNat :: t.body.map Fin.val

/-- The generated part follows UTF-8 (RFC 2279, a predicate `utf8` supplied by
the caller) with the single exception of the reserved value `FF`. -/
def TempBodyConforms (utf8 : List Octet → Prop) (body : List Octet) : Prop :=
  utf8 body ∨ body = reservedNoTempIdentity

/-- Octets that follow the UTF-8 transformation format. -/
def IsUtf8Octets (b : List Octet) : Prop :=
  ByteArray.validateUTF8 ⟨(b.map fun o => UInt8.ofNat o.val).toArray⟩ = true

/-- The generated part of a temporary identity is UTF-8, except for the reserved octet
value `FF`. -/
def TempBodyConformsUtf8 (body : List Octet) : Prop := TempBodyConforms IsUtf8Octets body

/-- The generated part is UTF-8 or else exactly the reserved octet `FF`. -/
@[req "REQ-23003-14.5-003"]
theorem tempBodyConformsUtf8_iff (body : List Octet) :
    TempBodyConformsUtf8 body ↔ IsUtf8Octets body ∨ body = [255] := Iff.rfl

/-- A temporary identity takes the form of a NAI username (RFC 4282 clause 2.1, updated
by RFC 7542 clause 2.2): the username octets are UTF-8 text of `atext` characters
forming a `dot-string`. -/
@[req "REQ-23003-14.5-001"]
def TempIdentity.IsNaiUsername (t : TempIdentity) : Prop :=
  ∃ s : String, String.fromUTF8? ⟨(t.usernameOctets.map UInt8.ofNat).toArray⟩ = some s ∧
    s.toList.all FiveGLean.TS23003.Nai.isAtext = true ∧
    FiveGLean.TS23003.Nai.isDotString s.toList = true

/-- The network allocates only identities of the NAI username form (RFC 4282,
clause 2.1): a UTF-8 generated part without `@`, which is not the reserved `FF`
username. `gen` is the generation procedure of clause 6.4.1 of TS 33.234, which
is outside the identity model. -/
@[req "REQ-23003-14.5-004"]
def TempIdentity.Allocatable (gen utf8 : List Octet → Prop) (t : TempIdentity) : Prop :=
  gen t.body ∧ utf8 t.body ∧ t.body ≠ reservedNoTempIdentity ∧ ∀ o ∈ t.body, o.val ≠ 64

theorem TempIdentity.allocatable_conforms {gen utf8 : List Octet → Prop} {t : TempIdentity}
    (h : t.Allocatable gen utf8) : TempBodyConforms utf8 t.body := Or.inl h.2.1

/-- An allocatable identity is never the reserved `FF` identity. -/
theorem TempIdentity.allocatable_ne_reserved {gen utf8 : List Octet → Prop} {t : TempIdentity}
    (h : t.Allocatable gen utf8) : t.body ≠ reservedNoTempIdentity := h.2.2.1

/-- The username octets of a temporary identity are an NAI username: they
contain no `@` octet as long as the generated part has none. -/
theorem TempIdentity.usernameOctets_noAt (t : TempIdentity) (h : ∀ o ∈ t.body, o.val ≠ 64) :
    ∀ n ∈ t.usernameOctets, n ≠ 64 := by
  intro n hn
  rcases List.mem_cons.1 hn with rfl | hm
  · cases t.method <;> cases t.kind <;> decide
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hm
    exact h o ho

/-! ## Clause 14.6: Alternative NAI -/

/-- The realm of the Alternative NAI. -/
def altRealm : List Char := "unreachable.3gppnetwork.org".toList

/-- An Alternative NAI: a non-null username and the fixed realm. -/
@[req "REQ-23003-14.6-004"]
structure AltNai where
  user : List Char
  ne : user ≠ []
  noAt : ∀ c ∈ user, c ≠ '@'

/-- The username is not derived from the IMSI. -/
def AltNai.NotImsiDerived (n : AltNai) : Prop := ¬ ∃ m i, n.user = imsiUser m i

/-- `<any_non_null_string>@unreachable.3gppnetwork.org`. -/
@[req "REQ-23003-14.6-001"]
def AltNai.chars (n : AltNai) : List Char := n.user ++ '@' :: altRealm

/-- The result is `<any_non_null_string>@unreachable.3gppnetwork.org`. -/
@[req "REQ-23003-14.6-005" "REQ-23003-14.6-006"]
theorem AltNai.chars_form (n : AltNai) :
    n.chars = n.user ++ '@' :: "unreachable.3gppnetwork.org".toList := rfl

/-- Reads an Alternative NAI. -/
def parseAltNai? (cs : List Char) : Option AltNai :=
  match splitAt? '@' cs with
  | some (u, r) =>
    if h : u ≠ [] ∧ (∀ c ∈ u, c ≠ '@') then
      if r = altRealm then some ⟨u, h.1, h.2⟩ else none
    else none
  | none => none

theorem parseAltNai?_chars (n : AltNai) : parseAltNai? n.chars = some n := by
  obtain ⟨u, hne, hat⟩ := n
  simp [parseAltNai?, AltNai.chars, splitAt?_append hat, hne]
  exact fun c hc => hat c hc

/-- The Alternative NAI shall not be routable from any AAA server: no AAA
server (`routable`) routes the realm `unreachable.3gppnetwork.org`. -/
@[req "REQ-23003-14.6-002"]
def AltRealmUnroutable (routable : List Char → Prop) : Prop := ¬ routable altRealm

example : String.ofList (AltNai.chars ⟨"user1".toList, by decide, by decide⟩) =
    "user1@unreachable.3gppnetwork.org" := by decide

/-! ## Clause 14.7: W-APN -/

/-- Does `l` contain the sublist `pat` as a factor? -/
def containsSub (pat l : List Char) : Bool :=
  (List.range (l.length + 1)).any fun i => pat.isPrefixOf (l.drop i)

/-- W-APN Network Identifier: a domain name (clause 9.1.1 format) that does not
contain `w-apn.` and does not end in `.3gppnetwork.org` (domain names are
compared without case). -/
@[req "REQ-23003-14.7.1-001"]
def wapnNiOk (ni : List Char) : Bool :=
  isDomainName ni && !containsSub "w-apn.".toList (ni.map Char.toLower) &&
    !(".3gppnetwork.org".toList.isSuffixOf (ni.map Char.toLower))

/-- The reserved Network Identifier for IMS emergency calls. -/
@[req "REQ-23003-14.7.1-007"]
def emergencyNi : List Char := "sos".toList

theorem emergencyNi_ok : wapnNiOk emergencyNi = true := by decide

/-- A Network Identifier that indicates a PDG: the FQDN of a PDG (locally
interpreted as a service request), or a Reserved Service Label alone, or a name
of three or more labels starting with a Reserved Service Label. -/
@[req "REQ-23003-14.7.1-002" "REQ-23003-14.7.1-003" "REQ-23003-14.7.1-004"
  "REQ-23003-14.7.1-005"]
inductive PdgServiceNi (pdgFqdn reserved : List Char → Prop) : List Char → Prop
  | fqdn (ni : List Char) : pdgFqdn ni → PdgServiceNi pdgFqdn reserved ni
  | labelAlone (l : List Char) : reserved l → splitDots l = [l] → PdgServiceNi pdgFqdn reserved l
  | labelThenMore (ni l : List Char) :
      reserved l → (splitDots ni).head? = some l → 3 ≤ (splitDots ni).length →
      PdgServiceNi pdgFqdn reserved ni

/-- Reserved Service Labels and their services are agreed between operators who
have WLAN roaming agreements: two such operators interpret every label alike. -/
@[req "REQ-23003-14.7.1-006"]
def ReservedLabelsAgreed {Op Svc : Type} (roaming : Op → Op → Prop)
    (meaning : Op → List Char → Option Svc) : Prop :=
  ∀ a b, roaming a b → ∀ l, meaning a l = meaning b l

/-- The default W-APN Operator Identifier
`w-apn.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`, with three digit MNC and MCC. -/
def defaultOi (p : PlmnId) : List Char := realmChars "w-apn".toList true p

/-- The default W-APN Operator Identifier has the format
`w-apn.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`, `<MNC>` and `<MCC>` being three
characters long. -/
@[req "REQ-23003-14.7.2-003" "REQ-23003-14.7.2-004" "REQ-23003-14.7.2-005"]
theorem defaultOi_form (p : PlmnId) :
    defaultOi p = "w-apn.mnc".toList ++ p.mnc.toChars3 ++ ".mcc".toList ++ p.mcc.toChars ++
        ".pub.3gppnetwork.org".toList ∧
      p.mnc.toChars3.length = 3 ∧ p.mcc.toChars.length = 3 := by
  obtain ⟨mcc, mnc⟩ := p
  cases mnc <;> exact ⟨rfl, rfl, rfl⟩

/-- A two-digit MNC gets one `0` on the left in the W-APN OI. -/
@[req "REQ-23003-14.7.2-006"]
theorem defaultOi_pads_mnc (mcc : Mcc) (d1 d2 : Digit) :
    defaultOi ⟨mcc, .two d1 d2⟩ = "w-apn.mnc".toList ++ ['0', d1.toChar, d2.toChar] ++
      ".mcc".toList ++ mcc.toChars ++ ".pub.3gppnetwork.org".toList := rfl

/-- The default Operator Identifier is composed of six labels. -/
theorem defaultOi_labels (p : PlmnId) :
    splitDots (defaultOi p) =
      ["w-apn".toList, mncLabel p, mccLabel p, "pub".toList, "3gppnetwork".toList, "org".toList] := by
  rw [defaultOi, realmChars_labels]
  have : splitDots "w-apn".toList = ["w-apn".toList] := by decide
  rw [this]
  simp [tailLabels]

/-- The last three labels are `pub.3gppnetwork.org`. -/
@[req "REQ-23003-14.7.2-001"]
theorem defaultOi_lastThree (p : PlmnId) :
    (splitDots (defaultOi p)).drop 3 = ["pub".toList, "3gppnetwork".toList, "org".toList] := by
  rw [defaultOi_labels]; rfl

/-- The second and third labels together identify the PLMN, two and three digit
MNCs included, provided the MNCs of one MCC do not overlap (clause 2.2). -/
@[req "REQ-23003-14.7.2-002"]
theorem defaultOi_identifies {p q : PlmnId} (hn : p.mcc = q.mcc → ¬ Mnc.Overlaps p.mnc q.mnc)
    (h : ((splitDots (defaultOi p)).drop 1).take 2 = ((splitDots (defaultOi q)).drop 1).take 2) :
    p = q := by
  rw [defaultOi_labels, defaultOi_labels] at h
  simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.cons.injEq, and_true, mncLabel, mccLabel] at h
  have hmnc : p.mnc.padded = q.mnc.padded :=
    digitsToChars_injective (List.append_cancel_left h.1)
  have hmcc : p.mcc.digits = q.mcc.digits :=
    digitsToChars_injective (List.append_cancel_left h.2)
  obtain ⟨⟨a, b, c⟩, pm⟩ := p
  obtain ⟨⟨a', b', c'⟩, qm⟩ := q
  simp only [Mcc.digits, List.cons.injEq, and_true] at hmcc
  obtain ⟨rfl, rfl, rfl⟩ := hmcc
  have hn := hn rfl
  cases pm <;> cases qm <;> simp_all [Mnc.padded, Mnc.Overlaps]

/-- MNC and MCC are coded on exactly three digits. -/
theorem defaultOi_three_digits (p : PlmnId) :
    p.mnc.padded.length = 3 ∧ p.mcc.digits.length = 3 := ⟨Mnc.length_padded _, rfl⟩

/-- A two digit MNC gets one `0` digit inserted at the left side. -/
theorem defaultOi_two_digit_mnc (a b : Digit) (mcc : Mcc) :
    mncLabel ⟨mcc, .two a b⟩ = "mnc".toList ++ digitsToChars [0, a, b] := rfl

/-- The alternative Operator Identifier `w-apn.<valid operator's REALM>`. -/
@[req "REQ-23003-14.7.3-001"]
def altOi (realm : List Char) : List Char := "w-apn".toList ++ '.' :: realm

/-- The REALM of an alternative Operator Identifier is owned by the operator
hosting the PDG, or may belong to the operator of the VPLMN. -/
@[req "REQ-23003-14.7.3-002"]
def AltOiRealmAllowed {Op : Type} (owns : Op → List Char → Prop) (pdgHost vplmn : Op)
    (realm : List Char) : Prop :=
  owns pdgHost realm ∨ owns vplmn realm

/-- The Operator Identifier of a W-APN. -/
inductive WapnOi where
  | default (p : PlmnId)
  | alternative (realm : List Char)

/-- Text of the Operator Identifier. -/
def WapnOi.chars : WapnOi → List Char
  | .default p => defaultOi p
  | .alternative r => altOi r

/-- A W-APN: Network Identifier followed by Operator Identifier. -/
structure Wapn where
  ni : List Char
  oi : WapnOi

/-- The W-APN text `NI.OI`, a FQDN of a PDG. -/
def Wapn.chars (w : Wapn) : List Char := w.ni ++ '.' :: w.oi.chars

/-- Octet coding of the W-APN: a length octet before each label, no terminating
zero length octet. -/
def Wapn.octets (w : Wapn) : List Nat := encodeName w.chars

/-- The maximum length of the encoded W-APN is 100 octets. -/
def Wapn.maxOctets : Nat := 100

theorem Wapn.octets_length (w : Wapn) : w.octets.length = w.chars.length + 1 :=
  encodeName_length _

theorem Wapn.decode_octets (w : Wapn) : decodeName w.octets = some w.chars :=
  decodeName_encodeName _

/-- The structure of the W-APN follows the Name Syntax (RFC 2181, RFC 1035,
RFC 1123), the Network Identifier satisfies clause 14.7.1 and the encoding is
at most 100 octets. -/
@[req "REQ-23003-14.7-001" "REQ-23003-14.7-002" "REQ-23003-14.7-003"]
def Wapn.Valid (w : Wapn) : Prop :=
  IsDomain w.chars ∧ wapnNiOk w.ni = true ∧ w.octets.length ≤ Wapn.maxOctets

theorem IsDomain.wapn_default {ni : List Char} (hni : IsDomain ni) (hlen : ni.length + 40 ≤ 255)
    (p : PlmnId) : IsDomain (Wapn.chars ⟨ni, .default p⟩) := by
  have hoi : IsDomain (defaultOi p) := realmChars_isDomain (by decide) (by decide) true p
  have hl : (defaultOi p).length = 39 := by
    simp [defaultOi, realmChars_length, suffix_length]
  have h : Wapn.chars ⟨ni, .default p⟩ = ni ++ '.' :: defaultOi p := rfl
  rw [h]
  exact IsDomain.append_dot hni hoi (by omega)

/-- Labels of a W-APN contain only letters, digits and hyphens. -/
theorem Wapn.labels_alphabet (w : Wapn) (h : IsDomain w.chars) :
    ∀ l ∈ splitDots w.chars, LabelAlphabet l := h.alphabet

/-- Labels of a W-APN begin and end with a letter or a digit. -/
theorem Wapn.labels_bounds (w : Wapn) (h : IsDomain w.chars) :
    ∀ l ∈ splitDots w.chars, LabelBounds l := h.bounds

/-- The W-APN for IMS emergency calls: the reserved Network Identifier `sos` with
the usual (default) Operator Identifier. -/
@[req "REQ-23003-14.7-004"]
def emergencyWapn (p : PlmnId) : Wapn := ⟨emergencyNi, .default p⟩

/-- Stage 3 specifications may use another W-APN encoding, which then takes
precedence over the octet coding of this clause. -/
@[req "REQ-23003-14.7-005"]
def effectiveEncoding (stage3 : Option (List Char → List Nat)) : List Char → List Nat :=
  stage3.getD encodeName

theorem effectiveEncoding_none : effectiveEncoding none = encodeName := rfl

theorem effectiveEncoding_some (f : List Char → List Nat) : effectiveEncoding (some f) = f := rfl

/-- Reads a W-APN with the default Operator Identifier: the Operator Identifier
has a fixed length of 39 characters. -/
def parseWapnDefault? (isTwo : Bool) (cs : List Char) : Option (List Char × PlmnId) :=
  if 40 ≤ cs.length then
    match cs.drop (cs.length - 40) with
    | '.' :: oi =>
      match parseRealm? "w-apn".toList true isTwo oi with
      | some p => if wapnNiOk (cs.take (cs.length - 40)) then some (cs.take (cs.length - 40), p)
                  else none
      | none => none
    | _ => none
  else none

theorem parseWapnDefault?_chars (ni : List Char) (p : PlmnId) (hni : wapnNiOk ni = true) :
    parseWapnDefault? (decide (p.mnc.length = 2)) (Wapn.chars ⟨ni, .default p⟩) =
      some (ni, p) := by
  have hl : (defaultOi p).length = 39 := by
    simp [defaultOi, realmChars_length, suffix_length]
  have hlen : (Wapn.chars ⟨ni, .default p⟩).length = ni.length + 40 := by
    simp [Wapn.chars, WapnOi.chars, hl]
  have h1 : (Wapn.chars ⟨ni, .default p⟩).length - 40 = ni.length := by omega
  unfold parseWapnDefault?
  have h40 : 40 ≤ (Wapn.chars ⟨ni, .default p⟩).length := by omega
  simp only [h40, ↓reduceIte, h1]
  have h2 : Wapn.chars ⟨ni, .default p⟩ = ni ++ '.' :: defaultOi p := rfl
  rw [h2, List.drop_left' rfl, List.take_left' rfl]
  simp only [defaultOi, parseRealm?_realmChars, hni]
  simp

/-- The emergency W-APN of the official example. -/
example : String.ofList (Wapn.chars (emergencyWapn ⟨⟨3, 4, 5⟩, .two 1 2⟩)) =
    "sos.w-apn.mnc012.mcc345.pub.3gppnetwork.org" := by decide

/-- The default Operator Identifier of the official example. -/
example : String.ofList (defaultOi ⟨⟨3, 4, 5⟩, .two 1 2⟩) =
    "w-apn.mnc012.mcc345.pub.3gppnetwork.org" := by decide

/-- The alternative Operator Identifier of the official example. -/
example : String.ofList (altOi "notareal.com".toList) = "w-apn.notareal.com" := by decide

example : (Wapn.octets (emergencyWapn ⟨⟨3, 4, 5⟩, .two 1 2⟩)).length = 44 := by decide

/-! ## Clause 14.8: emergency realm and emergency NAIs -/

/-- The emergency realm: the home network realm of 14.2 with the label `sos.`
at the beginning of the domain name. -/
@[req "REQ-23003-14.8-001"]
def emergencyRealm (i : Imsi) : List Char := addLabel "sos".toList (homeRealm i)

theorem emergencyRealm_eq (i : Imsi) :
    emergencyRealm i = realmChars "sos.wlan".toList false i.plmn := by
  have : "sos.wlan".toList = "sos".toList ++ '.' :: "wlan".toList := by decide
  simp [emergencyRealm, addLabel, homeRealm, derivStep3, derivStep2, realmChars, this]

/-- The first label of the realm of an emergency NAI: the emergency realm
`sos.wlan` where the PLMN supports it, otherwise the `wlan` realm. -/
def emergencyPrefix (supported : Bool) : List Char :=
  if supported then "sos.wlan".toList else "wlan".toList

/-- The emergency NAI built from the IMSI: the root form of clause 14.3 with the
emergency realm, for PLMNs where the emergency realm is supported. -/
def emergencyRootNai (supported : Bool) (n : FullAuth) : List Char :=
  fullAuthNai (emergencyPrefix supported) n

/-- Where the emergency realm is supported, the Root NAI of clause 14.3 carries
it; elsewhere the NAI is the ordinary Root NAI. -/
@[req "REQ-23003-14.8-002"]
theorem emergencyRootNai_form (n : FullAuth) :
    emergencyRootNai true n =
        imsiUser n.method n.imsi ++ '@' :: emergencyRealm n.imsi ∧
      emergencyRootNai false n = rootNai n := by
  rw [emergencyRealm_eq]
  exact ⟨rfl, rfl⟩

theorem parseFullAuthNai?_emergencyRootNai (n : FullAuth) :
    parseFullAuthNai? "sos.wlan".toList (decide (n.imsi.plmn.mnc.length = 2))
      (emergencyRootNai true n) = some n :=
  parseFullAuthNai?_fullAuthNai _ n

/-- The emergency decorated NAI: the decorated form of clause 14.4, the realm of
`otherrealm` being the emergency realm where it is supported. -/
def emergencyDecoratedNai (supported : Bool) (n : Decorated) : List Char :=
  decoratedNaiWith (emergencyPrefix supported) n

/-- Where the emergency realm is supported, `otherrealm` of the Decorated NAI is
the emergency realm of the selected PLMN; elsewhere the NAI is the ordinary
Decorated NAI. -/
@[req "REQ-23003-14.8-002"]
theorem emergencyDecoratedNai_form (n : Decorated) :
    emergencyDecoratedNai true n = homeRealm n.imsi ++ '!' ::
        (imsiUser n.method n.imsi ++ '@' :: realmChars "sos.wlan".toList false n.visited) ∧
      emergencyDecoratedNai false n = decoratedNai n := ⟨rfl, rfl⟩

/-- Upper-case hexadecimal digit character (MAC addresses are printed in
upper case in the official example). -/
def hexUpperChar (d : HexDigit) : Char :=
  if d.val < 10 then Char.ofNat (48 + d.val) else Char.ofNat (55 + d.val)

theorem HexDigit.ofChar?_hexUpperChar : ∀ d : HexDigit, HexDigit.ofChar? (hexUpperChar d) = some d := by
  decide

/-- `n` as exactly `w` upper-case hexadecimal digits. -/
def hexFixedUpper (w n : Nat) : List Char := (toFixed 16 w n).map hexUpperChar

theorem parseHex_map_hexUpperChar (ds : List HexDigit) :
    parseHex (ds.map hexUpperChar) = some ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [parseHex, List.map_cons, List.mapM_cons, HexDigit.ofChar?_hexUpperChar] at *
    simp [ih]

theorem parseHexFixed_hexFixedUpper (w n : Nat) (h : n < 16 ^ w) :
    parseHexFixed w (hexFixedUpper w n) = some n := by
  simp [parseHexFixed, hexFixedUpper, parseHex_map_hexUpperChar, ofDigitsBE_toFixed,
    Nat.mod_eq_of_lt h]

theorem hexUpperChar_ne_at : ∀ d : HexDigit, hexUpperChar d ≠ '@' := by decide

/-- The identifier of an emergency NAI without IMSI: the IMEI (15 digits) or,
if the IMEI is not available, the MAC address (48 bits). -/
inductive EmergencyId where
  | imei (d : DigitString 15 15)
  | mac (m : Fin (2 ^ 48))
  deriving DecidableEq

/-- `imei<IMEI>` or `mac<MAC>`, the MAC in hexadecimal without separators. -/
def EmergencyId.user : EmergencyId → List Char
  | .imei d => "imei".toList ++ d.toChars
  | .mac m => "mac".toList ++ hexFixedUpper 12 m.val

theorem EmergencyId.user_ne_at (e : EmergencyId) : ∀ c ∈ e.user, c ≠ '@' := by
  intro c hc
  cases e with
  | imei d =>
    simp only [user, List.mem_append] at hc
    rcases hc with h | h
    · revert c; decide
    · exact digits_ne_at _ c h
  | mac m =>
    simp only [user, List.mem_append, hexFixedUpper, List.mem_map] at hc
    rcases hc with h | ⟨d, _, rfl⟩
    · revert c; decide
    · exact hexUpperChar_ne_at d

/-- `imei<IMEI>@sos.wlan.mnc<visitedMNC>.mcc<visitedMCC>.3gppnetwork.org`, or
`mac<MAC>@sos.wlan...` if the IMEI is not available. The realm is built from the
PLMN selected by network selection, with MNC and MCC on three digits. -/
def emergencyIdNai (e : EmergencyId) (visited : PlmnId) : List Char :=
  e.user ++ '@' :: realmChars "sos.wlan".toList false visited

/-- The realm of that NAI codes MNC and MCC on three characters. -/
@[req "REQ-23003-14.8-005"]
theorem emergencyIdNai_three_digits (e : EmergencyId) (visited : PlmnId) :
    emergencyIdNai e visited = e.user ++ '@' :: ("sos.wlan.mnc".toList ++ visited.mnc.toChars3 ++
        ".mcc".toList ++ visited.mcc.toChars ++ ".3gppnetwork.org".toList) ∧
      visited.mnc.toChars3.length = 3 ∧ visited.mcc.toChars.length = 3 := by
  obtain ⟨mcc, mnc⟩ := visited
  cases mnc <;> exact ⟨rfl, rfl, rfl⟩

/-- A two-digit MNC gets one `0` on the left in the realm of that NAI. -/
@[req "REQ-23003-14.8-006"]
theorem emergencyIdNai_pads_mnc (e : EmergencyId) (mcc : Mcc) (d1 d2 : Digit) :
    emergencyIdNai e ⟨mcc, .two d1 d2⟩ = e.user ++ '@' :: ("sos.wlan.mnc".toList ++
      ['0', d1.toChar, d2.toChar] ++ ".mcc".toList ++ mcc.toChars ++
      ".3gppnetwork.org".toList) := rfl

/-- The exact format without IMSI: built with the IMEI, or, if the IMEI is not available,
with the MAC address. -/
def emergencyIdNaiFor (imei : Option (DigitString 15 15)) (mac : Fin (2 ^ 48))
    (visited : PlmnId) : List Char :=
  match imei with
  | some d => emergencyIdNai (.imei d) visited
  | none => emergencyIdNai (.mac mac) visited

/-- The two formats: `imei<IMEI>@sos.wlan.mnc<MNC>.mcc<MCC>.3gppnetwork.org`,
and `mac<MAC>@...` when no IMEI is available. -/
@[req "REQ-23003-14.8-004"]
theorem emergencyIdNaiFor_format (d : DigitString 15 15) (mac : Fin (2 ^ 48))
    (visited : PlmnId) :
    emergencyIdNaiFor (some d) mac visited = "imei".toList ++ d.toChars ++ '@' ::
        ("sos.wlan.mnc".toList ++ visited.mnc.toChars3 ++ ".mcc".toList ++ visited.mcc.toChars ++
          ".3gppnetwork.org".toList) ∧
      emergencyIdNaiFor none mac visited = "mac".toList ++ hexFixedUpper 12 mac.val ++ '@' ::
        ("sos.wlan.mnc".toList ++ visited.mnc.toChars3 ++ ".mcc".toList ++ visited.mcc.toChars ++
          ".3gppnetwork.org".toList) := ⟨rfl, rfl⟩

/-- The NAI built with the IMEI or the MAC address is the emergency NAI only
when no IMSI is available; `none` means that this rule does not apply. -/
@[req "REQ-23003-14.8-003"]
def emergencyNaiWithoutImsi (imsi : Option Imsi) (id : EmergencyId) (visited : PlmnId) :
    Option (List Char) :=
  match imsi with
  | some _ => none
  | none => some (emergencyIdNai id visited)

/-- Reads an emergency NAI without IMSI. -/
def parseEmergencyIdNai? (isTwo : Bool) (cs : List Char) : Option (EmergencyId × PlmnId) := do
  let (u, r) ← splitAt? '@' cs
  let p ← parseRealm? "sos.wlan".toList false isTwo r
  match stripPrefix? "imei".toList u with
  | some ds => (DigitString.parse? 15 15 ds).map (fun d => (EmergencyId.imei d, p))
  | none =>
    match stripPrefix? "mac".toList u with
    | some hs =>
      (parseHexFixed 12 hs).bind fun n =>
        if h : n < 2 ^ 48 then some (EmergencyId.mac ⟨n, h⟩, p) else none
    | none => none

theorem parseEmergencyIdNai?_emergencyIdNai (e : EmergencyId) (v : PlmnId) :
    parseEmergencyIdNai? (decide (v.mnc.length = 2)) (emergencyIdNai e v) = some (e, v) := by
  unfold parseEmergencyIdNai? emergencyIdNai
  rw [splitAt?_append e.user_ne_at]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [parseRealm?_realmChars]
  simp only [Option.bind_some]
  cases e with
  | imei d =>
    simp only [EmergencyId.user]
    rw [stripPrefix?_append]
    dsimp only
    rw [DigitString.parse?_toChars]
    rfl
  | mac m =>
    have hm : m.val < 16 ^ 12 := m.isLt
    have hn : ∀ x : List Char, stripPrefix? "imei".toList ("mac".toList ++ x) = none := by
      intro x
      have e1 : "imei".toList = ['i', 'm', 'e', 'i'] := by decide
      have e2 : "mac".toList = ['m', 'a', 'c'] := by decide
      simp [stripPrefix?, e1, e2]
    simp only [EmergencyId.user]
    rw [hn, stripPrefix?_append]
    dsimp only
    rw [parseHexFixed_hexFixedUpper 12 m.val hm]
    simp

/-- Official example: IMEI. -/
example : String.ofList (emergencyIdNai
    (.imei ⟨[2, 1, 9, 5, 5, 1, 2, 8, 8, 8, 8, 8, 8, 8, 8], by decide⟩) ⟨⟨3, 4, 5⟩, .two 1 2⟩) =
    "imei219551288888888@sos.wlan.mnc012.mcc345.3gppnetwork.org" := by decide

/-- Official example: MAC address 44-45-53-54-00-AB. -/
example : String.ofList (emergencyIdNai (.mac ⟨0x4445535400AB, by decide⟩) ⟨⟨3, 4, 5⟩, .two 1 2⟩) =
    "mac4445535400AB@sos.wlan.mnc012.mcc345.3gppnetwork.org" := by decide

/-- Official example of the emergency realm. -/
example : String.ofList (emergencyRealm exampleImsi) = "sos.wlan.mnc015.mcc234.3gppnetwork.org" := by
  decide

/-! ## Executable tests -/

#guard String.ofList (rootNai ⟨.aka, exampleImsi⟩) ==
  "0234150999999999@wlan.mnc015.mcc234.3gppnetwork.org"
#guard (parseRootNai? true "1234150999999999@wlan.mnc015.mcc234.3gppnetwork.org".toList).isSome
#guard (parseRootNai? true "2234150999999999@wlan.mnc015.mcc234.3gppnetwork.org".toList).isNone
#guard (parseRootNai? true "0234150999999999@wlan.mnc015.mcc234.pub.3gppnetwork.org".toList).isNone
#guard (parseDecoratedNai? true true
  ("wlan.mnc015.mcc234.3gppnetwork.org!0234150999999999@wlan.mnc071.mcc610.3gppnetwork.org".toList)
  ).isSome
#guard (parseAltNai? "x@unreachable.3gppnetwork.org".toList).isSome
#guard (parseAltNai? "@unreachable.3gppnetwork.org".toList).isNone
#guard (parseAltNai? "x@other.org".toList).isNone
#guard wapnNiOk "sos".toList
#guard !wapnNiOk "w-apn.foo".toList
#guard !wapnNiOk "x.3gppnetwork.org".toList
#guard (parseWapnDefault? true "sos.w-apn.mnc012.mcc345.pub.3gppnetwork.org".toList).isSome
#guard (encodeName "ab.c".toList) == [2, 97, 98, 1, 99]
#guard decodeName [2, 97, 98, 1, 99] == some "ab.c".toList
#guard (parseEmergencyIdNai? true
  "mac4445535400AB@sos.wlan.mnc012.mcc345.3gppnetwork.org".toList).isSome
#guard (parseEmergencyIdNai? true
  "imei21955128888888@sos.wlan.mnc012.mcc345.3gppnetwork.org".toList).isNone
/-! ## NAI form of the 5GS NAIs (clauses 28.7.2, 28.7.3 and 28.7.5) -/

/-- The NAI of a SUPI containing a network specific identifier takes the form
`username@realm` of a NAI. -/
@[req "REQ-23003-28.7.2-001" "REQ-23003-28.7.2-002"]
def SupiNaiConforms (n : Nai.SupiNai) : Prop := IsNaiForm (Nai.SupiNai.toChars n)

/-- The SUCI of a network specific identifier SUPI `s` takes the form `username@realm` of a
NAI, with the realm part of `s`. -/
@[req "REQ-23003-28.7.3-001" "REQ-23003-28.7.3-002"]
def SuciNaiOfNsiConforms (s : Nai.SupiNai) (n : Nai.SuciNai) : Prop :=
  IsNaiForm (Nai.UserRealm.toChars n) ∧ n.realm = s.realm

/-- The Alternative NAI takes the form of a NAI. -/
@[req "REQ-23003-28.7.5-001"]
def AlternativeNaiConforms (n : Nai.AlternativeNai) : Prop := IsNaiForm n.toNai.toChars

/-- The NAI of a 5G-GUTI takes the form `username@realm` of a NAI. -/
@[req "REQ-23003-28.7.8-001"]
def GutiNaiConforms (n : Nai.GutiNai) : Prop := IsNaiForm (Nai.GutiNai.toChars n)

/-- The decorated NAI of a SUCI, `Homerealm!username@otherrealm`, takes the form of a NAI,
whatever the use case specific labels `pre` are. -/
@[req "REQ-23003-28.7.9.1-001"]
def DecoratedSuciNaiConforms {pre : List Char} (d : Nai.DecoratedSuciNai pre) : Prop :=
  IsNaiForm (Nai.DecoratedNai.toChars d)

/-- The NAI of a UP-PRUK ID takes the form `username@realm` of a NAI. -/
@[req "REQ-23003-28.7.10-001"]
def UpPrukNaiConforms (n : Nai.UpPrukNai) : Prop := IsNaiForm (Nai.NetNai.toChars n)

/-- The NAI a UE uses for 5G NSWO is `<username>@5gc-nswo.[nid<NID>.]mnc<MNC>.mcc<MCC>.3gppnetwork.org`
and takes the form of a NAI; the username is empty for an anonymous SUPI. -/
@[req "REQ-23003-28.7.12-001"]
def NswoNaiConforms (username : List Char) (net : Nai.NetId) : Prop :=
  username = [] ∨ IsNaiForm (Nai.nswoNaiChars username net)

/-- The SUPI containing a GCI takes the form `username@realm` of a NAI. -/
@[req "REQ-23003-28.15.2-001" "REQ-23003-28.15.2-002"]
def GciSupiConforms (g : Nai.Gci) (realm : List Char) : Prop :=
  IsNaiForm (Nai.SupiNai.toChars (g.supi realm))

/-- The SUCI containing a GCI takes the form `username@realm` of a NAI, its realm identical to
the realm of the SUPI. -/
@[req "REQ-23003-28.15.5-001" "REQ-23003-28.15.5-002"]
def GciSuciConforms (g : Nai.Gci) (realm : List Char) : Prop :=
  IsNaiForm (Nai.UserRealm.toChars (g.suci realm)) ∧ (g.suci realm).realm = (g.supi realm).realm

/-- The SUPI containing a GLI takes the form `username@realm` of a NAI. -/
@[req "REQ-23003-28.16.2-001" "REQ-23003-28.16.2-002"]
def GliSupiConforms (g : Nai.Gli) (realm : List Char) : Prop :=
  IsNaiForm (Nai.SupiNai.toChars (g.supi realm))

/-- The SUCI containing a GLI takes the form `username@realm` of a NAI, its realm identical to
the realm of the SUPI. -/
@[req "REQ-23003-28.16.5-001" "REQ-23003-28.16.5-002"]
def GliSuciConforms (g : Nai.Gli) (realm : List Char) : Prop :=
  IsNaiForm (Nai.UserRealm.toChars (g.suci realm)) ∧ (g.suci realm).realm = (g.supi realm).realm

end FiveGLean.TS23003.Wlan
