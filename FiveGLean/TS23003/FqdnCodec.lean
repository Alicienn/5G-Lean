/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn

/-!
# Codec helpers for the dotted names of TS 23.003 clauses 20 to 27 and annexes C and E

Support module of `Misc20to27` and `Annexes`. It does not formalize a clause
by itself.

* `breakAt` and `splitDots`: splitting a character list at a delimiter, with
  the lemmas needed by the round trip theorems of the printers and parsers.
* `joinDots` lemmas for the label lists of `Basic.lean`.
* `PlmnTail`: the very common tail `mnc<MNC>.mcc<MCC><post>` of an FQDN, with
  printer, parser and both round trip theorems.
* `IsFqdn`: a label-level validity predicate for an FQDN (RFC 1035 and
  RFC 1123 labels, at most 255 octets).
* Upper-case hexadecimal printing (some examples of the specification use
  upper-case hexadecimal digits).

Status: formalized (no clause of its own). Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Fqdn

open FiveGLean.TS23003

/-! ## Splitting at a delimiter -/

/-- Splits a list at the first occurrence of `c`: the part before and the part after. -/
def breakAt (c : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | x :: xs =>
    if x = c then some ([], xs)
    else (breakAt c xs).map fun r => (x :: r.1, r.2)

theorem breakAt_append (c : Char) (xs ys : List Char) (h : ∀ x ∈ xs, x ≠ c) :
    breakAt c (xs ++ c :: ys) = some (xs, ys) := by
  induction xs with
  | nil => simp [breakAt]
  | cons x xs ih =>
    have hx : x ≠ c := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    simp [breakAt, hx, this]

theorem breakAt_sound {c : Char} {l a b : List Char} (h : breakAt c l = some (a, b)) :
    a ++ c :: b = l ∧ ∀ x ∈ a, x ≠ c := by
  induction l generalizing a b with
  | nil => simp [breakAt] at h
  | cons x xs ih =>
    unfold breakAt at h
    split at h
    · rename_i hx
      cases h
      simp [hx]
    · rename_i hx
      cases hr : breakAt c xs with
      | none => simp [hr] at h
      | some r =>
        simp [hr] at h
        obtain ⟨h1, h2⟩ := h
        subst h1; subst h2
        obtain ⟨e1, e2⟩ := ih hr
        refine ⟨by simp [e1], ?_⟩
        intro y hy
        simp at hy
        rcases hy with rfl | hy
        · exact hx
        · exact e2 y hy

/-- Splits at every dot. The result is never empty. -/
def splitDots : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = '.' then [] :: splitDots cs
    else match splitDots cs with
      | [] => [[c]]
      | h :: t => (c :: h) :: t

theorem splitDots_ne_nil (l : List Char) : splitDots l ≠ [] := by
  induction l with
  | nil => simp [splitDots]
  | cons c cs ih =>
    unfold splitDots
    split
    · simp
    · split
      · simp
      · simp

theorem splitDots_append_dot (l t : List Char) (hl : ∀ c ∈ l, c ≠ '.') :
    splitDots (l ++ '.' :: t) = l :: splitDots t := by
  induction l with
  | nil => simp [splitDots]
  | cons c cs ih =>
    have hc : c ≠ '.' := hl c (by simp)
    have := ih (fun y hy => hl y (by simp [hy]))
    simp only [List.cons_append, splitDots, hc, ite_false, this]

theorem splitDots_dotfree (l : List Char) (hl : ∀ c ∈ l, c ≠ '.') : splitDots l = [l] := by
  induction l with
  | nil => simp [splitDots]
  | cons c cs ih =>
    have hc : c ≠ '.' := hl c (by simp)
    have := ih (fun y hy => hl y (by simp [hy]))
    simp only [splitDots, hc, ite_false, this]

theorem splitDots_joinDots (ls : List (List Char)) (hne : ls ≠ [])
    (hl : ∀ l ∈ ls, ∀ c ∈ l, c ≠ '.') : splitDots (joinDots ls) = ls := by
  induction ls with
  | nil => exact absurd rfl hne
  | cons l ls ih =>
    cases ls with
    | nil => simpa [joinDots] using splitDots_dotfree l (hl l (by simp))
    | cons l2 ls2 =>
      have h1 : joinDots (l :: l2 :: ls2) = l ++ '.' :: joinDots (l2 :: ls2) := rfl
      rw [h1, splitDots_append_dot l _ (hl l (by simp)),
        ih (by simp) (fun x hx => hl x (by simp [hx]))]

theorem joinDots_splitDots (l : List Char) : joinDots (splitDots l) = l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    unfold splitDots
    split
    · rename_i hc
      have hne := splitDots_ne_nil cs
      cases hs : splitDots cs with
      | nil => exact absurd hs hne
      | cons h t =>
        rw [hs] at ih
        have : joinDots ([] :: h :: t) = '.' :: joinDots (h :: t) := rfl
        simp [this, ih, hc]
    · rename_i hc
      cases hs : splitDots cs with
      | nil => exact absurd hs (splitDots_ne_nil cs)
      | cons h t =>
        rw [hs] at ih
        show joinDots ((c :: h) :: t) = c :: cs
        cases t with
        | nil => simp [joinDots] at ih ⊢; simp [ih]
        | cons y ys =>
          have e1 : joinDots ((c :: h) :: y :: ys) = c :: h ++ '.' :: joinDots (y :: ys) := rfl
          have e2 : joinDots (h :: y :: ys) = h ++ '.' :: joinDots (y :: ys) := rfl
          rw [e1]
          rw [e2] at ih
          simp [ih]

/-- Labels followed by a dot each. -/
def dotAfter (ls : List (List Char)) : List Char := ls.flatMap (· ++ ['.'])

/-- Labels preceded by a dot each. -/
def dotBefore (ls : List (List Char)) : List Char := ls.flatMap ('.' :: ·)

theorem joinDots_cons (l : List Char) (ls : List (List Char)) :
    joinDots (l :: ls) = l ++ dotBefore ls := by
  induction ls generalizing l with
  | nil => simp [joinDots, dotBefore]
  | cons y ys ih =>
    have : joinDots (l :: y :: ys) = l ++ '.' :: joinDots (y :: ys) := rfl
    rw [this, ih y]
    simp [dotBefore]

theorem joinDots_append (xs ys : List (List Char)) (hy : ys ≠ []) :
    joinDots (xs ++ ys) = dotAfter xs ++ joinDots ys := by
  induction xs with
  | nil => simp [dotAfter]
  | cons x xs ih =>
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hy
    have e : joinDots (x :: (xs ++ y :: ys)) = x ++ '.' :: joinDots (xs ++ y :: ys) := by
      cases xs <;> rfl
    rw [List.cons_append, e, ih]
    simp [dotAfter]

/-! ## FQDN validity -/

/-- `s` is a fully qualified domain name: a non-empty list of DNS labels
(RFC 1035 clause 2.3.1, RFC 1123 clause 2.1) joined by dots, at most 255
octets long (clause 19.4.2.1). -/
@[req "REQ-23003-19.2-001" "REQ-23003-19.4.2.1-001"]
def IsFqdn (s : List Char) : Prop :=
  ∃ ls : List (List Char), ls ≠ [] ∧ joinDots ls = s ∧
    (∀ l ∈ ls, isDnsLabel l = true) ∧ s.length ≤ 255

theorem Digit.toChar_alnum : ∀ d : Digit, d.toChar.isAlphanum = true := by decide

theorem digitsToChars_alnum (ds : List Digit) : ∀ c ∈ digitsToChars ds, c.isAlphanum = true := by
  intro c hc
  simp only [digitsToChars, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  exact Digit.toChar_alnum d

theorem digitsToChars_ne_dot (ds : List Digit) : ∀ c ∈ digitsToChars ds, c ≠ '.' := by
  intro c hc
  simp only [digitsToChars, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  have : ∀ d : Digit, d.toChar ≠ '.' := by decide
  exact this d

/-! ## The tail `mnc<MNC>.mcc<MCC><post>` -/

theorem labels_length (p : PlmnId) : p.labels.length = 13 := by
  simp [PlmnId.labels, Mnc.toChars3, Mcc.toChars, digitsToChars_length, Mnc.length_padded,
    Mcc.digits]

/-- The label `mnc<MNC>` (MNC padded to three digits). -/
def mncLabel (p : PlmnId) : List Char := "mnc".toList ++ p.mnc.toChars3

/-- The label `mcc<MCC>`. -/
def mccLabel (p : PlmnId) : List Char := "mcc".toList ++ p.mcc.toChars

theorem labels_eq (p : PlmnId) : p.labels = mncLabel p ++ '.' :: mccLabel p := by
  simp [PlmnId.labels, mncLabel, mccLabel]

theorem mncLabel_length (p : PlmnId) : (mncLabel p).length = 6 := by
  simp [mncLabel, Mnc.toChars3, digitsToChars_length, Mnc.length_padded]

theorem mccLabel_length (p : PlmnId) : (mccLabel p).length = 6 := by
  simp [mccLabel, Mcc.toChars, digitsToChars_length, Mcc.digits]

theorem mncLabel_isDnsLabel (p : PlmnId) : isDnsLabel (mncLabel p) = true := by
  obtain ⟨mcc, mnc⟩ := p
  cases mnc with
  | two a b =>
    simp [isDnsLabel, mncLabel, Mnc.toChars3, Mnc.padded, digitsToChars, List.getLast?_cons,
      Digit.toChar_alnum]
  | three a b c =>
    simp [isDnsLabel, mncLabel, Mnc.toChars3, Mnc.padded, digitsToChars, List.getLast?_cons,
      Digit.toChar_alnum]

theorem mccLabel_isDnsLabel (p : PlmnId) : isDnsLabel (mccLabel p) = true := by
  obtain ⟨⟨a, b, c⟩, mnc⟩ := p
  simp [isDnsLabel, mccLabel, Mcc.toChars, Mcc.digits, digitsToChars, List.getLast?_cons,
    Digit.toChar_alnum]

theorem Mnc.toChars3_of_parse3? {t : Bool} {cs : List Char} {m : Mnc}
    (h : Mnc.parse3? t cs = some m) : m.toChars3 = cs := by
  unfold Mnc.parse3? at h
  split at h
  · rename_i a b c hp
    have e := digitsToChars_of_parseDigits hp
    split at h
    · split at h
      · rename_i ha
        cases h
        subst ha
        simpa [Mnc.toChars3, Mnc.padded] using e
      · cases h
    · cases h
      simpa [Mnc.toChars3, Mnc.padded] using e
  · cases h

theorem parseLabels?_sound {t : Bool} {cs : List Char} {p : PlmnId}
    (h : PlmnId.parseLabels? t cs = some p) : p.labels = cs := by
  unfold PlmnId.parseLabels? at h
  cases h1 : stripPrefix? ['m', 'n', 'c'] cs with
  | none => simp [h1] at h
  | some r =>
    cases h2 : Mnc.parse3? t (r.take 3) with
    | none => simp [h1, h2] at h
    | some mnc =>
      cases h3 : stripPrefix? ['.', 'm', 'c', 'c'] (r.drop 3) with
      | none => simp [h1, h2, h3] at h
      | some r2 =>
        cases h4 : Mcc.parse? r2 with
        | none => simp [h1, h2, h3, h4] at h
        | some mcc =>
          simp [h1, h2, h3, h4] at h
          subst h
          have e1 := eq_of_stripPrefix? h1
          have e3 := eq_of_stripPrefix? h3
          have e2 := Mnc.toChars3_of_parse3? h2
          have e4 := Mcc.toChars_of_parse? h4
          simp only [PlmnId.labels]
          rw [e2, e4, ← e1]
          have a1 : "mnc".toList = ['m', 'n', 'c'] := rfl
          have a2 : ".mcc".toList = ['.', 'm', 'c', 'c'] := rfl
          rw [a1, a2, List.append_assoc, List.append_assoc, e3, List.take_append_drop]

/-- Prints the tail `mnc<MNC>.mcc<MCC>` followed by `post`. -/
def printTail (post : List Char) (p : PlmnId) : List Char := p.labels ++ post

/-- Reads the tail `mnc<MNC>.mcc<MCC>` followed by exactly `post`. -/
def parseTail? (post : List Char) (isTwo : Bool) (cs : List Char) : Option PlmnId :=
  match PlmnId.parseLabels? isTwo (cs.take 13) with
  | some p => if cs.drop 13 = post then some p else none
  | none => none

theorem parseTail?_printTail (post : List Char) (p : PlmnId) :
    parseTail? post (decide (p.mnc.length = 2)) (printTail post p) = some p := by
  have hl := labels_length p
  have e1 : (printTail post p).take 13 = p.labels := by
    simp only [printTail]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have e2 : (printTail post p).drop 13 = post := by
    simp only [printTail]
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]
  simp [parseTail?, e1, e2, PlmnId.parseLabels?_labels]

theorem printTail_of_parseTail? {post cs : List Char} {t : Bool} {p : PlmnId}
    (h : parseTail? post t cs = some p) : printTail post p = cs := by
  unfold parseTail? at h
  cases h1 : PlmnId.parseLabels? t (cs.take 13) with
  | none => simp [h1] at h
  | some q =>
    simp only [h1] at h
    split at h
    · rename_i hd
      cases h
      rw [printTail, parseLabels?_sound h1, ← hd]
      exact List.take_append_drop 13 cs
    · cases h

/-- Two different tails never parse the same text. -/
theorem parseTail?_other {post post' : List Char} (hne : post ≠ post') (t : Bool) (p : PlmnId) :
    parseTail? post' t (printTail post p) = none := by
  cases h : parseTail? post' t (printTail post p) with
  | none => rfl
  | some q =>
    have := printTail_of_parseTail? h
    simp only [printTail] at this
    have hl := labels_length p
    have hq := labels_length q
    have := List.append_inj this (by omega)
    exact absurd this.2.symm hne

/-! ## Label lists of an FQDN -/

/-- The labels of `pre ++ [mnc<MNC>, mcc<MCC>] ++ post`. -/
def plmnLabels (pre post : List String) (p : PlmnId) : List (List Char) :=
  pre.map String.toList ++ [mncLabel p, mccLabel p] ++ post.map String.toList

theorem joinDots_plmnLabels (pre post : List String) (p : PlmnId) :
    joinDots (plmnLabels pre post p) =
      dotAfter (pre.map String.toList) ++ p.labels ++ dotBefore (post.map String.toList) := by
  unfold plmnLabels
  rw [List.append_assoc, joinDots_append _ _ (by simp), labels_eq]
  simp only [List.cons_append, List.nil_append]
  have h2 : joinDots (mncLabel p :: (mccLabel p :: post.map String.toList)) =
      mncLabel p ++ '.' :: (mccLabel p ++ dotBefore (post.map String.toList)) := by
    have : joinDots (mncLabel p :: mccLabel p :: post.map String.toList) =
        mncLabel p ++ '.' :: joinDots (mccLabel p :: post.map String.toList) := rfl
    rw [this, joinDots_cons]
  rw [h2]
  simp

/-! ## Upper-case hexadecimal -/

/-- Upper-case ASCII of a hexadecimal digit list. -/
def hexToCharsUpper (ds : List HexDigit) : List Char := (hexToChars ds).map Char.toUpper

theorem HexDigit.ofChar?_toUpper : ∀ d : HexDigit,
    HexDigit.ofChar? (HexDigit.toChar d).toUpper = some d := by decide

theorem parseHex_hexToCharsUpper (ds : List HexDigit) :
    parseHex (hexToCharsUpper ds) = some ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [parseHex, hexToCharsUpper, hexToChars, List.map_cons, List.mapM_cons,
      HexDigit.ofChar?_toUpper] at ih ⊢
    simp only [ih]
    rfl

/-- `n` as exactly `w` upper-case hexadecimal digits. -/
def hexFixedUpper (w n : Nat) : List Char := hexToCharsUpper (toFixed 16 w n)

theorem hexToCharsUpper_length (ds : List HexDigit) : (hexToCharsUpper ds).length = ds.length := by
  simp [hexToCharsUpper, hexToChars_length]

@[simp] theorem hexFixedUpper_length (w n : Nat) : (hexFixedUpper w n).length = w := by
  simp [hexFixedUpper, hexToCharsUpper_length]

theorem parseHexFixed_hexFixedUpper (w n : Nat) (h : n < 16 ^ w) :
    parseHexFixed w (hexFixedUpper w n) = some n := by
  simp [parseHexFixed, hexFixedUpper, hexToCharsUpper_length, parseHex_hexToCharsUpper, ofDigitsBE_toFixed,
    Nat.mod_eq_of_lt h]

/-! ## Fixed-width fields -/

/-- Reads exactly `n` characters: the field and the rest. -/
def readN (n : Nat) (cs : List Char) : Option (List Char × List Char) :=
  if n ≤ cs.length then some (cs.take n, cs.drop n) else none

theorem readN_append (n : Nat) (xs ys : List Char) (h : xs.length = n) :
    readN n (xs ++ ys) = some (xs, ys) := by
  subst h
  simp [readN]

theorem readN_sound {n : Nat} {cs a b : List Char} (h : readN n cs = some (a, b)) :
    a ++ b = cs ∧ a.length = n := by
  unfold readN at h
  split at h
  · rename_i hn
    cases h
    exact ⟨List.take_append_drop n cs, by simp; omega⟩
  · cases h

end FiveGLean.TS23003.Fqdn
