/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec


/-!
# TS 23.003 foundations: digits, hexadecimal, fixed-width numbers, text codecs

Shared building blocks for the identities of TS 23.003. This module does not
formalize a clause by itself; it provides the vocabulary used by every other
`FiveGLean.TS23003` module.

Conventions:

* Textual formats (FQDN, NAI, URI) are modelled over `List Char`. A `String`
  wrapper is `String.ofList`, and `String.toList_ofList` turns every round trip
  over `List Char` into a round trip over `String`.
* A parser for a textual format has type `List Char → Option α`; every printer
  `α → List Char` ships the theorem `parse (print x) = some x` and, where the
  format is canonical, the converse `parse s = some x → print x = s`.
* Hexadecimal digits are printed in lower case. The parsers accept both cases
  (DNS names are case-insensitive, RFC 4343), so the converse round trip holds
  for lower-case inputs only.
* Fixed-width fields are natural numbers bounded by `2 ^ n` (`Fin (2 ^ n)`),
  which keeps `decide`, `omega` and arithmetic proofs simple.

Status: formalized (no clause of its own).
-/

namespace FiveGLean.TS23003

/-! ## Decimal digits -/

/-- A decimal digit `0..9`. -/
abbrev Digit := Fin 10

/-- A hexadecimal digit `0..15`. -/
abbrev HexDigit := Fin 16

/-- The ASCII character of a decimal digit. -/
def Digit.toChar (d : Digit) : Char := Char.ofNat (48 + d.val)

/-- Reads one decimal digit. -/
def Digit.ofChar? (c : Char) : Option Digit :=
  if h : 48 ≤ c.toNat ∧ c.toNat < 58 then some ⟨c.toNat - 48, by omega⟩ else none

theorem Digit.ofChar?_toChar : ∀ d : Digit, Digit.ofChar? d.toChar = some d := by decide

theorem Digit.toChar_of_ofChar? {c : Char} {d : Digit} (h : Digit.ofChar? c = some d) :
    d.toChar = c := by
  unfold Digit.ofChar? at h
  split at h
  · rename_i hc
    cases h
    show Char.ofNat (48 + (c.toNat - 48)) = c
    rw [show 48 + (c.toNat - 48) = c.toNat by omega]
    exact Char.ofNat_toNat c
  · cases h

/-- Prints a list of decimal digits. -/
def digitsToChars (ds : List Digit) : List Char := ds.map Digit.toChar

/-- Reads a list of decimal digits (the whole input must be digits). -/
def parseDigits (cs : List Char) : Option (List Digit) := cs.mapM Digit.ofChar?

theorem parseDigits_digitsToChars (ds : List Digit) :
    parseDigits (digitsToChars ds) = some ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [parseDigits, digitsToChars, List.map_cons, List.mapM_cons,
      Digit.ofChar?_toChar] at *
    simp [ih]

theorem digitsToChars_of_parseDigits {cs : List Char} {ds : List Digit}
    (h : parseDigits cs = some ds) : digitsToChars ds = cs := by
  induction cs generalizing ds with
  | nil => simp [parseDigits] at h; subst h; rfl
  | cons c cs ih =>
    simp only [parseDigits, List.mapM_cons] at h
    cases hc : Digit.ofChar? c with
    | none => simp [hc] at h
    | some d =>
      cases hcs : cs.mapM Digit.ofChar? with
      | none => simp [hc, hcs] at h
      | some ds' =>
        simp [hc, hcs] at h
        subst h
        simp [digitsToChars, Digit.toChar_of_ofChar? hc, ← ih hcs]

theorem digitsToChars_length (ds : List Digit) : (digitsToChars ds).length = ds.length := by
  simp [digitsToChars]

theorem digitsToChars_injective : Function.Injective digitsToChars := by
  intro a b h
  have := parseDigits_digitsToChars a
  rw [h, parseDigits_digitsToChars] at this
  exact (Option.some.inj this).symm

/-! ## Hexadecimal digits -/

/-- The lower-case ASCII character of a hexadecimal digit. -/
def HexDigit.toChar (d : HexDigit) : Char :=
  if d.val < 10 then Char.ofNat (48 + d.val) else Char.ofNat (87 + d.val)

/-- Reads one hexadecimal digit, either case. -/
def HexDigit.ofChar? (c : Char) : Option HexDigit :=
  let n := c.toNat
  if h : 48 ≤ n ∧ n < 58 then some ⟨n - 48, by omega⟩
  else if h : 97 ≤ n ∧ n < 103 then some ⟨n - 87, by omega⟩
  else if h : 65 ≤ n ∧ n < 71 then some ⟨n - 55, by omega⟩
  else none

theorem HexDigit.ofChar?_toChar : ∀ d : HexDigit, HexDigit.ofChar? d.toChar = some d := by
  decide

/-- Is `c` a lower-case hexadecimal digit (`0-9a-f`)? -/
def isLowerHex (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Prints a list of hexadecimal digits in lower case. -/
def hexToChars (ds : List HexDigit) : List Char := ds.map HexDigit.toChar

/-- Reads a list of hexadecimal digits, either case. -/
def parseHex (cs : List Char) : Option (List HexDigit) := cs.mapM HexDigit.ofChar?

theorem parseHex_hexToChars (ds : List HexDigit) : parseHex (hexToChars ds) = some ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [parseHex, hexToChars, List.map_cons, List.mapM_cons,
      HexDigit.ofChar?_toChar] at *
    simp [ih]

theorem hexToChars_length (ds : List HexDigit) : (hexToChars ds).length = ds.length := by
  simp [hexToChars]

/-! ## Fixed-width big-endian numerals in any base -/

/-- The `w` least significant base-`b` digits of `n`, most significant first. -/
def toFixed (b : Nat) [NeZero b] : Nat → Nat → List (Fin b)
  | 0, _ => []
  | w + 1, n => toFixed b w (n / b) ++ [⟨n % b, Nat.mod_lt _ (Nat.pos_of_neZero b)⟩]

/-- The value of a big-endian list of base-`b` digits. -/
def ofDigitsBE (b : Nat) (ds : List (Fin b)) : Nat :=
  ds.foldl (fun acc d => acc * b + d.val) 0

theorem ofDigitsBE_append_singleton (b : Nat) (ds : List (Fin b)) (d : Fin b) :
    ofDigitsBE b (ds ++ [d]) = ofDigitsBE b ds * b + d.val := by
  simp [ofDigitsBE, List.foldl_append]

@[simp] theorem toFixed_length (b : Nat) [NeZero b] (w n : Nat) :
    (toFixed b w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [toFixed, ih]

theorem ofDigitsBE_toFixed (b : Nat) [NeZero b] (w n : Nat) :
    ofDigitsBE b (toFixed b w n) = n % b ^ w := by
  induction w generalizing n with
  | zero => simp [toFixed, ofDigitsBE, Nat.mod_one]
  | succ w ih =>
    rw [toFixed, ofDigitsBE_append_singleton, ih, Nat.pow_succ', Nat.mod_mul]
    simp only
    rw [Nat.mul_comm, Nat.add_comm]

theorem ofDigitsBE_lt (b : Nat) (ds : List (Fin b)) : ofDigitsBE b ds < b ^ ds.length := by
  obtain ⟨rs, rfl⟩ : ∃ rs, ds = rs.reverse := ⟨ds.reverse, by simp⟩
  induction rs with
  | nil => simp [ofDigitsBE]
  | cons d rs ih =>
    rw [List.reverse_cons, ofDigitsBE_append_singleton, List.length_append,
      List.length_singleton, Nat.pow_succ]
    have hd := d.isLt
    have : ofDigitsBE b rs.reverse + 1 ≤ b ^ rs.reverse.length := ih
    have h2 : (ofDigitsBE b rs.reverse + 1) * b ≤ b ^ rs.reverse.length * b :=
      Nat.mul_le_mul_right _ this
    rw [Nat.succ_mul] at h2
    omega

theorem toFixed_ofDigitsBE (b : Nat) [NeZero b] (ds : List (Fin b)) :
    toFixed b ds.length (ofDigitsBE b ds) = ds := by
  obtain ⟨rs, rfl⟩ : ∃ rs, ds = rs.reverse := ⟨ds.reverse, by simp⟩
  induction rs with
  | nil => rfl
  | cons d rs ih =>
    have hb := Nat.pos_of_neZero b
    rw [List.reverse_cons, ofDigitsBE_append_singleton, List.length_append,
      List.length_singleton, toFixed]
    have h1 : (ofDigitsBE b rs.reverse * b + d.val) / b = ofDigitsBE b rs.reverse := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt d.isLt, Nat.zero_add]
    have h2 : (ofDigitsBE b rs.reverse * b + d.val) % b = d.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.isLt]
    rw [h1, ih]
    congr 2
    exact Fin.ext h2

theorem toFixed_injective (b : Nat) [NeZero b] (w : Nat) {m n : Nat}
    (hm : m < b ^ w) (hn : n < b ^ w) (h : toFixed b w m = toFixed b w n) : m = n := by
  have := congrArg (ofDigitsBE b) h
  rwa [ofDigitsBE_toFixed, ofDigitsBE_toFixed, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at this

/-- `n` printed as exactly `w` lower-case hexadecimal digits. -/
def hexFixed (w n : Nat) : List Char := hexToChars (toFixed 16 w n)

/-- `n` printed as exactly `w` decimal digits. -/
def decFixed (w n : Nat) : List Char := digitsToChars (toFixed 10 w n)

/-- Reads exactly `w` hexadecimal digits as a number. -/
def parseHexFixed (w : Nat) (cs : List Char) : Option Nat :=
  if cs.length = w then (parseHex cs).map (ofDigitsBE 16) else none

/-- Reads exactly `w` decimal digits as a number. -/
def parseDecFixed (w : Nat) (cs : List Char) : Option Nat :=
  if cs.length = w then (parseDigits cs).map (ofDigitsBE 10) else none

theorem parseHexFixed_hexFixed (w n : Nat) (h : n < 16 ^ w) :
    parseHexFixed w (hexFixed w n) = some n := by
  simp [parseHexFixed, hexFixed, hexToChars_length, parseHex_hexToChars, ofDigitsBE_toFixed,
    Nat.mod_eq_of_lt h]

theorem parseDecFixed_decFixed (w n : Nat) (h : n < 10 ^ w) :
    parseDecFixed w (decFixed w n) = some n := by
  simp [parseDecFixed, decFixed, digitsToChars_length, parseDigits_digitsToChars,
    ofDigitsBE_toFixed, Nat.mod_eq_of_lt h]

@[simp] theorem hexFixed_length (w n : Nat) : (hexFixed w n).length = w := by
  simp [hexFixed, hexToChars_length]

@[simp] theorem decFixed_length (w n : Nat) : (decFixed w n).length = w := by
  simp [decFixed, digitsToChars_length]

/-- A number below `16 ^ w` printed on `w + 1` hexadecimal digits starts with a
`0`. -/
theorem hexFixed_succ_of_lt (w n : Nat) (h : n < 16 ^ w) :
    hexFixed (w + 1) n = '0' :: hexFixed w n := by
  have key : ∀ (w n : Nat), n < 16 ^ w → toFixed 16 (w + 1) n = 0 :: toFixed 16 w n := by
    intro w
    induction w with
    | zero =>
      intro n hn
      obtain rfl : n = 0 := by omega
      rfl
    | succ w ih =>
      intro n hn
      have hq : n / 16 < 16 ^ w := by
        rw [Nat.pow_succ] at hn
        omega
      conv => lhs; unfold toFixed
      rw [ih _ hq]
      conv => rhs; unfold toFixed
      rfl
  unfold hexFixed
  rw [key w n h]
  rfl

/-! ## Character classes and generic text helpers -/

/-- Does `pre` start `l`? If so, return the rest. -/
def stripPrefix? (pre l : List Char) : Option (List Char) :=
  if pre.isPrefixOf l then some (l.drop pre.length) else none

theorem stripPrefix?_append (pre rest : List Char) :
    stripPrefix? pre (pre ++ rest) = some rest := by
  simp [stripPrefix?, List.isPrefixOf_iff_prefix]

theorem eq_of_stripPrefix? {pre l rest : List Char} (h : stripPrefix? pre l = some rest) :
    pre ++ rest = l := by
  unfold stripPrefix? at h
  split at h
  · rename_i hp
    cases h
    rw [List.isPrefixOf_iff_prefix] at hp
    obtain ⟨t, rfl⟩ := hp
    simp
  · cases h

/-- Lower-case ASCII letter. -/
def isLowerAlpha (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'

/-- ASCII letter or digit. -/
def isAlnum (c : Char) : Bool := c.isAlphanum

/-- A DNS label as in RFC 1035 clause 2.3.1 with the RFC 1123 clause 2.1
relaxation (a label may start with a digit): 1 to 63 letters, digits or
hyphens, starting and ending with a letter or digit. -/
def isDnsLabel (l : List Char) : Bool :=
  match l.head?, l.getLast? with
  | some a, some z =>
    l.length ≤ 63 && l.all (fun c => c.isAlphanum || c == '-') && a.isAlphanum && z.isAlphanum
  | _, _ => false

/-- A domain name as in RFC 1035 / RFC 1123: dot-separated DNS labels, at most
255 octets in total. -/
def isDomainName (s : List Char) : Bool :=
  s.length ≤ 255 && (s.splitOn '.').all isDnsLabel

/-- Joins labels with dots. -/
def joinDots : List (List Char) → List Char
  | [] => []
  | [l] => l
  | l :: ls => l ++ '.' :: joinDots ls

/-! ## Decimal digit lists used as numbers of variable length -/

/-- A decimal string of `lo..hi` digits where every digit is significant
(leading zeros matter, as for the Routing Indicator or the MSIN). -/
def DigitString (lo hi : Nat) := { ds : List Digit // lo ≤ ds.length ∧ ds.length ≤ hi }

instance (lo hi : Nat) : DecidableEq (DigitString lo hi) :=
  inferInstanceAs (DecidableEq (Subtype _))

instance (lo hi : Nat) : Repr (DigitString lo hi) where
  reprPrec s _ := repr (String.ofList (digitsToChars s.val))

/-- Prints a digit string. -/
def DigitString.toChars {lo hi : Nat} (s : DigitString lo hi) : List Char := digitsToChars s.val

/-- Reads a digit string with a length check. -/
def DigitString.parse? (lo hi : Nat) (cs : List Char) : Option (DigitString lo hi) :=
  match parseDigits cs with
  | some ds => if h : lo ≤ ds.length ∧ ds.length ≤ hi then some ⟨ds, h⟩ else none
  | none => none

theorem DigitString.parse?_toChars {lo hi : Nat} (s : DigitString lo hi) :
    DigitString.parse? lo hi s.toChars = some s := by
  simp [DigitString.parse?, DigitString.toChars, parseDigits_digitsToChars, s.property]
  rfl

theorem DigitString.toChars_of_parse? {lo hi : Nat} {cs : List Char} {s : DigitString lo hi}
    (h : DigitString.parse? lo hi cs = some s) : s.toChars = cs := by
  unfold DigitString.parse? at h
  split at h
  · rename_i ds hds
    split at h
    · cases h; exact digitsToChars_of_parseDigits hds
    · cases h
  · cases h

/-- Builds a digit string from a `String` literal, checked at elaboration time
when used with `decide`. -/
def DigitString.ofString? (lo hi : Nat) (s : String) : Option (DigitString lo hi) :=
  DigitString.parse? lo hi s.toList

end FiveGLean.TS23003
