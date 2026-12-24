/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Http
import FiveGLean.TS26512.Caching

/-!
# TS 29.500: Custom HTTP headers (clauses 5.2.3.1, 5.2.3.2)

Computable model of the 3GPP SBI custom HTTP header syntax rules (clause 5.2.3.1)
and the 21 mandatory-to-support `3gpp-Sbi-*` custom headers (Table 5.2.3.2.1-1,
clauses 5.2.3.2.2 through 5.2.3.2.23; clause 5.2.3.2.18 is void):

* Clause 5.2.3.1: RFC 9110 `token` / `tchar` disallowed delimiter set,
  case-insensitive `HEXDIG`, strict percent-encoding/decoding with round-trip
  proof, ABNF rule-naming rules, `"3gpp-Sbi-"` header-name prefix rule, trimmed
  header value rule, and HTTP/2 binary header framing predicate;
* Clauses 5.2.3.2.2-5.2.3.2.23: typed values for all 21 custom headers,
  computable ABNF parsers and printers, and machine-checked round-trip proofs;
* Clause 5.2.3.2.1 (Table 5.2.3.2.1-1): `mandatoryCustomHeaders` catalog,
  `CustomHeaderContext`, `CustomHeaderViolation`, and computable checkers over
  `HttpRequest` and `HttpResponse` from `FiveGLean.TS29500.Http`.
-/

namespace FiveGLean.TS29500.ReqHeaders

open FiveGLean.Spec FiveGLean.TS29500

/-! ## Reducible string and character helpers -/

/-- Reducible `String.all` defined directly over `String.toList`. -/
def strAll (s : String) (p : Char → Bool) : Bool :=
  s.toList.all p

/-- Reducible prefix check on `Char` lists. -/
def charsStartsWith : List Char → List Char → Bool
  | [], _ => true
  | p :: ps, c :: cs => p == c && charsStartsWith ps cs
  | _ :: _, [] => false

/-- Reducible prefix check on `String`. -/
def strHasPrefix (s pref : String) : Bool :=
  charsStartsWith pref.toList s.toList

/-- Reducible suffix check on `String`. -/
def strEndsWith (s suf : String) : Bool :=
  charsStartsWith suf.toList.reverse s.toList.reverse

/-- Reducible ASCII lowercase conversion for a single character. -/
def toLowerAsciiChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Reducible ASCII lowercase conversion for a string. -/
def toLowerAscii (s : String) : String :=
  String.ofList (s.toList.map toLowerAsciiChar)

/-- Whether a character is horizontal whitespace (`SP` or `HTAB`). -/
def isOwsChar (c : Char) : Bool :=
  c == ' ' || c == '\t'

/-- Whether a character is an ASCII decimal digit (`0`-`9`). -/
def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/-- Whether a character is an ASCII letter (`A`-`Z` or `a`-`z`). -/
def isAsciiAlpha (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

/-- Whether a character is an ASCII alphanumeric character. -/
def isAsciiAlphaNum (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c

/-- Unpack `strAll` into membership over `String.toList`. -/
theorem strAll_mem {s : String} {p : Char → Bool} (h : strAll s p = true) :
    ∀ c ∈ s.toList, p c = true :=
  List.all_eq_true.mp h

/-- Strip leading horizontal whitespace characters. -/
def dropLeadingWs : List Char → List Char
  | [] => []
  | c :: cs => if isOwsChar c then dropLeadingWs cs else c :: cs

/-- Strip leading and trailing horizontal whitespace characters. -/
def trimWsChars (cs : List Char) : List Char :=
  (dropLeadingWs (dropLeadingWs cs).reverse).reverse

/-- Trim leading and trailing horizontal whitespace from a string. -/
def trimWsStr (s : String) : String :=
  String.ofList (trimWsChars s.toList)

theorem dropLeadingWs_of_not_ws_head {c : Char} {cs : List Char} (h : isOwsChar c = false) :
    dropLeadingWs (c :: cs) = c :: cs := by
  simp [dropLeadingWs, h]

theorem trimWsChars_of_no_ws (cs : List Char) (h : ∀ c ∈ cs, isOwsChar c = false) :
    trimWsChars cs = cs := by
  have hd : ∀ l, (∀ c ∈ l, isOwsChar c = false) → dropLeadingWs l = l := by
    intro l hl
    cases l with
    | nil => rfl
    | cons x xs => exact dropLeadingWs_of_not_ws_head (hl x (by simp))
  unfold trimWsChars
  rw [hd cs h, hd cs.reverse (fun c hc => h c (by simpa using hc)), List.reverse_reverse]

theorem trimWsChars_cons_space (cs : List Char) :
    trimWsChars (' ' :: cs) = trimWsChars cs := by
  simp [trimWsChars, dropLeadingWs, isOwsChar]

theorem getLastD_eq_getLast_cons (c : Char) (rest : List Char) :
    rest.getLastD c = (c :: rest).getLast (by simp) := by
  induction rest generalizing c with
  | nil => simp
  | cons r rs ih =>
    have h1 : (r :: rs).getLastD c = rs.getLastD r := by
      cases rs with | nil => simp [List.getLastD] | cons r2 rs2 => simp [List.getLastD]
    rw [h1, ih r]
    simp [List.getLast_cons]

theorem getLast?_append_ne_nil {α : Type} (l₁ l₂ : List α) (h : l₂ ≠ []) :
    (l₁ ++ l₂).getLast? = l₂.getLast? := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => cases l₂ with | nil => exact (h rfl).elim | cons _ _ => simp
    | cons y ys => simpa [List.cons_append] using ih

theorem trimWsChars_of_ends_non_ws (cs : List Char)
    (h : match cs with
         | [] => True
         | c :: rest => isOwsChar c = false ∧ isOwsChar (rest.getLastD c) = false) :
    trimWsChars cs = cs := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    obtain ⟨hhead, hlast⟩ := h
    have hd1 : dropLeadingWs (c :: rest) = c :: rest := dropLeadingWs_of_not_ws_head hhead
    unfold trimWsChars
    rw [hd1]
    cases hr : (c :: rest).reverse with
    | nil => exact (List.reverse_ne_nil_iff.mpr (by simp) hr).elim
    | cons l ls =>
      have hl : l = rest.getLastD c := by
        have hgl : (c :: rest).getLast (by simp) = l := by
          rw [← List.head_reverse (by simp : (c :: rest).reverse ≠ [])]
          simp [hr]
        rw [← hgl, getLastD_eq_getLast_cons]
      have hd2 : dropLeadingWs (l :: ls) = l :: ls :=
        dropLeadingWs_of_not_ws_head (by rw [hl]; exact hlast)
      rw [hd2, ← hr, List.reverse_reverse]

theorem trimWsChars_of_ends (cs : List Char) {a b : Char}
    (h1 : cs.head? = some a) (h2 : cs.getLast? = some b)
    (hw1 : isOwsChar a = false) (hw2 : isOwsChar b = false) :
    trimWsChars cs = cs := by
  apply trimWsChars_of_ends_non_ws
  cases cs with
  | nil => simp at h1
  | cons c rest =>
    simp at h1; subst h1
    refine ⟨hw1, ?_⟩
    rw [getLastD_eq_getLast_cons]
    have hgl : (c :: rest).getLast? = some ((c :: rest).getLast (by simp)) :=
      List.getLast?_eq_some_getLast (by simp)
    rw [hgl] at h2
    cases h2
    exact hw2

theorem trimWsChars_append_ends (p q : List Char) {a b : Char}
    (hp : p.head? = some a) (hq : q.getLast? = some b)
    (hwa : isOwsChar a = false) (hwb : isOwsChar b = false) :
    trimWsChars (p ++ q) = p ++ q := by
  apply trimWsChars_of_ends (p ++ q) (a := a) (b := b)
  · cases p with | nil => simp at hp | cons x xs => simpa using hp
  · cases q with
    | nil => simp at hq
    | cons y ys =>
      rw [getLast?_append_ne_nil p (y :: ys) (by simp)]
      exact hq
  · exact hwa
  · exact hwb

/-- Convenience wrapper for proving `trimWsChars s.toList = s.toList` on `s = a ++ b`. -/
theorem trimWsChars_str_append_ends (a b : String) {c1 c2 : Char}
    (ha : a.toList.head? = some c1) (hb : b.toList.getLast? = some c2)
    (hw1 : isOwsChar c1 = false) (hw2 : isOwsChar c2 = false) :
    trimWsChars (a ++ b).toList = (a ++ b).toList := by
  rw [String.toList_append]
  exact trimWsChars_append_ends a.toList b.toList ha hb hw1 hw2

/-- Helper: `s1 ++ s2` contains no `ch` when neither operand does. -/
theorem append_no_char {a b : String} {ch : Char}
    (ha : ∀ c ∈ a.toList, c ≠ ch) (hb : ∀ c ∈ b.toList, c ≠ ch) :
    ∀ c ∈ (a ++ b).toList, c ≠ ch := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

/-- Helper: `s1 ++ s2` has no horizontal whitespace when neither operand does. -/
theorem append_no_ws {a b : String}
    (ha : ∀ c ∈ a.toList, isOwsChar c = false) (hb : ∀ c ∈ b.toList, isOwsChar c = false) :
    ∀ c ∈ (a ++ b).toList, isOwsChar c = false := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

/-! ## Delimiter splitting and joining helpers -/

/-- Break a character list at the first occurrence of `sep`. -/
def breakAtChar (sep : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if c = sep then some ([], cs)
    else (breakAtChar sep cs).map (fun r => (c :: r.1, r.2))

theorem breakAtChar_append (sep : Char) (a b : List Char) (h : ∀ c ∈ a, c ≠ sep) :
    breakAtChar sep (a ++ sep :: b) = some (a, b) := by
  induction a with
  | nil => simp [breakAtChar]
  | cons x xs ih =>
    simp [breakAtChar, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem breakAtChar_free (sep : Char) (a : List Char) (h : ∀ c ∈ a, c ≠ sep) :
    breakAtChar sep a = none := by
  induction a with
  | nil => simp [breakAtChar]
  | cons x xs ih =>
    simp [breakAtChar, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- Split a character list on every occurrence of `sep`. Never returns `[]`. -/
def splitOnChar (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = sep then [] :: splitOnChar sep cs
    else match splitOnChar sep cs with
      | [] => [[c]]
      | h :: t => (c :: h) :: t

theorem splitOnChar_ne_nil (sep : Char) (a : List Char) : splitOnChar sep a ≠ [] := by
  induction a with
  | nil => simp [splitOnChar]
  | cons c cs _ =>
    unfold splitOnChar
    split
    · simp
    · split <;> simp

theorem splitOnChar_append_sep (sep : Char) (a b : List Char) (h : ∀ c ∈ a, c ≠ sep) :
    splitOnChar sep (a ++ sep :: b) = a :: splitOnChar sep b := by
  induction a with
  | nil => simp [splitOnChar]
  | cons x xs ih =>
    simp only [List.cons_append, splitOnChar, h x (by simp), ite_false,
      ih (fun y hy => h y (by simp [hy]))]

theorem splitOnChar_free (sep : Char) (a : List Char) (h : ∀ c ∈ a, c ≠ sep) :
    splitOnChar sep a = [a] := by
  induction a with
  | nil => simp [splitOnChar]
  | cons x xs ih =>
    simp only [splitOnChar, h x (by simp), ite_false, ih (fun y hy => h y (by simp [hy]))]

/-- Split a string on `sep` and trim horizontal whitespace from each segment. -/
def splitTrim (sep : Char) (s : String) : List String :=
  (splitOnChar sep s.toList).map (fun p => String.ofList (trimWsChars p))

/-- Join strings with a separator string. -/
def joinSep (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinSep sep xs

theorem splitTrim_joinSep_of_ne_space (sep : Char) (hsep : sep ≠ ' ') (xs : List String)
    (hne : xs ≠ [])
    (hfree : ∀ x ∈ xs, ∀ c ∈ x.toList, c ≠ sep)
    (htrim : ∀ x ∈ xs, trimWsChars x.toList = x.toList) :
    splitTrim sep (joinSep (String.ofList [sep, ' ']) xs) = xs := by
  have hcons : ∀ (l : List Char),
      (splitOnChar sep (' ' :: l)).map trimWsChars = (splitOnChar sep l).map trimWsChars := by
    intro l
    have hsp : splitOnChar sep (' ' :: l) =
        match splitOnChar sep l with
        | [] => [[' ']]
        | h :: t => (' ' :: h) :: t := by
      simp [splitOnChar, hsep.symm]
    rw [hsp]
    cases h : splitOnChar sep l with
    | nil => exact (splitOnChar_ne_nil sep l h).elim
    | cons hd tl => simp [trimWsChars_cons_space]
  have haux : ∀ (ys : List String), ys ≠ [] →
      (∀ y ∈ ys, ∀ c ∈ y.toList, c ≠ sep) →
      (∀ y ∈ ys, trimWsChars y.toList = y.toList) →
      (splitOnChar sep (joinSep (String.ofList [sep, ' ']) ys).toList).map trimWsChars =
        ys.map String.toList := by
    intro ys
    induction ys with
    | nil => intro h; exact (h rfl).elim
    | cons y rest ih =>
      intro _ hf ht
      cases rest with
      | nil =>
        have h1 := splitOnChar_free sep y.toList (hf y (by simp))
        simp [joinSep, h1, ht y (by simp)]
      | cons z zs =>
        have hj : (joinSep (String.ofList [sep, ' ']) (y :: z :: zs)).toList =
            y.toList ++ sep :: (' ' :: (joinSep (String.ofList [sep, ' ']) (z :: zs)).toList) := by
          simp [joinSep, String.toList_append]
        rw [hj, splitOnChar_append_sep sep y.toList _ (hf y (by simp))]
        simp only [List.map_cons, ht y (by simp), hcons]
        rw [ih (by simp) (fun a ha => hf a (by simp [ha])) (fun a ha => ht a (by simp [ha]))]
        simp
  unfold splitTrim
  have hmap := haux xs hne hfree htrim
  calc
    (splitOnChar sep (joinSep (String.ofList [sep, ' ']) xs).toList).map
        (fun p => String.ofList (trimWsChars p))
      = ((splitOnChar sep (joinSep (String.ofList [sep, ' ']) xs).toList).map trimWsChars).map
          String.ofList := by simp [List.map_map]
    _ = (xs.map String.toList).map String.ofList := by rw [hmap]
    _ = xs := by simp [List.map_map]

/-- Split on `";"`, trimming horizontal whitespace around each segment. -/
def splitSemiTrim (s : String) : List String := splitTrim ';' s

/-- Split on `"&"`, trimming horizontal whitespace around each segment. -/
def splitAmpTrim (s : String) : List String := splitTrim '&' s

/-- Split on single space `' '`. -/
def splitSpace (s : String) : List String :=
  (splitOnChar ' ' s.toList).map String.ofList

/-- Strip a fixed prefix from a character list. -/
def stripPrefixChars : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | p :: ps, c :: cs => if p = c then stripPrefixChars ps cs else none
  | _ :: _, [] => none

theorem stripPrefixChars_append (p rest : List Char) :
    stripPrefixChars p (p ++ rest) = some rest := by
  induction p with
  | nil => simp [stripPrefixChars]
  | cons x xs ih => simp [stripPrefixChars, ih]

/-- Remove surrounding double quotes `"` from a character list, if present. -/
def unquoteChars (cs : List Char) : Option (List Char) :=
  match cs with
  | '"' :: rest =>
    match rest.reverse with
    | '"' :: midRev => some midRev.reverse
    | _ => none
  | _ => none

/-- Wrap a character list in double quotes `"`. -/
def quoteChars (cs : List Char) : List Char :=
  '"' :: cs ++ ['"']

theorem unquoteChars_quoteChars (cs : List Char) :
    unquoteChars (quoteChars cs) = some cs := by
  simp [unquoteChars, quoteChars]

/-- Remove surrounding double quotes from a string. -/
def unquoteStr (s : String) : Option String :=
  (unquoteChars s.toList).map String.ofList

theorem unquoteStr_quote (s : String) : unquoteStr ("\"" ++ s ++ "\"") = some s := by
  unfold unquoteStr
  have hl : ("\"" ++ s ++ "\"").toList = quoteChars s.toList := by
    simp [quoteChars, String.toList_append]
  rw [hl, unquoteChars_quoteChars]
  simp

/-- Parse a `key=value` pair separated by the first `'='`. -/
def parseEqPair (s : String) : Option (String × String) :=
  (breakAtChar '=' s.toList).map (fun (k, v) =>
    (String.ofList (trimWsChars k), String.ofList (trimWsChars v)))

/-- Parse a `key: value` pair separated by the first `':'`. -/
def parseColonPair (s : String) : Option (String × String) :=
  (breakAtChar ':' s.toList).map (fun (k, v) =>
    (String.ofList (trimWsChars k), String.ofList (trimWsChars v)))

theorem parseEqPair_print (k v : String)
    (hk : ∀ c ∈ k.toList, c ≠ '=')
    (hkt : trimWsChars k.toList = k.toList)
    (hvt : trimWsChars v.toList = v.toList) :
    parseEqPair (k ++ "=" ++ v) = some (k, v) := by
  unfold parseEqPair
  have hl : (k ++ "=" ++ v).toList = k.toList ++ '=' :: v.toList := by
    simp [String.toList_append]
  rw [hl, breakAtChar_append '=' k.toList v.toList hk]
  simp [hkt, hvt]

theorem parseColonPair_print (k v : String)
    (hk : ∀ c ∈ k.toList, c ≠ ':')
    (hkt : trimWsChars k.toList = k.toList)
    (hvt : trimWsChars v.toList = v.toList) :
    parseColonPair (k ++ ": " ++ v) = some (k, v) := by
  unfold parseColonPair
  have hl : (k ++ ": " ++ v).toList = k.toList ++ ':' :: (' ' :: v.toList) := by
    simp [String.toList_append]
  rw [hl, breakAtChar_append ':' k.toList (' ' :: v.toList) hk]
  simp [hkt, trimWsChars_cons_space, hvt]

/-! ## Canonical decimal number codec with round-trip proof -/

/-- Decimal digit value (`'0'`-`'9'`). -/
def decDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat) else none

/-- Decimal digit character for `n % 10`. -/
def decDigitChar (n : Nat) : Char :=
  match n % 10 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

theorem decDigitVal_decDigitChar (n : Nat) (hn : n < 10) :
    decDigitVal (decDigitChar n) = some n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

/-- Render a natural number as canonical base-10 characters (no leading zeros except `"0"`). -/
def printNatCharsAux : Nat → List Char → List Char
  | 0, acc => acc
  | n + 1, acc =>
    have : (n + 1) / 10 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
    printNatCharsAux ((n + 1) / 10) (decDigitChar ((n + 1) % 10) :: acc)
termination_by n => n

/-- Canonical base-10 character list of a natural number. -/
def printNatChars (n : Nat) : List Char :=
  if n == 0 then ['0'] else printNatCharsAux n []

/-- Parse a non-empty list of base-10 digits into a `Nat`. -/
def parseNatDigits (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
    match decDigitVal c with
    | some d => parseNatDigits (acc * 10 + d) cs
    | none => none

/-- Parse a non-empty base-10 unsigned integer from characters. -/
def parseNatChars : List Char → Option Nat
  | [] => none
  | c :: cs =>
    match decDigitVal c with
    | some d => parseNatDigits d cs
    | none => none

private theorem printNatCharsAux_length (m : Nat) :
    ∀ r, (printNatCharsAux m r).length = (printNatCharsAux m []).length + r.length := by
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro r
    cases m with
    | zero => simp [printNatCharsAux]
    | succ j =>
      have hd : (j + 1) / 10 < j + 1 := Nat.div_lt_self (Nat.succ_pos j) (by decide)
      have h1 := ihm ((j + 1) / 10) hd (decDigitChar ((j + 1) % 10) :: r)
      have h2 := ihm ((j + 1) / 10) hd [decDigitChar ((j + 1) % 10)]
      rw [printNatCharsAux, h1, printNatCharsAux, h2]
      simp only [List.length_cons, List.length_nil]
      omega

private theorem printNatCharsAux_nonempty (m : Nat) :
    ∀ r, 0 < m → ∃ c cs, printNatCharsAux m r = c :: cs := by
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro r hm
    cases m with
    | zero => omega
    | succ j =>
      rw [printNatCharsAux]
      by_cases hj : (j + 1) / 10 = 0
      · rw [hj, printNatCharsAux]; exact ⟨_, r, rfl⟩
      · exact ihm _ (Nat.div_lt_self (Nat.succ_pos j) (by decide)) _ (Nat.pos_of_ne_zero hj)

theorem parseNatDigits_printNatCharsAux (n : Nat) :
    ∀ (rest : List Char) (acc : Nat), parseNatDigits acc (printNatCharsAux n rest) =
      parseNatDigits (acc * 10 ^ (printNatCharsAux n []).length + n) rest := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro rest acc
    cases n with
    | zero => simp [printNatCharsAux]
    | succ k =>
      have hdiv : (k + 1) / 10 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      have hmod : (k + 1) % 10 < 10 := Nat.mod_lt _ (by decide)
      have hlen : (printNatCharsAux (k + 1) []).length =
          (printNatCharsAux ((k + 1) / 10) []).length + 1 := by
        rw [printNatCharsAux, printNatCharsAux_length]; simp
      rw [printNatCharsAux, ih _ hdiv]
      simp only [parseNatDigits, decDigitVal_decDigitChar _ hmod, hlen, Nat.pow_succ]
      congr 1
      have hdm : (k + 1) / 10 * 10 + (k + 1) % 10 = k + 1 := by omega
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, hdm]

theorem parseNatChars_printNatChars (n : Nat) :
    parseNatChars (printNatChars n) = some n := by
  cases n with
  | zero => decide
  | succ k =>
    have hne : ((k + 1) == 0) = false := by
      cases h : ((k + 1) == 0) with
      | false => rfl
      | true => have := eq_of_beq h; omega
    unfold printNatChars
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨c, cs, hcs⟩ := printNatCharsAux_nonempty (k + 1) [] (Nat.succ_pos k)
    have hparse_eq : parseNatChars (c :: cs) = parseNatDigits 0 (c :: cs) := by
      simp only [parseNatChars, parseNatDigits, Nat.zero_mul, Nat.zero_add]
    rw [hcs, hparse_eq, ← hcs, parseNatDigits_printNatCharsAux]
    simp [parseNatDigits]

/-- Print a natural number as canonical base-10 string. -/
def printNat (n : Nat) : String :=
  String.ofList (printNatChars n)

/-- Parse a non-empty base-10 unsigned integer from string. -/
def parseNatExact (s : String) : Option Nat :=
  parseNatChars s.toList

theorem parseNatExact_printNat (n : Nat) : parseNatExact (printNat n) = some n := by
  simp [parseNatExact, printNat, parseNatChars_printNatChars]

private theorem printNatCharsAux_all_digits (m : Nat) :
    ∀ acc, (∀ c ∈ acc, isAsciiDigit c = true) →
      ∀ c ∈ printNatCharsAux m acc, isAsciiDigit c = true := by
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro acc hacc c hc
    cases m with
    | zero => exact hacc c (by simpa [printNatCharsAux] using hc)
    | succ j =>
      rw [printNatCharsAux] at hc
      apply ihm _ (Nat.div_lt_self (Nat.succ_pos j) (by decide)) _ _ c hc
      intro x hx
      simp at hx
      rcases hx with rfl | hx
      · have hm : (j + 1) % 10 < 10 := Nat.mod_lt _ (by decide)
        unfold decDigitChar
        generalize (j + 1) % 10 = k at hm
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
        | _ + 10 => omega
      · exact hacc x hx

theorem printNatChars_all_digits (n : Nat) :
    ∀ c ∈ printNatChars n, isAsciiDigit c = true := by
  unfold printNatChars
  split
  · intro c hc; simp at hc; subst hc; decide
  · exact printNatCharsAux_all_digits n [] (by simp)

theorem asciiDigit_facts {c : Char} (h : isAsciiDigit c = true) :
    isOwsChar c = false ∧ c ≠ ';' ∧ c ≠ '-' ∧ c ≠ '/' ∧ c ≠ ':' := by
  simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have hle : '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat :=
    ⟨Char.le_def.mp h.1, Char.le_def.mp h.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [isOwsChar]
    exact ⟨fun he => by rw [he] at hle; exact (by decide : ¬('0'.toNat ≤ ' '.toNat ∧ ' '.toNat ≤ '9'.toNat)) hle,
           fun he => by rw [he] at hle; exact (by decide : ¬('0'.toNat ≤ '\t'.toNat ∧ '\t'.toNat ≤ '9'.toNat)) hle⟩
  · intro he; rw [he] at hle; exact (by decide : ¬('0'.toNat ≤ ';'.toNat ∧ ';'.toNat ≤ '9'.toNat)) hle
  · intro he; rw [he] at hle; exact (by decide : ¬('0'.toNat ≤ '-'.toNat ∧ '-'.toNat ≤ '9'.toNat)) hle
  · intro he; rw [he] at hle; exact (by decide : ¬('0'.toNat ≤ '/'.toNat ∧ '/'.toNat ≤ '9'.toNat)) hle
  · intro he; rw [he] at hle; exact (by decide : ¬('0'.toNat ≤ ':'.toNat ∧ ':'.toNat ≤ '9'.toNat)) hle

theorem printNat_no_ws (n : Nat) : ∀ c ∈ (printNat n).toList, isOwsChar c = false :=
  fun c hc => (asciiDigit_facts (printNatChars_all_digits n c (by simpa [printNat] using hc))).1

theorem printNat_no_semi (n : Nat) : ∀ c ∈ (printNat n).toList, c ≠ ';' :=
  fun c hc => (asciiDigit_facts (printNatChars_all_digits n c (by simpa [printNat] using hc))).2.1

theorem printNat_no_slash (n : Nat) : ∀ c ∈ (printNat n).toList, c ≠ '/' :=
  fun c hc => (asciiDigit_facts (printNatChars_all_digits n c (by simpa [printNat] using hc))).2.2.2.1

/-- Print a boolean as `"true"` or `"false"`. -/
def printBool (b : Bool) : String :=
  if b then "true" else "false"

/-- Parse `"true"` or `"false"` strictly. -/
def parseBool : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

theorem parseBool_printBool (b : Bool) : parseBool (printBool b) = some b := by
  cases b <;> rfl

/-! ## Clause 5.2.3.1: Token/tchar restrictions, percent-encoding, and naming rules -/

/-- All 17 ASCII delimiter characters forbidden inside an RFC 9110 `token` or `tchar`
(clause 5.2.3.1: U+0022, 0028, 0029, 002C, 002F, 003A, 003B, 003C, 003D, 003E,
003F, 0040, 005B, 005C, 005D, 007B, 007D). -/
def forbiddenTokenChars : List Char :=
  ['"', '(', ')', ',', '/', ':', ';', '<', '=', '>', '?', '@', '[', '\\', ']', '{', '}']

/-- Whether a character is one of the 17 delimiters forbidden in `token` and `tchar`. -/
@[req "REQ-29500-5.2.3.1-001"]
def isForbiddenTokenChar (c : Char) : Bool :=
  forbiddenTokenChars.contains c

/-- Whether a character is an RFC 9110 `tchar` (VCHAR 0x21-0x7E excluding the 17 delimiters). -/
@[req "REQ-29500-5.2.3.1-001"]
def isTchar (c : Char) : Bool :=
  0x21 ≤ c.toNat && c.toNat ≤ 0x7E && !isForbiddenTokenChar c

/-- Whether a string is a non-empty RFC 9110 `token` (`1*tchar`). -/
@[req "REQ-29500-5.2.3.1-001"]
def isToken (s : String) : Bool :=
  !s.isEmpty && strAll s isTchar

/-- Whether a character is allowed unescaped in a 3GPP custom header `token`/`tchar` field
(clause 5.2.3.1: `tchar` excluding literal `'%'`, which must be encoded as `%25`). -/
@[req "REQ-29500-5.2.3.1-021"]
def isUnescapedTchar (c : Char) : Bool :=
  isTchar c && c != '%'

/-- Case-insensitive `HEXDIG` value (RFC 5234 with clause 5.2.3.1 equivalence of `A`-`F` and `a`-`f`). -/
@[req "REQ-29500-5.2.3.1-019"]
def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Whether a character is a valid case-insensitive hexadecimal digit (`HEXDIG`). -/
@[req "REQ-29500-5.2.3.1-019"]
def isHexDig (c : Char) : Bool :=
  (hexVal c).isSome

/-- Uppercase hexadecimal digit character for `n % 16`. -/
def hexDigitUpper (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'A' | 11 => 'B'
  | 12 => 'C' | 13 => 'D' | 14 => 'E' | _ => 'F'

theorem hexVal_hexDigitUpper (n : Nat) (hn : n < 16) :
    hexVal (hexDigitUpper n) = some n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => omega

@[req "REQ-29500-5.2.3.1-019"]
theorem hexVal_case_insensitive :
    ∀ p ∈ [('A', 'a'), ('B', 'b'), ('C', 'c'), ('D', 'd'), ('E', 'e'), ('F', 'f')],
      hexVal p.1 = hexVal p.2 := by decide

theorem hexDigitUpper_isTchar (n : Nat) : isTchar (hexDigitUpper n) = true := by
  have hm : n % 16 < 16 := Nat.mod_lt _ (by omega)
  unfold hexDigitUpper
  generalize n % 16 = k at hm
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => omega

/-- Percent-encode a single byte-range character per clause 5.2.3.1. -/
@[req "REQ-29500-5.2.3.1-020" "REQ-29500-5.2.3.1-021"]
def pctEncodeChar (c : Char) : List Char :=
  if isUnescapedTchar c then [c]
  else ['%', hexDigitUpper (c.toNat / 16), hexDigitUpper (c.toNat % 16)]

/-- Percent-encode a list of characters per clause 5.2.3.1. -/
@[req "REQ-29500-5.2.3.1-020" "REQ-29500-5.2.3.1-021"]
def pctEncodeChars (cs : List Char) : List Char :=
  cs.flatMap pctEncodeChar

/-- The UTF-8 octets of a string, each held as a character below 256. -/
def utf8Chars (s : String) : List Char :=
  s.toByteArray.data.toList.map (fun b => Char.ofNat b.toNat)

/-- Percent-encode a string per clause 5.2.3.1. -/
@[req "REQ-29500-5.2.3.1-020" "REQ-29500-5.2.3.1-021" "REQ-29500-5.2.3.1-018"]
def pctEncode (s : String) : String :=
  String.ofList (pctEncodeChars (utf8Chars s))

/-- Strictly decode a percent-encoded character list per clause 5.2.3.1. -/
@[req "REQ-29500-5.2.3.1-019" "REQ-29500-5.2.3.1-020" "REQ-29500-5.2.3.1-021"]
def pctDecodeChars : List Char → Option (List Char)
  | [] => some []
  | '%' :: h1 :: h2 :: rest =>
    match hexVal h1, hexVal h2, pctDecodeChars rest with
    | some a, some b, some rs =>
      let decoded := Char.ofNat (a * 16 + b)
      if isUnescapedTchar decoded then none
      else some (decoded :: rs)
    | _, _, _ => none
  | '%' :: _ => none
  | c :: rest =>
    if isUnescapedTchar c then (pctDecodeChars rest).map (c :: ·)
    else none

/-- Strictly decode a percent-encoded string per clause 5.2.3.1. -/
@[req "REQ-29500-5.2.3.1-019" "REQ-29500-5.2.3.1-020" "REQ-29500-5.2.3.1-021"]
def pctDecode (s : String) : Option String :=
  (pctDecodeChars s.toList).bind fun cs =>
    String.fromUTF8? ⟨(cs.map (fun c => c.toNat.toUInt8)).toArray⟩

/-- Whether a string is a valid canonical percent-encoded `token`/`tchar` value. -/
@[req "REQ-29500-5.2.3.1-020" "REQ-29500-5.2.3.1-021"]
def isValidPctEncoded (s : String) : Bool :=
  (pctDecode s).isSome

@[req "REQ-29500-5.2.3.1-020"]
theorem pctEncode_percent : pctEncode "%" = "%25" := by decide

theorem pctEncodeChars_all_tchar (cs : List Char) :
    ∀ x ∈ pctEncodeChars cs, isTchar x = true := by
  intro x hx
  unfold pctEncodeChars at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨c, _, hc⟩ := hx
  unfold pctEncodeChar at hc
  split at hc
  · rename_i h
    simp at hc; subst hc
    simp [isUnescapedTchar] at h
    exact h.1
  · simp at hc
    rcases hc with rfl | rfl | rfl
    · decide
    · exact hexDigitUpper_isTchar _
    · exact hexDigitUpper_isTchar _

private theorem pctDecodeChars_cons_unescaped {c : Char} {rs : List Char}
    (hu : isUnescapedTchar c = true) :
    pctDecodeChars (c :: rs) = (pctDecodeChars rs).map (c :: ·) := by
  have hne : c ≠ '%' := by intro he; subst he; simp [isUnescapedTchar] at hu
  cases rs with
  | nil => simp [pctDecodeChars, hu]
  | cons a as =>
    cases as with
    | nil => simp [pctDecodeChars, hu]
    | cons b bs => simp [pctDecodeChars, hne, hu]

/-- Round-trip proof for clause 5.2.3.1 percent-encoding over all byte-range characters. -/
theorem pctDecodeChars_pctEncodeChars (cs : List Char) (hbyte : ∀ c ∈ cs, c.toNat < 256) :
    pctDecodeChars (pctEncodeChars cs) = some cs := by
  induction cs with
  | nil => simp [pctEncodeChars, pctDecodeChars]
  | cons c rest ih =>
    have hc : c.toNat < 256 := hbyte c (by simp)
    have ihr := ih (fun x hx => hbyte x (by simp [hx]))
    change pctDecodeChars (pctEncodeChar c ++ pctEncodeChars rest) = some (c :: rest)
    unfold pctEncodeChar
    split
    · rename_i hu
      rw [List.singleton_append, pctDecodeChars_cons_unescaped hu, ihr]
      rfl
    · rename_i hnu
      have hnu_b : isUnescapedTchar c = false := by cases h : isUnescapedTchar c <;> simp_all
      have hval : (c.toNat / 16) * 16 + c.toNat % 16 = c.toNat := by omega
      have hch : Char.ofNat ((c.toNat / 16) * 16 + c.toNat % 16) = c := by rw [hval, Char.ofNat_toNat]
      simp only [List.cons_append, List.nil_append, pctDecodeChars,
        hexVal_hexDigitUpper _ (by omega : c.toNat / 16 < 16),
        hexVal_hexDigitUpper _ (by omega : c.toNat % 16 < 16), ihr, hch, hnu_b,
        Bool.false_eq_true, ↓reduceIte]

private theorem byte_toNat_ofNat (b : UInt8) : (Char.ofNat b.toNat).toNat = b.toNat := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hvalid : b.toNat.isValidChar := by
    unfold Nat.isValidChar
    left
    omega
  unfold Char.ofNat Char.ofNatAux Char.toNat
  simp [hvalid]

/-- String-level round-trip theorem for clause 5.2.3.1 percent-encoding, for any string. -/
theorem pctDecode_pctEncode (s : String) : pctDecode (pctEncode s) = some s := by
  have hbyte : ∀ c ∈ utf8Chars s, c.toNat < 256 := by
    intro c hc
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
    rw [byte_toNat_ofNat]
    exact b.toBitVec.isLt
  have hback : (utf8Chars s).map (fun c => c.toNat.toUInt8) = s.toByteArray.data.toList := by
    unfold utf8Chars
    rw [List.map_map]
    apply List.map_id''
    intro b
    simp [byte_toNat_ofNat]
  have hutf : String.fromUTF8? s.toByteArray = some s := by
    unfold String.fromUTF8?
    simp only [s.isValidUTF8, ↓reduceDIte]
    rfl
  unfold pctDecode pctEncode
  rw [String.toList_ofList, pctDecodeChars_pctEncodeChars _ hbyte]
  simp only [Option.bind_some, hback, Array.toArray_toList]
  exact hutf

/-- Check RFC 5234 section 2 ABNF rule name validity. -/
def isValidAbnfRuleName (name : String) : Bool :=
  match name.toList with
  | [] => false
  | c :: cs => isAsciiAlpha c && cs.all (fun x => isAsciiAlphaNum x || x == '-')

/-- Check the 3GPP SBI custom header ABNF rule naming convention (clause 5.2.3.1). -/
@[req "REQ-29500-5.2.3.1-023"]
def followsSbiRuleNaming (name : String) : Bool :=
  let low := toLowerAscii name
  isValidAbnfRuleName name && strHasPrefix low "sbi-" && strEndsWith low "-header"

/-- Check the 3GPP SBI custom header field name convention (`"3gpp-Sbi-"`). -/
@[req "REQ-29500-5.2.3.1-024"]
def isValidSbiHeaderName (name : String) : Bool :=
  strHasPrefix (toLowerAscii name) "3gpp-sbi-" && name.length > 9

/-- Check that a custom header value does not start or end with horizontal whitespace. -/
@[req "REQ-29500-5.2.3.1-025"]
def isTrimmedHeaderValue (value : String) : Bool :=
  match value.toList with
  | [] => true
  | c :: cs => !isOwsChar c && !isOwsChar (cs.getLastD c)

/-- Check that an `HttpHeader` conforms to HTTP/2 binary header framing (clause 5.2.3.1). -/
@[req "REQ-29500-5.2.3.1-024" "REQ-29500-5.2.3.1-025" "REQ-29500-5.2.3.1-026"]
def isValidHttp2CustomHeader (h : HttpHeader) : Bool :=
  isValidSbiHeaderName h.name && !h.name.toList.contains ':' && isTrimmedHeaderValue h.value

/-! ## Shared field predicates -/

/-- Whether a character is a `cbchar` (`-`, `_`, `DIGIT`, `ALPHA`). -/
def isCbChar (c : Char) : Bool :=
  c == '-' || c == '_' || isAsciiAlphaNum c

/-- Whether a character is a `b64urlchar` (`ALPHA`, `DIGIT`, `-`, `_`). -/
def isB64UrlChar (c : Char) : Bool :=
  c == '-' || c == '_' || isAsciiAlphaNum c

/-- Whether a character is an `NQCHAR` (RFC 6749 Appendix A). -/
def isNqChar (c : Char) : Bool :=
  c.toNat == 0x21 || (0x23 ≤ c.toNat && c.toNat ≤ 0x5B) || (0x5D ≤ c.toNat && c.toNat ≤ 0x7E)

/-- Clean field predicate: non-empty and free of horizontal whitespace and `bad` characters. -/
def isSafeField (s : String) (bad : List Char := [';', ',', '"']) : Bool :=
  !s.isEmpty && strAll s (fun c => !isOwsChar c && !bad.contains c)

theorem isSafeField_mem {s : String} {bad : List Char} (h : isSafeField s bad = true) :
    ∀ c ∈ s.toList, isOwsChar c = false ∧ c ∉ bad := by
  simp only [isSafeField, Bool.and_eq_true] at h
  intro c hc
  have h1 := strAll_mem h.2 c hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
  exact h1

theorem isSafeField_trimWsChars {s : String} {bad : List Char}
    (h : isSafeField s bad = true) : trimWsChars s.toList = s.toList :=
  trimWsChars_of_no_ws _ (fun c hc => (isSafeField_mem h c hc).1)

theorem isSafeField_no_char {s : String} {bad : List Char} {ch : Char}
    (h : isSafeField s bad = true) (hch : ch ∈ bad) : ∀ c ∈ s.toList, c ≠ ch := by
  intro c hc he; subst he; exact (isSafeField_mem h c hc).2 hch

theorem isSafeField_no_ws {s : String} {bad : List Char}
    (h : isSafeField s bad = true) : ∀ c ∈ s.toList, isOwsChar c = false :=
  fun c hc => (isSafeField_mem h c hc).1

theorem isSafeField_toList_ne_nil {s : String} {bad : List Char}
    (h : isSafeField s bad = true) : s.toList ≠ [] := by
  simp only [isSafeField, Bool.and_eq_true, Bool.not_eq_true',
    String.isEmpty_eq_false_iff] at h
  intro he; exact h.1 (by rw [← String.ofList_toList (s := s), he])

/-- Predicate that a string is a valid `path-absolute` (starts with `'/'`, no OWS, `'"'`, or `';'`). -/
def isPathAbsolute (s : String) : Bool :=
  match s.toList with
  | '/' :: rest => rest.all (fun c => !isOwsChar c && c != '"' && c != ';')
  | _ => false

theorem isPathAbsolute_inv {s : String} (h : isPathAbsolute s = true) :
    ∃ rest, s.toList = '/' :: rest ∧ ∀ c ∈ rest, isOwsChar c = false ∧ c ≠ '"' ∧ c ≠ ';' := by
  unfold isPathAbsolute at h
  cases hl : s.toList with
  | nil => simp [hl] at h
  | cons c rest =>
    rw [hl] at h
    by_cases hslash : c = '/'
    · subst hslash
      simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
      exact ⟨rest, rfl, fun x hx => ⟨(h x hx).1.1, (h x hx).1.2, (h x hx).2⟩⟩
    · have : (match c :: rest with
              | '/' :: rest => rest.all fun x => !isOwsChar x && x != '"' && x != ';'
              | _ => false) = false := by
        split
        · rename_i he; cases he; exact (hslash rfl).elim
        · rfl
      rw [this] at h
      exact Bool.noConfusion h

/-- Whether a string is an `nfinst` UUID (`8HEXDIG-4HEXDIG-4HEXDIG-4HEXDIG-12HEXDIG`). -/
def isValidNfInstId (s : String) : Bool :=
  match splitOnChar '-' s.toList with
  | [a, b, c, d, e] =>
    a.length == 8 && b.length == 4 && c.length == 4 && d.length == 4 && e.length == 12 &&
    a.all isHexDig && b.all isHexDig && c.all isHexDig && d.all isHexDig && e.all isHexDig
  | _ => false

/-- A URI scheme: a letter followed by letters, digits, `+`, `-` or `.` (RFC 3986). -/
def isUriScheme (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isAlpha && cs.all (fun d => d.isAlphanum || d == '+' || d == '-' || d == '.')

/-- A printable ASCII character that RFC 3986 allows somewhere in a URI. -/
def isUriChar (c : Char) : Bool :=
  decide (0x21 ≤ c.toNat) && decide (c.toNat ≤ 0x7E) &&
  !['"', '<', '>', '\\', '^', '`', '{', '|', '}'].contains c

/-- Syntax check of an absolute URI with an authority part: scheme, `://`, a non-empty rest and
only URI characters. The inner structure of the authority and path is not checked. -/
def isSimpleUri (s : String) : Bool :=
  match s.splitOn "://" with
  | scheme :: rest :: more =>
    isUriScheme scheme && !(String.intercalate "://" (rest :: more)).isEmpty && strAll s isUriChar
  | _ => false

/-! ## Table 5.2.3.2.1-1: Mandatory custom HTTP header catalog -/

/-- All 21 mandatory-to-support 3GPP SBI custom headers from Table 5.2.3.2.1-1
(clause 5.2.3.2.18 is void). -/
inductive CustomHeaderName where
  | messagePriority | callback | targetApiRoot | scpApiRoot | routingBinding
  | binding | discoveryPrefix | producerId | oci | lci | clientCredentials
  | sourceNfClientCredentials | nrfUri | targetNfId | maxForwardHops
  | originatingNetworkId | accessScope | accessToken | targetNfGroupId
  | nrfUriCallback | nfPeerInfo
  deriving DecidableEq, Repr

/-- Canonical wire header name (or prefix for `3gpp-Sbi-Discovery-`). -/
def CustomHeaderName.toString : CustomHeaderName → String
  | .messagePriority => "3gpp-Sbi-Message-Priority"
  | .callback => "3gpp-Sbi-Callback"
  | .targetApiRoot => "3gpp-Sbi-Target-apiRoot"
  | .scpApiRoot => "3gpp-Sbi-Scp-apiRoot"
  | .routingBinding => "3gpp-Sbi-Routing-Binding"
  | .binding => "3gpp-Sbi-Binding"
  | .discoveryPrefix => "3gpp-Sbi-Discovery-"
  | .producerId => "3gpp-Sbi-Producer-Id"
  | .oci => "3gpp-Sbi-Oci"
  | .lci => "3gpp-Sbi-Lci"
  | .clientCredentials => "3gpp-Sbi-Client-Credentials"
  | .sourceNfClientCredentials => "3gpp-Sbi-Source-NF-Client-Credentials"
  | .nrfUri => "3gpp-Sbi-Nrf-Uri"
  | .targetNfId => "3gpp-Sbi-Target-Nf-Id"
  | .maxForwardHops => "3gpp-Sbi-Max-Forward-Hops"
  | .originatingNetworkId => "3gpp-Sbi-Originating-Network-Id"
  | .accessScope => "3gpp-Sbi-Access-Scope"
  | .accessToken => "3gpp-Sbi-Access-Token"
  | .targetNfGroupId => "3gpp-Sbi-Target-Nf-Group-Id"
  | .nrfUriCallback => "3gpp-Sbi-Nrf-Uri-Callback"
  | .nfPeerInfo => "3gpp-Sbi-NF-Peer-Info"

/-- ABNF rule name of each custom header (clause 5.2.3.1), as in the ABNF file of the
specification. The discovery headers are a family named after their query parameter and
have no rule of their own. -/
def CustomHeaderName.abnfRuleName : CustomHeaderName → Option String
  | .messagePriority => some "Sbi-Message-Priority-Header"
  | .callback => some "Sbi-Callback-Header"
  | .targetApiRoot => some "Sbi-Target-apiRoot-Header"
  | .scpApiRoot => some "Sbi-Scp-ApiRoot-Header"
  | .routingBinding => some "Sbi-Routing-Binding-Header"
  | .binding => some "Sbi-Binding-Header"
  | .discoveryPrefix => none
  | .producerId => some "Sbi-Producer-Id-Header"
  | .oci => some "Sbi-Oci-Header"
  | .lci => some "Sbi-Lci-Header"
  | .clientCredentials => some "Sbi-Client-Credentials-Header"
  | .sourceNfClientCredentials => some "Sbi-Source-NF-Client-Credentials-Header"
  | .nrfUri => some "Sbi-Nrf-Uri-Header"
  | .targetNfId => some "Sbi-Target-Nf-Id-Header"
  | .maxForwardHops => some "Sbi-Max-Forward-Hops-Header"
  | .originatingNetworkId => some "Sbi-Originating-Network-Id-Header"
  | .accessScope => some "Sbi-Access-Scope-Header"
  | .accessToken => some "Sbi-Access-Token-Header"
  | .targetNfGroupId => some "Sbi-Target-Nf-Group-Id-Header"
  | .nrfUriCallback => some "Sbi-Nrf-Uri-Callback-Header"
  | .nfPeerInfo => some "Sbi-NF-Peer-Info-Header"

/-- Complete list of all 21 mandatory custom headers (Table 5.2.3.2.1-1). -/
def mandatoryCustomHeaders : List CustomHeaderName :=
  [.messagePriority, .callback, .targetApiRoot, .scpApiRoot, .routingBinding,
   .binding, .discoveryPrefix, .producerId, .oci, .lci, .clientCredentials,
   .sourceNfClientCredentials, .nrfUri, .targetNfId, .maxForwardHops,
   .originatingNetworkId, .accessScope, .accessToken, .targetNfGroupId,
   .nrfUriCallback, .nfPeerInfo]

theorem mandatoryCustomHeaders_length : mandatoryCustomHeaders.length = 21 := by decide
theorem mandatoryCustomHeaders_nodup : mandatoryCustomHeaders.Nodup := by decide
theorem mandatoryCustomHeaders_prefix :
    mandatoryCustomHeaders.all (fun h => strHasPrefix h.toString "3gpp-Sbi-") = true := by decide
theorem mandatoryCustomHeaders_rule_names :
    mandatoryCustomHeaders.all (fun h => h.abnfRuleName.all followsSbiRuleNaming) = true := by decide

/-! ## Clause 5.2.3.2.2: `3gpp-Sbi-Message-Priority` -/

/-- HTTP/2 message priority header value (0 = highest, 31 = lowest). -/
structure MessagePriority where
  value : Nat
  deriving DecidableEq, Repr

def MessagePriority.wellFormed (p : MessagePriority) : Bool := p.value ≤ 31
def MessagePriority.higherThan (p1 p2 : MessagePriority) : Bool := p1.value < p2.value
def MessagePriority.print (p : MessagePriority) : String := printNat p.value

def MessagePriority.parse (s : String) : Option MessagePriority :=
  match parseNatExact (trimWsStr s) with
  | some n => if n ≤ 31 then some ⟨n⟩ else none
  | none => none

theorem MessagePriority.parse_print (p : MessagePriority) (h : p.wellFormed = true) :
    MessagePriority.parse p.print = some p := by
  have hle : p.value ≤ 31 := by simpa [MessagePriority.wellFormed] using h
  have htrim : trimWsStr p.print = p.print := by
    unfold trimWsStr MessagePriority.print
    rw [trimWsChars_of_no_ws _ (printNat_no_ws p.value)]
    exact String.ofList_toList
  unfold MessagePriority.parse
  rw [htrim, MessagePriority.print, parseNatExact_printNat]
  simp [hle]

/-! ## Clause 5.2.3.2.3: `3gpp-Sbi-Callback` -/

/-- Parsed `3gpp-Sbi-Callback` header value (clause 5.2.3.2.3). -/
structure CallbackHeader where
  cbtype : String
  apiversion : Option Nat := none
  deriving DecidableEq, Repr

def CallbackHeader.wellFormed (h : CallbackHeader) : Bool :=
  !h.cbtype.isEmpty && strAll h.cbtype isCbChar

/-- Whether `apiversion` is present when required by the "should" rule (`major > 1`). -/
@[req "REQ-29500-5.2.3.2.3-001"]
def checkCallbackApiVersion (majorVersion : Nat) (cb : CallbackHeader) : Bool :=
  if majorVersion > 1 then cb.apiversion.isSome else true

def CallbackHeader.print (h : CallbackHeader) : String :=
  match h.apiversion with
  | none => h.cbtype
  | some v => h.cbtype ++ "; apiversion=" ++ printNat v

def CallbackHeader.parse (s : String) : Option CallbackHeader :=
  match splitSemiTrim s with
  | [cb] =>
    if !cb.isEmpty && strAll cb isCbChar then some { cbtype := cb } else none
  | [cb, verPart] =>
    if !cb.isEmpty && strAll cb isCbChar then
      match parseEqPair verPart with
      | some ("apiversion", v) =>
        (parseNatExact v).map (fun n => { cbtype := cb, apiversion := some n })
      | _ => none
    else none
  | _ => none

private theorem cbChar_facts {c : Char} (h : isCbChar c = true) :
    c ≠ ';' ∧ isOwsChar c = false := by
  have h1 : isAsciiAlpha c = true ∨ isAsciiDigit c = true ∨ c = '-' ∨ c = '_' := by
    simp only [isCbChar, isAsciiAlphaNum, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | (ha | hd)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
    · exact .inl ha
    · exact .inr (.inl hd)
  rcases h1 with ha | hd | rfl | rfl
  · simp only [isAsciiAlpha, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha
    rcases ha with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · have hl := Char.le_def.mp hlo; have hh := Char.le_def.mp hhi
      refine ⟨fun he => by rw [he] at hl hh; exact (by decide : ¬('A'.toNat ≤ ';'.toNat ∧ ';'.toNat ≤ 'Z'.toNat)) ⟨hl, hh⟩, ?_⟩
      simp [isOwsChar]
      exact ⟨fun he => by rw [he] at hl hh; exact (by decide : ¬('A'.toNat ≤ ' '.toNat ∧ ' '.toNat ≤ 'Z'.toNat)) ⟨hl, hh⟩,
             fun he => by rw [he] at hl hh; exact (by decide : ¬('A'.toNat ≤ '\t'.toNat ∧ '\t'.toNat ≤ 'Z'.toNat)) ⟨hl, hh⟩⟩
    · have hl := Char.le_def.mp hlo; have hh := Char.le_def.mp hhi
      refine ⟨fun he => by rw [he] at hl hh; exact (by decide : ¬('a'.toNat ≤ ';'.toNat ∧ ';'.toNat ≤ 'z'.toNat)) ⟨hl, hh⟩, ?_⟩
      simp [isOwsChar]
      exact ⟨fun he => by rw [he] at hl hh; exact (by decide : ¬('a'.toNat ≤ ' '.toNat ∧ ' '.toNat ≤ 'z'.toNat)) ⟨hl, hh⟩,
             fun he => by rw [he] at hl hh; exact (by decide : ¬('a'.toNat ≤ '\t'.toNat ∧ '\t'.toNat ≤ 'z'.toNat)) ⟨hl, hh⟩⟩
  · exact ⟨(asciiDigit_facts hd).2.1, (asciiDigit_facts hd).1⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

theorem CallbackHeader.parse_print (h : CallbackHeader) (hwf : h.wellFormed = true) :
    CallbackHeader.parse h.print = some h := by
  cases h with
  | mk cbtype apiversion =>
    simp only [CallbackHeader.wellFormed, Bool.and_eq_true] at hwf
    obtain ⟨hne, hcb⟩ := hwf
    have hcb_m := strAll_mem hcb
    have hnosemi : ∀ c ∈ cbtype.toList, c ≠ ';' := fun c hc => (cbChar_facts (hcb_m c hc)).1
    have htrim : trimWsChars cbtype.toList = cbtype.toList :=
      trimWsChars_of_no_ws _ (fun c hc => (cbChar_facts (hcb_m c hc)).2)
    cases apiversion with
    | none =>
      have hsp : splitSemiTrim cbtype = [cbtype] := by
        simp [splitSemiTrim, splitTrim, splitOnChar_free ';' cbtype.toList hnosemi, htrim]
      simp [CallbackHeader.parse, CallbackHeader.print, hsp, hne, hcb]
    | some v =>
      let vp := "apiversion=" ++ printNat v
      have hpnosemi : ∀ c ∈ vp.toList, c ≠ ';' :=
        append_no_char (by decide) (printNat_no_semi v)
      have hptrim : trimWsChars vp.toList = vp.toList :=
        trimWsChars_of_no_ws _ (append_no_ws (by decide) (printNat_no_ws v))
      have hsp : splitSemiTrim (cbtype ++ "; " ++ vp) = [cbtype, vp] := by
        exact splitTrim_joinSep_of_ne_space ';' (by decide) [cbtype, vp] (by simp)
          (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
          (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      have heqp : parseEqPair vp = some ("apiversion", printNat v) :=
        parseEqPair_print "apiversion" (printNat v) (by decide) (by decide)
          (trimWsChars_of_no_ws _ (printNat_no_ws v))
      have hcat : cbtype ++ "; apiversion=" ++ printNat v = cbtype ++ "; " ++ vp := by
        apply String.toList_inj.mp
        simp [vp, String.toList_append, List.append_assoc]
      unfold CallbackHeader.parse CallbackHeader.print
      dsimp only
      rw [hcat, hsp]
      simp [hne, hcb, heqp, parseNatExact_printNat]

/-! ## Clauses 5.2.3.2.4 and 5.2.3.2.23: `3gpp-Sbi-Target-apiRoot` and `3gpp-Sbi-Scp-apiRoot` -/

/-- URI scheme allowed in `3gpp-Sbi-Target-apiRoot` and `3gpp-Sbi-Scp-apiRoot`. -/
inductive SbiScheme where
  | http | https
  deriving DecidableEq, Repr

def SbiScheme.print : SbiScheme → String | .http => "http" | .https => "https"
def SbiScheme.parse : String → Option SbiScheme | "http" => some .http | "https" => some .https | _ => none
theorem SbiScheme.parse_print (s : SbiScheme) : SbiScheme.parse s.print = some s := by cases s <;> rfl

/-- Parsed `apiRoot` (`sbi-scheme "://" host [":" port] [path-absolute]`). -/
structure ApiRoot where
  scheme : SbiScheme
  host : String
  port : Option Nat := none
  pathPrefix : Option String := none
  deriving DecidableEq, Repr

def ApiRoot.wellFormed (a : ApiRoot) : Bool :=
  !a.host.isEmpty &&
  strAll a.host (fun c => c != '/' && c != ':' && !isOwsChar c) &&
  (match a.pathPrefix with | none => true | some p => isPathAbsolute p)

def ApiRoot.print (a : ApiRoot) : String :=
  let portPart := match a.port with | none => "" | some p => ":" ++ printNat p
  a.scheme.print ++ "://" ++ a.host ++ portPart ++ a.pathPrefix.getD ""

def ApiRoot.parse (s : String) : Option ApiRoot :=
  let parseRest (scheme : SbiScheme) (rest : List Char) : Option ApiRoot :=
    let (auth, pathOpt) :=
      match breakAtChar '/' rest with
      | none => (rest, none)
      | some (a, p) => (a, some (String.ofList ('/' :: p)))
    match breakAtChar ':' auth with
    | none =>
      if auth.isEmpty then none
      else some { scheme, host := String.ofList auth, port := none, pathPrefix := pathOpt }
    | some (h, pChars) =>
      if h.isEmpty then none
      else (parseNatChars pChars).map (fun p =>
        { scheme, host := String.ofList h, port := some p, pathPrefix := pathOpt })
  let cs := (trimWsStr s).toList
  match stripPrefixChars "https://".toList cs with
  | some rest => parseRest .https rest
  | none =>
    match stripPrefixChars "http://".toList cs with
    | some rest => parseRest .http rest
    | none => none

theorem ApiRoot.parse_print (a : ApiRoot) (hwf : a.wellFormed = true) :
    ApiRoot.parse a.print = some a := by
  cases a with
  | mk scheme host port pathPrefix =>
    simp only [ApiRoot.wellFormed, Bool.and_eq_true, Bool.not_eq_true',
      String.isEmpty_eq_false_iff] at hwf
    obtain ⟨⟨hne, hhost⟩, hpref⟩ := hwf
    have hhm := strAll_mem hhost
    have hhost_no_slash : ∀ c ∈ host.toList, c ≠ '/' := fun c hc => by
      have hh := hhm c hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hh
      exact hh.1.1
    have hhost_no_colon : ∀ c ∈ host.toList, c ≠ ':' := fun c hc => by
      have hh := hhm c hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hh
      exact hh.1.2
    have hhost_no_ws : ∀ c ∈ host.toList, isOwsChar c = false := fun c hc => by
      have hh := hhm c hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh
      exact hh.2
    have hne_l : host.toList ≠ [] := fun he =>
      hne (by rw [← String.ofList_toList (s := host), he])
    have hne_b : host.toList.isEmpty = false := by
      cases hl : host.toList with | nil => exact (hne_l hl).elim | cons _ _ => rfl
    have hpref_split : ∀ (auth : List Char), (∀ c ∈ auth, c ≠ '/') →
        (match breakAtChar '/' (auth ++ (pathPrefix.getD "").toList) with
         | none => (auth ++ (pathPrefix.getD "").toList, none)
         | some (a', p') => (a', some (String.ofList ('/' :: p')))) = (auth, pathPrefix) := by
      intro auth hauth
      cases pathPrefix with
      | none => simp [breakAtChar_free '/' auth hauth]
      | some p =>
        obtain ⟨rest, hp, _⟩ := isPathAbsolute_inv (by simpa using hpref)
        have hstr : "/" ++ String.ofList rest = p := by
          apply String.toList_inj.mp
          simp [String.toList_append, hp]
        simp [Option.getD, hp, breakAtChar_append '/' auth rest hauth, hstr]
    have htail_getLast : ∃ lc,
        (host ++ (match port with | none => "" | some p => ":" ++ printNat p) ++
          pathPrefix.getD "").toList.getLast? = some lc ∧ isOwsChar lc = false := by
      cases pathPrefix with
      | some p =>
        obtain ⟨pr, hp, hpr⟩ := isPathAbsolute_inv (by simpa using hpref)
        refine ⟨('/' :: pr).getLast (by simp), ?_, ?_⟩
        · simp only [Option.getD, String.toList_append, hp]
          rw [getLast?_append_ne_nil _ _ (by simp)]
          exact List.getLast?_eq_some_getLast (by simp)
        · cases pr with
          | nil => decide
          | cons r1 r2 =>
            have hm := List.getLast_mem (l := r1 :: r2) (by simp)
            simpa [List.getLast_cons] using (hpr _ hm).1
      | none =>
        cases port with
        | some pv =>
          have hne_p : (printNat pv).toList ≠ [] := by
            simp only [printNat, String.toList_ofList]
            unfold printNatChars
            split
            · simp
            · rename_i hnz
              have hpos : 0 < pv := by
                cases pv with
                | zero => simp at hnz
                | succ k => exact Nat.succ_pos k
              obtain ⟨c, cs, hcs⟩ := printNatCharsAux_nonempty pv [] hpos
              simp [hcs]
          refine ⟨(printNat pv).toList.getLast hne_p, ?_,
            printNat_no_ws pv _ (List.getLast_mem hne_p)⟩
          simp only [Option.getD, String.append_empty, String.toList_append]
          rw [getLast?_append_ne_nil _ _ (by simp),
              getLast?_append_ne_nil _ _ hne_p]
          exact List.getLast?_eq_some_getLast hne_p
        | none =>
          refine ⟨host.toList.getLast hne_l, ?_, hhost_no_ws _ (List.getLast_mem hne_l)⟩
          simp only [Option.getD, String.append_empty]
          exact List.getLast?_eq_some_getLast hne_l
    have htrim : trimWsStr (ApiRoot.print { scheme, host, port, pathPrefix }) =
        ApiRoot.print { scheme, host, port, pathPrefix } := by
      have hsch_head : (scheme.print ++ "://").toList.head? = some 'h' := by cases scheme <;> decide
      have h1 : ∀ (tail : String) (lc : Char),
          tail.toList.getLast? = some lc → isOwsChar lc = false →
          trimWsChars ((scheme.print ++ "://") ++ tail).toList =
            ((scheme.print ++ "://") ++ tail).toList :=
        fun tail lc hlc hwlc => trimWsChars_str_append_ends _ _ hsch_head hlc (by decide) hwlc
      obtain ⟨lc, hlc, hwlc⟩ := htail_getLast
      have hstr := h1 _ lc hlc hwlc
      cases port with
      | none =>
        have hsch_eq : ApiRoot.print { scheme, host, port := none, pathPrefix } =
            (scheme.print ++ "://") ++ (host ++ "" ++ pathPrefix.getD "") := by
          unfold ApiRoot.print; apply String.toList_inj.mp; simp [String.toList_append, List.append_assoc]
        unfold trimWsStr; rw [hsch_eq, hstr, String.ofList_toList]
      | some p =>
        have hsch_eq : ApiRoot.print { scheme, host, port := some p, pathPrefix } =
            (scheme.print ++ "://") ++ (host ++ (":" ++ printNat p) ++ pathPrefix.getD "") := by
          unfold ApiRoot.print; apply String.toList_inj.mp; simp [String.toList_append, List.append_assoc]
        unfold trimWsStr; rw [hsch_eq, hstr, String.ofList_toList]
    unfold ApiRoot.parse
    rw [htrim]
    have hauth_ns : ∀ p, ∀ c ∈ host.toList ++ ':' :: (printNat p).toList, c ≠ '/' := by
      intro p c hc
      rw [List.mem_append] at hc
      rcases hc with hl | hr
      · exact hhost_no_slash c hl
      · simp at hr; rcases hr with rfl | hr
        · decide
        · exact printNat_no_slash p c hr
    have hparse_rest_ok : ∀ (s : SbiScheme),
        (let (auth, pathOpt) :=
           match breakAtChar '/'
             (host.toList ++ (match port with | none => "" | some p => ":" ++ printNat p).toList ++
               (pathPrefix.getD "").toList) with
           | none => (host.toList ++ (match port with | none => "" | some p => ":" ++ printNat p).toList ++
               (pathPrefix.getD "").toList, none)
           | some (a, p) => (a, some (String.ofList ('/' :: p)))
         match breakAtChar ':' auth with
         | none => if auth.isEmpty then none else some ({ scheme := s, host := String.ofList auth, port := none, pathPrefix := pathOpt } : ApiRoot)
         | some (h, pChars) => if h.isEmpty then none else (parseNatChars pChars).map (fun p =>
             ({ scheme := s, host := String.ofList h, port := some p, pathPrefix := pathOpt } : ApiRoot))) =
        some { scheme := s, host, port, pathPrefix } := by
      intro s
      cases port with
      | none =>
        simp only [show "".toList = [] from rfl, List.append_nil]
        rw [hpref_split host.toList hhost_no_slash]
        simp [breakAtChar_free ':' host.toList hhost_no_colon, hne_b, String.ofList_toList]
      | some p =>
        simp only [String.toList_append, show ":".toList = [':'] from rfl,
          List.cons_append, List.nil_append]
        rw [hpref_split (host.toList ++ ':' :: (printNat p).toList) (hauth_ns p)]
        dsimp only
        rw [breakAtChar_append ':' host.toList (printNat p).toList hhost_no_colon]
        simp [hne_b, printNat, parseNatChars_printNatChars, String.ofList_toList]
    have hapi_list : (ApiRoot.print { scheme, host, port, pathPrefix }).toList =
        (scheme.print ++ "://").toList ++
          (host.toList ++ (match port with | none => "" | some p => ":" ++ printNat p).toList ++
            (pathPrefix.getD "").toList) := by
      unfold ApiRoot.print; simp [String.toList_append, List.append_assoc]
    rw [hapi_list]
    cases scheme with
    | http =>
      have hnh : stripPrefixChars "https://".toList
          (("http" ++ "://").toList ++ (host.toList ++
            (match port with | none => "" | some p => ":" ++ printNat p).toList ++
            (pathPrefix.getD "").toList)) = none := by simp [stripPrefixChars]
      have hok := stripPrefixChars_append "http://".toList
        (host.toList ++ (match port with | none => "" | some p => ":" ++ printNat p).toList ++
          (pathPrefix.getD "").toList)
      dsimp only [SbiScheme.print]
      rw [hnh]
      dsimp only
      rw [show ("http" ++ "://").toList = "http://".toList from rfl, hok]
      exact hparse_rest_ok .http
    | https =>
      have hok := stripPrefixChars_append "https://".toList
        (host.toList ++ (match port with | none => "" | some p => ":" ++ printNat p).toList ++
          (pathPrefix.getD "").toList)
      dsimp only [SbiScheme.print]
      rw [show ("https" ++ "://").toList = "https://".toList from rfl, hok]
      exact hparse_rest_ok .https

/-- `3gpp-Sbi-Target-apiRoot` header value (clause 5.2.3.2.4). -/
structure TargetApiRoot where
  apiRoot : ApiRoot
  deriving DecidableEq, Repr

def TargetApiRoot.print (h : TargetApiRoot) : String := h.apiRoot.print
def TargetApiRoot.parse (s : String) : Option TargetApiRoot := (ApiRoot.parse s).map TargetApiRoot.mk
theorem TargetApiRoot.parse_print (h : TargetApiRoot) (hwf : h.apiRoot.wellFormed = true) :
    TargetApiRoot.parse h.print = some h := by
  simp [TargetApiRoot.parse, TargetApiRoot.print, ApiRoot.parse_print h.apiRoot hwf]

/-- `3gpp-Sbi-Scp-apiRoot` header value (clause 5.2.3.2.23). -/
structure ScpApiRoot where
  apiRoot : ApiRoot
  deriving DecidableEq, Repr

def ScpApiRoot.print (h : ScpApiRoot) : String := h.apiRoot.print
def ScpApiRoot.parse (s : String) : Option ScpApiRoot := (ApiRoot.parse s).map ScpApiRoot.mk
theorem ScpApiRoot.parse_print (h : ScpApiRoot) (hwf : h.apiRoot.wellFormed = true) :
    ScpApiRoot.parse h.print = some h := by
  simp [ScpApiRoot.parse, ScpApiRoot.print, ApiRoot.parse_print h.apiRoot hwf]

/-! ## Clauses 5.2.3.2.5 and 5.2.3.2.6: `3gpp-Sbi-Routing-Binding` and `3gpp-Sbi-Binding` -/

/-- Binding level (`blvalue`, clauses 5.2.3.2.5 and 5.2.3.2.6). -/
inductive BindingLevel where
  | nfInstance | nfSet | nfServiceInstance | nfServiceSet
  deriving DecidableEq, Repr

def BindingLevel.print : BindingLevel → String
  | .nfInstance => "nf-instance" | .nfSet => "nf-set"
  | .nfServiceInstance => "nfservice-instance" | .nfServiceSet => "nfservice-set"

def BindingLevel.parse : String → Option BindingLevel
  | "nf-instance" => some .nfInstance | "nf-set" => some .nfSet
  | "nfservice-instance" => some .nfServiceInstance | "nfservice-set" => some .nfServiceSet
  | _ => none

theorem BindingLevel.parse_print (b : BindingLevel) : BindingLevel.parse b.print = some b := by
  cases b <;> rfl

/-- Binding applicability scope (`scope` parameter, clause 5.2.3.2.6). -/
inductive BindingScope where
  | otherService | subscriptionEvents | callback
  deriving DecidableEq, Repr

def BindingScope.print : BindingScope → String
  | .otherService => "other-service" | .subscriptionEvents => "subscription-events"
  | .callback => "callback"

def BindingScope.parse : String → Option BindingScope
  | "other-service" => some .otherService | "subscription-events" => some .subscriptionEvents
  | "callback" => some .callback | _ => none

theorem BindingScope.parse_print (s : BindingScope) : BindingScope.parse s.print = some s := by
  cases s <;> rfl

/-- Parameter names for `3gpp-Sbi-Routing-Binding` and `3gpp-Sbi-Binding`. -/
inductive BindingParamName where
  | nfinst | nfset | nfservinst | nfserviceset | servname | scope | backupamfinst | backupnf
  deriving DecidableEq, Repr

def BindingParamName.print : BindingParamName → String
  | .nfinst => "nfinst" | .nfset => "nfset" | .nfservinst => "nfservinst"
  | .nfserviceset => "nfserviceset" | .servname => "servname" | .scope => "scope"
  | .backupamfinst => "backupamfinst" | .backupnf => "backupnf"

def BindingParamName.parse : String → Option BindingParamName
  | "nfinst" => some .nfinst | "nfset" => some .nfset | "nfservinst" => some .nfservinst
  | "nfserviceset" => some .nfserviceset | "servname" => some .servname | "scope" => some .scope
  | "backupamfinst" => some .backupamfinst | "backupnf" => some .backupnf | _ => none

theorem BindingParamName.parse_print (p : BindingParamName) :
    BindingParamName.parse p.print = some p := by cases p <;> rfl

/-- Group parameter names for `3gpp-Sbi-Binding` (clause 5.2.3.2.6). -/
inductive GroupParamName where
  | oldgroupid | groupid | uribase | oldnfinst | oldservset | oldservinst | guami
  deriving DecidableEq, Repr

def GroupParamName.print : GroupParamName → String
  | .oldgroupid => "oldgroupid" | .groupid => "groupid" | .uribase => "uribase"
  | .oldnfinst => "oldnfinst" | .oldservset => "oldservset" | .oldservinst => "oldservinst"
  | .guami => "guami"

def GroupParamName.parse : String → Option GroupParamName
  | "oldgroupid" => some .oldgroupid | "groupid" => some .groupid | "uribase" => some .uribase
  | "oldnfinst" => some .oldnfinst | "oldservset" => some .oldservset
  | "oldservinst" => some .oldservinst | "guami" => some .guami | _ => none

theorem GroupParamName.parse_print (g : GroupParamName) :
    GroupParamName.parse g.print = some g := by cases g <;> rfl

/-- Parsed `3gpp-Sbi-Routing-Binding` header (clause 5.2.3.2.5). -/
structure RoutingBinding where
  bl : BindingLevel
  params : List (BindingParamName × String)
  callbackUriPrefix : Option String := none
  deriving DecidableEq, Repr

def RoutingBinding.hasParam (rb : RoutingBinding) (k : BindingParamName) : Bool :=
  rb.params.any (fun p => p.1 == k)

def RoutingBinding.wellFormed (rb : RoutingBinding) : Bool :=
  !rb.params.isEmpty &&
  rb.params.all (fun p => p.1 != .scope && isSafeField p.2 [';', ',', '"']) &&
  (match rb.callbackUriPrefix with | none => true | some p => isPathAbsolute p)

def RoutingBinding.print (rb : RoutingBinding) : String :=
  let base := "bl=" ++ rb.bl.print
  let ps := rb.params.map (fun p => p.1.print ++ "=" ++ p.2)
  let cp := match rb.callbackUriPrefix with
    | none => []
    | some p => ["callback-uri-prefix=\"" ++ p ++ "\""]
  joinSep "; " (base :: ps ++ cp)

private def parseRoutingParams : List String →
    Option (List (BindingParamName × String) × Option String)
  | [] => some ([], none)
  | [last] =>
    match parseEqPair last with
    | some ("callback-uri-prefix", v) =>
      match unquoteStr v with
      | some p => if isPathAbsolute p then some ([], some p) else none
      | none => none
    | some (k, v) =>
      match BindingParamName.parse k with
      | some .scope => none
      | some pn => if isSafeField v [';', ',', '"'] then some ([(pn, v)], none) else none
      | none => none
    | none => none
  | item :: rest =>
    match parseEqPair item with
    | some (k, v) =>
      match BindingParamName.parse k with
      | some .scope => none
      | some pn =>
        if isSafeField v [';', ',', '"'] then
          (parseRoutingParams rest).map (fun (ps, cp) => ((pn, v) :: ps, cp))
        else none
      | none => none
    | none => none

def RoutingBinding.parse (s : String) : Option RoutingBinding :=
  match splitSemiTrim s with
  | blPart :: rest =>
    match parseEqPair blPart with
    | some ("bl", blStr) =>
      match BindingLevel.parse blStr, parseRoutingParams rest with
      | some bl, some (ps, cp) =>
        if ps.isEmpty then none else some { bl, params := ps, callbackUriPrefix := cp }
      | _, _ => none
    | _ => none
  | [] => none

theorem BindingParamName.print_no_eq (p : BindingParamName) : ∀ c ∈ p.print.toList, c ≠ '=' := by
  cases p <;> decide
theorem BindingParamName.print_no_semi (p : BindingParamName) : ∀ c ∈ p.print.toList, c ≠ ';' := by
  cases p <;> decide
theorem BindingParamName.print_no_ws (p : BindingParamName) : ∀ c ∈ p.print.toList, isOwsChar c = false := by
  cases p <;> decide
theorem BindingParamName.print_trim (p : BindingParamName) : trimWsChars p.print.toList = p.print.toList := by
  cases p <;> decide
theorem BindingLevel.print_no_semi (b : BindingLevel) : ∀ c ∈ b.print.toList, c ≠ ';' := by
  cases b <;> decide
theorem BindingLevel.print_no_ws (b : BindingLevel) : ∀ c ∈ b.print.toList, isOwsChar c = false := by
  cases b <;> decide
theorem BindingLevel.print_trim (b : BindingLevel) : trimWsChars b.print.toList = b.print.toList := by
  cases b <;> decide

private def cbPrefixSegs : Option String → List String
  | none => []
  | some p => ["callback-uri-prefix=\"" ++ p ++ "\""]

private theorem parseRoutingParams_print
    (ps : List (BindingParamName × String)) (cp : Option String)
    (hps : ∀ p ∈ ps, p.1 ≠ .scope ∧ isSafeField p.2 [';', ',', '"'] = true)
    (hcp : ∀ p, cp = some p → isPathAbsolute p = true) :
    parseRoutingParams (ps.map (fun p => p.1.print ++ "=" ++ p.2) ++ cbPrefixSegs cp) =
    some (ps, cp) := by
  induction ps with
  | nil =>
    cases cp with
    | none => rfl
    | some p =>
      simp only [List.map_nil, List.nil_append, cbPrefixSegs, parseRoutingParams]
      have hqt : trimWsChars ("\"" ++ p ++ "\"").toList = ("\"" ++ p ++ "\"").toList :=
        trimWsChars_str_append_ends ("\"" ++ p) "\"" (c1 := '"') (c2 := '"')
          (by simp [String.toList_append]) (by decide) (by decide) (by decide)
      have heq := parseEqPair_print "callback-uri-prefix" ("\"" ++ p ++ "\"")
        (by decide) (by decide) hqt
      have hrew : "callback-uri-prefix=\"" ++ p ++ "\"" =
          "callback-uri-prefix" ++ "=" ++ ("\"" ++ p ++ "\"") := by
        apply String.toList_inj.mp; simp [String.toList_append]
      rw [hrew, heq]
      simp [unquoteStr_quote, hcp p rfl]
  | cons hd tl ih =>
    obtain ⟨k, v⟩ := hd
    have ⟨hnsc, hsafe⟩ := hps (k, v) (by simp)
    have htl := ih (fun p hp => hps p (by simp [hp]))
    have heq := parseEqPair_print k.print v
      (BindingParamName.print_no_eq k) (BindingParamName.print_trim k) (isSafeField_trimWsChars hsafe)
    cases tl with
    | nil =>
      cases cp with
      | none =>
        have hstep : ∀ (pk : BindingParamName), pk ≠ .scope →
            parseEqPair (pk.print ++ "=" ++ v) = some (pk.print, v) →
            parseRoutingParams [pk.print ++ "=" ++ v] = some ([(pk, v)], none) := by
          intro pk hpk hpe; unfold parseRoutingParams; rw [hpe]
          cases pk <;> simp_all [BindingParamName.print, BindingParamName.parse, cbPrefixSegs]
        simpa [cbPrefixSegs] using hstep k hnsc heq
      | some p =>
        have htl' : parseRoutingParams (cbPrefixSegs (some p)) = some ([], some p) := by
          simpa using htl
        have hstep : ∀ (pk : BindingParamName), pk ≠ .scope →
            parseEqPair (pk.print ++ "=" ++ v) = some (pk.print, v) →
            parseRoutingParams ((pk.print ++ "=" ++ v) :: cbPrefixSegs (some p)) =
              some ([(pk, v)], some p) := by
          intro pk hpk hpe; unfold cbPrefixSegs parseRoutingParams; rw [hpe]
          cases pk <;> simp_all [BindingParamName.print, BindingParamName.parse, cbPrefixSegs]
        simpa [cbPrefixSegs] using hstep k hnsc heq
    | cons hd2 tl2 =>
      let tail := (hd2.1.print ++ "=" ++ hd2.2) ::
        (tl2.map (fun p => p.1.print ++ "=" ++ p.2) ++ cbPrefixSegs cp)
      have htl' : parseRoutingParams tail = some (hd2 :: tl2, cp) := by
        simpa [tail, List.map_cons, List.cons_append] using htl
      have hstep : ∀ (pk : BindingParamName), pk ≠ .scope →
          parseEqPair (pk.print ++ "=" ++ v) = some (pk.print, v) →
          parseRoutingParams ((pk.print ++ "=" ++ v) :: tail) =
            some ((pk, v) :: hd2 :: tl2, cp) := by
        intro pk hpk hpe
        cases htail : tail with
        | nil => simp [tail] at htail
        | cons t0 ts =>
          unfold parseRoutingParams; rw [hpe]
          cases pk <;> simp_all [BindingParamName.print, BindingParamName.parse, cbPrefixSegs]
      simpa [tail, List.map_cons, List.cons_append] using hstep k hnsc heq

theorem RoutingBinding.parse_print (rb : RoutingBinding) (hwf : rb.wellFormed = true) :
    RoutingBinding.parse rb.print = some rb := by
  cases rb with
  | mk bl params callbackUriPrefix =>
    simp only [RoutingBinding.wellFormed, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true, bne_iff_ne, ne_eq] at hwf
    obtain ⟨⟨hne, hps⟩, hcp⟩ := hwf
    have hcp' : ∀ p, callbackUriPrefix = some p → isPathAbsolute p = true := by
      intro p hp; subst hp; exact hcp
    let segs := ("bl=" ++ bl.print) ::
      (params.map (fun p => p.1.print ++ "=" ++ p.2) ++ cbPrefixSegs callbackUriPrefix)
    have hfree : ∀ x ∈ segs, ∀ c ∈ x.toList, c ≠ ';' := by
      intro x hx
      simp [segs] at hx
      rcases hx with rfl | hx | hx
      · exact append_no_char (by decide) (BindingLevel.print_no_semi bl)
      · obtain ⟨k, v, hp, rfl⟩ := hx
        exact append_no_char (append_no_char (BindingParamName.print_no_semi k) (by decide))
          (isSafeField_no_char (hps (k, v) hp).2 (by simp))
      · cases hcb : callbackUriPrefix with
        | none => simp [hcb, cbPrefixSegs] at hx
        | some pref =>
          simp [hcb, cbPrefixSegs] at hx; subst hx
          obtain ⟨rest, hpl, hrest⟩ := isPathAbsolute_inv (hcp' pref hcb)
          have hp_ns : ∀ c ∈ pref.toList, c ≠ ';' := by
            intro c hc; rw [hpl] at hc; simp at hc
            rcases hc with rfl | hr
            · decide
            · exact (hrest c hr).2.2
          exact append_no_char (append_no_char (by decide) hp_ns) (by decide)
    have htrim : ∀ x ∈ segs, trimWsChars x.toList = x.toList := by
      intro x hx
      simp [segs] at hx
      rcases hx with rfl | hx | hx
      · exact trimWsChars_of_no_ws _ (append_no_ws (by decide) (BindingLevel.print_no_ws bl))
      · obtain ⟨k, v, hp, rfl⟩ := hx
        exact trimWsChars_of_no_ws _
          (append_no_ws (append_no_ws (BindingParamName.print_no_ws k) (by decide))
            (isSafeField_no_ws (hps (k, v) hp).2))
      · cases hcb : callbackUriPrefix with
        | none => simp [hcb, cbPrefixSegs] at hx
        | some pref =>
          simp [hcb, cbPrefixSegs] at hx; subst hx
          exact trimWsChars_str_append_ends ("callback-uri-prefix=\"" ++ pref) "\""
            (c1 := 'c') (c2 := '"') (by simp [String.toList_append]) (by decide)
            (by decide) (by decide)
    have hsp : splitSemiTrim (joinSep (String.ofList [';', ' ']) segs) = segs :=
      splitTrim_joinSep_of_ne_space ';' (by decide) segs (by simp [segs]) hfree htrim
    have hbl_pair : parseEqPair ("bl=" ++ bl.print) = some ("bl", bl.print) := by
      have hrew : "bl=" ++ bl.print = "bl" ++ "=" ++ bl.print := by
        apply String.toList_inj.mp; simp [String.toList_append]
      rw [hrew]; exact parseEqPair_print "bl" bl.print (by decide) (by decide) (BindingLevel.print_trim bl)
    have hpr := parseRoutingParams_print params callbackUriPrefix hps hcp'
    have hne_b : params.isEmpty = false := by
      cases params with | nil => exact (hne rfl).elim | cons _ _ => rfl
    have hprint_eq : RoutingBinding.print { bl, params, callbackUriPrefix } =
        joinSep (String.ofList [';', ' ']) segs := by
      cases callbackUriPrefix <;> rfl
    unfold RoutingBinding.parse
    rw [hprint_eq, hsp]
    dsimp only [segs]
    have hbl_p : parseEqPair ("bl=" ++ bl.print) = some ("bl", bl.print) := hbl_pair
    rw [hbl_p]
    simp only [BindingLevel.parse_print, hpr, hne_b, Bool.false_eq_true, ↓reduceIte]

/-- Check `nfinst` and `nfset` requirements for `3gpp-Sbi-Routing-Binding`. -/
@[req "REQ-29500-5.2.3.2.5-003"]
def checkRoutingBindingNfAndSet (rb : RoutingBinding) : List String :=
  let hasInst := rb.hasParam .nfinst
  let hasSet := rb.hasParam .nfset
  let e1 := if rb.bl == .nfInstance && !hasInst then ["missing nfinst for nf-instance"] else []
  let e2 := if rb.bl == .nfSet && !hasSet then ["missing nfset for nf-set"] else []
  e1 ++ e2

/-- Check `nfservinst` and `nfserviceset` requirements for `3gpp-Sbi-Routing-Binding`. -/
@[req "REQ-29500-5.2.3.2.5-001" "REQ-29500-5.2.3.2.5-005" "REQ-29500-5.2.3.2.5-006"
  "REQ-29500-5.2.3.2.5-007"]
def checkRoutingBindingService (rb : RoutingBinding) (serviceInstInSet : Bool := false) : List String :=
  let hasInst := rb.hasParam .nfinst
  let hasServInst := rb.hasParam .nfservinst
  let hasServSet := rb.hasParam .nfserviceset
  let e3 := if rb.bl == .nfServiceSet && !hasServSet then ["missing nfserviceset for nfservice-set"] else []
  let e4 :=
    if rb.bl == .nfServiceInstance then
      (if !hasServInst then ["missing nfservinst for nfservice-instance"] else []) ++
      (if !hasInst && !hasServSet then ["nfservice-instance requires nfinst or nfserviceset"] else []) ++
      (if serviceInstInSet && !hasServSet then ["nfservice-instance in set requires nfserviceset"] else [])
    else []
  e3 ++ e4

/-- Check `backupamfinst` constraints for `3gpp-Sbi-Routing-Binding`. -/
@[req "REQ-29500-5.2.3.2.5-009" "REQ-29500-5.2.3.2.5-010" "REQ-29500-5.2.3.2.5-011"]
def checkRoutingBindingBackupAmf (rb : RoutingBinding) : List String :=
  if rb.hasParam .backupamfinst then
    (if rb.bl == .nfSet then ["backupamfinst forbidden with bl=nf-set"] else []) ++
    (if rb.hasParam .nfset then ["backupamfinst forbidden with nfset parameter"] else [])
  else []

/-- Validate `3gpp-Sbi-Routing-Binding` semantic constraints (clause 5.2.3.2.5). -/
@[req "REQ-29500-5.2.3.2.5-001" "REQ-29500-5.2.3.2.5-002"]
def checkRoutingBinding (rb : RoutingBinding)
    (serviceInstInSet : Bool := false) (isNotifOrCallback : Bool := false) : List String :=
  let _ := isNotifOrCallback
  checkRoutingBindingNfAndSet rb ++
  checkRoutingBindingService rb serviceInstInSet ++
  checkRoutingBindingBackupAmf rb

/-- One Binding Indication entry inside `3gpp-Sbi-Binding` (clause 5.2.3.2.6). -/
structure BindingIndication where
  bl : BindingLevel
  params : List (BindingParamName × String)
  recoveryTime : Option String := none
  notifReceiver : Option String := none
  group : Option Bool := none
  groupParams : List (GroupParamName × String) := []
  noRedundancy : Bool := false
  callbackUriPrefix : Option String := none
  deriving DecidableEq, Repr

def BindingIndication.hasParam (bi : BindingIndication) (k : BindingParamName) : Bool :=
  bi.params.any (fun p => p.1 == k)

def BindingIndication.hasGroupParam (bi : BindingIndication) (g : GroupParamName) : Bool :=
  bi.groupParams.any (fun p => p.1 == g)

/-- Effective scopes of a `BindingIndication` (clause 5.2.3.2.6: absence defaults to `callback`). -/
@[req "REQ-29500-5.2.3.2.6-005" "REQ-29500-5.2.3.2.6-006"]
def BindingIndication.effectiveScopes (bi : BindingIndication) : List BindingScope :=
  let parsed := bi.params.filterMap (fun (k, v) =>
    if k == .scope then BindingScope.parse v else none)
  if parsed.isEmpty then [.callback] else parsed

/-- Effective service applicability for `other-service` scope (absence of `servname` means all). -/
@[req "REQ-29500-5.2.3.2.6-008"]
def BindingIndication.appliesToAllOtherServices (bi : BindingIndication) : Bool :=
  bi.effectiveScopes.contains .otherService && !bi.hasParam .servname

def BindingIndication.wellFormed (bi : BindingIndication) : Bool :=
  !bi.params.isEmpty &&
  bi.params.all (fun p => isSafeField p.2 [';', ',', '"']) &&
  (match bi.recoveryTime with | none => true | some r => isSafeField r [';', '"']) &&
  (match bi.notifReceiver with | none => true | some u => isSafeField u [';', ',', '"'] && isSimpleUri u) &&
  bi.groupParams.all (fun p => isSafeField p.2 [';', ',', '"']) &&
  (match bi.callbackUriPrefix with | none => true | some p => isPathAbsolute p)

def BindingIndication.print (bi : BindingIndication) : String :=
  let base := ["bl=" ++ bi.bl.print]
  let ps := bi.params.map (fun p => p.1.print ++ "=" ++ p.2)
  let rt := match bi.recoveryTime with | none => [] | some r => ["recoverytime=\"" ++ r ++ "\""]
  let nr := match bi.notifReceiver with | none => [] | some u => ["nr=" ++ u]
  let gr := match bi.group with | none => [] | some b => ["group=" ++ printBool b]
  let gps := bi.groupParams.map (fun p => p.1.print ++ "=" ++ p.2)
  let nored := if bi.noRedundancy then ["no-redundancy=true"] else []
  let cp := match bi.callbackUriPrefix with | none => [] | some p => ["callback-uri-prefix=\"" ++ p ++ "\""]
  joinSep "; " (base ++ ps ++ rt ++ nr ++ gr ++ gps ++ nored ++ cp)

def BindingIndication.parse (s : String) : Option BindingIndication :=
  match splitSemiTrim s with
  | blPart :: rest =>
    match parseEqPair blPart with
    | some ("bl", blStr) =>
      match BindingLevel.parse blStr with
      | none => none
      | some bl =>
        let step (acc : BindingIndication) (item : String) : Option BindingIndication :=
          match parseEqPair item with
          | none => none
          | some ("recoverytime", v) =>
            (unquoteStr v).map (fun r => { acc with recoveryTime := some r })
          | some ("nr", v) =>
            if isSimpleUri v then some { acc with notifReceiver := some v } else none
          | some ("group", v) =>
            (parseBool v).map (fun b => { acc with group := some b })
          | some ("no-redundancy", "true") =>
            some { acc with noRedundancy := true }
          | some ("callback-uri-prefix", v) =>
            match unquoteStr v with
            | some p => if isPathAbsolute p then some { acc with callbackUriPrefix := some p } else none
            | none => none
          | some (k, v) =>
            match BindingParamName.parse k with
            | some pn =>
              if isSafeField v [';', ',', '"'] then
                some { acc with params := acc.params ++ [(pn, v)] }
              else none
            | none =>
              match GroupParamName.parse k with
              | some gn =>
                if isSafeField v [';', ',', '"'] then
                  some { acc with groupParams := acc.groupParams ++ [(gn, v)] }
                else none
              | none => none
        match rest.foldlM step { bl, params := [] } with
        | some bi => if bi.params.isEmpty then none else some bi
        | none => none
    | _ => none
  | [] => none

/-- Check `groupid` and `oldgroupid` requirements for a `BindingIndication`. -/
@[req "REQ-29500-5.2.3.2.6-013" "REQ-29500-5.2.3.2.6-014"]
def checkBindingGroupParams (bi : BindingIndication) (isMultiContextUpdate : Bool) : List String :=
  if bi.hasGroupParam .oldgroupid then
    (if !isMultiContextUpdate then ["oldgroupid only allowed on multi-context update"] else []) ++
    (if !bi.hasGroupParam .groupid then ["oldgroupid requires groupid"] else [])
  else []

/-- Check `uribase` applicability for a `BindingIndication`. -/
@[req "REQ-29500-5.2.3.2.6-015"]
def checkBindingUriBase (bi : BindingIndication) (isMultiContextUpdate : Bool) : List String :=
  if bi.hasGroupParam .uribase && (!isMultiContextUpdate || bi.group != some true) then
    ["uribase requires multi-context update and group=true"]
  else []

/-- Check `no-redundancy` constraints for a `BindingIndication`. -/
@[req "REQ-29500-5.2.3.2.6-018" "REQ-29500-5.2.3.2.6-020"]
def checkBindingNoRedundancy (bi : BindingIndication) (peerSupportsNoRedundancy : Bool) : List String :=
  if bi.noRedundancy then
    (if bi.bl != .nfServiceInstance then ["no-redundancy requires bl=nfservice-instance"] else []) ++
    (if !bi.hasParam .nfservinst then ["no-redundancy requires nfservinst"] else []) ++
    (if !bi.hasParam .nfserviceset && !bi.hasParam .nfinst then
      ["no-redundancy requires nfserviceset or nfinst"] else []) ++
    (if !peerSupportsNoRedundancy then ["no-redundancy sent to peer without support"] else [])
  else []

/-- Check `nr` (notification receiver URI) fragment requirement for common URIs. -/
def checkBindingNotifReceiver (bi : BindingIndication) (callbackUriHasFragmentIfCommon : Bool) :
    List String :=
  if bi.notifReceiver.isSome && !callbackUriHasFragmentIfCommon then
    ["common notification URI requires correlationID fragment"]
  else []

/-- Check `callback-uri-prefix` syntax and uniqueness requirements. -/
def checkBindingCallbackUriPrefix (bi : BindingIndication)
    (prefixUniquelyIdentifiesInstance : Bool) : List String :=
  match bi.callbackUriPrefix with
  | some p =>
    (if !isPathAbsolute p then ["callback-uri-prefix must be path-absolute"] else []) ++
    (if !prefixUniquelyIdentifiesInstance then
      ["authority and callback-uri-prefix must uniquely identify consumer instance"] else [])
  | none => []

/-- Validate semantic requirements of a `BindingIndication` (clause 5.2.3.2.6). -/
def checkBindingIndication (bi : BindingIndication)
    (isMultiContextUpdate : Bool := false)
    (peerSupportsNoRedundancy : Bool := true)
    (callbackUriHasFragmentIfCommon : Bool := true)
    (prefixUniquelyIdentifiesInstance : Bool := true) : List String :=
  checkBindingGroupParams bi isMultiContextUpdate ++
  checkBindingUriBase bi isMultiContextUpdate ++
  checkBindingNoRedundancy bi peerSupportsNoRedundancy ++
  checkBindingNotifReceiver bi callbackUriHasFragmentIfCommon ++
  checkBindingCallbackUriPrefix bi prefixUniquelyIdentifiesInstance

/-- The parameters of a binding indication that name a binding entity for reselection. With
`no-redundancy`, `nfserviceset` and `nfinst` only identify the NF service instance. -/
@[req "REQ-29500-5.2.3.2.6-019"]
def reselectionEntities (bi : BindingIndication) : List (BindingParamName × String) :=
  bi.params.filter fun p =>
    decide (p.1 = .nfset ∨ p.1 = .nfservinst) ||
      (!bi.noRedundancy && decide (p.1 = .nfinst ∨ p.1 = .nfserviceset))

/-- Round-trip proof for a canonical `BindingIndication` with binding parameters. -/
theorem BindingIndication.parse_print_basic (bl : BindingLevel)
    (params : List (BindingParamName × String))
    (hne : params ≠ [])
    (hps : ∀ p ∈ params, isSafeField p.2 [';', ',', '"'] = true) :
    BindingIndication.parse (BindingIndication.print { bl, params }) = some { bl, params } := by
  let segs := ("bl=" ++ bl.print) :: params.map (fun p => p.1.print ++ "=" ++ p.2)
  have hfree : ∀ x ∈ segs, ∀ c ∈ x.toList, c ≠ ';' := by
    intro x hx; simp [segs] at hx
    rcases hx with rfl | ⟨k, v, hp, rfl⟩
    · exact append_no_char (by decide) (BindingLevel.print_no_semi bl)
    · exact append_no_char (append_no_char (BindingParamName.print_no_semi k) (by decide))
        (isSafeField_no_char (hps (k, v) hp) (by simp))
  have htrim : ∀ x ∈ segs, trimWsChars x.toList = x.toList := by
    intro x hx; simp [segs] at hx
    rcases hx with rfl | ⟨k, v, hp, rfl⟩
    · exact trimWsChars_of_no_ws _ (append_no_ws (by decide) (BindingLevel.print_no_ws bl))
    · exact trimWsChars_of_no_ws _
        (append_no_ws (append_no_ws (BindingParamName.print_no_ws k) (by decide))
          (isSafeField_no_ws (hps (k, v) hp)))
  have hsp : splitSemiTrim (joinSep (String.ofList [';', ' ']) segs) = segs :=
    splitTrim_joinSep_of_ne_space ';' (by decide) segs (by simp [segs]) hfree htrim
  have hbl : parseEqPair ("bl=" ++ bl.print) = some ("bl", bl.print) := by
    have hrew : "bl=" ++ bl.print = "bl" ++ "=" ++ bl.print := by
      apply String.toList_inj.mp; simp [String.toList_append]
    rw [hrew]; exact parseEqPair_print "bl" bl.print (by decide) (by decide) (BindingLevel.print_trim bl)
  let step : BindingIndication → String → Option BindingIndication :=
    fun a item =>
      match parseEqPair item with
      | none => none
      | some ("recoverytime", v) => (unquoteStr v).map (fun r => { a with recoveryTime := some r })
      | some ("nr", v) => if isSimpleUri v then some { a with notifReceiver := some v } else none
      | some ("group", v) => (parseBool v).map (fun b => { a with group := some b })
      | some ("no-redundancy", "true") => some { a with noRedundancy := true }
      | some ("callback-uri-prefix", v) =>
        match unquoteStr v with
        | some p => if isPathAbsolute p then some { a with callbackUriPrefix := some p } else none
        | none => none
      | some (k, v) =>
        match BindingParamName.parse k with
        | some pn => if isSafeField v [';', ',', '"'] then some { a with params := a.params ++ [(pn, v)] } else none
        | none =>
          match GroupParamName.parse k with
          | some gn => if isSafeField v [';', ',', '"'] then some { a with groupParams := a.groupParams ++ [(gn, v)] } else none
          | none => none
  have hfold : ∀ (rest : List (BindingParamName × String)) (acc : BindingIndication),
      (∀ p ∈ rest, isSafeField p.2 [';', ',', '"'] = true) →
      (rest.map (fun p => p.1.print ++ "=" ++ p.2)).foldlM step acc =
        some { acc with params := acc.params ++ rest } := by
    intro rest
    induction rest with
    | nil => intro acc _; simp
    | cons hd tl ih =>
      obtain ⟨k, v⟩ := hd
      intro acc hall
      have hs := hall (k, v) (by simp)
      have heq := parseEqPair_print k.print v
        (BindingParamName.print_no_eq k) (BindingParamName.print_trim k) (isSafeField_trimWsChars hs)
      simp only [List.map_cons, List.foldlM_cons]
      have hstep : step acc (k.print ++ "=" ++ v) = some { acc with params := acc.params ++ [(k, v)] } := by
        cases k <;> (
          dsimp only [step, BindingParamName.print] at heq ⊢
          rw [heq]
          simp [BindingParamName.parse, hs])
      rw [hstep]
      have hbind : (some { acc with params := acc.params ++ [(k, v)] } >>= fun b =>
          (tl.map (fun p => p.1.print ++ "=" ++ p.2)).foldlM step b) =
          (tl.map (fun p => p.1.print ++ "=" ++ p.2)).foldlM step
            { acc with params := acc.params ++ [(k, v)] } := rfl
      rw [hbind, ih _ (fun p hp => hall p (by simp [hp]))]
      simp [List.append_assoc]
  have hne_b : params.isEmpty = false := by
    cases params with | nil => exact (hne rfl).elim | cons _ _ => rfl
  have hprint_eq : BindingIndication.print { bl, params } =
      joinSep (String.ofList [';', ' ']) segs := by
    unfold BindingIndication.print
    simp only [List.append_nil, List.singleton_append, List.map_nil,
      Bool.false_eq_true, ↓reduceIte, segs]
  unfold BindingIndication.parse
  rw [hprint_eq, hsp]
  dsimp only [segs]
  rw [hbl]
  simp only [BindingLevel.parse_print]
  change (match (params.map (fun p => p.1.print ++ "=" ++ p.2)).foldlM step { bl, params := [] } with | _ => _) = _
  rw [hfold params { bl, params := [] } hps]
  simp [hne_b]

/-! ## Clause 5.2.3.2.7: `3gpp-Sbi-Discovery-*` -/

/-- OpenAPI serialization style for `3gpp-Sbi-Discovery-*` headers. -/
inductive DiscoveryStyle where
  | simple | applicationJson
  deriving DecidableEq, Repr

/-- Parsed `3gpp-Sbi-Discovery-<param>` header (clause 5.2.3.2.7). -/
structure DiscoveryHeader where
  paramName : String
  value : String
  style : DiscoveryStyle := .simple
  deriving DecidableEq, Repr

@[req "REQ-29500-5.2.3.2.7-003"]
def DiscoveryHeader.headerName (d : DiscoveryHeader) : String :=
  "3gpp-Sbi-Discovery-" ++ d.paramName

@[req "REQ-29500-5.2.3.2.7-003"]
def parseDiscoveryHeaderName (name : String) : Option String :=
  let pref := "3gpp-sbi-discovery-".toList
  match stripPrefixChars pref (toLowerAscii name).toList with
  | some rest =>
    if rest.isEmpty then none
    else some (String.ofList (name.toList.drop pref.length))
  | none => none

private theorem toLowerAscii_map_append (a b : List Char) :
    (a ++ b).map toLowerAsciiChar = a.map toLowerAsciiChar ++ b.map toLowerAsciiChar :=
  List.map_append

@[req "REQ-29500-5.2.3.2.7-003"]
theorem parseDiscoveryHeaderName_prefix (param : String) (hne : !param.isEmpty = true) :
    parseDiscoveryHeaderName ("3gpp-Sbi-Discovery-" ++ param) = some param := by
  unfold parseDiscoveryHeaderName
  have hlow : (toLowerAscii ("3gpp-Sbi-Discovery-" ++ param)).toList =
      "3gpp-sbi-discovery-".toList ++ param.toList.map toLowerAsciiChar := by
    rw [toLowerAscii, String.toList_ofList, String.toList_append, List.map_append]
    congr 1
  have hstrip := stripPrefixChars_append "3gpp-sbi-discovery-".toList (param.toList.map toLowerAsciiChar)
  have hne' : (param.toList.map toLowerAsciiChar).isEmpty = false := by
    cases h : param.toList with
    | nil =>
      have : param = "" := by rw [← String.ofList_toList (s := param), h]
      simp [this] at hne
    | cons _ _ => rfl
  dsimp only
  rw [hlow, hstrip]
  simp [hne', String.toList_append, String.ofList_toList]

/-- Check serialization style (`application/json` vs `simple`) for discovery headers. -/
def checkDiscoveryHeaderStyles (headers : List DiscoveryHeader)
    (jsonParams : List String := []) : List String :=
  headers.filterMap (fun d =>
    if jsonParams.contains d.paramName && d.style != .applicationJson then
      some ("expected application/json style for: " ++ d.paramName)
    else none)

/-- Check discovery headers against parameter lists and serialization styles given by the caller. -/
def checkDiscoveryHeaders (headers : List DiscoveryHeader)
    (mandatoryParams : List String := [])
    (jsonParams : List String := [])
    (allowedParams : Option (List String) := none) : List String :=
  let present := headers.map (·.paramName)
  let eMissing := mandatoryParams.filterMap (fun p =>
    if present.contains p then none else some ("missing discovery param: " ++ p))
  let eUnknown := match allowedParams with
    | none => []
    | some allowed => headers.filterMap (fun d =>
      if allowed.contains d.paramName then none
      else some ("unknown discovery param: " ++ d.paramName))
  eMissing ++ eUnknown ++ checkDiscoveryHeaderStyles headers jsonParams

/-! ## Clause 5.2.3.2.8: `3gpp-Sbi-Producer-Id` -/

/-- Parsed `3gpp-Sbi-Producer-Id` header (clause 5.2.3.2.8). -/
structure ProducerId where
  nfinst : String
  nfservinst : Option String := none
  nfset : Option String := none
  nfserviceset : Option String := none
  deriving DecidableEq, Repr

def ProducerId.wellFormed (p : ProducerId) : Bool :=
  isSafeField p.nfinst [';', ',', '"'] &&
  (match p.nfservinst with | none => true | some s => isSafeField s [';', ',', '"']) &&
  (match p.nfset with | none => true | some s => isSafeField s [';', ',', '"']) &&
  (match p.nfserviceset with | none => true | some s => isSafeField s [';', ',', '"'])

def ProducerId.print (p : ProducerId) : String :=
  let s1 := ["nfinst=" ++ p.nfinst]
  let s2 := match p.nfservinst with | none => [] | some v => ["nfservinst=" ++ v]
  let s3 := match p.nfset with | none => [] | some v => ["nfset=" ++ v]
  let s4 := match p.nfserviceset with | none => [] | some v => ["nfserviceset=" ++ v]
  joinSep "; " (s1 ++ s2 ++ s3 ++ s4)

def ProducerId.parse (s : String) : Option ProducerId :=
  match splitSemiTrim s with
  | first :: rest =>
    match parseEqPair first with
    | some ("nfinst", inst) =>
      if !isSafeField inst [';', ',', '"'] then none
      else
        let step (acc : ProducerId) (item : String) : Option ProducerId :=
          match parseEqPair item with
          | some ("nfservinst", v) =>
            if isSafeField v [';', ',', '"'] then some { acc with nfservinst := some v } else none
          | some ("nfset", v) =>
            if isSafeField v [';', ',', '"'] then some { acc with nfset := some v } else none
          | some ("nfserviceset", v) =>
            if isSafeField v [';', ',', '"'] then some { acc with nfserviceset := some v } else none
          | _ => none
        rest.foldlM step { nfinst := inst }
    | _ => none
  | [] => none

private def optKvSeg (k : String) : Option String → List String
  | none => []
  | some v => [k ++ "=" ++ v]

theorem ProducerId.parse_print (p : ProducerId) (hwf : p.wellFormed = true) :
    ProducerId.parse p.print = some p := by
  cases p with
  | mk nfinst nfservinst nfset nfserviceset =>
    simp only [ProducerId.wellFormed, Bool.and_eq_true] at hwf
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hwf
    let segs := ("nfinst=" ++ nfinst) ::
      (optKvSeg "nfservinst" nfservinst ++ optKvSeg "nfset" nfset ++ optKvSeg "nfserviceset" nfserviceset)
    have hsp : splitSemiTrim (joinSep (String.ofList [';', ' ']) segs) = segs := by
      apply splitTrim_joinSep_of_ne_space ';' (by decide) segs (by simp [segs])
      · intro x hx; simp [segs] at hx
        rcases hx with rfl | hx | hx | hx
        · exact append_no_char (by decide) (isSafeField_no_char h1 (by simp))
        · cases hs : nfservinst with | none => simp [hs, optKvSeg] at hx | some v => simp [hs, optKvSeg] at hx; subst hx; exact append_no_char (by decide) (isSafeField_no_char (by simpa [hs] using h2) (by simp))
        · cases hs : nfset with | none => simp [hs, optKvSeg] at hx | some v => simp [hs, optKvSeg] at hx; subst hx; exact append_no_char (by decide) (isSafeField_no_char (by simpa [hs] using h3) (by simp))
        · cases hs : nfserviceset with | none => simp [hs, optKvSeg] at hx | some v => simp [hs, optKvSeg] at hx; subst hx; exact append_no_char (by decide) (isSafeField_no_char (by simpa [hs] using h4) (by simp))
      · intro x hx; simp [segs] at hx
        rcases hx with rfl | hx | hx | hx
        · exact trimWsChars_of_no_ws _ (append_no_ws (by decide) (isSafeField_no_ws h1))
        · cases hs : nfservinst with | none => simp [hs, optKvSeg] at hx | some v => simp [hs, optKvSeg] at hx; subst hx; exact trimWsChars_of_no_ws _ (append_no_ws (by decide) (isSafeField_no_ws (by simpa [hs] using h2)))
        · cases hs : nfset with | none => simp [hs, optKvSeg] at hx | some v => simp [hs, optKvSeg] at hx; subst hx; exact trimWsChars_of_no_ws _ (append_no_ws (by decide) (isSafeField_no_ws (by simpa [hs] using h3)))
        · cases hs : nfserviceset with | none => simp [hs, optKvSeg] at hx | some v => simp [hs, optKvSeg] at hx; subst hx; exact trimWsChars_of_no_ws _ (append_no_ws (by decide) (isSafeField_no_ws (by simpa [hs] using h4)))
    have hp1 : parseEqPair ("nfinst=" ++ nfinst) = some ("nfinst", nfinst) := by
      have hrew : "nfinst=" ++ nfinst = "nfinst" ++ "=" ++ nfinst := by
        apply String.toList_inj.mp; simp [String.toList_append]
      rw [hrew]; exact parseEqPair_print "nfinst" nfinst (by decide) (by decide) (isSafeField_trimWsChars h1)
    have hjoin_eq : ProducerId.print { nfinst, nfservinst, nfset, nfserviceset } =
        joinSep (String.ofList [';', ' ']) segs := by
      unfold ProducerId.print
      cases nfservinst <;> cases nfset <;> cases nfserviceset <;> rfl
    unfold ProducerId.parse
    rw [hjoin_eq, hsp]
    dsimp only [segs]
    rw [hp1]
    simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases nfservinst with
    | none =>
      cases nfset with
      | none =>
        cases nfserviceset with
        | none => rfl
        | some v4 =>
          have hp4 : parseEqPair ("nfserviceset=" ++ v4) = some ("nfserviceset", v4) := by
            have hrew : "nfserviceset=" ++ v4 = "nfserviceset" ++ "=" ++ v4 := by
              apply String.toList_inj.mp; simp [String.toList_append]
            rw [hrew]; exact parseEqPair_print "nfserviceset" v4 (by decide) (by decide) (isSafeField_trimWsChars h4)
          simp [optKvSeg, hp4, h4]
      | some v3 =>
        have hp3 : parseEqPair ("nfset=" ++ v3) = some ("nfset", v3) := by
          have hrew : "nfset=" ++ v3 = "nfset" ++ "=" ++ v3 := by
            apply String.toList_inj.mp; simp [String.toList_append]
          rw [hrew]; exact parseEqPair_print "nfset" v3 (by decide) (by decide) (isSafeField_trimWsChars h3)
        cases nfserviceset with
        | none => simp [optKvSeg, hp3, h3]
        | some v4 =>
          have hp4 : parseEqPair ("nfserviceset=" ++ v4) = some ("nfserviceset", v4) := by
            have hrew : "nfserviceset=" ++ v4 = "nfserviceset" ++ "=" ++ v4 := by
              apply String.toList_inj.mp; simp [String.toList_append]
            rw [hrew]; exact parseEqPair_print "nfserviceset" v4 (by decide) (by decide) (isSafeField_trimWsChars h4)
          simp [optKvSeg, hp3, h3, hp4, h4]
    | some v2 =>
      have hp2 : parseEqPair ("nfservinst=" ++ v2) = some ("nfservinst", v2) := by
        have hrew : "nfservinst=" ++ v2 = "nfservinst" ++ "=" ++ v2 := by
          apply String.toList_inj.mp; simp [String.toList_append]
        rw [hrew]; exact parseEqPair_print "nfservinst" v2 (by decide) (by decide) (isSafeField_trimWsChars h2)
      cases nfset with
      | none =>
        cases nfserviceset with
        | none => simp [optKvSeg, hp2, h2]
        | some v4 =>
          have hp4 : parseEqPair ("nfserviceset=" ++ v4) = some ("nfserviceset", v4) := by
            have hrew : "nfserviceset=" ++ v4 = "nfserviceset" ++ "=" ++ v4 := by
              apply String.toList_inj.mp; simp [String.toList_append]
            rw [hrew]; exact parseEqPair_print "nfserviceset" v4 (by decide) (by decide) (isSafeField_trimWsChars h4)
          simp [optKvSeg, hp2, h2, hp4, h4]
      | some v3 =>
        have hp3 : parseEqPair ("nfset=" ++ v3) = some ("nfset", v3) := by
          have hrew : "nfset=" ++ v3 = "nfset" ++ "=" ++ v3 := by
            apply String.toList_inj.mp; simp [String.toList_append]
          rw [hrew]; exact parseEqPair_print "nfset" v3 (by decide) (by decide) (isSafeField_trimWsChars h3)
        cases nfserviceset with
        | none => simp [optKvSeg, hp2, h2, hp3, h3]
        | some v4 =>
          have hp4 : parseEqPair ("nfserviceset=" ++ v4) = some ("nfserviceset", v4) := by
            have hrew : "nfserviceset=" ++ v4 = "nfserviceset" ++ "=" ++ v4 := by
              apply String.toList_inj.mp; simp [String.toList_append]
            rw [hrew]; exact parseEqPair_print "nfserviceset" v4 (by decide) (by decide) (isSafeField_trimWsChars h4)
          simp [optKvSeg, hp2, h2, hp3, h3, hp4, h4]

/-! ## Clauses 5.2.3.2.9 and 5.2.3.2.10: `3gpp-Sbi-Oci` and `3gpp-Sbi-Lci` -/

/-- Scope of an OCI or LCI entry (clauses 5.2.3.2.9 and 5.2.3.2.10). -/
inductive ControlScope where
  | nfInstance (nfinst : String) (serviceName : Option String := none)
  | nfSet (nfset : String) (serviceName : Option String := none)
  | nfServiceInstance (nfservinst : String) (nfInst : Option String := none)
  | nfServiceSet (nfserviceset : String)
  | callbackUri (uris : List String)
  | scpFqdn (fqdn : String)
  | seppFqdn (fqdn : String)
  deriving DecidableEq, Repr

def ControlScope.validForLci : ControlScope → Bool
  | .nfInstance _ none | .nfSet _ none | .nfServiceInstance _ _
  | .nfServiceSet _ | .scpFqdn _ | .seppFqdn _ => true
  | _ => false

def ControlScope.printParts : ControlScope → List String
  | .nfInstance i none => ["NF-Instance: " ++ i]
  | .nfInstance i (some sn) => ["NF-Instance: " ++ i, "Service-Name: " ++ sn]
  | .nfSet s none => ["NF-Set: " ++ s]
  | .nfSet s (some sn) => ["NF-Set: " ++ s, "Service-Name: " ++ sn]
  | .nfServiceInstance si none => ["NF-Service-Instance: " ++ si]
  | .nfServiceInstance si (some i) => ["NF-Service-Instance: " ++ si, "NF-Inst: " ++ i]
  | .nfServiceSet ss => ["NF-Service-Set: " ++ ss]
  | .callbackUri uris => ["Callback-Uri: " ++ joinSep " & " (uris.map (fun u => "\"" ++ u ++ "\""))]
  | .scpFqdn f => ["SCP-FQDN: " ++ f]
  | .seppFqdn f => ["SEPP-FQDN: " ++ f]

def parseSeconds (s : String) : Option Nat :=
  match s.toList.reverse with
  | 's' :: digitsRev => parseNatChars digitsRev.reverse
  | _ => none

theorem parseSeconds_print (n : Nat) : parseSeconds (printNat n ++ "s") = some n := by
  simp [parseSeconds, printNat, String.toList_append, parseNatChars_printNatChars]

/-- A percentage: a decimal string of up to 3 digits followed by `%`, from 0 to 100. -/
def parsePercent (s : String) : Option Nat :=
  match s.toList.reverse with
  | '%' :: digitsRev =>
    if 3 < digitsRev.length then none else
    match parseNatChars digitsRev.reverse with
    | some n => if n ≤ 100 then some n else none
    | none => none
  | _ => none

private theorem printNatCharsAux_length_le (k : Nat) :
    ∀ n < 10 ^ k, ∀ acc, (printNatCharsAux n acc).length ≤ k + acc.length := by
  induction k with
  | zero =>
    intro n hn acc
    obtain rfl : n = 0 := by simpa using hn
    simp [printNatCharsAux]
  | succ k ih =>
    intro n hn acc
    cases n with
    | zero => simp [printNatCharsAux]
    | succ m =>
      have hq : (m + 1) / 10 < 10 ^ k := by
        rw [Nat.pow_succ] at hn
        omega
      have := ih _ hq (decDigitChar ((m + 1) % 10) :: acc)
      rw [printNatCharsAux]
      simp only [List.length_cons] at this
      omega

private theorem printNatChars_length_le_three (n : Nat) (h : n ≤ 100) :
    (printNatChars n).length ≤ 3 := by
  unfold printNatChars
  split
  · decide
  · exact printNatCharsAux_length_le 3 n (by omega) []

theorem parsePercent_print (n : Nat) (h : n ≤ 100) : parsePercent (printNat n ++ "%") = some n := by
  have hl := printNatChars_length_le_three n h
  simp [parsePercent, printNat, String.toList_append, parseNatChars_printNatChars, h,
    Nat.not_lt.mpr hl]

/-- One OCI entry inside `3gpp-Sbi-Oci` (clause 5.2.3.2.9). -/
structure OciEntry where
  timestamp : String
  validityPeriodSec : Nat
  reductionMetric : Nat
  scope : ControlScope
  sNssaiList : List String := []
  dnnList : List String := []
  extendRegTimer : Option Bool := none
  deriving DecidableEq, Repr

def OciEntry.print (e : OciEntry) : String :=
  let base :=
    [ "Timestamp: \"" ++ e.timestamp ++ "\""
    , "Period-of-Validity: " ++ printNat e.validityPeriodSec ++ "s"
    , "Overload-Reduction-Metric: " ++ printNat e.reductionMetric ++ "%"
    ]
  let sc := e.scope.printParts
  let sn := if e.sNssaiList.isEmpty then [] else ["S-NSSAI: " ++ joinSep " & " e.sNssaiList]
  let dn := if e.dnnList.isEmpty then [] else ["DNN: " ++ joinSep " & " e.dnnList]
  let ert := match e.extendRegTimer with
    | none => []
    | some b => ["Extend-Registration-Timer: " ++ printBool b]
  joinSep "; " (base ++ sc ++ sn ++ dn ++ ert)

/-- Parse an OCI header entry: timestamp, validity period, reduction metric and scope are all
required. The metric is a decimal string of up to 3 digits from 0 to 100 (`parsePercent`). -/
@[req "REQ-29500-6.4.3.4.1-017" "REQ-29500-5.2.3.2.9-001"]
def OciEntry.parse (s : String) : Option OciEntry :=
  match splitSemiTrim s with
  | tsPart :: vpPart :: mPart :: scPart :: rest =>
    match parseColonPair tsPart, parseColonPair vpPart, parseColonPair mPart, parseColonPair scPart with
    | some ("Timestamp", tsQ), some ("Period-of-Validity", vpS),
      some ("Overload-Reduction-Metric", mS), some (scK, scV) =>
      match unquoteStr tsQ, parseSeconds vpS, parsePercent mS with
      | some ts, some vp, some metric =>
        let scopeInit : Option ControlScope :=
          match scK with
          | "NF-Instance" => some (.nfInstance scV)
          | "NF-Set" => some (.nfSet scV)
          | "NF-Service-Instance" => some (.nfServiceInstance scV)
          | "NF-Service-Set" => some (.nfServiceSet scV)
          | "Callback-Uri" => (splitAmpTrim scV |>.mapM unquoteStr).map .callbackUri
          | "SCP-FQDN" => some (.scpFqdn scV)
          | "SEPP-FQDN" => some (.seppFqdn scV)
          | _ => none
        match scopeInit with
        | none => none
        | some sc0 =>
          let step (acc : OciEntry) (item : String) : Option OciEntry :=
            match parseColonPair item with
            | some ("NF-Inst", i) =>
              match acc.scope with
              | .nfServiceInstance si none => some { acc with scope := .nfServiceInstance si (some i) }
              | _ => none
            | some ("Service-Name", sn) =>
              match acc.scope with
              | .nfInstance i none => some { acc with scope := .nfInstance i (some sn) }
              | .nfSet s none => some { acc with scope := .nfSet s (some sn) }
              | _ => none
            | some ("S-NSSAI", v) => some { acc with sNssaiList := splitAmpTrim v }
            | some ("DNN", v) => some { acc with dnnList := splitAmpTrim v }
            | some ("Extend-Registration-Timer", v) =>
              (parseBool v).map (fun b => { acc with extendRegTimer := some b })
            | _ => none
          rest.foldlM step
            { timestamp := ts, validityPeriodSec := vp, reductionMetric := metric, scope := sc0 }
      | _, _, _ => none
    | _, _, _, _ => none
  | _ => none

/-- The OCI `Extend-Registration-Timer` indication a receiver takes: an NF of the IMS network
takes it; another NF may ignore it (`ignores` is its choice). -/
@[req "REQ-29500-5.2.3.2.9-004"]
def effectiveOciExtendRegTimer (e : OciEntry) (isImsNf ignores : Bool) : Option Bool :=
  if !isImsNf && ignores then none else e.extendRegTimer

/-- The registration timer given to a UE trying to get access to the IMS network by an NF that
received the OCI: a `true` `Extend-Registration-Timer` indication extends the normal timer to the
locally configured longer one. -/
@[req "REQ-29500-5.2.3.2.9-003"]
def registrationTimerUnderOci (e : OciEntry) (isImsNf ignores : Bool) (normal longer : Nat) :
    Nat :=
  if effectiveOciExtendRegTimer e isImsNf ignores == some true then max normal longer
  else normal

/-- Check OCI `NF-Service-Instance` scope identifier and `S-NSSAI` object formatting. -/
@[req "REQ-29500-5.2.3.2.9-006"]
def checkOciScopeAndSnssai (e : OciEntry) (sNssaiUsesObjectFormat : Bool := true) : List String :=
  let eNfInst :=
    match e.scope with
    | .nfServiceInstance _ none => ["NF-Service-Instance scope requires NF-Inst"]
    | _ => []
  let eSnssai :=
    if !e.sNssaiList.isEmpty && !sNssaiUsesObjectFormat then
      ["S-NSSAI must be percent-encoded JSON object format"]
    else if e.sNssaiList.any (fun x => !isValidPctEncoded x) then
      ["S-NSSAI contains invalid percent-encoding"]
    else []
  eNfInst ++ eSnssai

def checkOciEntry (e : OciEntry) (sNssaiUsesObjectFormat : Bool := true) : List String :=
  let eMetric := if e.reductionMetric ≤ 100 then [] else ["Overload-Reduction-Metric must be 0..100"]
  eMetric ++ checkOciScopeAndSnssai e sNssaiUsesObjectFormat

@[req "REQ-29500-5.2.3.2.9-007"]
def resolveOciNfInst (scope : ControlScope) (lastKnownNfInst : Option String) : ControlScope :=
  match scope with
  | .nfServiceInstance si none => .nfServiceInstance si lastKnownNfInst
  | other => other

theorem OciEntry.parse_print_nfInstance (ts inst : String) (vp m : Nat)
    (hts : isSafeField ts [';', '"'] = true)
    (hinst : isSafeField inst [';', ',', '"'] = true)
    (hm : m ≤ 100) :
    OciEntry.parse
      (OciEntry.print { timestamp := ts, validityPeriodSec := vp,
                        reductionMetric := m, scope := .nfInstance inst }) =
    some { timestamp := ts, validityPeriodSec := vp,
           reductionMetric := m, scope := .nfInstance inst } := by
  let s1 := "Timestamp: \"" ++ ts ++ "\""
  let s2 := "Period-of-Validity: " ++ printNat vp ++ "s"
  let s3 := "Overload-Reduction-Metric: " ++ printNat m ++ "%"
  let s4 := "NF-Instance: " ++ inst
  have h1f : ∀ c ∈ s1.toList, c ≠ ';' :=
    append_no_char (append_no_char (by decide) (isSafeField_no_char hts (by simp))) (by decide)
  have h2f : ∀ c ∈ s2.toList, c ≠ ';' :=
    append_no_char (append_no_char (by decide) (printNat_no_semi vp)) (by decide)
  have h3f : ∀ c ∈ s3.toList, c ≠ ';' :=
    append_no_char (append_no_char (by decide) (printNat_no_semi m)) (by decide)
  have h4f : ∀ c ∈ s4.toList, c ≠ ';' :=
    append_no_char (by decide) (isSafeField_no_char hinst (by simp))
  have h1t : trimWsChars s1.toList = s1.toList :=
    trimWsChars_str_append_ends ("Timestamp: \"" ++ ts) "\"" (c1 := 'T') (c2 := '"')
      (by simp [String.toList_append]) (by decide) (by decide) (by decide)
  have h2t : trimWsChars s2.toList = s2.toList :=
    trimWsChars_str_append_ends ("Period-of-Validity: " ++ printNat vp) "s" (c1 := 'P') (c2 := 's')
      (by simp [String.toList_append]) (by decide) (by decide) (by decide)
  have h3t : trimWsChars s3.toList = s3.toList :=
    trimWsChars_str_append_ends ("Overload-Reduction-Metric: " ++ printNat m) "%" (c1 := 'O') (c2 := '%')
      (by simp [String.toList_append]) (by decide) (by decide) (by decide)
  have h4t : trimWsChars s4.toList = s4.toList := by
    have hne := isSafeField_toList_ne_nil hinst
    exact trimWsChars_str_append_ends "NF-Instance: " inst (c1 := 'N')
      (c2 := inst.toList.getLast hne) (by decide) (List.getLast?_eq_some_getLast hne)
      (by decide) (isSafeField_no_ws hinst _ (List.getLast_mem hne))
  have hsp : splitSemiTrim (joinSep (String.ofList [';', ' ']) [s1, s2, s3, s4]) =
      [s1, s2, s3, s4] :=
    splitTrim_joinSep_of_ne_space ';' (by decide) [s1, s2, s3, s4] (by simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  have hp1 : parseColonPair s1 = some ("Timestamp", "\"" ++ ts ++ "\"") := by
    have hrew : s1 = "Timestamp" ++ ": " ++ ("\"" ++ ts ++ "\"") := by
      apply String.toList_inj.mp; simp [s1, String.toList_append]
    rw [hrew]; exact parseColonPair_print "Timestamp" ("\"" ++ ts ++ "\"") (by decide) (by decide)
      (trimWsChars_str_append_ends ("\"" ++ ts) "\"" (c1 := '"') (c2 := '"')
        (by simp [String.toList_append]) (by decide) (by decide) (by decide))
  have hp2 : parseColonPair s2 = some ("Period-of-Validity", printNat vp ++ "s") :=
    parseColonPair_print "Period-of-Validity" (printNat vp ++ "s") (by decide) (by decide)
      (trimWsChars_of_no_ws _ (append_no_ws (printNat_no_ws vp) (by decide)))
  have hp3 : parseColonPair s3 = some ("Overload-Reduction-Metric", printNat m ++ "%") :=
    parseColonPair_print "Overload-Reduction-Metric" (printNat m ++ "%") (by decide) (by decide)
      (trimWsChars_of_no_ws _ (append_no_ws (printNat_no_ws m) (by decide)))
  have hp4 : parseColonPair s4 = some ("NF-Instance", inst) :=
    parseColonPair_print "NF-Instance" inst (by decide) (by decide) (isSafeField_trimWsChars hinst)
  unfold OciEntry.parse OciEntry.print
  dsimp only [ControlScope.printParts]
  simp only [List.isEmpty_nil, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
  rw [show joinSep "; " [s1, s2, s3, s4] = joinSep (String.ofList [';', ' ']) [s1, s2, s3, s4] from rfl, hsp]
  dsimp only
  rw [hp1, hp2, hp3, hp4]
  simp [unquoteStr_quote, parseSeconds_print, parsePercent_print m hm]

/-- One LCI entry inside `3gpp-Sbi-Lci` (clause 5.2.3.2.10). -/
structure LciEntry where
  timestamp : String
  loadMetric : Nat
  scope : ControlScope
  sNssaiList : List String := []
  dnnList : List String := []
  relativeCapacity : Option Nat := none
  deriving DecidableEq, Repr

def LciEntry.print (e : LciEntry) : String :=
  let base :=
    [ "Timestamp: \"" ++ e.timestamp ++ "\""
    , "Load-Metric: " ++ printNat e.loadMetric ++ "%"
    ]
  let sc := e.scope.printParts
  let sn := if e.sNssaiList.isEmpty then [] else ["S-NSSAI: " ++ joinSep " & " e.sNssaiList]
  let dn := if e.dnnList.isEmpty then [] else ["DNN: " ++ joinSep " & " e.dnnList]
  let rc := match e.relativeCapacity with
    | none => []
    | some c => ["Relative-Capacity: " ++ printNat c ++ "%"]
  joinSep "; " (base ++ sc ++ sn ++ dn ++ rc)

/-- Parse an LCI header entry: timestamp, load metric and scope are all required. The metric
is a decimal string of up to 3 digits from 0 to 100 (`parsePercent`). -/
@[req "REQ-29500-6.3.3.4.1-011" "REQ-29500-5.2.3.2.10-001"]
def LciEntry.parse (s : String) : Option LciEntry :=
  match splitSemiTrim s with
  | tsPart :: mPart :: scPart :: rest =>
    match parseColonPair tsPart, parseColonPair mPart, parseColonPair scPart with
    | some ("Timestamp", tsQ), some ("Load-Metric", mS), some (scK, scV) =>
      match unquoteStr tsQ, parsePercent mS with
      | some ts, some metric =>
        let scopeInit : Option ControlScope :=
          match scK with
          | "NF-Instance" => some (.nfInstance scV)
          | "NF-Set" => some (.nfSet scV)
          | "NF-Service-Instance" => some (.nfServiceInstance scV)
          | "NF-Service-Set" => some (.nfServiceSet scV)
          | "SCP-FQDN" => some (.scpFqdn scV)
          | "SEPP-FQDN" => some (.seppFqdn scV)
          | _ => none
        match scopeInit with
        | none => none
        | some sc0 =>
          let step (acc : LciEntry) (item : String) : Option LciEntry :=
            match parseColonPair item with
            | some ("NF-Inst", i) =>
              match acc.scope with
              | .nfServiceInstance si none => some { acc with scope := .nfServiceInstance si (some i) }
              | _ => none
            | some ("S-NSSAI", v) => some { acc with sNssaiList := splitAmpTrim v }
            | some ("DNN", v) => some { acc with dnnList := splitAmpTrim v }
            | some ("Relative-Capacity", v) =>
              (parsePercent v).map (fun c => { acc with relativeCapacity := some c })
            | _ => none
          rest.foldlM step { timestamp := ts, loadMetric := metric, scope := sc0 }
      | _, _ => none
    | _, _, _ => none
  | _ => none

/-- Check LCI `NF-Service-Instance` scope identifier and `S-NSSAI` object formatting. -/
@[req "REQ-29500-5.2.3.2.10-004"]
def checkLciScopeAndSnssai (e : LciEntry) (sNssaiUsesObjectFormat : Bool := true) : List String :=
  let eNfInst :=
    match e.scope with
    | .nfServiceInstance _ none => ["NF-Service-Instance scope requires NF-Inst"]
    | _ => []
  let eSnssai :=
    if !e.sNssaiList.isEmpty && !sNssaiUsesObjectFormat then
      ["S-NSSAI must be percent-encoded JSON object format"]
    else if e.sNssaiList.any (fun x => !isValidPctEncoded x) then
      ["S-NSSAI contains invalid percent-encoding"]
    else []
  eNfInst ++ eSnssai

def checkLciEntry (e : LciEntry) (sNssaiUsesObjectFormat : Bool := true) : List String :=
  let eMetric := if e.loadMetric ≤ 100 then [] else ["Load-Metric must be 0..100"]
  let eScope := if e.scope.validForLci then [] else ["invalid Load Control Scope"]
  let eRc :=
    match e.relativeCapacity with
    | some c => if c ≤ 100 then [] else ["Relative-Capacity must be 0..100"]
    | none => []
  eMetric ++ eScope ++ eRc ++ checkLciScopeAndSnssai e sNssaiUsesObjectFormat

@[req "REQ-29500-5.2.3.2.10-005"]
def resolveLciNfInst (scope : ControlScope) (lastKnownNfInst : Option String) : ControlScope :=
  resolveOciNfInst scope lastKnownNfInst

theorem LciEntry.parse_print_nfInstance (ts inst : String) (m : Nat)
    (hts : isSafeField ts [';', '"'] = true)
    (hinst : isSafeField inst [';', ',', '"'] = true)
    (hm : m ≤ 100) :
    LciEntry.parse
      (LciEntry.print { timestamp := ts, loadMetric := m, scope := .nfInstance inst }) =
    some { timestamp := ts, loadMetric := m, scope := .nfInstance inst } := by
  let s1 := "Timestamp: \"" ++ ts ++ "\""
  let s2 := "Load-Metric: " ++ printNat m ++ "%"
  let s3 := "NF-Instance: " ++ inst
  have h1f : ∀ c ∈ s1.toList, c ≠ ';' :=
    append_no_char (append_no_char (by decide) (isSafeField_no_char hts (by simp))) (by decide)
  have h2f : ∀ c ∈ s2.toList, c ≠ ';' :=
    append_no_char (append_no_char (by decide) (printNat_no_semi m)) (by decide)
  have h3f : ∀ c ∈ s3.toList, c ≠ ';' :=
    append_no_char (by decide) (isSafeField_no_char hinst (by simp))
  have h1t : trimWsChars s1.toList = s1.toList :=
    trimWsChars_str_append_ends ("Timestamp: \"" ++ ts) "\"" (c1 := 'T') (c2 := '"')
      (by simp [String.toList_append]) (by decide) (by decide) (by decide)
  have h2t : trimWsChars s2.toList = s2.toList :=
    trimWsChars_str_append_ends ("Load-Metric: " ++ printNat m) "%" (c1 := 'L') (c2 := '%')
      (by simp [String.toList_append]) (by decide) (by decide) (by decide)
  have h3t : trimWsChars s3.toList = s3.toList := by
    have hne := isSafeField_toList_ne_nil hinst
    exact trimWsChars_str_append_ends "NF-Instance: " inst (c1 := 'N')
      (c2 := inst.toList.getLast hne) (by decide) (List.getLast?_eq_some_getLast hne)
      (by decide) (isSafeField_no_ws hinst _ (List.getLast_mem hne))
  have hsp : splitSemiTrim (joinSep (String.ofList [';', ' ']) [s1, s2, s3]) = [s1, s2, s3] :=
    splitTrim_joinSep_of_ne_space ';' (by decide) [s1, s2, s3] (by simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
  have hp1 : parseColonPair s1 = some ("Timestamp", "\"" ++ ts ++ "\"") := by
    have hrew : s1 = "Timestamp" ++ ": " ++ ("\"" ++ ts ++ "\"") := by
      apply String.toList_inj.mp; simp [s1, String.toList_append]
    rw [hrew]; exact parseColonPair_print "Timestamp" ("\"" ++ ts ++ "\"") (by decide) (by decide)
      (trimWsChars_str_append_ends ("\"" ++ ts) "\"" (c1 := '"') (c2 := '"')
        (by simp [String.toList_append]) (by decide) (by decide) (by decide))
  have hp2 : parseColonPair s2 = some ("Load-Metric", printNat m ++ "%") :=
    parseColonPair_print "Load-Metric" (printNat m ++ "%") (by decide) (by decide)
      (trimWsChars_of_no_ws _ (append_no_ws (printNat_no_ws m) (by decide)))
  have hp3 : parseColonPair s3 = some ("NF-Instance", inst) :=
    parseColonPair_print "NF-Instance" inst (by decide) (by decide) (isSafeField_trimWsChars hinst)
  unfold LciEntry.parse LciEntry.print
  dsimp only [ControlScope.printParts]
  simp only [List.isEmpty_nil, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
  rw [show joinSep "; " [s1, s2, s3] = joinSep (String.ofList [';', ' ']) [s1, s2, s3] from rfl, hsp]
  dsimp only
  rw [hp1, hp2, hp3]
  simp [unquoteStr_quote, parsePercent_print m hm]

/-! ## Clauses 5.2.3.2.11 and 5.2.3.2.22: Client Credentials Assertions (JWT/JWS) -/

/-- JWS Compact Serialization JWT (`1*b64urlchar "." 1*b64urlchar "." 1*b64urlchar`). -/
structure Jwt where
  header : String
  payload : String
  signature : String
  deriving DecidableEq, Repr

def Jwt.wellFormed (j : Jwt) : Bool :=
  !j.header.isEmpty && strAll j.header isB64UrlChar &&
  !j.payload.isEmpty && strAll j.payload isB64UrlChar &&
  !j.signature.isEmpty && strAll j.signature isB64UrlChar

/-- The three parts of a JWT joined with dots. -/
def Jwt.print (j : Jwt) : String := j.header ++ "." ++ j.payload ++ "." ++ j.signature

def Jwt.parse (s : String) : Option Jwt :=
  match splitOnChar '.' (trimWsStr s).toList with
  | [h, p, sig] =>
    let j : Jwt := { header := String.ofList h, payload := String.ofList p, signature := String.ofList sig }
    if j.wellFormed then some j else none
  | _ => none

private theorem b64UrlChar_facts {c : Char} (h : isB64UrlChar c = true) :
    c ≠ '.' ∧ isOwsChar c = false := by
  have h1 : isAsciiAlpha c = true ∨ isAsciiDigit c = true ∨ c = '-' ∨ c = '_' := by
    simp only [isB64UrlChar, isAsciiAlphaNum, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | (ha | hd)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
    · exact .inl ha
    · exact .inr (.inl hd)
  rcases h1 with ha | hd | rfl | rfl
  · simp only [isAsciiAlpha, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha
    rcases ha with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · have hl := Char.le_def.mp hlo; have hh := Char.le_def.mp hhi
      refine ⟨fun he => by rw [he] at hl hh; exact (by decide : ¬('A'.toNat ≤ '.'.toNat ∧ '.'.toNat ≤ 'Z'.toNat)) ⟨hl, hh⟩, ?_⟩
      simp [isOwsChar]
      exact ⟨fun he => by rw [he] at hl hh; exact (by decide : ¬('A'.toNat ≤ ' '.toNat ∧ ' '.toNat ≤ 'Z'.toNat)) ⟨hl, hh⟩,
             fun he => by rw [he] at hl hh; exact (by decide : ¬('A'.toNat ≤ '\t'.toNat ∧ '\t'.toNat ≤ 'Z'.toNat)) ⟨hl, hh⟩⟩
    · have hl := Char.le_def.mp hlo; have hh := Char.le_def.mp hhi
      refine ⟨fun he => by rw [he] at hl hh; exact (by decide : ¬('a'.toNat ≤ '.'.toNat ∧ '.'.toNat ≤ 'z'.toNat)) ⟨hl, hh⟩, ?_⟩
      simp [isOwsChar]
      exact ⟨fun he => by rw [he] at hl hh; exact (by decide : ¬('a'.toNat ≤ ' '.toNat ∧ ' '.toNat ≤ 'z'.toNat)) ⟨hl, hh⟩,
             fun he => by rw [he] at hl hh; exact (by decide : ¬('a'.toNat ≤ '\t'.toNat ∧ '\t'.toNat ≤ 'z'.toNat)) ⟨hl, hh⟩⟩
  · have hle : '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat := by
      simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
      exact ⟨Char.le_def.mp hd.1, Char.le_def.mp hd.2⟩
    exact ⟨fun he => by rw [he] at hle; exact (by decide : ¬('0'.toNat ≤ '.'.toNat ∧ '.'.toNat ≤ '9'.toNat)) hle,
           (asciiDigit_facts hd).1⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

theorem Jwt.parse_print (j : Jwt) (hwf : j.wellFormed = true) :
    Jwt.parse j.print = some j := by
  have hwf' := hwf
  cases j with
  | mk h p sig =>
    simp only [Jwt.wellFormed, Bool.and_eq_true] at hwf'
    obtain ⟨⟨⟨⟨⟨_, hh⟩, _⟩, hp⟩, _⟩, hs⟩ := hwf'
    have hhm := strAll_mem hh; have hpm := strAll_mem hp; have hsm := strAll_mem hs
    have htrim : trimWsStr (h ++ "." ++ p ++ "." ++ sig) = h ++ "." ++ p ++ "." ++ sig := by
      unfold trimWsStr
      rw [trimWsChars_of_no_ws _ (append_no_ws
        (append_no_ws (append_no_ws (append_no_ws (fun c hc => (b64UrlChar_facts (hhm c hc)).2) (by decide))
          (fun c hc => (b64UrlChar_facts (hpm c hc)).2)) (by decide))
        (fun c hc => (b64UrlChar_facts (hsm c hc)).2))]
      exact String.ofList_toList
    have hsplit : splitOnChar '.' (h ++ "." ++ p ++ "." ++ sig).toList =
        [h.toList, p.toList, sig.toList] := by
      have : (h ++ "." ++ p ++ "." ++ sig).toList =
          h.toList ++ '.' :: (p.toList ++ '.' :: sig.toList) := by
        simp [String.toList_append, List.append_assoc]
      rw [this, splitOnChar_append_sep '.' h.toList _ (fun c hc => (b64UrlChar_facts (hhm c hc)).1),
          splitOnChar_append_sep '.' p.toList _ (fun c hc => (b64UrlChar_facts (hpm c hc)).1),
          splitOnChar_free '.' sig.toList (fun c hc => (b64UrlChar_facts (hsm c hc)).1)]
    unfold Jwt.parse Jwt.print
    rw [htrim, hsplit]
    simp [String.ofList_toList, hwf]

/-- JOSE X.509 certificate reference header required in a Client Credentials Assertion. -/
inductive JoseX509Header where
  | x5u (url : String)
  | x5c (certs : List String)
  deriving DecidableEq, Repr

/-- `ClientCredentialsAssertion` JSON object (Table 5.2.3.2.11-1). -/
structure ClientCredentialsAssertion where
  joseHeader : JoseX509Header
  sub : String
  iat : Int
  exp : Int
  aud : List String
  jwsSigned : Bool := true
  deriving DecidableEq, Repr

/-- Check the JOSE `x5u` / `x5c` header of a Client Credentials Assertion. -/
def checkJoseX509Header (h : JoseX509Header) : List String :=
  match h with
  | .x5u u => if u.isEmpty then ["empty x5u URL"] else []
  | .x5c cs => if cs.isEmpty then ["empty x5c certificate chain"] else []

/-- Check the `sub`, `iat`, `exp`, and `aud` claims of a Client Credentials Assertion. -/
@[req "REQ-29500-5.2.3.2.11-010"]
def checkClientCredentialsClaims (cca : ClientCredentialsAssertion)
    (nowEpoch : Option Int := none) : List String :=
  let eSub := if isValidNfInstId cca.sub then [] else ["sub must be valid NfInstanceId UUID"]
  let eAud := if cca.aud.isEmpty then ["aud must contain at least 1 NFType/NRF"] else []
  let eTime := if cca.exp ≤ cca.iat then ["exp must be after iat"] else []
  let eExp := match nowEpoch with
    | some now => if now > cca.exp then ["CCA is expired"] else []
    | none => []
  eSub ++ eAud ++ eTime ++ eExp

/-- Check the signature flag, the JOSE header and the claims of an assertion. -/
def checkClientCredentialsAssertion (cca : ClientCredentialsAssertion)
    (nowEpoch : Option Int := none) : List String :=
  let eSig := if cca.jwsSigned then [] else ["CCA must be JWS-signed"]
  eSig ++ checkJoseX509Header cca.joseHeader ++ checkClientCredentialsClaims cca nowEpoch

@[req "REQ-29500-5.2.3.2.11-009"]
def ClientCredentialsAssertion.age (cca : ClientCredentialsAssertion) (nowEpoch : Int) : Int :=
  nowEpoch - cca.iat

/-- Check an assertion that has to identify the source NF instance. -/
def checkSourceNfClientCredentials (cca : ClientCredentialsAssertion)
    (expectedSourceNfInstId : String) (nowEpoch : Option Int := none) : List String :=
  let base := checkClientCredentialsAssertion cca nowEpoch
  let eSrc := if cca.sub == expectedSourceNfInstId then []
    else ["sub must match sourceNfInstanceId"]
  base ++ eSrc

/-- A JSON string literal (RFC 8259): quotation mark, reverse solidus and control characters are
escaped. -/
def jsonStringText (s : String) : String :=
  "\"" ++ String.ofList (s.toList.flatMap fun c =>
    if c == '"' then ['\\', '"']
    else if c == '\\' then ['\\', '\\']
    else if c.toNat < 32 then
      ['\\', 'u', '0', '0', hexDigitUpper (c.toNat / 16), hexDigitUpper (c.toNat % 16)]
    else [c]) ++ "\""

/-- The claims of Table 5.2.3.2.11-1 encoded as a JSON object. -/
@[req "REQ-29500-5.2.3.2.11-002"]
def ClientCredentialsAssertion.claimsJson (cca : ClientCredentialsAssertion) : String :=
  "{\"sub\":" ++ jsonStringText cca.sub ++ ",\"iat\":" ++ toString cca.iat ++
  ",\"exp\":" ++ toString cca.exp ++
  ",\"aud\":[" ++ ",".intercalate (cca.aud.map jsonStringText) ++ "]}"

/-- The JOSE header of the assertion, with the signature algorithm `alg`. -/
def ClientCredentialsAssertion.joseHeaderJson (cca : ClientCredentialsAssertion) (alg : String) :
    String :=
  let certificate := match cca.joseHeader with
    | .x5u url => "\"x5u\":" ++ jsonStringText url
    | .x5c certs => "\"x5c\":[" ++ ",".intercalate (certs.map jsonStringText) ++ "]"
  "{\"alg\":" ++ jsonStringText alg ++ "," ++ certificate ++ "}"

/-- BASE64URL without padding of the UTF-8 octets of a text (RFC 7515 clause 2). -/
def base64urlOfText (s : String) : String :=
  String.ofList (FiveGLean.TS26512.base64urlChars s.toUTF8.toList)

/-- The JWT of an assertion whose signature octets `signature` were computed by the signer. -/
def ClientCredentialsAssertion.toJwt (cca : ClientCredentialsAssertion) (alg : String)
    (signature : List UInt8) : Jwt :=
  { header := base64urlOfText (cca.joseHeaderJson alg)
    payload := base64urlOfText cca.claimsJson
    signature := String.ofList (FiveGLean.TS26512.base64urlChars signature) }

/-- The signed assertion converted to the JWS Compact Serialization (RFC 7515 clause 7.1):
`BASE64URL(header) . BASE64URL(payload) . BASE64URL(signature)`. -/
@[req "REQ-29500-5.2.3.2.11-006"]
def ClientCredentialsAssertion.compactSerialization (cca : ClientCredentialsAssertion)
    (alg : String) (signature : List UInt8) : String :=
  (cca.toJwt alg signature).print

/-- The assertion that identifies a source NF: a JWT as for a client, the `sub` claim being the
NF instance ID of the source NF. -/
@[req "REQ-29500-5.2.3.2.22-001"]
def sourceNfAssertion (cca : ClientCredentialsAssertion) (sourceNfInstanceId alg : String)
    (signature : List UInt8) : String :=
  { cca with sub := sourceNfInstanceId }.compactSerialization alg signature

/-! ## Clauses 5.2.3.2.12 and 5.2.3.2.20: `3gpp-Sbi-Nrf-Uri` and `3gpp-Sbi-Nrf-Uri-Callback` -/

/-- NRF API service name (`nnrf-disc` or `nnrf-nfm`). -/
inductive NrfServiceName where
  | nnrfDisc | nnrfNfm
  deriving DecidableEq, Repr

def NrfServiceName.print : NrfServiceName → String | .nnrfDisc => "nnrf-disc" | .nnrfNfm => "nnrf-nfm"
def NrfServiceName.parse : String → Option NrfServiceName
  | "nnrf-disc" => some .nnrfDisc | "nnrf-nfm" => some .nnrfNfm | _ => none
theorem NrfServiceName.parse_print (s : NrfServiceName) : NrfServiceName.parse s.print = some s := by
  cases s <;> rfl

/-- Parameter in a `3gpp-Sbi-Nrf-Uri` header (clause 5.2.3.2.12). -/
inductive NrfUriParam where
  | nnrfDisc (uri : String)
  | nnrfNfm (uri : String)
  | nnrfOauth2 (uri : String)
  | oauth2RequestedServices (services : List NrfServiceName)
  | ext (name uri : String)
  deriving DecidableEq, Repr

def NrfUriParam.print : NrfUriParam → String
  | .nnrfDisc u => "nnrf-disc: \"" ++ u ++ "\""
  | .nnrfNfm u => "nnrf-nfm: \"" ++ u ++ "\""
  | .nnrfOauth2 u => "nnrf-oauth2: \"" ++ u ++ "\""
  | .oauth2RequestedServices svcs =>
    "oauth2-requested-services: " ++ joinSep " & " (svcs.map NrfServiceName.print)
  | .ext n u => n ++ ": \"" ++ u ++ "\""

def NrfUriParam.parse (s : String) : Option NrfUriParam :=
  match parseColonPair s with
  | some ("nnrf-disc", v) => (unquoteStr v).bind (fun u => if isSimpleUri u then some (.nnrfDisc u) else none)
  | some ("nnrf-nfm", v) => (unquoteStr v).bind (fun u => if isSimpleUri u then some (.nnrfNfm u) else none)
  | some ("nnrf-oauth2", v) => (unquoteStr v).bind (fun u => if isSimpleUri u then some (.nnrfOauth2 u) else none)
  | some ("oauth2-requested-services", v) =>
    match (splitAmpTrim v).mapM NrfServiceName.parse with
    | some [] => none
    | some svcs => some (.oauth2RequestedServices svcs)
    | none => none
  | some (k, v) =>
    if isToken k then (unquoteStr v).bind (fun u => if isSimpleUri u then some (.ext k u) else none)
    else none
  | none => none

def printNrfUriHeader (params : List NrfUriParam) : String :=
  joinSep "; " (params.map NrfUriParam.print)

def parseNrfUriHeader (s : String) : Option (List NrfUriParam) :=
  match (splitSemiTrim s).mapM NrfUriParam.parse with
  | some [] => none
  | other => other

def checkNrfUriHeader (params : List NrfUriParam) : List String :=
  let hasOauth2Uri := params.any (fun p => match p with | .nnrfOauth2 _ => true | _ => false)
  let needsOauth2 := params.any (fun p =>
    match p with | .oauth2RequestedServices svcs => !svcs.isEmpty | _ => false)
  let eUris := params.filterMap (fun p =>
    match p with
    | .nnrfDisc u | .nnrfNfm u | .nnrfOauth2 u | .ext _ u =>
      if isSimpleUri u then none else some ("invalid RFC 3986 URI: " ++ u)
    | .oauth2RequestedServices _ => none)
  let eOauth2 := if needsOauth2 && !hasOauth2Uri then
    ["oauth2-requested-services requires nnrf-oauth2 URI"] else []
  eUris ++ eOauth2

/-- The URI used to request an access token for the NRF services: the `nnrf-oauth2` one. It has
to be present when OAuth2 authorization is required for accessing those services. -/
@[req "REQ-29500-5.2.3.2.12-004"]
def nrfTokenRequestUri (oauth2Required : Bool) (params : List NrfUriParam) :
    Except String (Option String) :=
  match params.findSome? (fun p => match p with | .nnrfOauth2 u => some u | _ => none) with
  | some u => .ok (some u)
  | none =>
    if oauth2Required then .error "OAuth2 is required but nnrf-oauth2 is absent" else .ok none

theorem NrfUriParam.parse_print_disc (u : String) (hu : isSimpleUri u = true) :
    NrfUriParam.parse (NrfUriParam.print (.nnrfDisc u)) = some (.nnrfDisc u) := by
  have hqt := trimWsChars_str_append_ends ("\"" ++ u) "\"" (c1 := '"') (c2 := '"')
    (by simp [String.toList_append]) (by decide) (by decide) (by decide)
  have hrew : "nnrf-disc: \"" ++ u ++ "\"" = "nnrf-disc" ++ ": " ++ ("\"" ++ u ++ "\"") := by
    apply String.toList_inj.mp; simp [String.toList_append]
  unfold NrfUriParam.parse NrfUriParam.print
  dsimp only
  rw [hrew, parseColonPair_print "nnrf-disc" ("\"" ++ u ++ "\"") (by decide) (by decide) hqt]
  simp [unquoteStr_quote, hu]

/-- Parameter in a `3gpp-Sbi-Nrf-Uri-Callback` header (clause 5.2.3.2.20). -/
inductive NrfUriCallbackParam where
  | nnrfDisc (uri : String)
  | nnrfNfm (uri : String)
  | ext (name uri : String)
  deriving DecidableEq, Repr

def NrfUriCallbackParam.print : NrfUriCallbackParam → String
  | .nnrfDisc u => "nnrf-disc: \"" ++ u ++ "\""
  | .nnrfNfm u => "nnrf-nfm: \"" ++ u ++ "\""
  | .ext n u => n ++ ": \"" ++ u ++ "\""

def NrfUriCallbackParam.parse (s : String) : Option NrfUriCallbackParam :=
  match parseColonPair s with
  | some ("nnrf-disc", v) => (unquoteStr v).bind (fun u => if isSimpleUri u then some (.nnrfDisc u) else none)
  | some ("nnrf-nfm", v) => (unquoteStr v).bind (fun u => if isSimpleUri u then some (.nnrfNfm u) else none)
  | some (k, v) =>
    if isToken k then (unquoteStr v).bind (fun u => if isSimpleUri u then some (.ext k u) else none)
    else none
  | none => none

def printNrfUriCallbackHeader (params : List NrfUriCallbackParam) : String :=
  joinSep "; " (params.map NrfUriCallbackParam.print)

def parseNrfUriCallbackHeader (s : String) : Option (List NrfUriCallbackParam) :=
  match (splitSemiTrim s).mapM NrfUriCallbackParam.parse with
  | some [] => none
  | other => other

@[req "REQ-29500-5.2.3.2.20-001"]
def checkNrfUriCallbackHeader (params : List NrfUriCallbackParam) : List String :=
  let hasDisc := params.any (fun p => match p with | .nnrfDisc _ => true | _ => false)
  let eDisc := if hasDisc then [] else ["3gpp-Sbi-Nrf-Uri-Callback requires nnrf-disc URI"]
  let eUris := params.filterMap (fun p =>
    match p with
    | .nnrfDisc u | .nnrfNfm u | .ext _ u =>
      if isSimpleUri u then none else some ("invalid RFC 3986 URI: " ++ u))
  eDisc ++ eUris

theorem NrfUriCallbackParam.parse_print_disc (u : String) (hu : isSimpleUri u = true) :
    NrfUriCallbackParam.parse (NrfUriCallbackParam.print (.nnrfDisc u)) = some (.nnrfDisc u) := by
  have hqt := trimWsChars_str_append_ends ("\"" ++ u) "\"" (c1 := '"') (c2 := '"')
    (by simp [String.toList_append]) (by decide) (by decide) (by decide)
  have hrew : "nnrf-disc: \"" ++ u ++ "\"" = "nnrf-disc" ++ ": " ++ ("\"" ++ u ++ "\"") := by
    apply String.toList_inj.mp; simp [String.toList_append]
  unfold NrfUriCallbackParam.parse NrfUriCallbackParam.print
  dsimp only
  rw [hrew, parseColonPair_print "nnrf-disc" ("\"" ++ u ++ "\"") (by decide) (by decide) hqt]
  simp [unquoteStr_quote, hu]

/-! ## Clause 5.2.3.2.13: `3gpp-Sbi-Target-Nf-Id` -/

/-- Parsed `3gpp-Sbi-Target-Nf-Id` header (clause 5.2.3.2.13). -/
structure TargetNfId where
  nfinst : String
  nfservinst : Option String := none
  deriving DecidableEq, Repr

def TargetNfId.wellFormed (t : TargetNfId) : Bool :=
  isSafeField t.nfinst [';', ',', '"'] &&
  (match t.nfservinst with | none => true | some s => isSafeField s [';', ',', '"'])

def TargetNfId.print (t : TargetNfId) : String :=
  match t.nfservinst with
  | none => "nfinst=" ++ t.nfinst
  | some s => "nfinst=" ++ t.nfinst ++ "; nfservinst=" ++ s

def TargetNfId.parse (s : String) : Option TargetNfId :=
  match splitSemiTrim s with
  | [a] =>
    match parseEqPair a with
    | some ("nfinst", i) => if isSafeField i [';', ',', '"'] then some { nfinst := i } else none
    | _ => none
  | [a, b] =>
    match parseEqPair a, parseEqPair b with
    | some ("nfinst", i), some ("nfservinst", si) =>
      if isSafeField i [';', ',', '"'] && isSafeField si [';', ',', '"'] then
        some { nfinst := i, nfservinst := some si }
      else none
    | _, _ => none
  | _ => none

theorem TargetNfId.parse_print (t : TargetNfId) (hwf : t.wellFormed = true) :
    TargetNfId.parse t.print = some t := by
  cases t with
  | mk nfinst nfservinst =>
    simp only [TargetNfId.wellFormed, Bool.and_eq_true] at hwf
    obtain ⟨h1, h2⟩ := hwf
    have h1f := append_no_char (by decide : ∀ c ∈ "nfinst=".toList, c ≠ ';')
      (isSafeField_no_char h1 (by simp))
    have h1t : trimWsChars ("nfinst=" ++ nfinst).toList = ("nfinst=" ++ nfinst).toList :=
      trimWsChars_of_no_ws _ (append_no_ws (by decide) (isSafeField_no_ws h1))
    have hp1 : parseEqPair ("nfinst=" ++ nfinst) = some ("nfinst", nfinst) := by
      have hrew : "nfinst=" ++ nfinst = "nfinst" ++ "=" ++ nfinst := by
        apply String.toList_inj.mp; simp [String.toList_append]
      rw [hrew]; exact parseEqPair_print "nfinst" nfinst (by decide) (by decide) (isSafeField_trimWsChars h1)
    cases nfservinst with
    | none =>
      have hsp : splitSemiTrim ("nfinst=" ++ nfinst) = ["nfinst=" ++ nfinst] := by
        unfold splitSemiTrim splitTrim
        rw [splitOnChar_free ';' ("nfinst=" ++ nfinst).toList h1f]
        simp only [List.map_cons, List.map_nil, h1t, String.ofList_toList]
      unfold TargetNfId.parse TargetNfId.print
      dsimp only
      rw [hsp]
      dsimp only
      rw [hp1]
      simp [h1]
    | some si =>
      have h2f : ∀ c ∈ ("nfservinst=" ++ si).toList, c ≠ ';' :=
        append_no_char (by decide : ∀ c ∈ "nfservinst=".toList, c ≠ ';')
          (isSafeField_no_char h2 (by simp))
      have h2t : trimWsChars ("nfservinst=" ++ si).toList = ("nfservinst=" ++ si).toList :=
        trimWsChars_of_no_ws _ (append_no_ws (by decide) (isSafeField_no_ws h2))
      have hsp : splitSemiTrim (("nfinst=" ++ nfinst) ++ "; " ++ ("nfservinst=" ++ si)) =
          ["nfinst=" ++ nfinst, "nfservinst=" ++ si] :=
        splitTrim_joinSep_of_ne_space ';' (by decide)
          ["nfinst=" ++ nfinst, "nfservinst=" ++ si] (by simp)
          (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
          (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      have hp2 : parseEqPair ("nfservinst=" ++ si) = some ("nfservinst", si) := by
        have hrew : "nfservinst=" ++ si = "nfservinst" ++ "=" ++ si := by
          apply String.toList_inj.mp; simp [String.toList_append]
        rw [hrew]; exact parseEqPair_print "nfservinst" si (by decide) (by decide) (isSafeField_trimWsChars h2)
      have hrew : "nfinst=" ++ nfinst ++ "; nfservinst=" ++ si =
          ("nfinst=" ++ nfinst) ++ "; " ++ ("nfservinst=" ++ si) := by
        apply String.toList_inj.mp; simp [String.toList_append, List.append_assoc]
      unfold TargetNfId.parse TargetNfId.print
      dsimp only
      rw [hrew, hsp]
      dsimp only
      rw [hp1, hp2]
      simp [h1, h2]

/-! ## Clause 5.2.3.2.14: `3gpp-Sbi-Max-Forward-Hops` -/

/-- Parsed `3gpp-Sbi-Max-Forward-Hops` header (clause 5.2.3.2.14). -/
structure MaxForwardHops where
  hops : Nat
  nodeType : String := "scp"
  deriving DecidableEq, Repr

def MaxForwardHops.wellFormed (m : MaxForwardHops) : Bool := m.hops ≤ 99 && m.nodeType == "scp"
def MaxForwardHops.print (m : MaxForwardHops) : String := printNat m.hops ++ "; nodetype=" ++ m.nodeType

def MaxForwardHops.parse (s : String) : Option MaxForwardHops :=
  match splitSemiTrim s with
  | [hPart, ntPart] =>
    match parseNatExact hPart, parseEqPair ntPart with
    | some h, some ("nodetype", "scp") => if h ≤ 99 then some { hops := h, nodeType := "scp" } else none
    | _, _ => none
  | _ => none

theorem MaxForwardHops.parse_print (m : MaxForwardHops) (hwf : m.wellFormed = true) :
    MaxForwardHops.parse m.print = some m := by
  cases m with
  | mk hops nodeType =>
    simp only [MaxForwardHops.wellFormed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwf
    obtain ⟨hle, rfl⟩ := hwf
    have hsp : splitSemiTrim (printNat hops ++ "; " ++ "nodetype=scp") =
        [printNat hops, "nodetype=scp"] :=
      splitTrim_joinSep_of_ne_space ';' (by decide) [printNat hops, "nodetype=scp"] (by simp)
        (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact printNat_no_semi hops; decide)
        (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact trimWsChars_of_no_ws _ (printNat_no_ws hops); decide)
    unfold MaxForwardHops.parse MaxForwardHops.print
    rw [show printNat hops ++ "; nodetype=" ++ "scp" = printNat hops ++ "; " ++ "nodetype=scp" by
      simp [String.append_assoc]]
    rw [hsp]
    have hnt : parseEqPair "nodetype=scp" = some ("nodetype", "scp") := by decide
    simp [parseNatExact_printNat, hnt, hle]

/-! ## Clause 5.2.3.2.15: `3gpp-Sbi-Originating-Network-Id` -/

/-- Source entity type when `3gpp-Sbi-Originating-Network-Id` is derived from configuration. -/
inductive SrcEntityType where
  | scp | sepp
  deriving DecidableEq, Repr

def SrcEntityType.print : SrcEntityType → String | .scp => "SCP" | .sepp => "SEPP"
def SrcEntityType.parse : String → Option SrcEntityType | "SCP" => some .scp | "SEPP" => some .sepp | _ => none
theorem SrcEntityType.parse_print (t : SrcEntityType) : SrcEntityType.parse t.print = some t := by
  cases t <;> rfl

/-- Optional `src: <SCP|SEPP>-<FQDN>` indicator (clause 5.2.3.2.15). -/
structure OriginatingSrcInfo where
  srcType : SrcEntityType
  srcFqdn : String
  deriving DecidableEq, Repr

/-- Parsed `3gpp-Sbi-Originating-Network-Id` header (clause 5.2.3.2.15). -/
structure OriginatingNetworkId where
  mcc : String
  mnc : String
  nid : Option String := none
  srcInfo : Option OriginatingSrcInfo := none
  deriving DecidableEq, Repr

def isValidSrcFqdn (s : String) : Bool :=
  s.length ≥ 4 && strAll s (fun c => isAsciiAlphaNum c || c == '-' || c == '.')

def OriginatingNetworkId.wellFormed (o : OriginatingNetworkId) : Bool :=
  o.mcc.length == 3 && strAll o.mcc isAsciiDigit &&
  (o.mnc.length == 2 || o.mnc.length == 3) && strAll o.mnc isAsciiDigit &&
  (match o.nid with | none => true | some n => n.length == 11 && strAll n isHexDig) &&
  (match o.srcInfo with | none => true | some si => isValidSrcFqdn si.srcFqdn)

def OriginatingNetworkId.print (o : OriginatingNetworkId) : String :=
  let idPart := match o.nid with
    | none => o.mcc ++ "-" ++ o.mnc
    | some n => o.mcc ++ "-" ++ o.mnc ++ "-" ++ n
  match o.srcInfo with
  | none => idPart
  | some si => idPart ++ "; src: " ++ si.srcType.print ++ "-" ++ si.srcFqdn

def OriginatingNetworkId.parse (s : String) : Option OriginatingNetworkId :=
  let parseId (idStr : String) : Option (String × String × Option String) :=
    match splitOnChar '-' idStr.toList with
    | [mccL, mncL] =>
      let mcc := String.ofList mccL; let mnc := String.ofList mncL
      if mcc.length == 3 && strAll mcc isAsciiDigit &&
         (mnc.length == 2 || mnc.length == 3) && strAll mnc isAsciiDigit then
        some (mcc, mnc, none)
      else none
    | [mccL, mncL, nidL] =>
      let mcc := String.ofList mccL; let mnc := String.ofList mncL; let nid := String.ofList nidL
      if mcc.length == 3 && strAll mcc isAsciiDigit &&
         (mnc.length == 2 || mnc.length == 3) && strAll mnc isAsciiDigit &&
         nid.length == 11 && strAll nid isHexDig then
        some (mcc, mnc, some nid)
      else none
    | _ => none
  let parseSrc (srcStr : String) : Option OriginatingSrcInfo :=
    match parseColonPair srcStr with
    | some ("src", v) =>
      match breakAtChar '-' v.toList with
      | some (tL, fL) =>
        let f := String.ofList fL
        match SrcEntityType.parse (String.ofList tL) with
        | some st => if isValidSrcFqdn f then some { srcType := st, srcFqdn := f } else none
        | none => none
      | none => none
    | _ => none
  match splitSemiTrim s with
  | [idStr] => (parseId idStr).map (fun (mcc, mnc, nid) => { mcc, mnc, nid })
  | [idStr, srcStr] =>
    match parseId idStr, parseSrc srcStr with
    | some (mcc, mnc, nid), some si => some { mcc, mnc, nid, srcInfo := some si }
    | _, _ => none
  | _ => none

@[req "REQ-29500-5.2.3.2.15-001" "REQ-29500-5.2.3.2.15-002"]
def checkOriginatingNetworkId (o : OriginatingNetworkId)
    (derivedFromConfig : Bool) (entityFqdn : Option String := none) : List String :=
  match o.srcInfo, derivedFromConfig with
  | some _, false => ["srcinfo shall only be present when value is derived from configuration"]
  | none, true => ["config-derived Originating-Network-Id requires srcinfo"]
  | some si, true =>
    let eFqdn := match entityFqdn with
      | some f =>
        if toLowerAscii si.srcFqdn == toLowerAscii f then []
        else ["srcfqdn must match inserting SCP/SEPP FQDN"]
      | none => []
    let eValid := if isValidSrcFqdn si.srcFqdn then [] else ["invalid srcfqdn syntax"]
    eFqdn ++ eValid
  | none, false => []

theorem OriginatingNetworkId.parse_print_plmn (mcc mnc : String)
    (hwf : OriginatingNetworkId.wellFormed { mcc, mnc } = true) :
    OriginatingNetworkId.parse (OriginatingNetworkId.print { mcc, mnc }) = some { mcc, mnc } := by
  simp only [OriginatingNetworkId.wellFormed, Bool.and_eq_true] at hwf
  obtain ⟨⟨⟨⟨⟨hmccL, hmccD⟩, hmncL⟩, hmncD⟩, _⟩, _⟩ := hwf
  have hcm := strAll_mem hmccD; have hnm := strAll_mem hmncD
  have h1f : ∀ c ∈ (mcc ++ "-" ++ mnc).toList, c ≠ ';' :=
    append_no_char (append_no_char (fun c hc => (asciiDigit_facts (hcm c hc)).2.1) (by decide))
      (fun c hc => (asciiDigit_facts (hnm c hc)).2.1)
  have h1t : trimWsChars (mcc ++ "-" ++ mnc).toList = (mcc ++ "-" ++ mnc).toList :=
    trimWsChars_of_no_ws _ (append_no_ws
      (append_no_ws (fun c hc => (asciiDigit_facts (hcm c hc)).1) (by decide))
      (fun c hc => (asciiDigit_facts (hnm c hc)).1))
  have hsp : splitSemiTrim (mcc ++ "-" ++ mnc) = [mcc ++ "-" ++ mnc] := by
    unfold splitSemiTrim splitTrim
    rw [splitOnChar_free ';' (mcc ++ "-" ++ mnc).toList h1f]
    simp only [List.map_cons, List.map_nil, h1t, String.ofList_toList]
  have hdash : splitOnChar '-' (mcc ++ "-" ++ mnc).toList = [mcc.toList, mnc.toList] := by
    have : (mcc ++ "-" ++ mnc).toList = mcc.toList ++ '-' :: mnc.toList := by simp [String.toList_append]
    rw [this, splitOnChar_append_sep '-' mcc.toList _ (fun c hc => (asciiDigit_facts (hcm c hc)).2.2.1),
        splitOnChar_free '-' mnc.toList (fun c hc => (asciiDigit_facts (hnm c hc)).2.2.1)]
  unfold OriginatingNetworkId.parse OriginatingNetworkId.print
  dsimp only
  rw [hsp]
  dsimp only
  rw [hdash]
  simp [String.ofList_toList, hmccL, hmccD, hmncL, hmncD]

/-! ## Clause 5.2.3.2.16: `3gpp-Sbi-Access-Scope` -/

/-- Parsed `3gpp-Sbi-Access-Scope` header (clause 5.2.3.2.16). -/
structure AccessScope where
  tokens : List String
  deriving DecidableEq, Repr

def AccessScope.wellFormed (a : AccessScope) : Bool :=
  !a.tokens.isEmpty && a.tokens.all (fun t => !t.isEmpty && strAll t isNqChar)

def AccessScope.print (a : AccessScope) : String := joinSep " " a.tokens

def AccessScope.parse (s : String) : Option AccessScope :=
  let a : AccessScope := { tokens := splitSpace (trimWsStr s) }
  if a.wellFormed then some a else none

private theorem nqChar_facts {c : Char} (h : isNqChar c = true) :
    c ≠ ' ' ∧ isOwsChar c = false := by
  simp only [isNqChar, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hne_sp : c.toNat ≠ ' '.toNat := by
    rcases h with (he | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · intro hs; rw [hs] at he; exact (by decide : (32 : Nat) ≠ 0x21) he
    · intro hs; rw [hs] at h1; exact (by decide : ¬(0x23 ≤ (32 : Nat))) h1
    · intro hs; rw [hs] at h1; exact (by decide : ¬(0x5D ≤ (32 : Nat))) h1
  have hne_tb : c.toNat ≠ '\t'.toNat := by
    rcases h with (he | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · intro hs; rw [hs] at he; exact (by decide : (9 : Nat) ≠ 0x21) he
    · intro hs; rw [hs] at h1; exact (by decide : ¬(0x23 ≤ (9 : Nat))) h1
    · intro hs; rw [hs] at h1; exact (by decide : ¬(0x5D ≤ (9 : Nat))) h1
  exact ⟨fun he => hne_sp (by rw [he]),
         by simp [isOwsChar]; exact ⟨fun he => hne_sp (by rw [he]), fun he => hne_tb (by rw [he])⟩⟩

theorem AccessScope.parse_print (a : AccessScope) (hwf : a.wellFormed = true) :
    AccessScope.parse a.print = some a := by
  have hwf' := hwf
  cases a with
  | mk tokens =>
    simp only [AccessScope.wellFormed, Bool.and_eq_true, List.all_eq_true] at hwf'
    obtain ⟨hne, htoks⟩ := hwf'
    have hne_l : tokens ≠ [] := by cases tokens with | nil => simp at hne | cons _ _ => simp
    have hsplit_join : ∀ (ts : List String), ts ≠ [] →
        (∀ t ∈ ts, strAll t isNqChar = true) →
        splitOnChar ' ' (joinSep " " ts).toList = ts.map String.toList := by
      intro ts
      induction ts with
      | nil => intro h; exact (h rfl).elim
      | cons t rest ih =>
        intro _ hall
        have hnd : ∀ c ∈ t.toList, c ≠ ' ' :=
          fun c hc => (nqChar_facts (strAll_mem (hall t (by simp)) c hc)).1
        cases rest with
        | nil => simpa [joinSep] using splitOnChar_free ' ' t.toList hnd
        | cons t2 ts2 =>
          have hj : (joinSep " " (t :: t2 :: ts2)).toList =
              t.toList ++ ' ' :: (joinSep " " (t2 :: ts2)).toList := by
            simp [joinSep, String.toList_append]
          rw [hj, splitOnChar_append_sep ' ' t.toList _ hnd,
              ih (by simp) (fun x hx => hall x (by simp [hx]))]
          simp
    have hends : ∀ (ts : List String), ts ≠ [] →
        (∀ x ∈ ts, !x.isEmpty = true ∧ strAll x isNqChar = true) →
        ∃ c1 c2, (joinSep " " ts).toList.head? = some c1 ∧
                 (joinSep " " ts).toList.getLast? = some c2 ∧
                 isOwsChar c1 = false ∧ isOwsChar c2 = false := by
      intro ts
      induction ts with
      | nil => intro h; exact (h rfl).elim
      | cons hd tl ih =>
        intro _ hall
        have hhd_ne : hd.toList ≠ [] := by
          have hne_s := (hall hd (by simp)).1
          intro he
          have heq : hd = "" := by rw [← String.ofList_toList (s := hd), he]
          simp [heq] at hne_s
        have hhd_ws : ∀ c ∈ hd.toList, isOwsChar c = false :=
          fun c hc => (nqChar_facts (strAll_mem (hall hd (by simp)).2 c hc)).2
        cases tl with
        | nil =>
          cases hl : hd.toList with
          | nil => exact (hhd_ne hl).elim
          | cons c cs =>
            refine ⟨c, (c :: cs).getLast (by simp), ?_, ?_,
              hhd_ws c (by rw [hl]; simp),
              hhd_ws _ (by rw [hl]; exact List.getLast_mem (by simp))⟩
            · simp [joinSep, hl]
            · simp [joinSep, hl, List.getLast?_eq_some_getLast]
        | cons hd2 tl2 =>
          obtain ⟨_, c2, _, hgl2, _, hw2⟩ := ih (by simp) (fun x hx => hall x (by simp [hx]))
          cases hl : hd.toList with
          | nil => exact (hhd_ne hl).elim
          | cons c cs =>
            have hne2 : (joinSep " " (hd2 :: tl2)).toList ≠ [] := by
              intro he; rw [he] at hgl2; simp at hgl2
            refine ⟨c, c2, ?_, ?_, hhd_ws c (by rw [hl]; simp), hw2⟩
            · simp [joinSep, String.toList_append, hl]
            · simp only [joinSep, String.toList_append]
              rw [getLast?_append_ne_nil _ _ (by simp [hne2])]
              exact hgl2
    have htrim : trimWsStr (joinSep " " tokens) = joinSep " " tokens := by
      obtain ⟨c1, c2, h1, h2, hw1, hw2⟩ := hends tokens hne_l htoks
      unfold trimWsStr
      rw [trimWsChars_of_ends _ h1 h2 hw1 hw2]
      exact String.ofList_toList
    unfold AccessScope.parse AccessScope.print splitSpace
    rw [htrim, hsplit_join tokens hne_l (fun t ht => (htoks t ht).2)]
    simp [List.map_map, hwf]

/-! ## Clause 5.2.3.2.17: `3gpp-Sbi-Access-Token` -/

/-- Parsed `3gpp-Sbi-Access-Token` header (`credentials`, RFC 9110 clause 11.4). -/
structure AccessToken where
  scheme : String
  token : String
  deriving DecidableEq, Repr

def AccessToken.wellFormed (a : AccessToken) : Bool :=
  isToken a.scheme && !a.token.isEmpty && strAll a.token (fun c => !isOwsChar c)

def AccessToken.print (a : AccessToken) : String := a.scheme ++ " " ++ a.token

def AccessToken.parse (s : String) : Option AccessToken :=
  match breakAtChar ' ' (trimWsStr s).toList with
  | some (sch, tok) =>
    let a : AccessToken := { scheme := String.ofList sch, token := String.ofList (dropLeadingWs tok) }
    if a.wellFormed then some a else none
  | none => none

theorem AccessToken.parse_print (a : AccessToken) (hwf : a.wellFormed = true) :
    AccessToken.parse a.print = some a := by
  have hwf' := hwf
  cases a with
  | mk scheme token =>
    simp only [AccessToken.wellFormed, Bool.and_eq_true, Bool.not_eq_true',
      String.isEmpty_eq_false_iff] at hwf'
    obtain ⟨⟨hsch, htk_ne⟩, htk_ws⟩ := hwf'
    have hsch_nosp : ∀ c ∈ scheme.toList, c ≠ ' ' ∧ isOwsChar c = false := by
      intro c hc
      simp only [isToken, Bool.and_eq_true] at hsch
      have ht := strAll_mem hsch.2 c hc
      simp only [isTchar, Bool.and_eq_true, decide_eq_true_eq] at ht
      have hge : 0x21 ≤ c.toNat := ht.1.1
      have hne_sp : c ≠ ' ' := fun he => by rw [he] at hge; exact (by decide : ¬(0x21 ≤ (32 : Nat))) hge
      have hne_tb : c ≠ '\t' := fun he => by rw [he] at hge; exact (by decide : ¬(0x21 ≤ (9 : Nat))) hge
      exact ⟨hne_sp, by simp [isOwsChar, hne_sp, hne_tb]⟩
    have hsch_ne : scheme.toList ≠ [] := by
      simp only [isToken, Bool.and_eq_true, Bool.not_eq_true',
        String.isEmpty_eq_false_iff] at hsch
      intro he; exact hsch.1 (by rw [← String.ofList_toList (s := scheme), he])
    have htk_l_ne : token.toList ≠ [] :=
      fun he => htk_ne (by rw [← String.ofList_toList (s := token), he])
    have htk_wsm : ∀ c ∈ token.toList, isOwsChar c = false := fun c hc => by
      simpa using strAll_mem htk_ws c hc
    have htrim : trimWsStr (scheme ++ " " ++ token) = scheme ++ " " ++ token := by
      unfold trimWsStr
      rw [trimWsChars_str_append_ends (scheme ++ " ") token
        (c1 := scheme.toList.head hsch_ne) (c2 := token.toList.getLast htk_l_ne)
        (by
          rw [String.toList_append]
          have : ∀ (l1 l2 : List Char) (hn : l1 ≠ []), (l1 ++ l2).head? = some (l1.head hn) := by
            intro l1 l2 hn; cases l1 with | nil => exact (hn rfl).elim | cons _ _ => rfl
          exact this scheme.toList " ".toList hsch_ne)
        (List.getLast?_eq_some_getLast htk_l_ne)
        (hsch_nosp _ (List.head_mem hsch_ne)).2
        (htk_wsm _ (List.getLast_mem htk_l_ne))]
      exact String.ofList_toList
    have hdrop : dropLeadingWs token.toList = token.toList := by
      cases htl : token.toList with
      | nil => exact (htk_l_ne htl).elim
      | cons d ds => exact dropLeadingWs_of_not_ws_head (htk_wsm d (by rw [htl]; simp))
    unfold AccessToken.parse AccessToken.print
    rw [htrim]
    have : (scheme ++ " " ++ token).toList = scheme.toList ++ ' ' :: token.toList := by
      simp [String.toList_append]
    rw [this, breakAtChar_append ' ' scheme.toList token.toList (fun c hc => (hsch_nosp c hc).1)]
    dsimp only
    rw [hdrop]
    simp [String.ofList_toList, hwf]

/-! ## Clause 5.2.3.2.19: `3gpp-Sbi-Target-Nf-Group-Id` -/

/-- Parsed `3gpp-Sbi-Target-Nf-Group-Id` header (clause 5.2.3.2.19). -/
structure TargetNfGroupId where
  nfgid : String
  deriving DecidableEq, Repr

def TargetNfGroupId.wellFormed (t : TargetNfGroupId) : Bool := isToken t.nfgid
def TargetNfGroupId.print (t : TargetNfGroupId) : String := "nfgid=\"" ++ t.nfgid ++ "\""

def TargetNfGroupId.parse (s : String) : Option TargetNfGroupId :=
  match parseEqPair (trimWsStr s) with
  | some ("nfgid", v) => (unquoteStr v).bind (fun id => if isToken id then some { nfgid := id } else none)
  | _ => none

theorem TargetNfGroupId.parse_print (t : TargetNfGroupId) (hwf : t.wellFormed = true) :
    TargetNfGroupId.parse t.print = some t := by
  cases t with
  | mk nfgid =>
    have htok : isToken nfgid = true := hwf
    have hqt := trimWsChars_str_append_ends ("\"" ++ nfgid) "\"" (c1 := '"') (c2 := '"')
      (by simp [String.toList_append]) (by decide) (by decide) (by decide)
    have ht : trimWsStr ("nfgid=\"" ++ nfgid ++ "\"") = "nfgid=\"" ++ nfgid ++ "\"" := by
      unfold trimWsStr
      rw [trimWsChars_str_append_ends ("nfgid=\"" ++ nfgid) "\"" (c1 := 'n') (c2 := '"')
        (by simp [String.toList_append]) (by decide) (by decide) (by decide)]
      exact String.ofList_toList
    unfold TargetNfGroupId.parse TargetNfGroupId.print
    rw [ht, show "nfgid=\"" ++ nfgid ++ "\"" = "nfgid" ++ "=" ++ ("\"" ++ nfgid ++ "\"") by
      apply String.toList_inj.mp; simp [String.toList_append]]
    rw [parseEqPair_print "nfgid" ("\"" ++ nfgid ++ "\"") (by decide) (by decide) hqt]
    simp [unquoteStr_quote, htok]

/-! ## Clause 5.2.3.2.21: `3gpp-Sbi-NF-Peer-Info` -/

/-- Peer type parameter names for `3gpp-Sbi-NF-Peer-Info` (clause 5.2.3.2.21). -/
inductive PeerType where
  | srcinst | srcservinst | srcscp | srcsepp
  | dstinst | dstservinst | dstscp | dstsepp
  | dstfqdn | srcfqdn
  deriving DecidableEq, Repr

def PeerType.print : PeerType → String
  | .srcinst => "srcinst" | .srcservinst => "srcservinst" | .srcscp => "srcscp" | .srcsepp => "srcsepp"
  | .dstinst => "dstinst" | .dstservinst => "dstservinst" | .dstscp => "dstscp" | .dstsepp => "dstsepp"
  | .dstfqdn => "dstfqdn" | .srcfqdn => "srcfqdn"

def PeerType.parse : String → Option PeerType
  | "srcinst" => some .srcinst | "srcservinst" => some .srcservinst | "srcscp" => some .srcscp
  | "srcsepp" => some .srcsepp | "dstinst" => some .dstinst | "dstservinst" => some .dstservinst
  | "dstscp" => some .dstscp | "dstsepp" => some .dstsepp | "dstfqdn" => some .dstfqdn
  | "srcfqdn" => some .srcfqdn | _ => none

theorem PeerType.parse_print (p : PeerType) : PeerType.parse p.print = some p := by cases p <;> rfl

def PeerType.isSource : PeerType → Bool
  | .srcinst | .srcservinst | .srcscp | .srcsepp | .srcfqdn => true | _ => false

/-- Parsed `3gpp-Sbi-NF-Peer-Info` header (clause 5.2.3.2.21). -/
structure NfPeerInfo where
  entries : List (PeerType × String)
  deriving DecidableEq, Repr

def NfPeerInfo.has (p : NfPeerInfo) (pt : PeerType) : Bool := p.entries.any (fun e => e.1 == pt)
def NfPeerInfo.wellFormed (p : NfPeerInfo) : Bool :=
  !p.entries.isEmpty && p.entries.all (fun e => isSafeField e.2 [';', ',', '"'])
def NfPeerInfo.print (p : NfPeerInfo) : String :=
  joinSep "; " (p.entries.map (fun e => e.1.print ++ "=" ++ e.2))

def NfPeerInfo.parse (s : String) : Option NfPeerInfo :=
  let parseOne (item : String) : Option (PeerType × String) :=
    match parseEqPair item with
    | some (k, v) =>
      match PeerType.parse k with
      | some pt => if isSafeField v [';', ',', '"'] then some (pt, v) else none
      | none => none
    | none => none
  match (splitSemiTrim s).mapM parseOne with
  | some [] => none
  | some es => some { entries := es }
  | none => none

theorem PeerType.print_no_eq (p : PeerType) : ∀ c ∈ p.print.toList, c ≠ '=' := by
  cases p <;> decide
theorem PeerType.print_no_semi (p : PeerType) : ∀ c ∈ p.print.toList, c ≠ ';' := by
  cases p <;> decide
theorem PeerType.print_no_ws (p : PeerType) : ∀ c ∈ p.print.toList, isOwsChar c = false := by
  cases p <;> decide
theorem PeerType.print_trim (p : PeerType) : trimWsChars p.print.toList = p.print.toList := by
  cases p <;> decide

theorem NfPeerInfo.parse_print (p : NfPeerInfo) (hwf : p.wellFormed = true) :
    NfPeerInfo.parse p.print = some p := by
  cases p with
  | mk entries =>
    simp only [NfPeerInfo.wellFormed, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true] at hwf
    obtain ⟨hne, hent⟩ := hwf
    let segs := entries.map (fun e => e.1.print ++ "=" ++ e.2)
    have hfree : ∀ x ∈ segs, ∀ c ∈ x.toList, c ≠ ';' := by
      intro x hx
      obtain ⟨⟨pt, v⟩, he, rfl⟩ := List.mem_map.mp hx
      exact append_no_char (append_no_char (PeerType.print_no_semi pt) (by decide))
        (isSafeField_no_char (hent (pt, v) he) (by simp))
    have htrim : ∀ x ∈ segs, trimWsChars x.toList = x.toList := by
      intro x hx
      obtain ⟨⟨pt, v⟩, he, rfl⟩ := List.mem_map.mp hx
      exact trimWsChars_of_no_ws _
        (append_no_ws (append_no_ws (PeerType.print_no_ws pt) (by decide))
          (isSafeField_no_ws (hent (pt, v) he)))
    have hsp : splitSemiTrim (joinSep (String.ofList [';', ' ']) segs) = segs :=
      splitTrim_joinSep_of_ne_space ';' (by decide) segs (by simp [segs, hne]) hfree htrim
    have hmap : ∀ (es : List (PeerType × String)),
        (∀ e ∈ es, isSafeField e.2 [';', ',', '"'] = true) →
        (es.map (fun e => e.1.print ++ "=" ++ e.2)).mapM
          (fun item => match parseEqPair item with
            | some (k, v) =>
              match PeerType.parse k with
              | some pt => if isSafeField v [';', ',', '"'] then some (pt, v) else none
              | none => none
            | none => none) = some es := by
      intro es
      induction es with
      | nil => intro _; rfl
      | cons hd rest ih =>
        obtain ⟨pt, v⟩ := hd
        intro hall
        have hs := hall (pt, v) (by simp)
        have heq := parseEqPair_print pt.print v
          (PeerType.print_no_eq pt) (PeerType.print_trim pt) (isSafeField_trimWsChars hs)
        simp [heq, PeerType.parse_print, hs, ih (fun x hx => hall x (by simp [hx]))]
    have hres := hmap entries hent
    unfold NfPeerInfo.parse NfPeerInfo.print
    dsimp only
    rw [show joinSep "; " (entries.map (fun e => e.1.print ++ "=" ++ e.2)) =
        joinSep (String.ofList [';', ' ']) segs from rfl, hsp, hres]
    cases entries with | nil => exact (hne rfl).elim | cons _ _ => rfl

/-- Check source peer entries (`srcinst`, `srcservinst`, `srcscp`, `srcsepp`). -/
@[req "REQ-29500-5.2.3.2.21-001"]
def checkNfPeerInfoSource (pi : NfPeerInfo) (senderIsScp senderIsSepp : Bool) : List String :=
  let hasSrc := pi.entries.any (fun e => e.1.isSource)
  let eSrc := if hasSrc then [] else ["missing source peer information"]
  let eSrcServ :=
    if pi.has .srcservinst && !pi.has .srcinst then ["srcservinst requires srcinst"] else []
  let eSrcScp :=
    if pi.has .srcscp && !senderIsScp then ["srcscp may only be included by an SCP"] else []
  let eSrcSepp :=
    if pi.has .srcsepp && !senderIsSepp then ["srcsepp may only be included by a SEPP"] else []
  eSrc ++ eSrcServ ++ eSrcScp ++ eSrcSepp

/-- Check destination peer entries (`dstinst`, `dstservinst`, `dstscp`, `dstsepp`). -/
@[req "REQ-29500-5.2.3.2.21-004"]
def checkNfPeerInfoDest (pi : NfPeerInfo) : List String :=
  let eDstServ :=
    if pi.has .dstservinst && !pi.has .dstinst then ["dstservinst requires dstinst"] else []
  let ePrefix := pi.entries.filterMap (fun (pt, v) =>
    match pt with
    | .srcscp | .dstscp =>
      if strHasPrefix v "SCP-" &&
          FiveGLean.TS29571.isValidFqdn (String.ofList (v.toList.drop 4)) then none
      else some ("expected SCP-<FQDN> format for " ++ pt.print)
    | .srcsepp | .dstsepp =>
      if strHasPrefix v "SEPP-" &&
          FiveGLean.TS29571.isValidFqdn (String.ofList (v.toList.drop 5)) then none
      else some ("expected SEPP-<FQDN> format for " ++ pt.print)
    | _ => none)
  eDstServ ++ ePrefix

/-- Check `dstfqdn` and `srcfqdn` message-direction constraints. -/
@[req "REQ-29500-5.2.3.2.21-007" "REQ-29500-5.2.3.2.21-008"]
def checkNfPeerInfoFqdn (pi : NfPeerInfo) (isRequest destInstKnown reqHadDstFqdn : Bool)
    (originatedByNf : Bool := true) (includedByClient : Bool := true) : List String :=
  let eFormat := pi.entries.filterMap (fun (pt, v) =>
    match pt with
    | .dstfqdn | .srcfqdn =>
      if FiveGLean.TS29571.isValidFqdn v then none else some ("expected an FQDN for " ++ pt.print)
    | _ => none)
  let eDstFqdn :=
    if pi.has .dstfqdn && (!isRequest || destInstKnown || !includedByClient) then
      ["dstfqdn only allowed in requests when destination NF instance ID is unknown"]
    else []
  let eSrcFqdn :=
    if pi.has .srcfqdn && (isRequest || !reqHadDstFqdn || !originatedByNf) then
      ["srcfqdn only allowed in NF responses answering a request with dstfqdn"]
    else []
  eFormat ++ eDstFqdn ++ eSrcFqdn

/-- Validate semantic rules of `3gpp-Sbi-NF-Peer-Info` (clause 5.2.3.2.21). -/
@[req "REQ-29500-5.2.3.2.21-002" "REQ-29500-5.2.3.2.21-003"]
def checkNfPeerInfo (pi : NfPeerInfo)
    (isRequest : Bool := true)
    (senderIsScp : Bool := false)
    (senderIsSepp : Bool := false)
    (destInstKnown : Bool := true)
    (reqHadDstFqdn : Bool := false)
    (originatedByNf : Bool := true) : List String :=
  checkNfPeerInfoSource pi senderIsScp senderIsSepp ++
  checkNfPeerInfoDest pi ++
  checkNfPeerInfoFqdn pi isRequest destInstKnown reqHadDstFqdn originatedByNf

/-! ## Table 5.2.3.2.1-1: Usage checkers over `HttpRequest` and `HttpResponse` -/

/-- Entity role for evaluating custom header insertion/forwarding rules (Table 5.2.3.2.1-1). -/
inductive SbiEntityRole where
  | nfConsumer | nfProducer | scp | sepp
  deriving DecidableEq, Repr

/-- Capability record for custom header support (Table 5.2.3.2.1-1). -/
structure CustomHeaderCaps where
  supportedHeaders : List CustomHeaderName := mandatoryCustomHeaders
  deriving DecidableEq, Repr

/-- Context for validating custom headers on an HTTP/2 request or response. -/
structure CustomHeaderContext where
  role : SbiEntityRole := .nfConsumer
  needsPriority : Bool := false
  isCallback : Bool := false
  isDirectEventNotification : Bool := false
  isIndirectComm : Bool := false
  isCrossPlmnOrSnpn : Bool := false
  targetIsNoRedundancy : Bool := false
  canDetermineOriginNetworkId : Bool := true
  originNetworkIdFromConfig : Bool := false
  towardsSepp : Bool := false
  delegatesConsumerReselection : Bool := false
  receivedNrfUriCallback : Bool := false
  isOverloaded : Bool := false
  allowOptionalHeaders : Bool := true
  deriving DecidableEq, Repr

/-- Violations detected by the Table 5.2.3.2.1-1 custom header checkers. -/
inductive CustomHeaderViolation where
  | missingCustomHeaderSupport (header : CustomHeaderName)
  | invalidHeaderNamePrefix (name : String)
  | headerValueNotTrimmed (name : String)
  | missingMessagePriority
  | missingCallbackHeader
  | callbackHeaderNotForwarded
  | missingOriginatingNetworkId
  | missingSrcInfoOnConfigDerivedOrigin
  | routingBindingOnNoRedundancyResource
  | missingNrfUriForDelegatedConsumerReselection
  | missingNfPeerInfo
  | nfPeerInfoNotForwarded
  | invalidHeaderSyntax (header : CustomHeaderName)
  | semanticError (header : CustomHeaderName) (detail : String)
  deriving DecidableEq, Repr

@[req "REQ-29500-5.2.3.2.1-001"]
def checkCustomHeaderCaps (caps : CustomHeaderCaps) : List CustomHeaderViolation :=
  mandatoryCustomHeaders.filter (fun h => !caps.supportedHeaders.contains h)
    |>.map .missingCustomHeaderSupport

/-- Check that all `3gpp-Sbi-*` header values start and end with non-whitespace characters. -/
@[req "REQ-29500-5.2.3.1-025"]
def checkCustomHeadersTrimmed (headers : List HttpHeader) : List CustomHeaderViolation :=
  headers.filterMap (fun h =>
    if strHasPrefix (toLowerAscii h.name) "3gpp-sbi-" && !isTrimmedHeaderValue h.value then
      some (.headerValueNotTrimmed h.name)
    else none)

/-- Check `3gpp-Sbi-Message-Priority` presence when message priority must be conveyed. -/
@[req "REQ-29500-5.2.3.2.1-002"]
def checkCustomPriority (ctx : CustomHeaderContext) (headers : List HttpHeader) :
    List CustomHeaderViolation :=
  if ctx.needsPriority && (lookupHeader headers "3gpp-sbi-message-priority").isNone then
    [.missingMessagePriority]
  else []

/-- Check `3gpp-Sbi-Callback` presence on cross-PLMN or indirect callback POST requests. -/
@[req "REQ-29500-5.2.3.2.1-003" "REQ-29500-5.2.3.2.1-004"]
def checkCustomCallback (ctx : CustomHeaderContext) (req : HttpRequest) :
    List CustomHeaderViolation :=
  if ctx.isCallback && req.method == .post &&
     (ctx.isCrossPlmnOrSnpn || ctx.isIndirectComm) &&
     !req.hasHeader "3gpp-sbi-callback" then
    [.missingCallbackHeader]
  else []

/-- Check that `3gpp-Sbi-Routing-Binding` is omitted when targeting a `no-redundancy` resource. -/
@[req "REQ-29500-5.2.3.2.6-021"]
def checkCustomNoRedundancy (ctx : CustomHeaderContext) (req : HttpRequest) :
    List CustomHeaderViolation :=
  if ctx.targetIsNoRedundancy && req.hasHeader "3gpp-sbi-routing-binding" then
    [.routingBindingOnNoRedundancyResource]
  else []

/-- Check `3gpp-Sbi-Originating-Network-Id` insertion and `srcinfo` flag for cross-PLMN/SNPN
requests (Table 5.2.3.2.1-1). -/
@[req "REQ-29500-5.2.3.2.1-021"]
def checkCustomOriginatingNetwork (ctx : CustomHeaderContext) (req : HttpRequest) :
    List CustomHeaderViolation :=
  let needInsert :=
    ((ctx.role == .nfConsumer || ctx.role == .nfProducer) && ctx.isCrossPlmnOrSnpn) ||
    (ctx.role == .sepp && ctx.isCrossPlmnOrSnpn && ctx.canDetermineOriginNetworkId)
  if needInsert && !req.hasHeader "3gpp-sbi-originating-network-id" then
    [.missingOriginatingNetworkId]
  else
    match req.headerValue "3gpp-sbi-originating-network-id" with
    | some v =>
      match OriginatingNetworkId.parse v with
      | none => [.invalidHeaderSyntax .originatingNetworkId]
      | some o =>
        if ctx.role == .sepp && ctx.originNetworkIdFromConfig && o.srcInfo.isNone then
          [.missingSrcInfoOnConfigDerivedOrigin]
        else []
    | none => []

/-- `3gpp-Sbi-Originating-Network-Id` insertion by a relaying node: an SCP sending towards a
SEPP, a sending SEPP (request towards another PLMN or SNPN) or a receiving SEPP (request that
arrived from another PLMN or SNPN) adds the value it has determined, and only when the request
does not carry the header already. -/
@[req "REQ-29500-5.2.3.2.1-022" "REQ-29500-5.2.3.2.1-023"]
def relayOriginatingNetworkId (role : SbiEntityRole)
    (towardsSepp towardsOtherNetwork fromOtherNetwork : Bool)
    (determined : Option OriginatingNetworkId) (headers : List HttpHeader) : List HttpHeader :=
  match determined with
  | some o =>
    if ((role == .scp && towardsSepp) || (role == .sepp && (towardsOtherNetwork || fromOtherNetwork))) &&
        (lookupHeader headers "3gpp-sbi-originating-network-id").isNone then
      headers ++ [{ name := "3gpp-Sbi-Originating-Network-Id", value := o.print }]
    else headers
  | none => headers

/-- The source network a SEPP sends: the one it has determined. A SEPP that cannot uniquely
determine it either rejects the message (`none`) or sends a configured value that `srcinfo` marks
as derived by configuration. -/
@[req "REQ-29500-5.2.3.2.1-025"]
def seppOriginatingNetwork (uniquelyDetermined : Option OriginatingNetworkId) (reject : Bool)
    (configured : OriginatingNetworkId) (seppFqdn : String) : Option OriginatingNetworkId :=
  match uniquelyDetermined with
  | some o => some o
  | none =>
    if reject then none
    else some { configured with srcInfo := some { srcType := .sepp, srcFqdn := seppFqdn } }

/-- Whether an optional routing/target apiRoot header from Table 5.2.3.2.1-1 is permitted
in the given request direction. -/
def isRoutingApiRootHeaderPermitted (h : CustomHeaderName) : Bool :=
  match h with
  | .targetApiRoot | .scpApiRoot | .discoveryPrefix | .routingBinding => true
  | _ => false

/-- Whether an optional client credentials or NRF URI header from Table 5.2.3.2.1-1 is
permitted in a service request or notification request. -/
def isAuthOrNrfRequestHeaderPermitted (h : CustomHeaderName) : Bool :=
  match h with
  | .clientCredentials | .sourceNfClientCredentials | .nrfUri => true
  | _ => false

/-- Whether an optional forwarding/callback-NRF header from Table 5.2.3.2.1-1 is
permitted in a service or notification request. -/
def isHopOrNrfCallbackHeaderPermitted (h : CustomHeaderName) : Bool :=
  match h with
  | .nrfUri | .maxForwardHops | .nrfUriCallback => true
  | _ => false

/-- Whether an optional Producer-Id, OCI, or LCI header from Table 5.2.3.2.1-1 is
permitted in a response or notification. -/
def isProducerOrControlHeaderPermitted (h : CustomHeaderName) : Bool :=
  match h with
  | .producerId | .oci | .lci => true
  | _ => false

def checkCustomRequest (ctx : CustomHeaderContext) (req : HttpRequest) : List CustomHeaderViolation :=
  checkCustomHeadersTrimmed req.headers ++
  checkCustomPriority ctx req.headers ++
  checkCustomCallback ctx req ++
  checkCustomNoRedundancy ctx req ++
  checkCustomOriginatingNetwork ctx req

@[req "REQ-29500-5.2.3.2.1-005"]
def checkCustomRequestWarnings (ctx : CustomHeaderContext) (req : HttpRequest) :
    List CustomHeaderViolation :=
  let wCb :=
    if ctx.isDirectEventNotification && req.method == .post &&
       !req.hasHeader "3gpp-sbi-callback" then
      [.missingCallbackHeader]
    else []
  let wOrig :=
    if ctx.role == .scp && ctx.towardsSepp && ctx.canDetermineOriginNetworkId &&
       !req.hasHeader "3gpp-sbi-originating-network-id" then
      [.missingOriginatingNetworkId]
    else []
  let wNrf :=
    if ctx.isIndirectComm && ctx.isCallback &&
       ctx.delegatesConsumerReselection && ctx.receivedNrfUriCallback &&
       !req.hasHeader "3gpp-sbi-nrf-uri" then
      [.missingNrfUriForDelegatedConsumerReselection]
    else []
  let wPeer := if !req.hasHeader "3gpp-sbi-nf-peer-info" then [.missingNfPeerInfo] else []
  wCb ++ wOrig ++ wNrf ++ wPeer

@[req "REQ-29500-5.2.3.2.1-006"]
def checkCustomForwardedRequest (incoming forwarded : HttpRequest) :
    List CustomHeaderViolation :=
  if incoming.hasHeader "3gpp-sbi-callback" && !forwarded.hasHeader "3gpp-sbi-callback" then
    [.callbackHeaderNotForwarded]
  else []

@[req "REQ-29500-5.2.3.2.1-030"]
def checkCustomForwardedRequestWarnings (incoming forwarded : HttpRequest) :
    List CustomHeaderViolation :=
  if incoming.hasHeader "3gpp-sbi-nf-peer-info" && !forwarded.hasHeader "3gpp-sbi-nf-peer-info" then
    [.nfPeerInfoNotForwarded]
  else []

@[req "REQ-29500-5.2.3.1-025" "REQ-29500-5.2.3.2.1-002"]
def checkCustomResponse (ctx : CustomHeaderContext) (resp : HttpResponse) :
    List CustomHeaderViolation :=
  checkCustomHeadersTrimmed resp.headers ++ checkCustomPriority ctx resp.headers

def checkCustomResponseWarnings (resp : HttpResponse) : List CustomHeaderViolation :=
  if !resp.hasHeader "3gpp-sbi-nf-peer-info" then [.missingNfPeerInfo] else []

/-! ## Key property theorems -/

theorem checkCustomHeaderCaps_default_ok : checkCustomHeaderCaps {} = [] := by decide

theorem forbiddenTokenChars_not_tchar :
    forbiddenTokenChars.all (fun c => !isTchar c) = true := by decide

/-- Delimiters U+0022 (`"`), U+0028 (`(`), U+0029 (`)`), and U+002C (`,`) are forbidden in `token`/`tchar`. -/
@[req "REQ-29500-5.2.3.1-002" "REQ-29500-5.2.3.1-003"
  "REQ-29500-5.2.3.1-004" "REQ-29500-5.2.3.1-005"]
theorem forbiddenTokenChars_group1 :
    (['"', '(', ')', ','].all fun c => isForbiddenTokenChar c && !isTchar c) = true := by decide

/-- Delimiters U+002F (`/`), U+003B (`;`), U+003C (`<`), and U+003D (`=`) are forbidden in `token`/`tchar`. -/
@[req "REQ-29500-5.2.3.1-006" "REQ-29500-5.2.3.1-007"
  "REQ-29500-5.2.3.1-008" "REQ-29500-5.2.3.1-009"]
theorem forbiddenTokenChars_group2 :
    (['/', ';', '<', '='].all fun c => isForbiddenTokenChar c && !isTchar c) = true := by decide

/-- Delimiters U+003E (`>`), U+003F (`?`), U+0040 (`@`), and U+005B (`[`) are forbidden in `token`/`tchar`. -/
@[req "REQ-29500-5.2.3.1-010" "REQ-29500-5.2.3.1-011"
  "REQ-29500-5.2.3.1-012" "REQ-29500-5.2.3.1-013"]
theorem forbiddenTokenChars_group3 :
    (['>', '?', '@', '['].all fun c => isForbiddenTokenChar c && !isTchar c) = true := by decide

/-- Delimiters U+005C (`\`), U+005D (`]`), U+007B (`{`), and U+007D (`}`) are forbidden in `token`/`tchar`. -/
@[req "REQ-29500-5.2.3.1-014" "REQ-29500-5.2.3.1-015"
  "REQ-29500-5.2.3.1-016" "REQ-29500-5.2.3.1-017"]
theorem forbiddenTokenChars_group4 :
    (['\\', ']', '{', '}'].all fun c => isForbiddenTokenChar c && !isTchar c) = true := by decide

/-- `backupamfinst` is only permitted with `nf-instance`, `nfservice-instance`, or `nfservice-set`. -/
@[req "REQ-29500-5.2.3.2.5-009" "REQ-29500-5.2.3.2.5-011"]
theorem checkRoutingBinding_backupamfinst_allowed_levels :
    ∀ bl ∈ [BindingLevel.nfInstance, .nfServiceInstance, .nfServiceSet, .nfSet],
      (checkRoutingBindingBackupAmf { bl, params := [(.backupamfinst, "amf-backup")] }).isEmpty =
        (bl != .nfSet) := by decide

/-- An IMS NF cannot ignore the indication; another NF may. -/
theorem effectiveOciExtendRegTimer_ims_vs_other (e : OciEntry) (ignores : Bool) :
    effectiveOciExtendRegTimer e true ignores = e.extendRegTimer ∧
    effectiveOciExtendRegTimer e false true = none := ⟨rfl, rfl⟩

/-- Every mandatory custom header uses the `"3gpp-Sbi-"` prefix (clause 5.2.3.1). -/
@[req "REQ-29500-5.2.3.1-024"]
theorem mandatoryCustomHeaders_prefix_req :
    mandatoryCustomHeaders.all (fun h => strHasPrefix h.toString "3gpp-Sbi-") = true :=
  mandatoryCustomHeaders_prefix

/-- When a SEPP derives the originating network ID from configuration and `srcInfo` is
absent, `checkCustomOriginatingNetwork` reports `missingSrcInfoOnConfigDerivedOrigin`. -/
theorem checkCustomOriginatingNetwork_config_requires_srcInfo (req : HttpRequest)
    (v : String) (o : OriginatingNetworkId)
    (hHdr : req.headerValue "3gpp-sbi-originating-network-id" = some v)
    (hParse : OriginatingNetworkId.parse v = some o)
    (hNoSrc : o.srcInfo = none) :
    CustomHeaderViolation.missingSrcInfoOnConfigDerivedOrigin ∈
      checkCustomOriginatingNetwork
        { role := .sepp, isCrossPlmnOrSnpn := true, originNetworkIdFromConfig := true } req := by
  have hHas : req.hasHeader "3gpp-sbi-originating-network-id" = true := by
    simp [HttpRequest.hasHeader, hHdr]
  simp [checkCustomOriginatingNetwork, hHas, hHdr, hParse, hNoSrc]

theorem checkRoutingBinding_nfInstance_requires_nfinst :
    checkRoutingBinding { bl := .nfInstance, params := [(.nfset, "set1")] } ≠ [] := by decide

theorem checkRoutingBinding_nfSet_forbids_backupamfinst :
    checkRoutingBinding { bl := .nfSet, params := [(.nfset, "set1"), (.backupamfinst, "a")] } ≠ [] := by decide

theorem checkCustomRequest_callback_indirect_rejected (req : HttpRequest)
    (hm : req.method = .post)
    (hno : req.hasHeader "3gpp-sbi-callback" = false) :
    CustomHeaderViolation.missingCallbackHeader ∈
      checkCustomRequest { isCallback := true, isIndirectComm := true } req := by
  simp [checkCustomRequest, checkCustomCallback, hm, hno]

theorem checkCustomRequest_noRedundancy_rejects_routingBinding (req : HttpRequest)
    (h : req.hasHeader "3gpp-sbi-routing-binding" = true) :
    CustomHeaderViolation.routingBindingOnNoRedundancyResource ∈
      checkCustomRequest { targetIsNoRedundancy := true } req := by
  simp [checkCustomRequest, checkCustomNoRedundancy, h]

theorem checkCustomForwardedRequest_preserves_callback (inc fwd : HttpRequest)
    (hi : inc.hasHeader "3gpp-sbi-callback" = true)
    (hf : fwd.hasHeader "3gpp-sbi-callback" = false) :
    CustomHeaderViolation.callbackHeaderNotForwarded ∈ checkCustomForwardedRequest inc fwd := by
  simp [checkCustomForwardedRequest, hi, hf]

end FiveGLean.TS29500.ReqHeaders
