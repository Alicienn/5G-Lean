/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn

/-!
# TS 23.003 clause 19 (EPC): FQDN formats

Clauses covered: 19.2 (Home Network Realm/Domain), 19.4.2.1 (FQDN syntax),
19.4.2.2.1 (APN-FQDN), 19.4.2.3 (TAI FQDN), 19.4.2.4 (MME node and pool FQDN),
19.4.2.5 (RAI FQDN), 19.4.2.6 (SGSN FQDN), 19.4.2.7 (RNC FQDN),
19.4.2.8 (EPC nodes zone), 19.4.2.9, 19.4.2.9.1 to 19.4.2.9.5 (ePDG FQDNs),
19.4.2.9A, 19.4.2.9A.1 to 19.4.2.9A.7 (emergency ePDG FQDNs and country based
emergency numbers), 19.4.2.10 (Global eNodeB-ID FQDN), 19.4.2.11 (local home
network FQDN), 19.4.2.12 (UCMF FQDN), 19.4.2.13 (PGW Set FQDN).

Every FQDN is modelled as a list of labels. A `Codec` bundles the label list of
a value, a parser from labels and the round-trip theorem; the character level
printer is `joinDots` of the labels and the character level parser splits at
the dots, with the generic theorem `Codec.parse?_toChars`.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Epc

open FiveGLean.Spec

/-! ## Labels and splitting -/

/-- A DNS label as a list of characters. -/
abbrev Label := List Char

/-- A label contains no dot. -/
def DotFree (l : Label) : Prop := ∀ c ∈ l, c ≠ '.'

/-- Joins pieces with a separator character. -/
def joinSep (sep : Char) : List (List Char) → List Char
  | [] => []
  | [l] => l
  | l :: ls => l ++ sep :: joinSep sep ls

/-- Splits at every occurrence of `sep` (the inverse of `joinSep` on non-empty
lists of separator-free pieces). -/
def splitSep (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = sep then [] :: splitSep sep cs
    else match splitSep sep cs with
      | [] => [[c]]
      | w :: ws => (c :: w) :: ws

theorem joinDots_eq_joinSep (ls : List Label) : joinDots ls = joinSep '.' ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    cases ls with
    | nil => rfl
    | cons m ms => simp only [joinDots, joinSep] at *; rw [ih]

theorem splitSep_append (sep : Char) (l r : List Char) (h : ∀ c ∈ l, c ≠ sep) :
    splitSep sep (l ++ sep :: r) = l :: splitSep sep r := by
  induction l with
  | nil => simp [splitSep]
  | cons c cs ih =>
    have hc : c ≠ sep := h c (by simp)
    have := ih (fun d hd => h d (by simp [hd]))
    simp [splitSep, hc, this]

theorem splitSep_free (sep : Char) (l : List Char) (h : ∀ c ∈ l, c ≠ sep) :
    splitSep sep l = [l] := by
  induction l with
  | nil => simp [splitSep]
  | cons c cs ih =>
    have hc : c ≠ sep := h c (by simp)
    have := ih (fun d hd => h d (by simp [hd]))
    simp [splitSep, hc, this]

theorem splitSep_joinSep (sep : Char) : ∀ (ls : List (List Char)), ls ≠ [] →
    (∀ l ∈ ls, ∀ c ∈ l, c ≠ sep) → splitSep sep (joinSep sep ls) = ls
  | [], h, _ => absurd rfl h
  | [l], _, hf => by simpa [joinSep] using splitSep_free sep l (hf l (by simp))
  | l :: m :: ms, _, hf => by
    have ih := splitSep_joinSep sep (m :: ms) (by simp) (fun x hx => hf x (by simp [hx]))
    simp only [joinSep]
    rw [splitSep_append sep l _ (hf l (by simp)), ih]

theorem splitSep_ne_nil (sep : Char) (cs : List Char) : splitSep sep cs ≠ [] := by
  induction cs with
  | nil => simp [splitSep]
  | cons c cs ih =>
    unfold splitSep
    split
    · simp
    · split <;> simp_all

/-- `joinSep` is a left inverse of `splitSep`: splitting at a separator and joining
again gives back the input. -/
theorem joinSep_splitSep (sep : Char) (cs : List Char) : joinSep sep (splitSep sep cs) = cs := by
  induction cs with
  | nil => simp [splitSep, joinSep]
  | cons c cs ih =>
    unfold splitSep
    by_cases h : c = sep
    · have hne := splitSep_ne_nil sep cs
      simp only [h, ite_true]
      cases hs : splitSep sep cs with
      | nil => exact absurd hs hne
      | cons w ws => rw [hs] at ih; simp [joinSep, ih]
    · simp only [h, ite_false]
      cases hs : splitSep sep cs with
      | nil => exact absurd hs (splitSep_ne_nil sep cs)
      | cons w ws =>
        rw [hs] at ih
        cases ws with
        | nil => simp [joinSep] at ih ⊢; simp [ih]
        | cons v vs => simp [joinSep] at ih ⊢; simp [ih]

/-- Every label of the list is non-empty and has no dot. -/
def WellLabelled (ls : List Label) : Prop := ls ≠ [] ∧ ∀ l ∈ ls, DotFree l

/-! ## Codecs -/

/-- A textual FQDN format: a label printer, a parser from labels (which is told
whether the MNC of the PLMN has two digits when the PLMN is part of the name)
and the round-trip proof. -/
structure Codec (α : Type) where
  labels : α → List Label
  twoDigit : α → Bool
  parseL : Bool → List Label → Option α
  roundtrip : ∀ x, parseL (twoDigit x) (labels x) = some x
  wf : ∀ x, WellLabelled (labels x)

namespace Codec
variable {α : Type} (c : Codec α)

/-- The FQDN as characters. -/
def toChars (x : α) : List Char := joinSep '.' (c.labels x)

/-- Parses an FQDN from characters. -/
def parse? (two : Bool) (cs : List Char) : Option α := c.parseL two (splitSep '.' cs)

theorem parse?_toChars (x : α) : c.parse? (c.twoDigit x) (c.toChars x) = some x := by
  obtain ⟨h1, h2⟩ := c.wf x
  simp only [parse?, toChars]
  rw [splitSep_joinSep '.' _ h1 h2]
  exact c.roundtrip x

/-- Two values with the same FQDN and the same PLMN digit convention are equal. -/
theorem toChars_injective {x y : α} (h2 : c.twoDigit x = c.twoDigit y)
    (h : c.toChars x = c.toChars y) : x = y := by
  have hx := c.parse?_toChars x
  have hy := c.parse?_toChars y
  rw [← h2, ← h] at hy
  exact Option.some.inj (hx.symm.trans hy)

end Codec

/-! ## Label building blocks -/

/-- A literal label. -/
def L (s : String) : Label := s.toList

/-- A label made of a literal prefix and exactly `w` hexadecimal digits. -/
def hexLabel (pre : String) (w n : Nat) : Label := pre.toList ++ hexFixed w n

/-- Reads a label `pre` + `w` hexadecimal digits. -/
def parseHexLabel? (pre : String) (w : Nat) (l : Label) : Option Nat := do
  let r ← stripPrefix? pre.toList l
  parseHexFixed w r

theorem parseHexLabel?_hexLabel (pre : String) (w n : Nat) (h : n < 16 ^ w) :
    parseHexLabel? pre w (hexLabel pre w n) = some n := by
  simp [parseHexLabel?, hexLabel, stripPrefix?_append, parseHexFixed_hexFixed w n h]

theorem hexFixed_dotFree (w n : Nat) : DotFree (hexFixed w n) := by
  intro c hc
  simp only [hexFixed, hexToChars, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  have hd : ∀ d : HexDigit, d.toChar ≠ '.' := by decide
  exact hd d

theorem digitsToChars_dotFree (ds : List Digit) : DotFree (digitsToChars ds) := by
  intro c hc
  simp only [digitsToChars, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  have hd : ∀ d : Digit, d.toChar ≠ '.' := by decide
  exact hd d

theorem dotFree_append {a b : Label} (ha : DotFree a) (hb : DotFree b) : DotFree (a ++ b) := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact ha c h
  · exact hb c h

theorem hexLabel_dotFree (pre : String) (hp : DotFree pre.toList) (w n : Nat) :
    DotFree (hexLabel pre w n) := dotFree_append hp (hexFixed_dotFree w n)

theorem hexLabel_ne_nil (pre : String) (hp : pre ≠ "") (w n : Nat) : hexLabel pre w n ≠ [] := by
  simp only [hexLabel, ne_eq, List.append_eq_nil_iff, not_and]
  intro h
  exact absurd (String.toList_eq_nil_iff.1 h) hp

instance : DecidablePred DotFree := fun l => inferInstanceAs (Decidable (∀ c ∈ l, c ≠ '.'))

/-- All labels of the list are dot free. -/
def DF (ls : List Label) : Prop := ∀ l ∈ ls, DotFree l

instance : DecidablePred DF := fun ls => inferInstanceAs (Decidable (∀ l ∈ ls, DotFree l))

@[simp] theorem DF_nil : DF [] := by intro l hl; simp at hl
@[simp] theorem DF_cons (a : Label) (r : List Label) : DF (a :: r) ↔ DotFree a ∧ DF r := by
  simp [DF]
@[simp] theorem DF_append (a b : List Label) : DF (a ++ b) ↔ DF a ∧ DF b := by
  simp [DF]; grind

theorem DF_wf (ls : List Label) (h : ls ≠ []) (hd : DF ls) : WellLabelled ls := ⟨h, hd⟩

/-! ## PLMN labels and the common FQDN suffixes -/

/-- `mnc<MNC>` with the MNC zero-padded to three digits. -/
def mncLabel (p : PlmnId) : Label := "mnc".toList ++ p.mnc.toChars3

/-- `mcc<MCC>`. -/
def mccLabel (p : PlmnId) : Label := "mcc".toList ++ p.mcc.toChars

/-- The two labels `mnc<MNC>.mcc<MCC>`. -/
def plmnLabels (p : PlmnId) : List Label := [mncLabel p, mccLabel p]

/-- The suffix `3gppnetwork.org`. -/
def s3gpp : List Label := [L "3gppnetwork", L "org"]

/-- The suffix `pub.3gppnetwork.org`. -/
def spub : List Label := [L "pub", L "3gppnetwork", L "org"]

theorem DF_plmnLabels (p : PlmnId) : DF (plmnLabels p) := by
  have h1 : DotFree (mncLabel p) :=
    dotFree_append (by decide) (digitsToChars_dotFree _)
  have h2 : DotFree (mccLabel p) :=
    dotFree_append (by decide) (digitsToChars_dotFree _)
  simp [plmnLabels, h1, h2]

theorem DF_s3gpp : DF s3gpp := by decide
theorem DF_spub : DF spub := by decide

theorem plmnLabels_join (p : PlmnId) :
    p.labels = mncLabel p ++ '.' :: mccLabel p := by
  simp [PlmnId.labels, mncLabel, mccLabel]

/-- Reads `mnc<MNC>.mcc<MCC>` from exactly two labels. -/
def parsePlmnLabels? (two : Bool) : List Label → Option PlmnId
  | [m, c] => PlmnId.parseLabels? two (m ++ '.' :: c)
  | _ => none

theorem parsePlmnLabels?_plmnLabels (p : PlmnId) :
    parsePlmnLabels? (decide (p.mnc.length = 2)) (plmnLabels p) = some p := by
  simp only [parsePlmnLabels?, plmnLabels]
  rw [← plmnLabels_join]
  exact PlmnId.parseLabels?_labels p

/-- Reads `mnc<MNC>.mcc<MCC>` followed by exactly the labels `suffix`. -/
def parseTail? (two : Bool) (suffix : List Label) : List Label → Option PlmnId
  | m :: c :: rest => if rest = suffix then parsePlmnLabels? two [m, c] else none
  | _ => none

theorem parseTail?_plmnLabels (p : PlmnId) (suffix : List Label) :
    parseTail? (decide (p.mnc.length = 2)) suffix (plmnLabels p ++ suffix) = some p := by
  simp only [plmnLabels, List.cons_append, List.nil_append, parseTail?, ite_true]
  exact parsePlmnLabels?_plmnLabels p

/-- Reads one hexadecimal label as a bounded number. -/
def parseHexLabelFin? (pre : String) (w m : Nat) (l : Label) : Option (Fin m) :=
  match parseHexLabel? pre w l with
  | some n => if h : n < m then some ⟨n, h⟩ else none
  | none => none

theorem parseHexLabelFin?_hexLabel (pre : String) (w m : Nat) (hm : m ≤ 16 ^ w) (x : Fin m) :
    parseHexLabelFin? pre w m (hexLabel pre w x.val) = some x := by
  have := x.isLt
  simp [parseHexLabelFin?, parseHexLabel?_hexLabel pre w x.val (by omega), this]

/-- Matches a literal label. -/
def isLit (s : String) (l : Label) : Bool := decide (l = L s)

theorem isLit_L (s : String) : isLit s (L s) = true := by simp [isLit]

theorem eq_of_isLit {s : String} {l : Label} (h : isLit s l = true) : l = L s := by
  simpa [isLit] using h

/-! ## Two and three octet tracking area codes -/

/-- Tracking Area Code of 2 octets (16 bits). -/
abbrev Tac := Fin (2 ^ 16)

/-- Tracking Area Code of 3 octets (5GS). -/
abbrev Tac3 := Fin (2 ^ 24)

/-- Most significant byte of a 2-octet TAC. -/
def Tac.hi (t : Tac) : Fin 256 := ⟨t.val / 256, by have := t.isLt; omega⟩

/-- Least significant byte of a 2-octet TAC. -/
def Tac.lo (t : Tac) : Fin 256 := ⟨t.val % 256, by omega⟩

/-- Builds a 2-octet TAC from its bytes. -/
def Tac.ofBytes (hi lo : Fin 256) : Tac := ⟨hi.val * 256 + lo.val, by omega⟩

theorem Tac.ofBytes_hi_lo (t : Tac) : Tac.ofBytes t.hi t.lo = t := by
  apply Fin.ext; simp only [Tac.ofBytes, Tac.hi, Tac.lo]; omega

/-- The reserved TAC values 0000 and FFFE (clause 19.4.2.3). -/
def Tac.Reserved (t : Tac) : Prop := t.val = 0x0000 ∨ t.val = 0xFFFE

/-- Most significant byte of a 3-octet TAC. -/
def Tac3.hi (t : Tac3) : Fin 256 := ⟨t.val / 65536, by have := t.isLt; omega⟩
/-- Middle byte of a 3-octet TAC. -/
def Tac3.mid (t : Tac3) : Fin 256 := ⟨t.val / 256 % 256, by omega⟩
/-- Least significant byte of a 3-octet TAC. -/
def Tac3.lo (t : Tac3) : Fin 256 := ⟨t.val % 256, by omega⟩
/-- Builds a 3-octet TAC from its bytes. -/
def Tac3.ofBytes (hi mid lo : Fin 256) : Tac3 :=
  ⟨hi.val * 65536 + mid.val * 256 + lo.val, by omega⟩

theorem Tac3.ofBytes_hi_mid_lo (t : Tac3) : Tac3.ofBytes t.hi t.mid t.lo = t := by
  apply Fin.ext; simp only [Tac3.ofBytes, Tac3.hi, Tac3.mid, Tac3.lo]; omega

/-! ## Literal labels -/

/-- Strips the literal labels `ss` from the front of a label list. -/
def stripLits : List String → List Label → Option (List Label)
  | [], ls => some ls
  | s :: ss, l :: ls => if isLit s l then stripLits ss ls else none
  | _ :: _, [] => none

theorem stripLits_append (ss : List String) (r : List Label) :
    stripLits ss (ss.map L ++ r) = some r := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [stripLits, isLit_L, ih]

/-- Is a list of literal labels dot free? (Checked by `decide` on literals.) -/
theorem DF_lits (ss : List String) (h : ss.all (fun s => s.toList.all (· != '.')) = true) :
    DF (ss.map L) := by
  intro l hl
  simp only [List.mem_map] at hl
  obtain ⟨s, hs, rfl⟩ := hl
  intro c hc
  have := List.all_eq_true.1 h s hs
  have := List.all_eq_true.1 this c hc
  simpa [L] using this

/-- The optional label `sos`. -/
def sosLabels (b : Bool) : List Label := if b then [L "sos"] else []

/-- Reads an optional leading `sos` label. -/
def optSos : List Label → Bool × List Label
  | l :: ls => if isLit "sos" l then (true, ls) else (false, l :: ls)
  | [] => (false, [])

theorem optSos_sosLabels (b : Bool) (r : List Label) (h : ∀ x ∈ r.head?, isLit "sos" x = false) :
    optSos (sosLabels b ++ r) = (b, r) := by
  cases b
  · cases r with
    | nil => simp [sosLabels, optSos]
    | cons x xs => simp at h; simp [sosLabels, optSos, h]
  · simp [sosLabels, optSos, isLit_L]

theorem DF_sosLabels (b : Bool) : DF (sosLabels b) := by cases b <;> decide

/-! ## A PLMN together with a payload: the common shape of the EPC FQDNs -/

/-- A payload located in a PLMN. -/
structure At (β : Type) where
  plmn : PlmnId
  data : β
  deriving DecidableEq

/-- Builds the codec of an FQDN of the form `pre(data).mnc<MNC>.mcc<MCC>.suffix`. -/
def plmnCodec {β : Type} (pre : β → List Label) (parsePre : List Label → Option (β × List Label))
    (hpre : ∀ b r, parsePre (pre b ++ r) = some (b, r)) (hdf : ∀ b, DF (pre b))
    (suf : List Label) (hsuf : DF suf) : Codec (At β) where
  labels x := pre x.data ++ plmnLabels x.plmn ++ suf
  twoDigit x := decide (x.plmn.mnc.length = 2)
  parseL two ls := do
    let (b, r) ← parsePre ls
    let p ← parseTail? two suf r
    pure ⟨p, b⟩
  roundtrip x := by
    obtain ⟨p, b⟩ := x
    simp [List.append_assoc, hpre, parseTail?_plmnLabels]
  wf x := DF_wf _ (by simp [plmnLabels]) (by simp [hdf, DF_plmnLabels, hsuf])

/-- Two values written with the same MNC length have different names. -/
theorem Codec.labels_inj {α : Type} (c : Codec α) (x y : α) (ht : c.twoDigit x = c.twoDigit y)
    (h : c.labels x = c.labels y) : x = y := by
  have hx := c.roundtrip x
  rw [ht, h, c.roundtrip y] at hx
  exact (Option.some.inj hx).symm

/-! ## 19.2 Home Network Realm/Domain -/

/-- Home Network Realm/Domain `epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def homeRealm : Codec PlmnId :=
  let c := plmnCodec (β := Unit) (fun _ => [L "epc"])
    (fun ls => match ls with | l :: r => if isLit "epc" l then some ((), r) else none | [] => none)
    (by intro b r; simp [isLit_L]) (by intro b; decide) s3gpp DF_s3gpp
  { labels := fun p => c.labels ⟨p, ()⟩
    twoDigit := fun p => c.twoDigit ⟨p, ()⟩
    parseL := fun two ls => (c.parseL two ls).map At.plmn
    roundtrip := by intro p; simp [c.roundtrip ⟨p, ()⟩]
    wf := fun p => c.wf ⟨p, ()⟩ }

/-- The name is `epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`, `<MNC>` and `<MCC>`
being those of the PLMN, three characters long. -/
@[req "REQ-23003-19.2-004"]
theorem homeRealm_form (p : PlmnId) :
    homeRealm.toChars p = "epc.mnc".toList ++ p.mnc.toChars3 ++ ".mcc".toList ++
        p.mcc.toChars ++ ".3gppnetwork.org".toList ∧
      p.mnc.toChars3.length = 3 ∧ p.mcc.toChars.length = 3 := by
  obtain ⟨mcc, mnc⟩ := p
  cases mnc <;> exact ⟨rfl, rfl, rfl⟩

/-- A two-digit MNC gets a `0` at the beginning in the Home Network Realm. -/
@[req "REQ-23003-19.2-005"]
theorem homeRealm_pads_mnc (mcc : Mcc) (d1 d2 : Digit) :
    homeRealm.toChars ⟨mcc, .two d1 d2⟩ = "epc.mnc".toList ++
      ['0', d1.toChar, d2.toChar] ++ ".mcc".toList ++ mcc.toChars ++
      ".3gppnetwork.org".toList := rfl

/-! ## 19.4.2.3 TAI FQDN -/

/-- Labels before the PLMN of a TAI FQDN: `tac-lb<lb>.tac-hb<hb>.tac.epc`. -/
def taiPre (t : Tac) : List Label :=
  [hexLabel "tac-lb" 2 t.lo.val, hexLabel "tac-hb" 2 t.hi.val, L "tac", L "epc"]

def taiParsePre : List Label → Option (Tac × List Label)
  | lb :: hb :: a :: b :: r => do
    let lo ← parseHexLabelFin? "tac-lb" 2 256 lb
    let hi ← parseHexLabelFin? "tac-hb" 2 256 hb
    if isLit "tac" a && isLit "epc" b then some (Tac.ofBytes hi lo, r) else none
  | _ => none

theorem taiParsePre_taiPre (t : Tac) (r : List Label) :
    taiParsePre (taiPre t ++ r) = some (t, r) := by
  have h256 : (256 : Nat) ≤ 16 ^ 2 := by decide
  simp [taiPre, taiParsePre, parseHexLabelFin?_hexLabel _ _ _ h256, isLit_L, Tac.ofBytes_hi_lo]

theorem DF_taiPre (t : Tac) : DF (taiPre t) := by
  simp only [taiPre, DF_cons, DF_nil, and_true]
  exact ⟨hexLabel_dotFree _ (by decide) _ _, hexLabel_dotFree _ (by decide) _ _, by decide, by decide⟩

/-- The TAI FQDN `tac-lb<lb>.tac-hb<hb>.tac.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def taiFqdn : Codec (At Tac) :=
  plmnCodec taiPre taiParsePre taiParsePre_taiPre DF_taiPre s3gpp DF_s3gpp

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

/-- The TAI FQDN is the Home Network Realm with `tac` added at the beginning and
the TAC encoded as the sub-domain in front of it. -/
@[req "REQ-23003-19.4.2.3-002"]
theorem taiFqdn_subdomain (p : PlmnId) (t : Tac) :
    taiFqdn.labels ⟨p, t⟩ = ("tac-lb".toList ++ hexFixed 2 t.lo.val) ::
      ("tac-hb".toList ++ hexFixed 2 t.hi.val) :: "tac".toList :: homeRealm.labels p := rfl

/-- `tac-lb<lb>.tac-hb<hb>.tac.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.3-003"]
theorem taiFqdn_form (p : PlmnId) (t : Tac) :
    taiFqdn.labels ⟨p, t⟩ = ["tac-lb".toList ++ hexFixed 2 t.lo.val,
      "tac-hb".toList ++ hexFixed 2 t.hi.val, "tac".toList, "epc".toList,
      "mnc".toList ++ p.mnc.toChars3, "mcc".toList ++ p.mcc.toChars,
      "3gppnetwork".toList, "org".toList] := rfl

/-- A TAC byte of one significant digit is written with a `0` on its left. -/
@[req "REQ-23003-19.4.2.3-004"]
theorem taiFqdn_pads (p : PlmnId) (t : Tac) :
    (t.lo.val < 16 → (taiFqdn.labels ⟨p, t⟩)[0]? =
        some ("tac-lb".toList ++ '0' :: hexFixed 1 t.lo.val)) ∧
      (t.hi.val < 16 → (taiFqdn.labels ⟨p, t⟩)[1]? =
        some ("tac-hb".toList ++ '0' :: hexFixed 1 t.hi.val)) := by
  constructor <;> intro h <;>
    rw [taiFqdn_form, ← hexFixed_succ_of_lt 1 _ (by simpa using h)] <;> rfl

/-! ## Fields of the node identifiers -/

/-- MME Group ID (16 bits). -/
abbrev Mmegi := Fin (2 ^ 16)
/-- MME Code (8 bits). -/
abbrev Mmec := Fin (2 ^ 8)
/-- Location Area Code (16 bits). -/
abbrev Lac := Fin (2 ^ 16)
/-- Routing Area Code (8 bits in TS 23.003 clause 4.2; printed on 4 hexadecimal digits here). -/
abbrev Rac := Fin (2 ^ 16)
/-- Network Resource Identifier of an SGSN. -/
abbrev Nri := Fin (2 ^ 16)
/-- RNC-ID. -/
abbrev RncId := Fin (2 ^ 16)

theorem h4 : (2 ^ 16 : Nat) ≤ 16 ^ 4 := by decide
theorem h2 : (2 ^ 8 : Nat) ≤ 16 ^ 2 := by decide

/-! ## 19.4.2.4 MME node and pool FQDN -/

def mmeNodePre (x : Mmegi × Mmec) : List Label :=
  [hexLabel "mmec" 2 x.2.val, hexLabel "mmegi" 4 x.1.val, L "mme", L "epc"]

def mmeNodeParsePre : List Label → Option ((Mmegi × Mmec) × List Label)
  | c :: g :: a :: b :: r => do
    let mmec ← parseHexLabelFin? "mmec" 2 (2 ^ 8) c
    let mmegi ← parseHexLabelFin? "mmegi" 4 (2 ^ 16) g
    if isLit "mme" a && isLit "epc" b then some ((mmegi, mmec), r) else none
  | _ => none

theorem mmeNodeParsePre_mmeNodePre (x : Mmegi × Mmec) (r : List Label) :
    mmeNodeParsePre (mmeNodePre x ++ r) = some (x, r) := by
  simp [mmeNodePre, mmeNodeParsePre, parseHexLabelFin?_hexLabel _ _ _ h2,
    parseHexLabelFin?_hexLabel _ _ _ h4, isLit_L]

/-- MME node FQDN `mmec<MMEC>.mmegi<MMEGI>.mme.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def mmeNodeFqdn : Codec (At (Mmegi × Mmec)) :=
  plmnCodec mmeNodePre mmeNodeParsePre mmeNodeParsePre_mmeNodePre
    (by intro x; simp only [mmeNodePre, DF_cons, DF_nil, and_true]
        exact ⟨hexLabel_dotFree _ (by decide) _ _, hexLabel_dotFree _ (by decide) _ _,
          by decide, by decide⟩) s3gpp DF_s3gpp

def mmePoolPre (g : Mmegi) : List Label := [hexLabel "mmegi" 4 g.val, L "mme", L "epc"]

def mmePoolParsePre : List Label → Option (Mmegi × List Label)
  | g :: a :: b :: r => do
    let mmegi ← parseHexLabelFin? "mmegi" 4 (2 ^ 16) g
    if isLit "mme" a && isLit "epc" b then some (mmegi, r) else none
  | _ => none

theorem mmePoolParsePre_mmePoolPre (g : Mmegi) (r : List Label) :
    mmePoolParsePre (mmePoolPre g ++ r) = some (g, r) := by
  simp [mmePoolPre, mmePoolParsePre, parseHexLabelFin?_hexLabel _ _ _ h4, isLit_L]

/-- MME pool FQDN `mmegi<MMEGI>.mme.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def mmePoolFqdn : Codec (At Mmegi) :=
  plmnCodec mmePoolPre mmePoolParsePre mmePoolParsePre_mmePoolPre
    (by intro x; simp only [mmePoolPre, DF_cons, DF_nil, and_true]
        exact ⟨hexLabel_dotFree _ (by decide) _ _, by decide, by decide⟩) s3gpp DF_s3gpp

/-- Both MME names are the Home Network Realm with `mme` added at the beginning,
behind the MMEC and MMEGI labels. -/
@[req "REQ-23003-19.4.2.4-001"]
theorem mmeFqdn_subdomain (p : PlmnId) (g : Mmegi) (c : Mmec) :
    (mmeNodeFqdn.labels ⟨p, g, c⟩).drop 2 = "mme".toList :: homeRealm.labels p ∧
      (mmePoolFqdn.labels ⟨p, g⟩).drop 1 = "mme".toList :: homeRealm.labels p := ⟨rfl, rfl⟩

/-- `mmec<MMEC>.mmegi<MMEGI>.mme.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.4-002"]
theorem mmeNodeFqdn_form (p : PlmnId) (g : Mmegi) (c : Mmec) :
    mmeNodeFqdn.labels ⟨p, g, c⟩ = ["mmec".toList ++ hexFixed 2 c.val,
      "mmegi".toList ++ hexFixed 4 g.val, "mme".toList, "epc".toList,
      "mnc".toList ++ p.mnc.toChars3, "mcc".toList ++ p.mcc.toChars,
      "3gppnetwork".toList, "org".toList] := rfl

/-- `mmegi<MMEGI>.mme.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.4-003"]
theorem mmePoolFqdn_form (p : PlmnId) (g : Mmegi) :
    mmePoolFqdn.labels ⟨p, g⟩ = ["mmegi".toList ++ hexFixed 4 g.val, "mme".toList,
      "epc".toList, "mnc".toList ++ p.mnc.toChars3, "mcc".toList ++ p.mcc.toChars,
      "3gppnetwork".toList, "org".toList] := rfl

/-- An MMEC of one significant digit is written with a `0` on its left. -/
@[req "REQ-23003-19.4.2.4-004"]
theorem mmeNodeFqdn_pads_mmec (p : PlmnId) (g : Mmegi) (c : Mmec) (h : c.val < 16) :
    (mmeNodeFqdn.labels ⟨p, g, c⟩)[0]? = some ("mmec".toList ++ '0' :: hexFixed 1 c.val) := by
  rw [mmeNodeFqdn_form, ← hexFixed_succ_of_lt 1 _ (by simpa using h)]
  rfl

/-- An MMEGI of fewer than four significant digits is written with a `0` on its
left. -/
@[req "REQ-23003-19.4.2.4-005"]
theorem mmeNodeFqdn_pads_mmegi (p : PlmnId) (g : Mmegi) (c : Mmec) (h : g.val < 16 ^ 3) :
    (mmeNodeFqdn.labels ⟨p, g, c⟩)[1]? = some ("mmegi".toList ++ '0' :: hexFixed 3 g.val) := by
  rw [mmeNodeFqdn_form, ← hexFixed_succ_of_lt 3 _ h]
  rfl

/-! ## 19.4.2.5 RAI FQDN -/

def raiPre (x : Lac × Rac) : List Label :=
  [hexLabel "rac" 4 x.2.val, hexLabel "lac" 4 x.1.val, L "rac", L "epc"]

def raiParsePre : List Label → Option ((Lac × Rac) × List Label)
  | c :: g :: a :: b :: r => do
    let rac ← parseHexLabelFin? "rac" 4 (2 ^ 16) c
    let lac ← parseHexLabelFin? "lac" 4 (2 ^ 16) g
    if isLit "rac" a && isLit "epc" b then some ((lac, rac), r) else none
  | _ => none

theorem raiParsePre_raiPre (x : Lac × Rac) (r : List Label) :
    raiParsePre (raiPre x ++ r) = some (x, r) := by
  simp [raiPre, raiParsePre, parseHexLabelFin?_hexLabel _ _ _ h4, isLit_L]

/-- RAI FQDN `rac<RAC>.lac<LAC>.rac.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def raiFqdn : Codec (At (Lac × Rac)) :=
  plmnCodec raiPre raiParsePre raiParsePre_raiPre
    (by intro x; simp only [raiPre, DF_cons, DF_nil, and_true]
        exact ⟨hexLabel_dotFree _ (by decide) _ _, hexLabel_dotFree _ (by decide) _ _,
          by decide, by decide⟩) s3gpp DF_s3gpp

/-- The RAI name is the Home Network Realm with `rac` added at the beginning,
behind the RAC and LAC labels. -/
@[req "REQ-23003-19.4.2.5-001"]
theorem raiFqdn_subdomain (p : PlmnId) (l : Lac) (r : Rac) :
    (raiFqdn.labels ⟨p, l, r⟩).drop 2 = "rac".toList :: homeRealm.labels p := rfl

/-- `rac<RAC>.lac<LAC>.rac.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`, with RAC and
LAC written as hex digits. -/
@[req "REQ-23003-19.4.2.5-002" "REQ-23003-19.4.2.5-003"]
theorem raiFqdn_form (p : PlmnId) (l : Lac) (r : Rac) :
    raiFqdn.labels ⟨p, l, r⟩ = ["rac".toList ++ hexFixed 4 r.val,
      "lac".toList ++ hexFixed 4 l.val, "rac".toList, "epc".toList,
      "mnc".toList ++ p.mnc.toChars3, "mcc".toList ++ p.mcc.toChars,
      "3gppnetwork".toList, "org".toList] := rfl

/-! ## 19.4.2.6 SGSN FQDN -/

def sgsnPre (x : Nri × Lac × Rac) : List Label :=
  [hexLabel "nri-sgsn" 4 x.1.val, hexLabel "rac" 4 x.2.2.val, hexLabel "lac" 4 x.2.1.val,
   L "rac", L "epc"]

def sgsnParsePre : List Label → Option ((Nri × Lac × Rac) × List Label)
  | n :: c :: g :: a :: b :: r => do
    let nri ← parseHexLabelFin? "nri-sgsn" 4 (2 ^ 16) n
    let rac ← parseHexLabelFin? "rac" 4 (2 ^ 16) c
    let lac ← parseHexLabelFin? "lac" 4 (2 ^ 16) g
    if isLit "rac" a && isLit "epc" b then some ((nri, lac, rac), r) else none
  | _ => none

theorem sgsnParsePre_sgsnPre (x : Nri × Lac × Rac) (r : List Label) :
    sgsnParsePre (sgsnPre x ++ r) = some (x, r) := by
  simp [sgsnPre, sgsnParsePre, parseHexLabelFin?_hexLabel _ _ _ h4, isLit_L]

/-- SGSN FQDN `nri-sgsn<NRI>.rac<RAC>.lac<LAC>.rac.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def sgsnFqdn : Codec (At (Nri × Lac × Rac)) :=
  plmnCodec sgsnPre sgsnParsePre sgsnParsePre_sgsnPre
    (by intro x; simp only [sgsnPre, DF_cons, DF_nil, and_true]
        exact ⟨hexLabel_dotFree _ (by decide) _ _, hexLabel_dotFree _ (by decide) _ _,
          hexLabel_dotFree _ (by decide) _ _, by decide, by decide⟩) s3gpp DF_s3gpp

/-- `nri-sgsn<NRI>.rac<RAC>.lac<LAC>.rac.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`,
with the NRI written as hex digits. -/
@[req "REQ-23003-19.4.2.6-001" "REQ-23003-19.4.2.6-002"]
theorem sgsnFqdn_form (p : PlmnId) (n : Nri) (l : Lac) (r : Rac) :
    sgsnFqdn.labels ⟨p, n, l, r⟩ = ["nri-sgsn".toList ++ hexFixed 4 n.val,
      "rac".toList ++ hexFixed 4 r.val, "lac".toList ++ hexFixed 4 l.val,
      "rac".toList, "epc".toList, "mnc".toList ++ p.mnc.toChars3,
      "mcc".toList ++ p.mcc.toChars, "3gppnetwork".toList, "org".toList] := rfl

/-! ## 19.4.2.7 RNC FQDN -/

def rncPre (x : RncId) : List Label := [hexLabel "rnc" 4 x.val, L "rnc", L "epc"]

def rncParsePre : List Label → Option (RncId × List Label)
  | g :: a :: b :: r => do
    let rnc ← parseHexLabelFin? "rnc" 4 (2 ^ 16) g
    if isLit "rnc" a && isLit "epc" b then some (rnc, r) else none
  | _ => none

theorem rncParsePre_rncPre (x : RncId) (r : List Label) :
    rncParsePre (rncPre x ++ r) = some (x, r) := by
  simp [rncPre, rncParsePre, parseHexLabelFin?_hexLabel _ _ _ h4, isLit_L]

/-- RNC FQDN `rnc<RNC>.rnc.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def rncFqdn : Codec (At RncId) :=
  plmnCodec rncPre rncParsePre rncParsePre_rncPre
    (by intro x; simp only [rncPre, DF_cons, DF_nil, and_true]
        exact ⟨hexLabel_dotFree _ (by decide) _ _, by decide, by decide⟩) s3gpp DF_s3gpp

/-- The RNC name is the Home Network Realm with `rnc` added at the beginning,
behind the RNC-ID label. -/
@[req "REQ-23003-19.4.2.7-001"]
theorem rncFqdn_subdomain (p : PlmnId) (n : RncId) :
    (rncFqdn.labels ⟨p, n⟩).drop 1 = "rnc".toList :: homeRealm.labels p := rfl

/-- `rnc<RNC>.rnc.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`, with the RNC-ID
written as hex digits. -/
@[req "REQ-23003-19.4.2.7-002" "REQ-23003-19.4.2.7-003"]
theorem rncFqdn_form (p : PlmnId) (n : RncId) :
    rncFqdn.labels ⟨p, n⟩ = ["rnc".toList ++ hexFixed 4 n.val, "rnc".toList,
      "epc".toList, "mnc".toList ++ p.mnc.toChars3, "mcc".toList ++ p.mcc.toChars,
      "3gppnetwork".toList, "org".toList] := rfl

/-! ## Fixed literal prefixes: node zone, UCMF -/

/-- A codec for `lit1.lit2.mnc<MNC>.mcc<MCC>.3gppnetwork.org` (no payload). -/
def litCodec (a b : String) (ha : a.toList.all (· != '.') = true)
    (hb : b.toList.all (· != '.') = true) : Codec PlmnId :=
  let c := plmnCodec (β := Unit) (fun _ => [L a, L b])
    (fun ls => match ls with
      | x :: y :: r => if isLit a x && isLit b y then some ((), r) else none
      | _ => none)
    (by intro u r; simp [isLit_L])
    (by intro u; apply DF_lits [a, b]; simp [ha, hb]) s3gpp DF_s3gpp
  { labels := fun p => c.labels ⟨p, ()⟩
    twoDigit := fun p => c.twoDigit ⟨p, ()⟩
    parseL := fun two ls => (c.parseL two ls).map At.plmn
    roundtrip := by intro p; simp [c.roundtrip ⟨p, ()⟩]
    wf := fun p => c.wf ⟨p, ()⟩ }

/-- EPC nodes DNS zone `node.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def nodeZone : Codec PlmnId := litCodec "node" "epc" (by decide) (by decide)

/-- The node zone is the Home Network Realm with `node` added at the beginning:
`node.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.8-001"]
theorem nodeZone_form (p : PlmnId) :
    nodeZone.labels p = "node".toList :: homeRealm.labels p ∧
      nodeZone.labels p = ["node".toList, "epc".toList, "mnc".toList ++ p.mnc.toChars3,
        "mcc".toList ++ p.mcc.toChars, "3gppnetwork".toList, "org".toList] :=
  ⟨rfl, rfl⟩

/-- UCMF FQDN `ucmf.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`, built from the
serving network identity. -/
def ucmfFqdn : Codec PlmnId := litCodec "ucmf" "epc" (by decide) (by decide)

/-- `ucmf.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.12-001"]
theorem ucmfFqdn_form (p : PlmnId) :
    ucmfFqdn.labels p = ["ucmf".toList, "epc".toList, "mnc".toList ++ p.mnc.toChars3,
      "mcc".toList ++ p.mcc.toChars, "3gppnetwork".toList, "org".toList] := rfl

/-! ## 19.4.2.9 ePDG FQDNs (non-emergency) and 19.4.2.9A (emergency)

All the emergency formats of clause 19.4.2.9A are the non-emergency formats of
clause 19.4.2.9 with the label `sos` added before `epdg.epc`; the Boolean
`sos` of every payload below selects the emergency variant. -/

theorem optSos_epdg (b : Bool) (r : List Label) :
    optSos (sosLabels b ++ (L "epdg" :: r)) = (b, L "epdg" :: r) :=
  optSos_sosLabels b _ (by intro x hx; simp at hx; subst hx; decide)

/-- Reads `[sos.]epdg.epc`. -/
def epdgTailParse (ls : List Label) : Option (Bool × List Label) :=
  match optSos ls with
  | (b, r) => (stripLits ["epdg", "epc"] r).map (fun r' => (b, r'))

theorem epdgTailParse_tail (b : Bool) (r : List Label) :
    epdgTailParse (sosLabels b ++ [L "epdg", L "epc"] ++ r) = some (b, r) := by
  have := optSos_epdg b (L "epc" :: r)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
  simp [epdgTailParse, this, stripLits, isLit_L]

theorem DF_epdgTail (b : Bool) : DF (sosLabels b ++ [L "epdg", L "epc"]) := by
  simp only [DF_append, DF_sosLabels, true_and]; decide

/-- The 'Operator Identifier based ePDG FQDN' (clause 19.4.2.9.2) and its emergency
variant (clause 19.4.2.9A.2): `[sos.]epdg.epc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.9.2-004"]
def epdgOiFqdn : Codec (At Bool) :=
  plmnCodec (fun b => sosLabels b ++ [L "epdg", L "epc"]) epdgTailParse
    (by intro b r; exact epdgTailParse_tail b r) DF_epdgTail spub DF_spub

/-- The emergency name is the Operator Identifier based ePDG FQDN with `sos`
before `epdg.epc`: `sos.epdg.epc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.9A.2-001" "REQ-23003-19.4.2.9A.2-002"]
theorem epdgOiFqdn_sos (p : PlmnId) :
    epdgOiFqdn.labels ⟨p, true⟩ = "sos".toList :: epdgOiFqdn.labels ⟨p, false⟩ ∧
      epdgOiFqdn.labels ⟨p, true⟩ = ["sos".toList, "epdg".toList, "epc".toList,
        "mnc".toList ++ p.mnc.toChars3, "mcc".toList ++ p.mcc.toChars,
        "pub".toList, "3gppnetwork".toList, "org".toList] := ⟨rfl, rfl⟩

/-- `epdg.epc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`: the last three labels are
`pub.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.9.2-002" "REQ-23003-19.4.2.9.2-005"]
theorem epdgOiFqdn_form (p : PlmnId) :
    epdgOiFqdn.labels ⟨p, false⟩ = ["epdg".toList, "epc".toList,
      "mnc".toList ++ p.mnc.toChars3, "mcc".toList ++ p.mcc.toChars,
      "pub".toList, "3gppnetwork".toList, "org".toList] := rfl

/-- The MNC and the MCC of the name are both written on 3 digits. -/
@[req "REQ-23003-19.4.2.9.2-007" "REQ-23003-19.4.2.9.2-008" "REQ-23003-19.4.2.9.2-009"]
theorem epdgOiFqdn_digits (p : PlmnId) :
    ((epdgOiFqdn.labels ⟨p, false⟩).drop 2).take 2 =
        ["mnc".toList ++ p.mnc.toChars3, "mcc".toList ++ p.mcc.toChars] ∧
      p.mnc.toChars3.length = 3 ∧ p.mcc.toChars.length = 3 := by
  obtain ⟨mcc, mnc⟩ := p
  cases mnc <;> exact ⟨rfl, rfl, rfl⟩

/-- A two digit MNC gets one `0` on the left in the ePDG FQDN. -/
@[req "REQ-23003-19.4.2.9.2-010"]
theorem epdgOiFqdn_pads_mnc (mcc : Mcc) (d1 d2 : Digit) :
    (epdgOiFqdn.labels ⟨⟨mcc, .two d1 d2⟩, false⟩)[2]? =
      some ("mnc".toList ++ ['0', d1.toChar, d2.toChar]) := rfl

/-- The labels `mnc<MNC>` and `mcc<MCC>` of the Operator Identifier based ePDG FQDN identify
the PLMN when the MNCs of one MCC do not overlap (clause 2.2). -/
@[req "REQ-23003-19.4.2.9.2-001" "REQ-23003-19.4.2.9.2-003"]
theorem epdgOiFqdn_identifies (sos : Bool) {p q : PlmnId}
    (hn : p.mcc = q.mcc → ¬ Mnc.Overlaps p.mnc q.mnc)
    (h : epdgOiFqdn.labels ⟨p, sos⟩ = epdgOiFqdn.labels ⟨q, sos⟩) : p = q := by
  have h' : [mncLabel p, mccLabel p] = [mncLabel q, mccLabel q] :=
    List.append_cancel_left (List.append_cancel_right h)
  simp only [mncLabel, mccLabel, List.cons.injEq, and_true] at h'
  have hmnc := Mnc.widen_eq_of_toChars3_eq (List.append_cancel_left h'.1)
  have hmcc : p.mcc.digits = q.mcc.digits :=
    digitsToChars_injective (List.append_cancel_left h'.2)
  refine PlmnId.eq_of_widen_eq hn ?_
  obtain ⟨⟨a, b, c⟩, m⟩ := p
  obtain ⟨⟨a', b', c'⟩, n⟩ := q
  simp only [Mcc.digits, List.cons.injEq, and_true] at hmcc
  obtain ⟨rfl, rfl, rfl⟩ := hmcc
  simp [PlmnId.widen, hmnc]

/-- When roaming, the Operator Identifier based ePDG FQDN is built as described above
with the MNC and MCC of the VPLMN or of the HPLMN. -/
@[req "REQ-23003-19.4.2.9.2-006"]
def epdgOiFqdnRoaming (sos visited : Bool) (hplmn vplmn : PlmnId) : List Label :=
  epdgOiFqdn.labels ⟨if visited then vplmn else hplmn, sos⟩

/-- Labels before the PLMN of the 2-octet TAC ePDG FQDN. -/
def epdgTaiPre (x : Bool × Tac) : List Label :=
  [hexLabel "tac-lb" 2 x.2.lo.val, hexLabel "tac-hb" 2 x.2.hi.val, L "tac"] ++
    (sosLabels x.1 ++ [L "epdg", L "epc"])

def epdgTaiParsePre : List Label → Option ((Bool × Tac) × List Label)
  | lb :: hb :: a :: r => do
    let lo ← parseHexLabelFin? "tac-lb" 2 256 lb
    let hi ← parseHexLabelFin? "tac-hb" 2 256 hb
    if isLit "tac" a then
      let (b, r') ← epdgTailParse r
      some ((b, Tac.ofBytes hi lo), r')
    else none
  | _ => none

theorem epdgTaiParsePre_pre (x : Bool × Tac) (r : List Label) :
    epdgTaiParsePre (epdgTaiPre x ++ r) = some (x, r) := by
  have h256 : (256 : Nat) ≤ 16 ^ 2 := by decide
  have := epdgTailParse_tail x.1 r
  simp only [List.append_assoc, List.cons_append, List.nil_append] at this
  simp [epdgTaiPre, epdgTaiParsePre, parseHexLabelFin?_hexLabel _ _ _ h256, isLit_L,
    Tac.ofBytes_hi_lo, this]

/-- The 'Tracking Area Identity based ePDG FQDN' using a 2 octet TAC (clause
19.4.2.9.3) and its emergency variant (clause 19.4.2.9A.3):
`tac-lb<lb>.tac-hb<hb>.tac.[sos.]epdg.epc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
def epdgTaiFqdn : Codec (At (Bool × Tac)) :=
  plmnCodec epdgTaiPre epdgTaiParsePre epdgTaiParsePre_pre
    (by intro x
        refine (DF_append _ _).2 ⟨?_, DF_epdgTail _⟩
        simp only [DF_cons, DF_nil, and_true]
        exact ⟨hexLabel_dotFree _ (by decide) _ _, hexLabel_dotFree _ (by decide) _ _,
          by decide⟩) spub DF_spub

/-- Labels before the PLMN of the LAC based ePDG FQDN. -/
def epdgLaiPre (x : Bool × Lac) : List Label :=
  hexLabel "lac" 4 x.2.val :: (sosLabels x.1 ++ [L "epdg", L "epc"])

def epdgLaiParsePre : List Label → Option ((Bool × Lac) × List Label)
  | l :: r => do
    let lac ← parseHexLabelFin? "lac" 4 (2 ^ 16) l
    let (b, r') ← epdgTailParse r
    some ((b, lac), r')
  | _ => none

theorem epdgLaiParsePre_pre (x : Bool × Lac) (r : List Label) :
    epdgLaiParsePre (epdgLaiPre x ++ r) = some (x, r) := by
  have := epdgTailParse_tail x.1 r
  simp only [List.append_assoc, List.cons_append, List.nil_append] at this
  simp [epdgLaiPre, epdgLaiParsePre, parseHexLabelFin?_hexLabel _ _ _ h4, this]

/-- The 'Location Area Identity based ePDG FQDN' (clause 19.4.2.9.3) and its
emergency variant (clause 19.4.2.9A.3):
`lac<LAC>.[sos.]epdg.epc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
def epdgLaiFqdn : Codec (At (Bool × Lac)) :=
  plmnCodec epdgLaiPre epdgLaiParsePre epdgLaiParsePre_pre
    (by intro x
        exact (DF_cons _ _).2 ⟨hexLabel_dotFree _ (by decide) _ _, DF_epdgTail _⟩) spub DF_spub

/-- The 2 octet TAC based and the LAI based ePDG FQDNs, respectively
`tac-lb<lb>.tac-hb<hb>.tac.epdg.epc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org` and
`lac<LAC>.epdg.epc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.9.3-001"]
theorem epdgTaiLaiFqdn_form (p : PlmnId) (t : Tac) (l : Lac) :
    epdgTaiFqdn.labels ⟨p, false, t⟩ = ["tac-lb".toList ++ hexFixed 2 t.lo.val,
        "tac-hb".toList ++ hexFixed 2 t.hi.val, "tac".toList, "epdg".toList, "epc".toList,
        "mnc".toList ++ p.mnc.toChars3, "mcc".toList ++ p.mcc.toChars,
        "pub".toList, "3gppnetwork".toList, "org".toList] ∧
      epdgLaiFqdn.labels ⟨p, false, l⟩ = ["lac".toList ++ hexFixed 4 l.val,
        "epdg".toList, "epc".toList, "mnc".toList ++ p.mnc.toChars3,
        "mcc".toList ++ p.mcc.toChars, "pub".toList, "3gppnetwork".toList, "org".toList] :=
  ⟨rfl, rfl⟩

/-- The LAC, together with the MCC and MNC, identifies the Location Area
Identity: two LAI based names are equal only for the same PLMN and LAC. -/
@[req "REQ-23003-19.4.2.9.3-006"]
theorem epdgLaiFqdn_identifies (p p' : PlmnId) (l l' : Lac) (hlen : p.mnc.length = p'.mnc.length)
    (h : epdgLaiFqdn.labels ⟨p, false, l⟩ = epdgLaiFqdn.labels ⟨p', false, l'⟩) :
    p = p' ∧ l = l' := by
  have e := Codec.labels_inj epdgLaiFqdn ⟨p, false, l⟩ ⟨p', false, l'⟩
    (show decide (p.mnc.length = 2) = decide (p'.mnc.length = 2) by rw [hlen]) h
  exact ⟨congrArg At.plmn e, congrArg (fun a => a.data.2) e⟩

/-- The LAC is written as hex digits, filled with `0` on the left up to 4 digits. -/
@[req "REQ-23003-19.4.2.9.3-007"]
theorem epdgLaiFqdn_lac (p : PlmnId) (l : Lac) :
    (epdgLaiFqdn.labels ⟨p, false, l⟩)[0]? = some ("lac".toList ++ hexFixed 4 l.val) ∧
      (l.val < 16 ^ 3 → hexFixed 4 l.val = '0' :: hexFixed 3 l.val) :=
  ⟨rfl, fun h => hexFixed_succ_of_lt 3 _ h⟩

/-- The MNC and MCC of the name identify the PLMN of the ePDG, both on 3 digits. -/
@[req "REQ-23003-19.4.2.9.3-002"]
theorem epdgTaiFqdn_digits (p : PlmnId) (t : Tac) :
    ((epdgTaiFqdn.labels ⟨p, false, t⟩).drop 5).take 2 =
        ["mnc".toList ++ p.mnc.toChars3, "mcc".toList ++ p.mcc.toChars] ∧
      p.mnc.toChars3.length = 3 ∧ p.mcc.toChars.length = 3 := by
  obtain ⟨mcc, mnc⟩ := p
  cases mnc <;> exact ⟨rfl, rfl, rfl⟩

/-- A two digit MNC gets one `0` on the left in the TAI based ePDG FQDN. -/
@[req "REQ-23003-19.4.2.9.3-003"]
theorem epdgTaiFqdn_pads_mnc (mcc : Mcc) (d1 d2 : Digit) (t : Tac) :
    (epdgTaiFqdn.labels ⟨⟨mcc, .two d1 d2⟩, false, t⟩)[5]? =
      some ("mnc".toList ++ ['0', d1.toChar, d2.toChar]) := rfl

/-- The TAC, together with the MCC and MNC, identifies the Tracking Area
Identity: two TAI based names are equal only for the same PLMN and TAC. -/
@[req "REQ-23003-19.4.2.9.3-004"]
theorem epdgTaiFqdn_identifies (p p' : PlmnId) (t t' : Tac) (hlen : p.mnc.length = p'.mnc.length)
    (h : epdgTaiFqdn.labels ⟨p, false, t⟩ = epdgTaiFqdn.labels ⟨p', false, t'⟩) :
    p = p' ∧ t = t' := by
  have e := Codec.labels_inj epdgTaiFqdn ⟨p, false, t⟩ ⟨p', false, t'⟩
    (show decide (p.mnc.length = 2) = decide (p'.mnc.length = 2) by rw [hlen]) h
  exact ⟨congrArg At.plmn e, congrArg (fun a => a.data.2) e⟩

/-- A TAC byte with fewer than 2 significant hex digits gets a `0` on the left. -/
@[req "REQ-23003-19.4.2.9.3-005"]
theorem epdgTaiFqdn_pads_tac (p : PlmnId) (t : Tac) :
    (t.lo.val < 16 → (epdgTaiFqdn.labels ⟨p, false, t⟩)[0]? =
        some ("tac-lb".toList ++ '0' :: hexFixed 1 t.lo.val)) ∧
      (t.hi.val < 16 → (epdgTaiFqdn.labels ⟨p, false, t⟩)[1]? =
        some ("tac-hb".toList ++ '0' :: hexFixed 1 t.hi.val)) := by
  constructor <;> intro h <;> rw [← hexFixed_succ_of_lt 1 _ (by simpa using h)] <;> rfl

/-- The emergency TAI and LAI based names are the non emergency ones with `sos`
before `epdg.epc`: `tac-lb<lb>.tac-hb<hb>.tac.sos.epdg.epc...` and
`lac<LAC>.sos.epdg.epc...`. -/
@[req "REQ-23003-19.4.2.9A.3-001" "REQ-23003-19.4.2.9A.3-002"]
theorem epdgTaiLaiFqdn_sos (p : PlmnId) (t : Tac) (l : Lac) :
    epdgTaiFqdn.labels ⟨p, true, t⟩ = ["tac-lb".toList ++ hexFixed 2 t.lo.val,
        "tac-hb".toList ++ hexFixed 2 t.hi.val, "tac".toList, "sos".toList, "epdg".toList,
        "epc".toList, "mnc".toList ++ p.mnc.toChars3, "mcc".toList ++ p.mcc.toChars,
        "pub".toList, "3gppnetwork".toList, "org".toList] ∧
      epdgLaiFqdn.labels ⟨p, true, l⟩ = ["lac".toList ++ hexFixed 4 l.val, "sos".toList,
        "epdg".toList, "epc".toList, "mnc".toList ++ p.mnc.toChars3,
        "mcc".toList ++ p.mcc.toChars, "pub".toList, "3gppnetwork".toList, "org".toList] :=
  ⟨rfl, rfl⟩

/-- Labels before the PLMN of the 5GS TAI based ePDG FQDN (3 octet TAC). -/
def epdgTai5gPre (x : Bool × Tac3) : List Label :=
  [hexLabel "tac-lb" 2 x.2.lo.val, hexLabel "tac-mb" 2 x.2.mid.val,
   hexLabel "tac-hb" 2 x.2.hi.val, L "5gstac"] ++ (sosLabels x.1 ++ [L "epdg", L "epc"])

def epdgTai5gParsePre : List Label → Option ((Bool × Tac3) × List Label)
  | lb :: mb :: hb :: a :: r => do
    let lo ← parseHexLabelFin? "tac-lb" 2 256 lb
    let mid ← parseHexLabelFin? "tac-mb" 2 256 mb
    let hi ← parseHexLabelFin? "tac-hb" 2 256 hb
    if isLit "5gstac" a then
      let (b, r') ← epdgTailParse r
      some ((b, Tac3.ofBytes hi mid lo), r')
    else none
  | _ => none

theorem epdgTai5gParsePre_pre (x : Bool × Tac3) (r : List Label) :
    epdgTai5gParsePre (epdgTai5gPre x ++ r) = some (x, r) := by
  have h256 : (256 : Nat) ≤ 16 ^ 2 := by decide
  have := epdgTailParse_tail x.1 r
  simp only [List.append_assoc, List.cons_append, List.nil_append] at this
  simp [epdgTai5gPre, epdgTai5gParsePre, parseHexLabelFin?_hexLabel _ _ _ h256, isLit_L,
    Tac3.ofBytes_hi_mid_lo, this]

/-- The '5GS Tracking Area Identity based ePDG FQDN' using a 3 octet TAC
(clause 19.4.2.9.3) and its emergency variant (clause 19.4.2.9A.3):
`tac-lb<lb>.tac-mb<mb>.tac-hb<hb>.5gstac.[sos.]epdg.epc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
def epdgTai5gFqdn : Codec (At (Bool × Tac3)) :=
  plmnCodec epdgTai5gPre epdgTai5gParsePre epdgTai5gParsePre_pre
    (by intro x
        refine (DF_append _ _).2 ⟨?_, DF_epdgTail _⟩
        simp only [DF_cons, DF_nil, and_true]
        exact ⟨hexLabel_dotFree _ (by decide) _ _, hexLabel_dotFree _ (by decide) _ _,
          hexLabel_dotFree _ (by decide) _ _, by decide⟩) spub DF_spub

/-- `tac-lb<lb>.tac-mb<mb>.tac-hb<hb>.5gstac.epdg.epc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.9.3-008"]
theorem epdgTai5gFqdn_form (p : PlmnId) (t : Tac3) :
    epdgTai5gFqdn.labels ⟨p, false, t⟩ = ["tac-lb".toList ++ hexFixed 2 t.lo.val,
      "tac-mb".toList ++ hexFixed 2 t.mid.val, "tac-hb".toList ++ hexFixed 2 t.hi.val,
      "5gstac".toList, "epdg".toList, "epc".toList, "mnc".toList ++ p.mnc.toChars3,
      "mcc".toList ++ p.mcc.toChars, "pub".toList, "3gppnetwork".toList, "org".toList] := rfl

/-- The 5GS TAC, together with the MCC and MNC, identifies the 5GS Tracking Area
Identity: two such names are equal only for the same PLMN and TAC. -/
@[req "REQ-23003-19.4.2.9.3-011"]
theorem epdgTai5gFqdn_identifies (p p' : PlmnId) (t t' : Tac3)
    (hlen : p.mnc.length = p'.mnc.length)
    (h : epdgTai5gFqdn.labels ⟨p, false, t⟩ = epdgTai5gFqdn.labels ⟨p', false, t'⟩) :
    p = p' ∧ t = t' := by
  have e := Codec.labels_inj epdgTai5gFqdn ⟨p, false, t⟩ ⟨p', false, t'⟩
    (show decide (p.mnc.length = 2) = decide (p'.mnc.length = 2) by rw [hlen]) h
  exact ⟨congrArg At.plmn e, congrArg (fun a => a.data.2) e⟩

/-- A 5GS TAC byte with fewer than 2 significant hex digits gets a `0` on the left. -/
@[req "REQ-23003-19.4.2.9.3-012"]
theorem epdgTai5gFqdn_pads_tac (p : PlmnId) (t : Tac3) :
    (t.lo.val < 16 → (epdgTai5gFqdn.labels ⟨p, false, t⟩)[0]? =
        some ("tac-lb".toList ++ '0' :: hexFixed 1 t.lo.val)) ∧
      (t.mid.val < 16 → (epdgTai5gFqdn.labels ⟨p, false, t⟩)[1]? =
        some ("tac-mb".toList ++ '0' :: hexFixed 1 t.mid.val)) ∧
      (t.hi.val < 16 → (epdgTai5gFqdn.labels ⟨p, false, t⟩)[2]? =
        some ("tac-hb".toList ++ '0' :: hexFixed 1 t.hi.val)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rw [← hexFixed_succ_of_lt 1 _ (by simpa using h)] <;> rfl

/-- The MNC and MCC of the 5GS name identify the PLMN of the ePDG, both on 3 digits. -/
@[req "REQ-23003-19.4.2.9.3-009"]
theorem epdgTai5gFqdn_digits (p : PlmnId) (t : Tac3) :
    ((epdgTai5gFqdn.labels ⟨p, false, t⟩).drop 6).take 2 =
        ["mnc".toList ++ p.mnc.toChars3, "mcc".toList ++ p.mcc.toChars] ∧
      p.mnc.toChars3.length = 3 ∧ p.mcc.toChars.length = 3 := by
  obtain ⟨mcc, mnc⟩ := p
  cases mnc <;> exact ⟨rfl, rfl, rfl⟩

/-- A two digit MNC gets one `0` on the left in the 5GS TAI based ePDG FQDN. -/
@[req "REQ-23003-19.4.2.9.3-010"]
theorem epdgTai5gFqdn_pads_mnc (mcc : Mcc) (d1 d2 : Digit) (t : Tac3) :
    (epdgTai5gFqdn.labels ⟨⟨mcc, .two d1 d2⟩, false, t⟩)[6]? =
      some ("mnc".toList ++ ['0', d1.toChar, d2.toChar]) := rfl

/-- The emergency 5GS name is the non emergency one with `sos` before `epdg.epc`:
`tac-lb<lb>.tac-mb<mb>.tac-hb<hb>.5gstac.sos.epdg.epc...`. -/
@[req "REQ-23003-19.4.2.9A.3-003" "REQ-23003-19.4.2.9A.3-004"]
theorem epdgTai5gFqdn_sos (p : PlmnId) (t : Tac3) :
    epdgTai5gFqdn.labels ⟨p, true, t⟩ = ["tac-lb".toList ++ hexFixed 2 t.lo.val,
      "tac-mb".toList ++ hexFixed 2 t.mid.val, "tac-hb".toList ++ hexFixed 2 t.hi.val,
      "5gstac".toList, "sos".toList, "epdg".toList, "epc".toList,
      "mnc".toList ++ p.mnc.toChars3, "mcc".toList ++ p.mcc.toChars,
      "pub".toList, "3gppnetwork".toList, "org".toList] := rfl

/-! ## 19.4.2.9.4 and 19.4.2.9A.4 Visited Country FQDN -/

/-- `mcc<MCC>` of a bare MCC. -/
def mccLabel' (m : Mcc) : Label := "mcc".toList ++ m.toChars

/-- Reads `mcc<MCC>`. -/
def parseMccLabel (l : Label) : Option Mcc :=
  match stripPrefix? "mcc".toList l with
  | some r => Mcc.parse? r
  | none => none

theorem parseMccLabel_mccLabel' (m : Mcc) : parseMccLabel (mccLabel' m) = some m := by
  unfold parseMccLabel mccLabel'
  rw [stripPrefix?_append]
  exact Mcc.parse?_toChars m

theorem mccLabel'_dotFree (m : Mcc) : DotFree (mccLabel' m) :=
  dotFree_append (by decide) (digitsToChars_dotFree _)

/-- Labels `[sos.]epdg.epc.mcc<MCC>.visited-country.pub.3gppnetwork.org`. -/
def visitedLabels (x : Bool × Mcc) : List Label :=
  sosLabels x.1 ++ [L "epdg", L "epc", mccLabel' x.2, L "visited-country"] ++ spub

def visitedParse (_two : Bool) (ls : List Label) : Option (Bool × Mcc) :=
  match optSos ls with
  | (b, e :: p :: m :: v :: rest) =>
    if isLit "epdg" e && isLit "epc" p && isLit "visited-country" v && decide (rest = spub) then
      (parseMccLabel m).map (fun mcc => (b, mcc))
    else none
  | _ => none

/-- The Visited Country FQDN (clause 19.4.2.9.4) and its emergency variant
(clause 19.4.2.9A.4): `[sos.]epdg.epc.mcc<MCC>.visited-country.pub.3gppnetwork.org`. -/
def visitedCountryFqdn : Codec (Bool × Mcc) where
  labels := visitedLabels
  twoDigit _ := false
  parseL := visitedParse
  roundtrip x := by
    obtain ⟨b, m⟩ := x
    have := optSos_epdg b (L "epc" :: mccLabel' m :: L "visited-country" :: spub)
    simp only [visitedLabels, visitedParse, List.append_assoc, List.cons_append,
      List.nil_append] at this ⊢
    simp [this, isLit_L, parseMccLabel_mccLabel']
  wf x := DF_wf _ (by simp [visitedLabels]) (by
    simp only [visitedLabels, DF_append, DF_sosLabels, DF_spub, DF_cons, DF_nil, and_true, true_and]
    exact ⟨by decide, by decide, mccLabel'_dotFree _, by decide⟩)

/-- The Visited Country FQDN as constructed by clause 19.4.2.9.4:
`epdg.epc.mcc<MCC>.visited-country.pub.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.9.1-005" "REQ-23003-19.4.2.9.4-001" "REQ-23003-19.4.2.9.4-007"]
theorem visitedCountryFqdn_form (m : Mcc) :
    visitedCountryFqdn.labels (false, m) = ["epdg".toList, "epc".toList,
      "mcc".toList ++ m.toChars, "visited-country".toList, "pub".toList,
      "3gppnetwork".toList, "org".toList] := rfl

/-- The first two labels are `epdg.epc`, the fourth is `visited-country` and the
last three are `pub.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.9.4-003" "REQ-23003-19.4.2.9.4-004" "REQ-23003-19.4.2.9.4-006"]
theorem visitedCountryFqdn_fixed_labels (m : Mcc) :
    (visitedCountryFqdn.labels (false, m)).take 2 = ["epdg".toList, "epc".toList] ∧
      (visitedCountryFqdn.labels (false, m))[3]? = some "visited-country".toList ∧
      (visitedCountryFqdn.labels (false, m)).drop 4 =
        ["pub".toList, "3gppnetwork".toList, "org".toList] := ⟨rfl, rfl, rfl⟩

/-- The third label holds the MCC of the visited country and identifies it: two
names are equal only for the same MCC. -/
@[req "REQ-23003-19.4.2.9.4-002" "REQ-23003-19.4.2.9.4-005"]
theorem visitedCountryFqdn_identifies (m m' : Mcc) :
    (visitedCountryFqdn.labels (false, m))[2]? = some ("mcc".toList ++ m.toChars) ∧
      (visitedCountryFqdn.labels (false, m) = visitedCountryFqdn.labels (false, m') → m = m') :=
  ⟨rfl, fun h => congrArg Prod.snd
    (Codec.labels_inj visitedCountryFqdn (false, m) (false, m') rfl h)⟩

/-- The MCC is written on 3 digits. -/
@[req "REQ-23003-19.4.2.9.4-008" "REQ-23003-19.4.2.9.4-009"]
theorem visitedCountryFqdn_mcc_digits (m : Mcc) :
    (visitedCountryFqdn.labels (false, m))[2]? = some ("mcc".toList ++ m.toChars) ∧
      m.toChars.length = 3 := ⟨rfl, rfl⟩

/-- The Visited Country Emergency FQDN is the Visited Country FQDN with `sos`
before `epdg.epc`: `sos.epdg.epc.mcc<MCC>.visited-country.pub.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.9A.4-001" "REQ-23003-19.4.2.9A.4-002" "REQ-23003-19.4.2.9A.1-005"]
theorem visitedCountryFqdn_sos (m : Mcc) :
    visitedCountryFqdn.labels (true, m) = "sos".toList :: visitedCountryFqdn.labels (false, m) ∧
      visitedCountryFqdn.labels (true, m) = ["sos".toList, "epdg".toList, "epc".toList,
        "mcc".toList ++ m.toChars, "visited-country".toList, "pub".toList,
        "3gppnetwork".toList, "org".toList] := ⟨rfl, rfl⟩

/-! ## 19.4.2.9A.6 Country based Emergency Numbers FQDN -/

def enLabels (m : Mcc) : List Label :=
  [L "sos", L "en", L "epc", mccLabel' m, L "visited-country"] ++ spub

def enParse (_two : Bool) : List Label → Option Mcc
  | s :: e :: p :: m :: v :: rest =>
    if isLit "sos" s && isLit "en" e && isLit "epc" p && isLit "visited-country" v &&
        decide (rest = spub) then
      parseMccLabel m
    else none
  | _ => none

/-- The Country based Emergency Numbers FQDN:
`sos.en.epc.mcc<MCC>.visited-country.pub.3gppnetwork.org`. -/
def countryEmergencyFqdn : Codec Mcc where
  labels := enLabels
  twoDigit _ := false
  parseL := enParse
  roundtrip m := by
    simp [enLabels, enParse, isLit_L, parseMccLabel_mccLabel']
  wf m := DF_wf _ (by simp [enLabels]) (by
    simp only [enLabels, DF_append, DF_spub, DF_cons, DF_nil, and_true]
    exact ⟨by decide, by decide, by decide, mccLabel'_dotFree _, by decide⟩)

/-- The name of the Visited Country Emergency FQDN with the label `epdg` replaced
by `en`: `sos.en.epc.mcc<MCC>.visited-country.pub.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.9A.6-001" "REQ-23003-19.4.2.9A.6-002"]
theorem countryEmergencyFqdn_form (m : Mcc) :
    countryEmergencyFqdn.labels m =
        (visitedCountryFqdn.labels (true, m)).set 1 "en".toList ∧
      countryEmergencyFqdn.labels m = ["sos".toList, "en".toList, "epc".toList,
        "mcc".toList ++ m.toChars, "visited-country".toList, "pub".toList,
        "3gppnetwork".toList, "org".toList] := ⟨rfl, rfl⟩

/-! ## 19.4.2.9A.7 Emergency number replacement fields -/

/-- A DNS label has no dot. -/
theorem isDnsLabel_dotFree {l : Label} (h : isDnsLabel l = true) : DotFree l := by
  intro c hc hdot
  subst hdot
  unfold isDnsLabel at h
  cases hh : l.head? <;> cases hl : l.getLast? <;> simp [hh, hl] at h
  have := h.1.1.2 '.' hc
  simp at this

/-- `emergency-type = "sos" *("." sub-label)` and `emergency-number = 1*DIGIT`
(Table 19.4.2.9A.7-1). The `sos` label is implicit. -/
structure EmergencyNumberReplacement where
  subTypes : List {l : Label // isDnsLabel l = true}
  number : DigitString 1 63
  mcc : Mcc
  deriving DecidableEq

namespace EmergencyNumberReplacement

/-- Labels `sos.<sub-labels>.<number>.sos.en.epc.mcc<MCC>.visited-country.pub.3gppnetwork.org`. -/
def labels (x : EmergencyNumberReplacement) : List Label :=
  L "sos" :: (x.subTypes.map Subtype.val ++ [x.number.toChars]) ++
    ([L "sos", L "en", L "epc", mccLabel' x.mcc, L "visited-country"] ++ spub)

def parseSubs (ls : List Label) : Option (List {l : Label // isDnsLabel l = true}) :=
  ls.mapM (fun l => if h : isDnsLabel l = true then some ⟨l, h⟩ else none)

theorem parseSubs_map (xs : List {l : Label // isDnsLabel l = true}) :
    parseSubs (xs.map Subtype.val) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [parseSubs, List.mapM_cons, x.property] at ih ⊢; simp [ih]

theorem parseSubs_unattach (xs : List {l : Label // isDnsLabel l = true}) :
    parseSubs xs.unattach = some xs := by
  exact parseSubs_map xs

def parseL (ls : List Label) : Option EmergencyNumberReplacement :=
  match ls.reverse with
  | org :: gpp :: pub :: vc :: m :: epc :: en :: sos2 :: num :: rest =>
    if isLit "sos" sos2 && isLit "en" en && isLit "epc" epc && isLit "visited-country" vc &&
        decide ([pub, gpp, org] = spub) then
      match rest.reverse, parseMccLabel m, DigitString.parse? 1 63 num with
      | s0 :: subs, some mcc, some n =>
        if isLit "sos" s0 then
          match parseSubs subs with
          | some st => some ⟨st, n, mcc⟩
          | none => none
        else none
      | _, _, _ => none
    else none
  | _ => none

theorem parseL_labels (x : EmergencyNumberReplacement) : parseL x.labels = some x := by
  obtain ⟨st, n, mcc⟩ := x
  simp [labels, parseL, spub, isLit_L, parseMccLabel_mccLabel',
    DigitString.parse?_toChars, parseSubs_unattach, List.reverse_append]

end EmergencyNumberReplacement

/-- The Emergency Number replacement field of the NAPTR records of the Country
based Emergency Numbers FQDN (clause 19.4.2.9A.7):
`<emergency-type>.<emergency-number>.sos.en.epc.mcc<MCC>.visited-country.pub.3gppnetwork.org`.
The number is one label (at least one digit) and the type has at least one
label (`sos` and optional sub-labels). -/
def emergencyNumberFqdn : Codec EmergencyNumberReplacement where
  labels := EmergencyNumberReplacement.labels
  twoDigit _ := false
  parseL _ := EmergencyNumberReplacement.parseL
  roundtrip := EmergencyNumberReplacement.parseL_labels
  wf x := DF_wf _ (by simp [EmergencyNumberReplacement.labels]) (by
    obtain ⟨st, n, mcc⟩ := x
    simp only [EmergencyNumberReplacement.labels, DF_append, DF_cons, DF_spub, DF_nil, and_true]
    refine ⟨⟨by decide, ?_, digitsToChars_dotFree _⟩, by decide, by decide, by decide,
      mccLabel'_dotFree _, by decide⟩
    intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨v, _, rfl⟩ := hl
    exact isDnsLabel_dotFree v.property)

/-- The replacement field is `sos.<sub-labels>.<number>` followed by
`sos.en.epc.mcc<MCC>.visited-country.pub.3gppnetwork.org`: it holds both an
emergency type and an emergency number. -/
@[req "REQ-23003-19.4.2.9A.7-002"]
theorem emergencyNumberFqdn_form (x : EmergencyNumberReplacement) :
    emergencyNumberFqdn.labels x =
      ("sos".toList :: x.subTypes.map Subtype.val) ++ [x.number.toChars] ++
        ["sos".toList, "en".toList, "epc".toList, "mcc".toList ++ x.mcc.toChars,
          "visited-country".toList, "pub".toList, "3gppnetwork".toList, "org".toList] := by
  show EmergencyNumberReplacement.labels x = _
  simp only [EmergencyNumberReplacement.labels, List.cons_append, List.append_assoc]
  rfl

/-- The number is one or more decimal digits and each sub-label of the type is a
DNS label (letters, digits and inner hyphens). -/
@[req "REQ-23003-19.4.2.9A.7-003"]
theorem emergencyNumber_syntax (x : EmergencyNumberReplacement) :
    x.number.toChars ≠ [] ∧ (∀ c ∈ x.number.toChars, c.isDigit = true) ∧
      ∀ s ∈ x.subTypes, isDnsLabel s.val = true := by
  have digit : ∀ d : Digit, d.toChar.isDigit = true := by decide
  refine ⟨?_, ?_, fun s _ => s.property⟩
  · have h := x.number.property.1
    intro e
    have : x.number.val.length = 0 := by
      simpa [DigitString.toChars, digitsToChars] using congrArg List.length e
    omega
  · intro c hc
    simp only [DigitString.toChars, digitsToChars, List.mem_map] at hc
    obtain ⟨d, _, rfl⟩ := hc
    exact digit d

/-- The emergency number fills exactly one label, the one after the type. -/
@[req "REQ-23003-19.4.2.9A.7-004"]
theorem emergencyNumber_single_label (x : EmergencyNumberReplacement) :
    (emergencyNumberFqdn.labels x)[x.subTypes.length + 1]? = some x.number.toChars ∧
      '.' ∉ x.number.toChars := by
  refine ⟨?_, fun h => digitsToChars_dotFree _ _ h rfl⟩
  rw [emergencyNumberFqdn_form]
  simp

/-- The emergency type, ahead of the number, has at least one label. -/
@[req "REQ-23003-19.4.2.9A.7-005"]
theorem emergencyType_nonEmpty (x : EmergencyNumberReplacement) :
    (emergencyNumberFqdn.labels x).take (x.subTypes.length + 1) =
        "sos".toList :: x.subTypes.map Subtype.val ∧
      1 ≤ ((emergencyNumberFqdn.labels x).take (x.subTypes.length + 1)).length := by
  have e : (emergencyNumberFqdn.labels x).take (x.subTypes.length + 1) =
      "sos".toList :: x.subTypes.map Subtype.val := by
    rw [emergencyNumberFqdn_form, List.append_assoc, List.take_left' (by simp)]
  exact ⟨e, by rw [e]; simp⟩

/-! ## 19.4.2.9.5 and 19.4.2.9A.5 Replacement field of the regulatory-requirement NAPTR records -/

/-- The NAPTR records associated to a Visited Country FQDN list, as replacement
fields, the PLMNs of the visited country that may be used for ePDG selection:
each replacement field is an Operator Identifier based ePDG FQDN (emergency
variant when `sos`). The PLMN may have a different MCC than the one of the
Visited Country FQDN (countries with several MCCs). -/
@[req "REQ-23003-19.4.2.9.5-002" "REQ-23003-19.4.2.9.5-003"
  "REQ-23003-19.4.2.9A.5-002" "REQ-23003-19.4.2.9A.1-006" "REQ-23003-19.4.2.9.1-006"]
def NaptrReplacementsOk (sos : Bool) (plmns : List PlmnId) (replacements : List (List Label)) :
    Prop :=
  ∀ r ∈ replacements, ∃ p ∈ plmns, r = epdgOiFqdn.labels ⟨p, sos⟩

/-- If the visited country mandates the selection of an ePDG in the country
(`mandates`), the NAPTR records of the Visited Country FQDN are provisioned with
replacement fields identifying the PLMNs usable for ePDG selection (all of them,
and at least one). -/
@[req "REQ-23003-19.4.2.9.5-001" "REQ-23003-19.4.2.9A.5-001"]
def NaptrProvisioned (mandates sos : Bool) (plmns : List PlmnId)
    (replacements : List (List Label)) : Prop :=
  mandates = true → replacements ≠ [] ∧ NaptrReplacementsOk sos plmns replacements ∧
    ∀ p ∈ plmns, epdgOiFqdn.labels ⟨p, sos⟩ ∈ replacements

/-- Builds the replacement fields of the NAPTR records for a set of PLMNs. -/
def naptrReplacements (sos : Bool) (plmns : List PlmnId) : List (List Label) :=
  plmns.map (fun p => epdgOiFqdn.labels ⟨p, sos⟩)

theorem naptrReplacements_ok (sos : Bool) (plmns : List PlmnId) :
    NaptrReplacementsOk sos plmns (naptrReplacements sos plmns) := by
  intro r hr
  simp only [naptrReplacements, List.mem_map] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  exact ⟨p, hp, rfl⟩

theorem naptrReplacements_provisioned (sos : Bool) (plmns : List PlmnId) (h : plmns ≠ []) :
    NaptrProvisioned true sos plmns (naptrReplacements sos plmns) := by
  intro _
  refine ⟨by simp [naptrReplacements, h], naptrReplacements_ok _ _, fun p hp => ?_⟩
  exact List.mem_map.2 ⟨p, hp, rfl⟩

/-- A replacement field may carry an MCC different from the MCC of the Visited
Country FQDN. -/
theorem naptr_other_mcc_allowed :
    ∃ (v : Mcc) (p : PlmnId), p.mcc ≠ v ∧
      NaptrReplacementsOk false [p] (naptrReplacements false [p]) :=
  ⟨⟨3, 4, 5⟩, ⟨⟨3, 4, 6⟩, .two 1 2⟩, by decide, naptrReplacements_ok _ _⟩

/-! ## 19.4.2.9.1 and 19.4.2.9A.1: the ePDG FQDN formats -/

/-- The formats an ePDG FQDN may take (non-emergency, clause 19.4.2.9.1, and
emergency, clause 19.4.2.9A.1, selected by the `sos` flag inside each payload),
including a name configured in the UE by the HPLMN, which may have any format. -/
@[req "REQ-23003-19.4.2.9.1-002" "REQ-23003-19.4.2.9.1-003" "REQ-23003-19.4.2.9.1-004"
  "REQ-23003-19.4.2.9A.1-002" "REQ-23003-19.4.2.9A.1-003" "REQ-23003-19.4.2.9A.1-004"]
inductive EpdgFqdn where
  | operatorId (x : At Bool)
  | tai (x : At (Bool × Tac))
  | lai (x : At (Bool × Lac))
  | tai5g (x : At (Bool × Tac3))
  | configured (labels : List Label)

/-- The labels of an ePDG FQDN. -/
def EpdgFqdn.labels : EpdgFqdn → List Label
  | .operatorId x => epdgOiFqdn.labels x
  | .tai x => epdgTaiFqdn.labels x
  | .lai x => epdgLaiFqdn.labels x
  | .tai5g x => epdgTai5gFqdn.labels x
  | .configured l => l

/-- The formats for a service: a constructed ePDG FQDN for non-emergency bearer services
is one of the four formats without `sos`, one for emergency bearer services one of the four
with `sos`; a configured name may have any format. -/
@[req "REQ-23003-19.4.2.9.1-001" "REQ-23003-19.4.2.9A.1-001"]
def EpdgFqdn.ForService (emergency : Bool) : EpdgFqdn → Prop
  | .operatorId x => x.data = emergency
  | .tai x => x.data.1 = emergency
  | .lai x => x.data.1 = emergency
  | .tai5g x => x.data.1 = emergency
  | .configured _ => True

/-- The emergency variants differ from the non-emergency ones exactly by the
`sos` label inserted before `epdg.epc`. -/
theorem epdgOi_sos_labels (p : PlmnId) :
    epdgOiFqdn.labels ⟨p, true⟩ = L "sos" :: epdgOiFqdn.labels ⟨p, false⟩ := by
  simp [epdgOiFqdn, plmnCodec, sosLabels]

theorem epdgTai_sos_labels (p : PlmnId) (t : Tac) :
    epdgTaiFqdn.labels ⟨p, true, t⟩ =
      (epdgTaiFqdn.labels ⟨p, false, t⟩).take 3 ++ L "sos" :: (epdgTaiFqdn.labels ⟨p, false, t⟩).drop 3 := by
  simp [epdgTaiFqdn, plmnCodec, epdgTaiPre, sosLabels]

/-! ## 19.4.2.10 Global eNodeB-ID FQDN -/

/-- eNodeB-ID: 20 bits for a macro eNodeB, 28 bits for a home eNodeB; both are
carried as a number below `2 ^ 28`. -/
abbrev EnbId := Fin (2 ^ 28)

theorem ofDigitsBE_zero_cons (ds : List HexDigit) :
    ofDigitsBE 16 ((0 : Fin 16) :: ds) = ofDigitsBE 16 ds := by
  simp [ofDigitsBE, List.foldl_cons]

theorem ofDigitsBE_replicate_zero (k : Nat) (ds : List HexDigit) :
    ofDigitsBE 16 (List.replicate k (0 : Fin 16) ++ ds) = ofDigitsBE 16 ds := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, ofDigitsBE_zero_cons, ih]

theorem ofDigitsBE_dropWhile (ds : List HexDigit) :
    ofDigitsBE 16 (ds.dropWhile (fun d => decide (d = 0))) = ofDigitsBE 16 ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases h : d = 0
    · subst h; rw [List.dropWhile_cons_of_pos (by simp), ih, ofDigitsBE_zero_cons]
    · rw [List.dropWhile_cons_of_neg (by simpa using h)]

/-- The significant hexadecimal digits of `n < 2 ^ 28`, zero-padded on the left
to at least 4 digits (clause 19.4.2.10). -/
def hexSig (n : Nat) : List HexDigit :=
  let ds := (toFixed 16 7 n).dropWhile (fun d => decide (d = 0))
  List.replicate (4 - ds.length) 0 ++ ds

theorem length_dropWhile_le' {α : Type} (p : α → Bool) (l : List α) : (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true
    · rw [List.dropWhile_cons_of_pos h]; simp; omega
    · rw [List.dropWhile_cons_of_neg (by simpa using h)]; exact Nat.le_refl _

theorem hexSig_length (n : Nat) : 4 ≤ (hexSig n).length ∧ (hexSig n).length ≤ 7 := by
  have h := length_dropWhile_le' (fun d => decide (d = (0 : Fin 16))) (toFixed 16 7 n)
  simp only [toFixed_length] at h
  simp only [hexSig, List.length_append, List.length_replicate]
  omega

theorem ofDigitsBE_hexSig (n : Nat) (hn : n < 2 ^ 28) : ofDigitsBE 16 (hexSig n) = n := by
  simp only [hexSig, ofDigitsBE_replicate_zero, ofDigitsBE_dropWhile, ofDigitsBE_toFixed]
  exact Nat.mod_eq_of_lt (by simpa using hn)

/-- Label `enb<eNodeB-ID>` with the ID printed on at least 4 significant hexadecimal digits. -/
def enbLabel (x : EnbId) : Label := "enb".toList ++ hexToChars (hexSig x.val)

/-- Reads `enb<eNodeB-ID>` (4 to 7 hexadecimal digits). -/
def parseEnbLabel? (l : Label) : Option EnbId :=
  match stripPrefix? "enb".toList l with
  | some r =>
    match parseHex r with
    | some ds =>
      if h : 4 ≤ ds.length ∧ ds.length ≤ 7 then
        some ⟨ofDigitsBE 16 ds, by
          have := ofDigitsBE_lt 16 ds
          have h7 : 16 ^ ds.length ≤ 16 ^ 7 := Nat.pow_le_pow_right (by omega) h.2
          have : (16:Nat) ^ 7 = 2 ^ 28 := by decide
          omega⟩
      else none
    | none => none
  | none => none

theorem parseEnbLabel?_enbLabel (x : EnbId) : parseEnbLabel? (enbLabel x) = some x := by
  have h := hexSig_length x.val
  have hv := ofDigitsBE_hexSig x.val x.isLt
  unfold parseEnbLabel? enbLabel
  rw [stripPrefix?_append]
  simp only
  rw [parseHex_hexToChars]
  simp only
  simp only [h, and_self, ↓reduceDIte]
  exact congrArg some (Fin.ext hv)

theorem hexToChars_dotFree (ds : List HexDigit) : DotFree (hexToChars ds) := by
  intro c hc
  simp only [hexToChars, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  have hd : ∀ d : HexDigit, d.toChar ≠ '.' := by decide
  exact hd d

def enbPre (x : EnbId) : List Label := [enbLabel x, L "enb", L "epc"]

def enbParsePre : List Label → Option (EnbId × List Label)
  | l :: a :: b :: r => do
    let x ← parseEnbLabel? l
    if isLit "enb" a && isLit "epc" b then some (x, r) else none
  | _ => none

theorem enbParsePre_enbPre (x : EnbId) (r : List Label) :
    enbParsePre (enbPre x ++ r) = some (x, r) := by
  have := parseEnbLabel?_enbLabel x
  simp only [enbPre, enbParsePre, List.cons_append, List.nil_append, this]
  simp [isLit_L]

/-- Global eNodeB-ID FQDN `enb<eNodeB-ID>.enb.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`
where the eNodeB-ID is printed with at least 4 hexadecimal digits. -/
def enbFqdn : Codec (At EnbId) :=
  plmnCodec enbPre enbParsePre enbParsePre_enbPre
    (by intro x; simp only [enbPre, DF_cons, DF_nil, and_true]
        exact ⟨dotFree_append (by decide) (hexToChars_dotFree _), by decide, by decide⟩)
    s3gpp DF_s3gpp

/-- The eNodeB name is the Home Network Realm with `enb` added at the beginning,
behind the eNodeB-ID label. -/
@[req "REQ-23003-19.4.2.10-001"]
theorem enbFqdn_subdomain (p : PlmnId) (e : EnbId) :
    (enbFqdn.labels ⟨p, e⟩).drop 1 = "enb".toList :: homeRealm.labels p := rfl

/-- `enb<eNodeB-ID>.enb.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.10-002"]
theorem enbFqdn_form (p : PlmnId) (e : EnbId) :
    enbFqdn.labels ⟨p, e⟩ = ["enb".toList ++ hexToChars (hexSig e.val), "enb".toList,
      "epc".toList, "mnc".toList ++ p.mnc.toChars3, "mcc".toList ++ p.mcc.toChars,
      "3gppnetwork".toList, "org".toList] := rfl

/-- The eNodeB-ID label is a full hexadecimal representation: its digits have the
value of the identifier. -/
@[req "REQ-23003-19.4.2.10-003"]
theorem enbFqdn_full_hex (p : PlmnId) (e : EnbId) :
    (enbFqdn.labels ⟨p, e⟩)[0]? = some ("enb".toList ++ hexToChars (hexSig e.val)) ∧
      ofDigitsBE 16 (hexSig e.val) = e.val := ⟨rfl, ofDigitsBE_hexSig _ e.isLt⟩

/-- With fewer than 4 significant digits, `0` digits are inserted on the left of
the eNodeB-ID up to 4 digits. -/
@[req "REQ-23003-19.4.2.10-004"]
theorem enbId_padding (e : EnbId)
    (h : ((toFixed 16 7 e.val).dropWhile (fun d => decide (d = 0))).length < 4) :
    hexSig e.val =
        List.replicate (4 - ((toFixed 16 7 e.val).dropWhile (fun d => decide (d = 0))).length) 0 ++
          (toFixed 16 7 e.val).dropWhile (fun d => decide (d = 0)) ∧
      (hexSig e.val).length = 4 := by
  refine ⟨rfl, ?_⟩
  simp only [hexSig, List.length_append, List.length_replicate]
  omega

/-! ## 19.4.2.11 Local Home Network-ID FQDN and 19.4.2.13 PGW Set FQDN -/

/-- A name of an operator-chosen label: `pre` followed by the name forms a valid DNS
label (clause 19.4.2.1); the name is not empty. -/
def PrefixedName (pre : String) : Type :=
  {n : Label // n ≠ [] ∧ isDnsLabel (pre.toList ++ n) = true}

instance (pre : String) : DecidableEq (PrefixedName pre) :=
  inferInstanceAs (DecidableEq (Subtype _))

/-- Codec of `<pre><name>.<a>.<b>.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def prefixedCodec (pre a b : String) (_hpre : pre.toList.all (· != '.') = true)
    (ha : a.toList.all (· != '.') = true) (hb : b.toList.all (· != '.') = true) :
    Codec (At (PrefixedName pre)) :=
  plmnCodec (fun n => [pre.toList ++ n.val, L a, L b])
    (fun ls => match ls with
      | l :: x :: y :: r =>
        match stripPrefix? pre.toList l with
        | some n =>
          if h : n ≠ [] ∧ isDnsLabel (pre.toList ++ n) = true then
            if isLit a x && isLit b y then some (⟨n, h⟩, r) else none
          else none
        | none => none
      | _ => none)
    (by intro n r; simp [stripPrefix?_append, n.property, isLit_L]; rfl)
    (by intro n
        have h1 : DotFree (pre.toList ++ n.val) := isDnsLabel_dotFree n.property.2
        simp only [DF_cons, DF_nil, and_true]
        refine ⟨h1, ?_, ?_⟩
        · intro c hc; have := List.all_eq_true.1 ha c (by simpa [L] using hc); simpa [L] using this
        · intro c hc; have := List.all_eq_true.1 hb c (by simpa [L] using hc); simpa [L] using this)
    s3gpp DF_s3gpp

/-- The Local Home Network-ID FQDN `lhn<LHN name>.lhn.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`
(the MNC and MCC are those of the visited network). The LHN name is an operator
choice whose labels follow clause 19.4.2.1. -/
def lhnFqdn : Codec (At (PrefixedName "lhn")) :=
  prefixedCodec "lhn" "lhn" "epc" (by decide) (by decide) (by decide)

/-- `lhn<LHN name>.lhn.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.11-002"]
theorem lhnFqdn_form (p : PlmnId) (n : PrefixedName "lhn") :
    lhnFqdn.labels ⟨p, n⟩ = ["lhn".toList ++ n.val, "lhn".toList, "epc".toList,
      "mnc".toList ++ p.mnc.toChars3, "mcc".toList ++ p.mcc.toChars,
      "3gppnetwork".toList, "org".toList] := rfl

/-- The label holding the LHN name follows the label rules of clause 19.4.2.1. -/
@[req "REQ-23003-19.4.2.11-003"]
theorem lhnFqdn_name_label (p : PlmnId) (n : PrefixedName "lhn") :
    (lhnFqdn.labels ⟨p, n⟩)[0]? = some ("lhn".toList ++ n.val) ∧
      isDnsLabel ("lhn".toList ++ n.val) = true := ⟨rfl, n.property.2⟩

/-- The two networks of a roaming UE. -/
structure RoamingPlmns where
  home : PlmnId
  visited : PlmnId

/-- The subdomain of the Local Home Network FQDN: the label `lhn` added to the beginning
of the Home Network Realm/Domain built from the MNC and MCC of the visited network. -/
@[req "REQ-23003-19.4.2.11-001"]
def lhnSubdomain (n : RoamingPlmns) : List Label := L "lhn" :: homeRealm.labels n.visited

/-- The PGW Set FQDN `set<Set Id>.pgwset.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`
(three-digit MNC). The Set Id consists of letters, digits and hyphens and ends
with a letter or a digit. -/
def pgwSetFqdn : Codec (At (PrefixedName "set")) :=
  prefixedCodec "set" "pgwset" "epc" (by decide) (by decide) (by decide)

/-- The PGW Set FQDN is built from the MCC, the MNC and the Set ID:
`set<Set Id>.pgwset.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-19.4.2.13-001" "REQ-23003-19.4.2.13-002"]
theorem pgwSetFqdn_form (p : PlmnId) (n : PrefixedName "set") :
    pgwSetFqdn.labels ⟨p, n⟩ = ["set".toList ++ n.val, "pgwset".toList, "epc".toList,
      "mnc".toList ++ p.mnc.toChars3, "mcc".toList ++ p.mcc.toChars,
      "3gppnetwork".toList, "org".toList] := rfl

/-- A two digit MNC gets one `0` on the left in the PGW Set FQDN. -/
@[req "REQ-23003-19.4.2.13-003"]
theorem pgwSetFqdn_pads_mnc (mcc : Mcc) (d1 d2 : Digit) (n : PrefixedName "set") :
    (pgwSetFqdn.labels ⟨⟨mcc, .two d1 d2⟩, n⟩)[3]? =
      some ("mnc".toList ++ ['0', d1.toChar, d2.toChar]) := rfl

/-- Two PGW Set IDs identify the same PGW Set when they differ only in case. -/
def PgwSetId.Equiv (a b : PrefixedName "set") : Prop :=
  a.val.map Char.toLower = b.val.map Char.toLower

/-- A Set ID holds letters, digits and hyphens only, ends with a letter or a digit,
and two Set IDs that differ only in case identify the same PGW Set. -/
@[req "REQ-23003-19.4.2.13-004"]
theorem pgwSetId_syntax (n : PrefixedName "set") :
    (∀ c ∈ n.val, c.isAlphanum = true ∨ c = '-') ∧
      (∃ z, n.val.getLast? = some z ∧ z.isAlphanum = true) ∧
      ∀ m : PrefixedName "set",
        PgwSetId.Equiv n m ↔ n.val.map Char.toLower = m.val.map Char.toLower := by
  have h := n.property.2
  have hz : ("set".toList ++ n.val).getLast? = some (n.val.getLast n.property.1) := by
    rw [List.getLast?_append, List.getLast?_eq_some_getLast n.property.1]
    rfl
  have ha : ("set".toList ++ n.val).head? = some 's' := rfl
  unfold isDnsLabel at h
  rw [ha, hz] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, hall⟩, _⟩, hlast⟩ := h
  refine ⟨fun c hc => ?_, ⟨_, List.getLast?_eq_some_getLast n.property.1, hlast⟩,
    fun _ => Iff.rfl⟩
  have := List.all_eq_true.1 hall c (List.mem_append_right _ hc)
  simpa using this

theorem PgwSetId.equiv_refl (a : PrefixedName "set") : PgwSetId.Equiv a a := rfl
theorem PgwSetId.equiv_symm {a b : PrefixedName "set"} (h : PgwSetId.Equiv a b) :
    PgwSetId.Equiv b a := h.symm
theorem PgwSetId.equiv_trans {a b c : PrefixedName "set"} (h : PgwSetId.Equiv a b)
    (h' : PgwSetId.Equiv b c) : PgwSetId.Equiv a c := h.trans h'

/-! ## 19.4.2.2.1 APN-FQDN -/

/-- An APN: APN Network Identifier (one or more labels), optional leading labels
of an APN-OI Replacement field (empty for the default APN-OI) and the
`mnc<MNC>.mcc<MCC>.gprs` tail (clause 9.1). -/
structure Apn where
  ni : List String
  oiPrefix : List String
  plmn : PlmnId

namespace Apn

/-- The labels of the APN, ending in `mnc<MNC>.mcc<MCC>.gprs`. -/
def labels (a : Apn) : List String :=
  a.ni ++ a.oiPrefix ++ [String.ofList (mncLabel a.plmn), String.ofList (mccLabel a.plmn), "gprs"]

/-- The APN-FQDN labels: `apn.epc` is inserted between the label `mnc<MNC>` and
its preceding label, and the final `gprs` is replaced by `3gppnetwork.org`. -/
def fqdnLabels (a : Apn) : List String :=
  a.ni ++ a.oiPrefix ++ ["apn", "epc", String.ofList (mncLabel a.plmn),
    String.ofList (mccLabel a.plmn), "3gppnetwork", "org"]

end Apn

/-- Derives the APN-FQDN labels from the labels of an APN (APN-NI followed by the
default APN-OI or by an APN-OI Replacement field ending in `mnc.mcc.gprs`). -/
@[req "REQ-23003-19.4.2.2.1-001" "REQ-23003-19.4.2.2.1-002"]
def apnToFqdn (ls : List String) : Option (List String) :=
  match ls.reverse with
  | "gprs" :: mcc :: mnc :: rest =>
    some (rest.reverse ++ ["apn", "epc", mnc, mcc, "3gppnetwork", "org"])
  | _ => none

/-- Recovers the APN labels from an APN-FQDN. -/
def fqdnToApn (ls : List String) : Option (List String) :=
  match ls.reverse with
  | "org" :: "3gppnetwork" :: mcc :: mnc :: "epc" :: "apn" :: rest =>
    some (rest.reverse ++ [mnc, mcc, "gprs"])
  | _ => none

theorem apnToFqdn_labels (a : Apn) : apnToFqdn a.labels = some a.fqdnLabels := by
  simp [apnToFqdn, Apn.labels, Apn.fqdnLabels]

theorem fqdnToApn_fqdnLabels (a : Apn) : fqdnToApn a.fqdnLabels = some a.labels := by
  simp [fqdnToApn, Apn.labels, Apn.fqdnLabels]

theorem fqdnToApn_apnToFqdn (ls f : List String) (h : apnToFqdn ls = some f) :
    fqdnToApn f = some ls := by
  unfold apnToFqdn at h
  split at h
  · rename_i mcc mnc rest hr
    cases h
    have hls : ls = rest.reverse ++ [mnc, mcc, "gprs"] := by
      have := congrArg List.reverse hr; simpa using this
    subst hls
    simp [fqdnToApn]
  · cases h

/-- The labels inserted by the APN-FQDN derivation are valid DNS labels, so a
valid APN yields a valid APN-FQDN. -/
theorem apnToFqdn_valid (ls f : List String) (h : apnToFqdn ls = some f)
    (hv : ∀ l ∈ ls, isDnsLabel l.toList = true) : ∀ l ∈ f, isDnsLabel l.toList = true := by
  unfold apnToFqdn at h
  split at h
  · rename_i mcc mnc rest hr
    cases h
    have hls : ls = rest.reverse ++ [mnc, mcc, "gprs"] := by
      have := congrArg List.reverse hr; simpa using this
    subst hls
    intro l hl
    simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with hl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hv l (by simp [hl])
    · decide
    · decide
    · exact hv _ (by simp)
    · exact hv _ (by simp)
    · decide
    · decide
  · cases h

/-- Example 1 of clause 19.4.2.2.1. -/
example : apnToFqdn ["internet", "mnc015", "mcc234", "gprs"] =
    some ["internet", "apn", "epc", "mnc015", "mcc234", "3gppnetwork", "org"] := by decide

/-- Example 2 of clause 19.4.2.2.1. -/
example : apnToFqdn ["internet", "province1", "mnc015", "mcc234", "gprs"] =
    some ["internet", "province1", "apn", "epc", "mnc015", "mcc234", "3gppnetwork", "org"] := by
  decide

/-! ## 19.2 Home Network Realm/Domain of an IMSI -/

/-- Step 1 to 3 of clause 19.2: split the first 5 or 6 digits of the IMSI into MCC and
MNC (the number of MNC digits is given by the caller, see the NOTE of the clause). -/
def imsiPlmn? (imsi : List Digit) (twoDigitMnc : Bool) : Option PlmnId :=
  match imsi with
  | a :: b :: c :: d :: e :: rest =>
    if twoDigitMnc then some ⟨⟨a, b, c⟩, .two d e⟩
    else match rest with
      | f :: _ => some ⟨⟨a, b, c⟩, .three d e f⟩
      | [] => none
  | _ => none

/-- The Home Network Realm/Domain of an IMSI. -/
@[req "REQ-23003-19.2-006"]
def imsiHomeRealm (imsi : List Digit) (twoDigitMnc : Bool) : Option (List Char) :=
  (imsiPlmn? imsi twoDigitMnc).map homeRealm.toChars

/-- The first 5 or 6 digits of the IMSI give the MCC and the MNC, a two digit
MNC with a zero at the beginning. -/
@[req "REQ-23003-19.2-007"]
theorem imsiPlmn?_steps (a b c d e f : Digit) (rest : List Digit) :
    (imsiPlmn? (a :: b :: c :: d :: e :: rest) true).map
        (fun p => (p.mcc.digits, p.mnc.padded)) = some ([a, b, c], [0, d, e]) ∧
      (imsiPlmn? (a :: b :: c :: d :: e :: f :: rest) false).map
        (fun p => (p.mcc.digits, p.mnc.padded)) = some ([a, b, c], [d, e, f]) := ⟨rfl, rfl⟩

/-- The realm of an IMSI is `mnc<MNC>.mcc<MCC>.3gppnetwork.org`, made of that
MCC and MNC, with the label `epc` added at the beginning. -/
@[req "REQ-23003-19.2-008" "REQ-23003-19.2-009"]
theorem imsiHomeRealm_form (imsi : List Digit) (twoDigitMnc : Bool) :
    imsiHomeRealm imsi twoDigitMnc = (imsiPlmn? imsi twoDigitMnc).map (fun p =>
      "epc".toList ++ '.' :: ("mnc".toList ++ p.mnc.toChars3 ++ ".mcc".toList ++
        p.mcc.toChars ++ ".3gppnetwork.org".toList)) := by
  unfold imsiHomeRealm
  congr 1
  funext p
  obtain ⟨mcc, mnc⟩ := p
  cases mnc <;> rfl

theorem imsiPlmn?_digits (p : PlmnId) (msin : List Digit) (hm : 1 ≤ msin.length) :
    imsiPlmn? (p.digits ++ msin) (decide (p.mnc.length = 2)) = some p := by
  obtain ⟨⟨a, b, c⟩, mnc⟩ := p
  cases mnc with
  | two d e => simp [imsiPlmn?, PlmnId.digits, Mcc.digits, Mnc.digits, Mnc.length]
  | three d e f => 
    cases msin with
    | nil => simp at hm
    | cons g gs => simp [imsiPlmn?, PlmnId.digits, Mcc.digits, Mnc.digits, Mnc.length]

/-! ## 19.2 and 19.4.2.1: every label of every FQDN is a valid DNS label -/

theorem isDnsLabel_append (pre x : List Char) (hp : isDnsLabel pre = true) (hx : x ≠ [])
    (hxa : ∀ c ∈ x, c.isAlphanum = true) (hlen : pre.length + x.length ≤ 63) :
    isDnsLabel (pre ++ x) = true := by
  unfold isDnsLabel at hp ⊢
  obtain ⟨a, ha⟩ : ∃ a, pre.head? = some a := by
    cases pre with
    | nil => simp at hp
    | cons a _ => exact ⟨a, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, x.getLast? = some z := by
    cases h : x.getLast? with
    | none => simp [List.getLast?_eq_none_iff] at h; exact absurd h hx
    | some z => exact ⟨z, rfl⟩
  have hpa : pre ≠ [] := by intro h; simp [h] at hp
  have hxz : z.isAlphanum = true := hxa z (List.mem_of_getLast? hz)
  simp only [ha] at hp
  cases hl : pre.getLast? <;> simp [hl] at hp
  simp only [List.head?_append, ha, Option.some_or, List.getLast?_append, hz]
  simp at hp ⊢
  exact ⟨⟨⟨hlen, hp.1.1.2, fun c hc => Or.inl (hxa c hc)⟩, hp.1.2⟩, hxz⟩

/-- All labels of the list are valid DNS labels (RFC 1035 clause 2.3.1, RFC 1123
clause 2.1): letters, digits and hyphens, beginning and ending with a letter or
a digit. -/
def VL (ls : List Label) : Prop := ∀ l ∈ ls, isDnsLabel l = true

/-- Each label of a valid FQDN consists of letters, digits and hyphens, and
begins and ends with a letter or a digit. -/
@[req "REQ-23003-19.2-002" "REQ-23003-19.2-003" "REQ-23003-19.4.2.1-002" "REQ-23003-19.4.2.1-003"]
theorem VL.labels {ls : List Label} (h : VL ls) : ∀ l ∈ ls,
    (∀ c ∈ l, c.isAlphanum = true ∨ c = '-') ∧
      ∃ a z, l.head? = some a ∧ l.getLast? = some z ∧
        a.isAlphanum = true ∧ z.isAlphanum = true := by
  intro l hl
  have h' := h l hl
  unfold isDnsLabel at h'
  split at h'
  · rename_i a z ha hz
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h'
    exact ⟨h'.1.1.2, a, z, ha, hz, h'.1.2, h'.2⟩
  · simp at h'

instance : DecidablePred VL := fun ls => inferInstanceAs (Decidable (∀ l ∈ ls, isDnsLabel l = true))

@[simp] theorem VL_nil : VL [] := by intro l hl; simp at hl
@[simp] theorem VL_cons (a : Label) (r : List Label) : VL (a :: r) ↔ isDnsLabel a = true ∧ VL r := by
  simp [VL]
@[simp] theorem VL_append (a b : List Label) : VL (a ++ b) ↔ VL a ∧ VL b := by
  simp [VL]; grind

theorem VL_sosLabels (b : Bool) : VL (sosLabels b) := by cases b <;> decide
theorem VL_s3gpp : VL s3gpp := by decide
theorem VL_spub : VL spub := by decide

theorem valid_hexLabel (pre : String) (hp : isDnsLabel pre.toList = true) (w n : Nat)
    (hw : 1 ≤ w) (hl : pre.length + w ≤ 63) : isDnsLabel (hexLabel pre w n) = true := by
  apply isDnsLabel_append _ _ hp
  · intro h
    have := congrArg List.length h
    simp at this; omega
  · intro c hc
    simp only [hexFixed, hexToChars, List.mem_map] at hc
    obtain ⟨d, _, rfl⟩ := hc
    have hd : ∀ d : HexDigit, d.toChar.isAlphanum = true := by decide
    exact hd d
  · simpa [String.length] using hl

theorem valid_plmnLabels (p : PlmnId) : VL (plmnLabels p) := by
  have hd : ∀ d : Digit, d.toChar.isAlphanum = true := by decide
  have hall : ∀ ds : List Digit, ∀ c ∈ digitsToChars ds, c.isAlphanum = true := by
    intro ds c hc
    simp only [digitsToChars, List.mem_map] at hc
    obtain ⟨d, _, rfl⟩ := hc
    exact hd d
  have h1 : isDnsLabel (mncLabel p) = true := by
    apply isDnsLabel_append _ _ (by decide)
    · simp only [Mnc.toChars3, ne_eq, ← List.length_eq_zero_iff, digitsToChars_length,
        Mnc.length_padded]; omega
    · exact hall _
    · simp [Mnc.toChars3, digitsToChars_length, Mnc.length_padded]
  have h2 : isDnsLabel (mccLabel p) = true := by
    apply isDnsLabel_append _ _ (by decide)
    · simp [Mcc.toChars, digitsToChars, Mcc.digits]
    · exact hall _
    · simp [Mcc.toChars, digitsToChars, Mcc.digits]
  simp [plmnLabels, h1, h2]

theorem plmnCodec_valid {β : Type} (pre : β → List Label)
    (parsePre : List Label → Option (β × List Label))
    (hpre : ∀ b r, parsePre (pre b ++ r) = some (b, r)) (hdf : ∀ b, DF (pre b))
    (suf : List Label) (hsuf : DF suf) (hv : ∀ b, VL (pre b)) (hs : VL suf) (x : At β) :
    VL ((plmnCodec pre parsePre hpre hdf suf hsuf).labels x) := by
  simp [plmnCodec, hv, valid_plmnLabels, hs]

theorem taiFqdn_valid (x : At Tac) : VL (taiFqdn.labels x) :=
  plmnCodec_valid _ _ _ _ _ _ (fun t => by
    simp only [taiPre, VL_cons, VL_nil, and_true]
    exact ⟨valid_hexLabel _ (by decide) _ _ (by decide) (by decide),
      valid_hexLabel _ (by decide) _ _ (by decide) (by decide), by decide, by decide⟩) VL_s3gpp x

theorem mmeNodeFqdn_valid (x : At (Mmegi × Mmec)) : VL (mmeNodeFqdn.labels x) :=
  plmnCodec_valid _ _ _ _ _ _ (fun t => by
    simp only [mmeNodePre, VL_cons, VL_nil, and_true]
    exact ⟨valid_hexLabel _ (by decide) _ _ (by decide) (by decide),
      valid_hexLabel _ (by decide) _ _ (by decide) (by decide), by decide, by decide⟩) VL_s3gpp x

theorem mmePoolFqdn_valid (x : At Mmegi) : VL (mmePoolFqdn.labels x) :=
  plmnCodec_valid _ _ _ _ _ _ (fun t => by
    simp only [mmePoolPre, VL_cons, VL_nil, and_true]
    exact ⟨valid_hexLabel _ (by decide) _ _ (by decide) (by decide), by decide, by decide⟩)
    VL_s3gpp x

theorem raiFqdn_valid (x : At (Lac × Rac)) : VL (raiFqdn.labels x) :=
  plmnCodec_valid _ _ _ _ _ _ (fun t => by
    simp only [raiPre, VL_cons, VL_nil, and_true]
    exact ⟨valid_hexLabel _ (by decide) _ _ (by decide) (by decide),
      valid_hexLabel _ (by decide) _ _ (by decide) (by decide), by decide, by decide⟩) VL_s3gpp x

theorem sgsnFqdn_valid (x : At (Nri × Lac × Rac)) : VL (sgsnFqdn.labels x) :=
  plmnCodec_valid _ _ _ _ _ _ (fun t => by
    simp only [sgsnPre, VL_cons, VL_nil, and_true]
    exact ⟨valid_hexLabel _ (by decide) _ _ (by decide) (by decide),
      valid_hexLabel _ (by decide) _ _ (by decide) (by decide),
      valid_hexLabel _ (by decide) _ _ (by decide) (by decide), by decide, by decide⟩) VL_s3gpp x

theorem rncFqdn_valid (x : At RncId) : VL (rncFqdn.labels x) :=
  plmnCodec_valid _ _ _ _ _ _ (fun t => by
    simp only [rncPre, VL_cons, VL_nil, and_true]
    exact ⟨valid_hexLabel _ (by decide) _ _ (by decide) (by decide), by decide, by decide⟩)
    VL_s3gpp x

theorem VL_epdgTail (b : Bool) : VL (sosLabels b ++ [L "epdg", L "epc"]) := by
  simp only [VL_append, VL_sosLabels, true_and]; decide

theorem epdgOiFqdn_valid (x : At Bool) : VL (epdgOiFqdn.labels x) :=
  plmnCodec_valid _ _ _ _ _ _ (fun b => VL_epdgTail b) VL_spub x

theorem epdgTaiFqdn_valid (x : At (Bool × Tac)) : VL (epdgTaiFqdn.labels x) :=
  plmnCodec_valid _ _ _ _ _ _ (fun t => by
    refine (VL_append _ _).2 ⟨?_, VL_epdgTail _⟩
    simp only [VL_cons, VL_nil, and_true]
    exact ⟨valid_hexLabel _ (by decide) _ _ (by decide) (by decide),
      valid_hexLabel _ (by decide) _ _ (by decide) (by decide), by decide⟩) VL_spub x

theorem epdgLaiFqdn_valid (x : At (Bool × Lac)) : VL (epdgLaiFqdn.labels x) :=
  plmnCodec_valid _ _ _ _ _ _ (fun t =>
    (VL_cons _ _).2 ⟨valid_hexLabel _ (by decide) _ _ (by decide) (by decide), VL_epdgTail _⟩)
    VL_spub x

theorem epdgTai5gFqdn_valid (x : At (Bool × Tac3)) : VL (epdgTai5gFqdn.labels x) :=
  plmnCodec_valid _ _ _ _ _ _ (fun t => by
    refine (VL_append _ _).2 ⟨?_, VL_epdgTail _⟩
    simp only [VL_cons, VL_nil, and_true]
    exact ⟨valid_hexLabel _ (by decide) _ _ (by decide) (by decide),
      valid_hexLabel _ (by decide) _ _ (by decide) (by decide),
      valid_hexLabel _ (by decide) _ _ (by decide) (by decide), by decide⟩) VL_spub x

theorem homeRealm_valid (p : PlmnId) : VL (homeRealm.labels p) := by
  simp [homeRealm, plmnCodec, valid_plmnLabels, VL_s3gpp]
  decide

theorem nodeZone_valid (p : PlmnId) : VL (nodeZone.labels p) := by
  simp [nodeZone, litCodec, plmnCodec, valid_plmnLabels, VL_s3gpp]
  decide

theorem ucmfFqdn_valid (p : PlmnId) : VL (ucmfFqdn.labels p) := by
  simp [ucmfFqdn, litCodec, plmnCodec, valid_plmnLabels, VL_s3gpp]
  decide

/-! ## Link of the syntax requirements -/

/-- The FQDN syntax of clause 19.4.2.1 (and the realm syntax of clauses 19.2 and
19.8): a domain name whose labels are valid DNS labels. -/
def ValidFqdn (ls : List Label) : Prop := ls ≠ [] ∧ VL ls

/-- The Home Network Realm/Domain of any PLMN is a valid FQDN. -/
theorem homeRealm_validFqdn (p : PlmnId) : ValidFqdn (homeRealm.labels p) :=
  ⟨(homeRealm.wf p).1, homeRealm_valid p⟩

/-- Different stage 3 protocol specifications may specify their own encoding of the
W-APN, taking precedence over the definitions of this clause: modelled as an
override of the APN-FQDN function. -/
def ApnEncoding := List String → Option (List String)

/-- The encoding of this specification, used unless a stage 3 specification overrides it. -/
def defaultApnEncoding : ApnEncoding := apnToFqdn

/-- The APN Network Identifier may be used alone to access a service of a PDN-GW
or GGSN; for GPRS/PS roaming over Gn/Gp the full APN (ending in `.gprs`) may
also be used for the DNS procedures of TS 23.060. -/
def Apn.legacyDnsName (a : Apn) : List String := a.labels

theorem Apn.legacyDnsName_gprs (a : Apn) : a.legacyDnsName.getLast? = some "gprs" := by
  simp [Apn.legacyDnsName, Apn.labels]

/-- The NRI of the SGSN FQDN derived by a target MME from the 8-bit MME Code of the
GUTI: when the NRI length configured in the MME is `x` (at most 8) bits, only the most
significant `x` bits of the MME Code are used. -/
@[req "REQ-23003-19.4.2.6-003" "REQ-23003-19.4.2.6-004"]
def nriOfMmec (mmec : Mmec) (x : Nat) : Nri :=
  ⟨mmec.val / 2 ^ (8 - x), by
    have := mmec.isLt
    have : mmec.val / 2 ^ (8 - x) ≤ mmec.val := Nat.div_le_self _ _
    omega⟩

theorem nriOfMmec_full (mmec : Mmec) : (nriOfMmec mmec 8).val = mmec.val := by
  simp [nriOfMmec]

theorem nriOfMmec_lt (mmec : Mmec) (x : Nat) (hx : x ≤ 8) : (nriOfMmec mmec x).val < 2 ^ x := by
  have h := mmec.isLt
  simp only [nriOfMmec]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  have : 2 ^ x * 2 ^ (8 - x) = 2 ^ 8 := by rw [← Nat.pow_add]; congr 1; omega
  omega

/-- A name is under the EPC nodes DNS zone of a PLMN. -/
def UnderNodeZone (p : PlmnId) (ls : List Label) : Prop := ∃ pre, ls = pre ++ nodeZone.labels p

/-- The EPC nodes zone is operator controlled: 3GPP shall never define a name below it.
Every FQDN of the shape `... <k>.epc.mnc.mcc.3gppnetwork.org` with `k` different from
`node` (all the formats of this clause) lies outside every node zone. -/
theorem not_underNodeZone (pre : List Label) (k : Label) (hk : k ≠ L "node") (p q : PlmnId) :
    ¬ UnderNodeZone q (pre ++ [k, L "epc"] ++ plmnLabels p ++ s3gpp) := by
  rintro ⟨pre', h⟩
  have h' : (pre ++ ([k, L "epc"] ++ plmnLabels p ++ s3gpp)) =
      pre' ++ ([L "node", L "epc"] ++ plmnLabels q ++ s3gpp) := by
    simpa [nodeZone, litCodec, plmnCodec, List.append_assoc] using h
  have := List.append_inj' h' (by simp [plmnLabels, s3gpp])
  have h2 := this.2
  simp at h2
  exact hk h2.1

theorem tai_not_underNodeZone (x : At Tac) (q : PlmnId) : ¬ UnderNodeZone q (taiFqdn.labels x) := by
  have := not_underNodeZone [hexLabel "tac-lb" 2 x.data.lo.val, hexLabel "tac-hb" 2 x.data.hi.val]
    (L "tac") (by decide) x.plmn q
  simpa [taiFqdn, plmnCodec, taiPre] using this

/-! ## Official examples -/

/-- Example of clause 19.2: IMSI 234150999999999, MCC 234, MNC 15. -/
example : imsiHomeRealm [2,3,4,1,5,0,9,9,9,9,9,9,9,9,9] true =
    some "epc.mnc015.mcc234.3gppnetwork.org".toList := by decide

example : String.ofList (homeRealm.toChars ⟨⟨2, 3, 4⟩, .two 1 5⟩) =
    "epc.mnc015.mcc234.3gppnetwork.org" := by decide

example : isDomainName (homeRealm.toChars ⟨⟨2, 3, 4⟩, .two 1 5⟩) = true := by decide

/-- TAI FQDN (clause 19.4.2.3) for TAC H'0B21, MCC 345, MNC 12. -/
example : String.ofList (taiFqdn.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, ⟨0x0B21, by decide⟩⟩) =
    "tac-lb21.tac-hb0b.tac.epc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (mmeNodeFqdn.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, ⟨0x8001, by decide⟩, ⟨0x1A, by decide⟩⟩) =
    "mmec1a.mmegi8001.mme.epc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (mmePoolFqdn.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, ⟨0x8001, by decide⟩⟩) =
    "mmegi8001.mme.epc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (raiFqdn.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, ⟨0x0B21, by decide⟩, ⟨0x00A5, by decide⟩⟩) =
    "rac00a5.lac0b21.rac.epc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (sgsnFqdn.toChars
    ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, ⟨0x0010, by decide⟩, ⟨0x0B21, by decide⟩, ⟨0x00A5, by decide⟩⟩) =
    "nri-sgsn0010.rac00a5.lac0b21.rac.epc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (rncFqdn.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, ⟨0x0123, by decide⟩⟩) =
    "rnc0123.rnc.epc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (nodeZone.toChars ⟨⟨3, 4, 5⟩, .two 1 2⟩) =
    "node.epc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (ucmfFqdn.toChars ⟨⟨3, 4, 5⟩, .two 1 2⟩) =
    "ucmf.epc.mnc012.mcc345.3gppnetwork.org" := by decide

/-- Operator Identifier based ePDG FQDN (clause 19.4.2.9.2) for MCC 345, MNC 12. -/
example : String.ofList (epdgOiFqdn.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, false⟩) =
    "epdg.epc.mnc012.mcc345.pub.3gppnetwork.org" := by decide

/-- Operator Identifier based Emergency ePDG FQDN (clause 19.4.2.9A.2). -/
example : String.ofList (epdgOiFqdn.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, true⟩) =
    "sos.epdg.epc.mnc012.mcc345.pub.3gppnetwork.org" := by decide

example : String.ofList (epdgTaiFqdn.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, false, ⟨0x0B21, by decide⟩⟩) =
    "tac-lb21.tac-hb0b.tac.epdg.epc.mnc012.mcc345.pub.3gppnetwork.org" := by decide

example : String.ofList (epdgTaiFqdn.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, true, ⟨0x0B21, by decide⟩⟩) =
    "tac-lb21.tac-hb0b.tac.sos.epdg.epc.mnc012.mcc345.pub.3gppnetwork.org" := by decide

example : String.ofList (epdgLaiFqdn.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, false, ⟨0x0B21, by decide⟩⟩) =
    "lac0b21.epdg.epc.mnc012.mcc345.pub.3gppnetwork.org" := by decide

example : String.ofList (epdgLaiFqdn.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, true, ⟨0x0B21, by decide⟩⟩) =
    "lac0b21.sos.epdg.epc.mnc012.mcc345.pub.3gppnetwork.org" := by decide

example : String.ofList (epdgTai5gFqdn.toChars
    ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, false, ⟨0x0B1A21, by decide⟩⟩) =
    "tac-lb21.tac-mb1a.tac-hb0b.5gstac.epdg.epc.mnc012.mcc345.pub.3gppnetwork.org" := by decide

example : String.ofList (epdgTai5gFqdn.toChars
    ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, true, ⟨0x0B1A21, by decide⟩⟩) =
    "tac-lb21.tac-mb1a.tac-hb0b.5gstac.sos.epdg.epc.mnc012.mcc345.pub.3gppnetwork.org" := by decide

example : String.ofList (visitedCountryFqdn.toChars (false, ⟨3, 4, 5⟩)) =
    "epdg.epc.mcc345.visited-country.pub.3gppnetwork.org" := by decide

example : String.ofList (visitedCountryFqdn.toChars (true, ⟨3, 4, 5⟩)) =
    "sos.epdg.epc.mcc345.visited-country.pub.3gppnetwork.org" := by decide

example : String.ofList (countryEmergencyFqdn.toChars ⟨3, 4, 5⟩) =
    "sos.en.epc.mcc345.visited-country.pub.3gppnetwork.org" := by decide

/-- NAPTR replacement fields of the example of clause 19.4.2.9.5 (MNC 012, 013, 014). -/
example : (naptrReplacements false [⟨⟨3, 4, 5⟩, .three 0 1 2⟩, ⟨⟨3, 4, 5⟩, .three 0 1 3⟩,
    ⟨⟨3, 4, 5⟩, .three 0 1 4⟩]).map (fun l => String.ofList (joinSep '.' l)) =
    ["epdg.epc.mnc012.mcc345.pub.3gppnetwork.org", "epdg.epc.mnc013.mcc345.pub.3gppnetwork.org",
     "epdg.epc.mnc014.mcc345.pub.3gppnetwork.org"] := by decide

/-- NAPTR replacement fields of the example of clause 19.4.2.9A.5 (emergency). -/
example : (naptrReplacements true [⟨⟨3, 4, 5⟩, .three 0 1 2⟩]).map
    (fun l => String.ofList (joinSep '.' l)) =
    ["sos.epdg.epc.mnc012.mcc345.pub.3gppnetwork.org"] := by decide

/-- Emergency number replacement of the example of clause 19.4.2.9A.7. -/
example : String.ofList (emergencyNumberFqdn.toChars
    ⟨[⟨L "ambulance", by decide⟩], ⟨[1, 5], by decide⟩, ⟨3, 4, 5⟩⟩) =
    "sos.ambulance.15.sos.en.epc.mcc345.visited-country.pub.3gppnetwork.org" := by decide

example : String.ofList (emergencyNumberFqdn.toChars
    ⟨[⟨L "marine", by decide⟩], ⟨[1, 9, 6], by decide⟩, ⟨3, 4, 5⟩⟩) =
    "sos.marine.196.sos.en.epc.mcc345.visited-country.pub.3gppnetwork.org" := by decide

/-- Global eNodeB-ID FQDN (clause 19.4.2.10): at least four digits. -/
example : String.ofList (enbFqdn.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, ⟨0x0ABC, by decide⟩⟩) =
    "enb0abc.enb.epc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (enbFqdn.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, ⟨0x1234567, by decide⟩⟩) =
    "enb1234567.enb.epc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (enbFqdn.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, ⟨0x00005, by decide⟩⟩) =
    "enb0005.enb.epc.mnc012.mcc345.3gppnetwork.org" := by decide

/-- PGW Set FQDN example of clause 19.4.2.13: MCC 345, MNC 12, Set ID "12". -/
example : String.ofList (pgwSetFqdn.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, ⟨"12".toList, by decide⟩⟩) =
    "set12.pgwset.epc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (lhnFqdn.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, ⟨"campus-1".toList, by decide⟩⟩) =
    "lhncampus-1.lhn.epc.mnc012.mcc345.3gppnetwork.org" := by decide

-- Parsing examples.
#guard (taiFqdn.parse? true
  "tac-lb21.tac-hb0b.tac.epc.mnc012.mcc345.3gppnetwork.org".toList).isSome
#guard (taiFqdn.parse? true
  "tac-lb21.tac-hb0b.tac.epc.mnc012.mcc345.3gppnetwork.org".toList).map (·.data.val) = some 0x0B21
#guard (epdgTaiFqdn.parse? false
  "tac-lb21.tac-hb0b.tac.sos.epdg.epc.mnc012.mcc345.pub.3gppnetwork.org".toList).map
  (fun x => x.data.1) = some true
#guard (taiFqdn.parse? true "tac-lb21.tac-hb0b.epc.mnc012.mcc345.3gppnetwork.org".toList).isNone

end FiveGLean.TS23003.Epc
