/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn

/-!
# TS 23.003 clauses 25.2, 28.3 (except N3IWF), 28.5, 28.17 and 28.18: 5GC FQDNs

Formalized here (the N3IWF FQDNs of clause 28.3.2.2 are in `FqdnN3iwf.lean`):

* clause 25.2: OCS home network domain name, derivation from the IMSI;
* clause 28.3.2.3 and 28.3.2.4: NRF and NSSF FQDN, API roots `https://<FQDN>/`;
* clause 28.3.2.5: AMF Name FQDN; 28.3.2.6: 5GS TAI FQDN; 28.3.2.7: AMF Set FQDN;
  28.3.2.8: AMF Instance FQDN; 28.3.2.9: SMF Set FQDN; 28.3.2.10: SMSF FQDN and
  Diameter realm; 28.3.2.11: 5G DDNMF FQDN (all with PLMN and SNPN variants where the
  specification gives them);
* clause 28.5: routing to NFs of other PLMNs, Telescopic FQDN;
* clause 28.17: DNS subdomain for operator usage; clause 28.18: inter SNPN routing.

Every FQDN is the dotted concatenation of DNS labels. A format is a value of
`Fmt α`: a tail of labels determined by the identity `α` (PLMN, SNPN, TAC, AMF Set,
...), optionally preceded by prefix labels. `Fmt` bundles a printer, a reader, the proof
that the reader inverts the printer (`Fmt.parse?_print`), injectivity
(`Fmt.print_injective`) and validity of the printed name as a domain name
(`Fmt.print_isDomainName`). The MNC is always printed with three digits; since the
padded form hides the MNC length, readers take the length as a hint, as in `Plmn.lean`.
Hexadecimal fields have a fixed width (`hexFixed`) and are printed in lower case;
readers accept both cases.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Fqdn5Gc

open FiveGLean.Spec

theorem noDot_of_isDnsLabel {l : List Char} (h : isDnsLabel l = true) : ∀ c ∈ l, c ≠ '.' := by
  unfold isDnsLabel at h
  split at h
  · simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨_, hall⟩, _⟩, _⟩ := h
    intro c hc hdot
    have := hall c hc
    subst hdot
    simp at this
  · cases h

theorem isDnsLabel_length_le {l : List Char} (h : isDnsLabel l = true) : l.length ≤ 63 := by
  unfold isDnsLabel at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  · cases h

theorem digit_alnum : ∀ d : Digit, d.toChar.isAlphanum = true := by decide
theorem hexd_alnum : ∀ d : HexDigit, d.toChar.isAlphanum = true := by decide

theorem digitsToChars_alnum (ds : List Digit) : ∀ c ∈ digitsToChars ds, c.isAlphanum = true := by
  intro c hc
  simp only [digitsToChars, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  exact digit_alnum d

theorem hexToChars_alnum (ds : List HexDigit) : ∀ c ∈ hexToChars ds, c.isAlphanum = true := by
  intro c hc
  simp only [hexToChars, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  exact hexd_alnum d

theorem isDnsLabel_cat (pre body : List Char)
    (hpre : (pre.all fun c => c.isAlphanum || c == '-') = true)
    (hhead : (pre.head?.map Char.isAlphanum) = some true)
    (hbody : ∀ c ∈ body, c.isAlphanum = true) (hne : body ≠ [])
    (hlen : pre.length + body.length ≤ 63) : isDnsLabel (pre ++ body) = true := by
  obtain ⟨a, pre', rfl⟩ : ∃ a pre', pre = a :: pre' := by
    cases pre with
    | nil => simp at hhead
    | cons a pre' => exact ⟨a, pre', rfl⟩
  obtain ⟨bs, z, rfl⟩ : ∃ bs z, body = bs ++ [z] := by
    rcases List.eq_nil_or_concat body with h | ⟨bs, z, h⟩
    · exact absurd h hne
    · exact ⟨bs, z, by simpa using h⟩
  have ha : a.isAlphanum = true := by simpa using hhead
  have hz : z.isAlphanum = true := hbody _ (by simp)
  have h1 : (a :: pre' ++ (bs ++ [z])).head? = some a := rfl
  have h2 : (a :: pre' ++ (bs ++ [z])).getLast? = some z := by
    rw [← List.append_assoc]
    exact List.getLast?_concat
  unfold isDnsLabel
  rw [h1, h2]
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  simp only [List.all_cons, Bool.and_eq_true] at hpre
  refine ⟨⟨⟨by simp at hlen ⊢; omega, ?_⟩, ha⟩, hz⟩
  intro c hc
  simp only [List.cons_append, List.mem_append, List.mem_cons] at hc
  rcases hc with rfl | hc | hc | hc
  · simp [ha]
  · have := hpre.2; simp only [List.all_eq_true] at this; simpa using this c hc
  · simp [hbody c (by simp [hc])]
  · simp at hc; subst hc; simp [hz]


/-! ## Dot-separated labels -/

theorem splitOn_cons_dot (x y : List Char) (hx : ∀ c ∈ x, c ≠ '.') :
    (x ++ '.' :: y).splitOn '.' = x :: y.splitOn '.' := by
  induction x with
  | nil => simp [List.splitOn, List.splitOnP_cons_eq_ite_modifyHead]
  | cons c x ih =>
    have hc : c ≠ '.' := hx c (by simp)
    have := ih (fun d hd => hx d (by simp [hd]))
    simp only [List.cons_append, List.splitOn, List.splitOnP_cons_eq_ite_modifyHead] at this ⊢
    simp [hc, this]

theorem splitOn_noDot (x : List Char) (hx : ∀ c ∈ x, c ≠ '.') : x.splitOn '.' = [x] := by
  induction x with
  | nil => simp [List.splitOn]
  | cons c x ih =>
    have hc : c ≠ '.' := hx c (by simp)
    have := ih (fun d hd => hx d (by simp [hd]))
    simp only [List.splitOn, List.splitOnP_cons_eq_ite_modifyHead] at this ⊢
    simp [hc, this]

/-- Splitting the dotted concatenation of dot-free labels gives the labels back. -/
theorem splitOn_joinDots : ∀ (ls : List (List Char)), ls ≠ [] →
    (∀ l ∈ ls, ∀ c ∈ l, c ≠ '.') → (joinDots ls).splitOn '.' = ls
  | [], h, _ => absurd rfl h
  | [l], _, hv => by
    simpa [joinDots] using splitOn_noDot l (hv l (by simp))
  | l :: l2 :: rest, _, hv => by
    have h1 := splitOn_cons_dot l (joinDots (l2 :: rest)) (hv l (by simp))
    have h2 := splitOn_joinDots (l2 :: rest) (by simp)
      (fun m hm => hv m (List.mem_cons_of_mem _ hm))
    simp only [joinDots]
    rw [h1, h2]

theorem joinDots_append : ∀ (pre rest : List (List Char)), pre ≠ [] → rest ≠ [] →
    joinDots (pre ++ rest) = joinDots pre ++ '.' :: joinDots rest
  | [], _, h, _ => absurd rfl h
  | [l], rest, _, hr => by
    cases rest with
    | nil => exact absurd rfl hr
    | cons r rs => simp [joinDots]
  | l :: l2 :: pre, rest, _, hr => by
    have := joinDots_append (l2 :: pre) rest (by simp) hr
    simp only [List.cons_append, joinDots] at this ⊢
    rw [this]; simp

/-- A dotted concatenation of DNS labels is a domain name when it is short enough. -/
theorem isDomainName_joinDots (ls : List (List Char)) (hne : ls ≠ [])
    (hl : ∀ l ∈ ls, isDnsLabel l = true) (hlen : (joinDots ls).length ≤ 255) :
    isDomainName (joinDots ls) = true := by
  unfold isDomainName
  rw [splitOn_joinDots ls hne (fun l hl' => noDot_of_isDnsLabel (hl l hl'))]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨hlen, hl⟩


/-! ## Label constructors and readers -/

/-- A literal label. -/
def lit (s : String) : List Char := s.toList

/-- Checks that a label is the expected literal. -/
def expect (l s : List Char) : Option Unit := if l = s then some () else none

@[simp] theorem expect_self (l : List Char) : expect l l = some () := by simp [expect]

theorem expect_eq {l s : List Char} (h : expect l s = some ()) : l = s := by
  unfold expect at h; split at h
  · assumption
  · cases h

/-- `mnc<MNC>` with the MNC padded to three digits. -/
def mncLabel (m : Mnc) : List Char := lit "mnc" ++ m.toChars3

/-- `mcc<MCC>`. -/
def mccLabel (c : Mcc) : List Char := lit "mcc" ++ c.toChars

/-- `nid<NID>`: the NID as 11 hexadecimal digits (clause 12.7). -/
def nidLabel (n : Nid) : List Char := lit "nid" ++ n.toChars

/-- A label made of a literal prefix and `w` hexadecimal digits of `n`. -/
def hexLabel (pre : String) (w n : Nat) : List Char := lit pre ++ hexFixed w n

/-- `snpnid<MCC><MNC><NID>` with `SNPNID = PLMN-Id || NID` and a three digit MNC. -/
def snpnIdLabel (s : SnpnId) : List Char :=
  lit "snpnid" ++ (s.plmn.mcc.toChars ++ s.plmn.mnc.toChars3 ++ s.nid.toChars)

theorem mnc_toChars3_length (m : Mnc) : m.toChars3.length = 3 := by
  simp [Mnc.toChars3, digitsToChars_length, Mnc.length_padded]

theorem mcc_toChars_length (c : Mcc) : c.toChars.length = 3 := by
  simp [Mcc.toChars, digitsToChars_length, Mcc.digits]

theorem nid_toChars_length (n : Nid) : n.toChars.length = 11 := by
  simp [Nid.toChars]

theorem hexFixed_alnum (w n : Nat) : ∀ c ∈ hexFixed w n, c.isAlphanum = true :=
  hexToChars_alnum _

theorem mnc_toChars3_alnum (m : Mnc) : ∀ c ∈ m.toChars3, c.isAlphanum = true :=
  digitsToChars_alnum _

theorem mcc_toChars_alnum (m : Mcc) : ∀ c ∈ m.toChars, c.isAlphanum = true :=
  digitsToChars_alnum _

theorem nid_toChars_alnum (n : Nid) : ∀ c ∈ n.toChars, c.isAlphanum = true := by
  intro c hc
  simp only [Nid.toChars, List.mem_append] at hc
  rcases hc with hc | hc <;> exact hexFixed_alnum _ _ c hc

@[simp] theorem mncLabel_length (m : Mnc) : (mncLabel m).length = 6 := by
  simp [mncLabel, lit, mnc_toChars3_length]

@[simp] theorem mccLabel_length (c : Mcc) : (mccLabel c).length = 6 := by
  simp [mccLabel, lit, mcc_toChars_length]

@[simp] theorem nidLabel_length (n : Nid) : (nidLabel n).length = 14 := by
  simp [nidLabel, lit, nid_toChars_length]

@[simp] theorem hexLabel_length (pre : String) (w n : Nat) :
    (hexLabel pre w n).length = (lit pre).length + w := by
  simp [hexLabel, lit]

@[simp] theorem snpnIdLabel_length (s : SnpnId) : (snpnIdLabel s).length = 23 := by
  simp [snpnIdLabel, lit, mcc_toChars_length, mnc_toChars3_length, nid_toChars_length]

theorem mncLabel_valid (m : Mnc) : isDnsLabel (mncLabel m) = true :=
  isDnsLabel_cat _ _ (by decide) (by decide) (mnc_toChars3_alnum m)
    (by intro h; have := mnc_toChars3_length m; simp [h] at this) (by simp [lit, mnc_toChars3_length])

theorem mccLabel_valid (m : Mcc) : isDnsLabel (mccLabel m) = true :=
  isDnsLabel_cat _ _ (by decide) (by decide) (mcc_toChars_alnum m)
    (by intro h; have := mcc_toChars_length m; simp [h] at this) (by simp [lit, mcc_toChars_length])

theorem nidLabel_valid (n : Nid) : isDnsLabel (nidLabel n) = true :=
  isDnsLabel_cat _ _ (by decide) (by decide) (nid_toChars_alnum n)
    (by intro h; have := nid_toChars_length n; simp [h] at this) (by simp [lit, nid_toChars_length])

theorem hexLabel_valid (pre : String) (hpre : (lit pre).all (fun c => c.isAlphanum || c == '-') = true)
    (hhead : ((lit pre).head?.map Char.isAlphanum) = some true) (w n : Nat) (hw : 0 < w)
    (hlen : (lit pre).length + w ≤ 63) : isDnsLabel (hexLabel pre w n) = true :=
  isDnsLabel_cat _ _ hpre hhead (hexFixed_alnum w n)
    (by intro h; have := hexFixed_length w n; simp [h] at this; omega) (by simpa using hlen)

theorem snpnIdLabel_valid (s : SnpnId) : isDnsLabel (snpnIdLabel s) = true :=
  isDnsLabel_cat _ _ (by decide) (by decide) (by
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact mcc_toChars_alnum _ c hc
    · exact mnc_toChars3_alnum _ c hc
    · exact nid_toChars_alnum _ c hc)
    (by
      intro h; have := congrArg List.length h
      simp [mcc_toChars_length, mnc_toChars3_length, nid_toChars_length] at this)
    (by simp [lit, mcc_toChars_length, mnc_toChars3_length, nid_toChars_length])

/-- Reads `mnc<3 digits>`; the flag says whether the MNC has two digits. -/
def parseMncLabel? (two : Bool) (l : List Char) : Option Mnc := do
  let r ← stripPrefix? (lit "mnc") l
  Mnc.parse3? two r

/-- Reads `mcc<3 digits>`. -/
def parseMccLabel? (l : List Char) : Option Mcc := do
  let r ← stripPrefix? (lit "mcc") l
  Mcc.parse? r

/-- Reads `nid<11 hexadecimal digits>`. -/
def parseNidLabel? (l : List Char) : Option Nid := do
  let r ← stripPrefix? (lit "nid") l
  Nid.parse? r

/-- Reads `snpnid<MCC><MNC><NID>`. -/
def parseSnpnIdLabel? (two : Bool) (l : List Char) : Option SnpnId := do
  let r ← stripPrefix? (lit "snpnid") l
  let mcc ← Mcc.parse? (r.take 3)
  let mnc ← Mnc.parse3? two ((r.drop 3).take 3)
  let nid ← Nid.parse? (r.drop 6)
  pure ⟨⟨mcc, mnc⟩, nid⟩

/-- Reads a label made of a literal prefix and `w` hexadecimal digits, below `2 ^ k`. -/
def parseHexLabel? (pre : String) (w k : Nat) (l : List Char) : Option (Fin (2 ^ k)) := do
  let r ← stripPrefix? (lit pre) l
  let n ← parseHexFixed w r
  if h : n < 2 ^ k then some ⟨n, h⟩ else none

theorem parseMncLabel?_mncLabel (m : Mnc) :
    parseMncLabel? (decide (m.length = 2)) (mncLabel m) = some m := by
  simp [parseMncLabel?, mncLabel, stripPrefix?_append, Mnc.parse3?_toChars3]

theorem parseMccLabel?_mccLabel (m : Mcc) : parseMccLabel? (mccLabel m) = some m := by
  simp [parseMccLabel?, mccLabel, stripPrefix?_append, Mcc.parse?_toChars]

theorem parseNidLabel?_nidLabel (n : Nid) : parseNidLabel? (nidLabel n) = some n := by
  simp [parseNidLabel?, nidLabel, stripPrefix?_append, Nid.parse?_toChars]

theorem parseHexLabel?_hexLabel (pre : String) (w k : Nat) (n : Nat) (h : n < 2 ^ k)
    (hk : 2 ^ k ≤ 16 ^ w) : parseHexLabel? pre w k (hexLabel pre w n) = some ⟨n, h⟩ := by
  simp [parseHexLabel?, hexLabel, stripPrefix?_append,
    parseHexFixed_hexFixed w n (Nat.lt_of_lt_of_le h hk), h]

theorem parseSnpnIdLabel?_snpnIdLabel (s : SnpnId) :
    parseSnpnIdLabel? (decide (s.plmn.mnc.length = 2)) (snpnIdLabel s) = some s := by
  obtain ⟨⟨mcc, mnc⟩, nid⟩ := s
  simp only [parseSnpnIdLabel?, snpnIdLabel, stripPrefix?_append, Option.bind_eq_bind,
    Option.bind_some]
  have h1 : (Mcc.toChars mcc).length = 3 := mcc_toChars_length mcc
  have h2 : (Mnc.toChars3 mnc).length = 3 := mnc_toChars3_length mnc
  have e6 : List.drop 6 (mcc.toChars ++ (mnc.toChars3 ++ nid.toChars)) = nid.toChars := by
    rw [← List.append_assoc]; exact List.drop_left' (by simp [h1, h2])
  have e3 : List.drop 3 (mcc.toChars ++ (mnc.toChars3 ++ nid.toChars)) =
      mnc.toChars3 ++ nid.toChars := List.drop_left' h1
  simp only [List.append_assoc]
  rw [e6, List.take_left' h1, e3, List.take_left' h2, Mcc.parse?_toChars,
    Mnc.parse3?_toChars3, Nid.parse?_toChars]
  rfl


/-! ## The generic FQDN format: optional prefix labels and a structured tail -/

/-- A family of FQDNs `<prefix labels>.<tail labels>` where the tail has a fixed
number of labels determined by the identity `a`. The MNC length is not
recoverable from the three digit label, so the reader is told whether the MNC
has two digits (`two`), exactly as in `PlmnId.parseLabels?`. -/
structure Fmt (α : Type) where
  /-- Number of labels of the tail. -/
  tailLen : Nat
  /-- Upper bound of the length in characters of the dotted tail. -/
  maxLen : Nat
  /-- The tail labels of an identity. -/
  tail : α → List (List Char)
  /-- Does the identity have a two digit MNC (the hint given to the reader)? -/
  two : α → Bool
  /-- Reads the tail labels. -/
  parseTail : Bool → List (List Char) → Option α
  tail_length : ∀ a, (tail a).length = tailLen
  tail_pos : 0 < tailLen
  tail_label : ∀ a, ∀ l ∈ tail a, isDnsLabel l = true
  tail_len_le : ∀ a, (joinDots (tail a)).length ≤ maxLen
  roundtrip : ∀ a, parseTail (two a) (tail a) = some a

namespace Fmt

variable {α : Type} (f : Fmt α)

/-- The FQDN with the given prefix labels. -/
def print (pre : List (List Char)) (a : α) : List Char := joinDots (pre ++ f.tail a)

/-- Reads an FQDN: returns the prefix labels and the identity. -/
def parse? (two : Bool) (cs : List Char) : Option (List (List Char) × α) :=
  let ls := cs.splitOn '.'
  if f.tailLen ≤ ls.length then
    (f.parseTail two (ls.drop (ls.length - f.tailLen))).map
      (fun a => (ls.take (ls.length - f.tailLen), a))
  else none

theorem parse?_print (pre : List (List Char)) (a : α)
    (hpre : ∀ l ∈ pre, isDnsLabel l = true) :
    f.parse? (f.two a) (f.print pre a) = some (pre, a) := by
  have hne : pre ++ f.tail a ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [f.tail_length] at this
    have := f.tail_pos; omega
  have hsplit : (f.print pre a).splitOn '.' = pre ++ f.tail a := by
    apply splitOn_joinDots _ hne
    intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact noDot_of_isDnsLabel (hpre l h)
    · exact noDot_of_isDnsLabel (f.tail_label a l h)
  have hlen : (pre ++ f.tail a).length - f.tailLen = pre.length := by
    simp [f.tail_length]
  unfold parse?
  simp only [hsplit]
  have hc : f.tailLen ≤ (pre ++ f.tail a).length := by simp [f.tail_length]
  simp only [hc, ↓reduceIte]
  rw [hlen, List.drop_left' rfl, List.take_left' rfl, f.roundtrip]
  rfl

/-- Injectivity: the prefix and the identity are recovered from the FQDN. -/
theorem print_injective {pre pre' : List (List Char)} {a a' : α}
    (hpre : ∀ l ∈ pre, isDnsLabel l = true) (hpre' : ∀ l ∈ pre', isDnsLabel l = true)
    (h2 : f.two a = f.two a') (h : f.print pre a = f.print pre' a') :
    pre = pre' ∧ a = a' := by
  have e1 := f.parse?_print pre a hpre
  have e2 := f.parse?_print pre' a' hpre'
  rw [← h, ← h2] at e2
  have := Option.some.inj (e1.symm.trans e2)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem print_isDomainName (pre : List (List Char)) (a : α) (hne : pre ≠ [])
    (hpre : ∀ l ∈ pre, isDnsLabel l = true)
    (hlen : (joinDots pre).length + 1 + f.maxLen ≤ 255) :
    isDomainName (f.print pre a) = true := by
  have htne : f.tail a ≠ [] := by
    intro h
    have := f.tail_length a
    rw [h] at this; have := f.tail_pos; simp_all
  apply isDomainName_joinDots _ (by simp [htne])
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact hpre l h
    · exact f.tail_label a l h
  · rw [joinDots_append _ _ hne htne]
    have := f.tail_len_le a
    simp only [List.length_append, List.length_cons]
    omega

theorem tail_isDomainName (a : α) (hmax : f.maxLen ≤ 255) :
    isDomainName (f.print [] a) = true := by
  have htne : f.tail a ≠ [] := by
    intro h
    have := f.tail_length a
    rw [h] at this; have := f.tail_pos; simp_all
  unfold print
  rw [List.nil_append]
  exact isDomainName_joinDots _ htne (f.tail_label a) (Nat.le_trans (f.tail_len_le a) hmax)

end Fmt


/-! ### Fixed prefix and label sequences -/

namespace Fmt

variable {α : Type} (f : Fmt α)

theorem print_prefix (pre : List (List Char)) (a : α) (hne : pre ≠ []) :
    f.print pre a = joinDots pre ++ '.' :: f.print [] a := by
  have htne : f.tail a ≠ [] := by
    intro h
    have := f.tail_length a
    rw [h] at this; have := f.tail_pos; simp_all
  unfold print
  rw [joinDots_append _ _ hne htne, List.nil_append]

/-- Splitting the printed FQDN at the dots gives the labels back: the positions of the
labels (first, last, third, ...) are those of the prefix followed by the tail. -/
theorem print_splitOn (pre : List (List Char)) (a : α) (hpre : ∀ l ∈ pre, isDnsLabel l = true) :
    (f.print pre a).splitOn '.' = pre ++ f.tail a := by
  have hne : pre ++ f.tail a ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [f.tail_length] at this
    have := f.tail_pos; omega
  apply splitOn_joinDots _ hne
  intro l hl
  rcases List.mem_append.1 hl with h | h
  · exact noDot_of_isDnsLabel (hpre l h)
  · exact noDot_of_isDnsLabel (f.tail_label a l h)

/-- Reads an FQDN whose prefix labels are exactly `pre`. -/
def parseExact? (pre : List (List Char)) (two : Bool) (cs : List Char) : Option α :=
  match f.parse? two cs with
  | some (pre', a) => if pre' = pre then some a else none
  | none => none

theorem parseExact?_print (pre : List (List Char)) (a : α)
    (hpre : ∀ l ∈ pre, isDnsLabel l = true) :
    f.parseExact? pre (f.two a) (f.print pre a) = some a := by
  simp [parseExact?, f.parse?_print pre a hpre]

/-- A trailing part of an FQDN: the other FQDN is a suffix of it. -/
theorem print_suffix (pre : List (List Char)) (a : α) (hne : pre ≠ []) :
    f.print [] a <:+ f.print pre a := by
  rw [f.print_prefix pre a hne]
  exact ⟨joinDots pre ++ ['.'], by simp⟩

end Fmt

/-- A non-empty sequence of DNS labels: the `<AMF-id>` of an AMF Name, the
labels assigned by a PLMN to an SMSF, or an SNPN domain name chosen by the
operator. -/
structure Labels where
  labels : List (List Char)
  ne : labels ≠ []
  valid : ∀ l ∈ labels, isDnsLabel l = true

instance : DecidableEq Labels := fun a b =>
  if h : a.labels = b.labels then isTrue (by cases a; cases b; simp_all)
  else isFalse (by intro e; exact h (by rw [e]))

/-- The labels printed with dots. -/
def Labels.toChars (x : Labels) : List Char := joinDots x.labels

/-- Reads a label sequence. -/
def Labels.ofLabels? (ls : List (List Char)) : Option Labels :=
  if h : ls ≠ [] ∧ ∀ l ∈ ls, isDnsLabel l = true then some ⟨ls, h.1, h.2⟩ else none

theorem Labels.ofLabels?_labels (x : Labels) : Labels.ofLabels? x.labels = some x := by
  obtain ⟨ls, hne, hv⟩ := x
  simp only [Labels.ofLabels?]
  simp [hne]
  exact hv

/-- A dotted label sequence is a domain name when it is short enough. -/
theorem Labels.isDomainName (x : Labels) (h : x.toChars.length ≤ 255) :
    isDomainName x.toChars = true :=
  isDomainName_joinDots _ x.ne x.valid h

/-- Removes a final literal label. -/
def stripLastLit? (kw : List Char) (pre : List (List Char)) : Option (List (List Char)) :=
  if pre.getLast? = some kw then some pre.dropLast else none

theorem stripLastLit?_concat (kw : List Char) (xs : List (List Char)) :
    stripLastLit? kw (xs ++ [kw]) = some xs := by
  simp [stripLastLit?]

namespace Fmt

variable {α : Type} (f : Fmt α)

/-- Reads an FQDN `<labels>.<keyword>.<tail>`. -/
def parseIdKw? (kw : String) (two : Bool) (cs : List Char) : Option (Labels × α) :=
  match f.parse? two cs with
  | some (pre, a) =>
    match stripLastLit? (lit kw) pre with
    | some ids => (Labels.ofLabels? ids).map (fun x => (x, a))
    | none => none
  | none => none

theorem parseIdKw?_print (kw : String) (hkw : isDnsLabel (lit kw) = true) (x : Labels) (a : α) :
    f.parseIdKw? kw (f.two a) (f.print (x.labels ++ [lit kw]) a) = some (x, a) := by
  have hv : ∀ l ∈ x.labels ++ [lit kw], isDnsLabel l = true := by
    intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact x.valid l h
    · simp at h; subst h; exact hkw
  simp [parseIdKw?, f.parse?_print _ a hv, stripLastLit?_concat, Labels.ofLabels?_labels]

end Fmt


/-! ## Identity types -/

/-- AMF Set ID: 10 bits. -/
abbrev AmfSetId := Fin (2 ^ 10)
/-- AMF Region ID: 8 bits. -/
abbrev AmfRegionId := Fin (2 ^ 8)
/-- AMF Pointer: 6 bits. -/
abbrev AmfPointer := Fin (2 ^ 6)
/-- 5GS TAC: 24 bits. -/
abbrev Tac24 := Fin (2 ^ 24)
/-- EPS TAC: 16 bits. -/
abbrev Tac16 := Fin (2 ^ 16)

/-- A PLMN with a TAC of `n` bits. -/
structure PlmnTac (n : Nat) where
  plmn : PlmnId
  tac : Fin (2 ^ n)
  deriving DecidableEq, Repr

/-- An AMF Set within a network `N` (a PLMN or an SNPN). -/
structure AmfSetKey (N : Type) where
  net : N
  setId : AmfSetId
  region : AmfRegionId
  deriving DecidableEq, Repr

/-- An AMF instance within a PLMN. -/
structure AmfInstanceKey where
  plmn : PlmnId
  pointer : AmfPointer
  setId : AmfSetId
  region : AmfRegionId
  deriving DecidableEq, Repr

/-- Label validity of the hexadecimal labels used in this module. -/
theorem hexLabel_valid_set (n : Nat) : isDnsLabel (hexLabel "set" 3 n) = true :=
  hexLabel_valid "set" (by decide) (by decide) 3 n (by decide) (by decide)
theorem hexLabel_valid_region (n : Nat) : isDnsLabel (hexLabel "region" 2 n) = true :=
  hexLabel_valid "region" (by decide) (by decide) 2 n (by decide) (by decide)
theorem hexLabel_valid_pt (n : Nat) : isDnsLabel (hexLabel "pt" 2 n) = true :=
  hexLabel_valid "pt" (by decide) (by decide) 2 n (by decide) (by decide)
theorem hexLabel_valid_lb (n : Nat) : isDnsLabel (hexLabel "tac-lb" 2 n) = true :=
  hexLabel_valid "tac-lb" (by decide) (by decide) 2 n (by decide) (by decide)
theorem hexLabel_valid_mb (n : Nat) : isDnsLabel (hexLabel "tac-mb" 2 n) = true :=
  hexLabel_valid "tac-mb" (by decide) (by decide) 2 n (by decide) (by decide)
theorem hexLabel_valid_hb (n : Nat) : isDnsLabel (hexLabel "tac-hb" 2 n) = true :=
  hexLabel_valid "tac-hb" (by decide) (by decide) 2 n (by decide) (by decide)

/-! ## Home Network Domain as a tail (clause 28.2) -/

/-- `5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def homePlmn : Fmt PlmnId where
  tailLen := 5
  maxLen := 33
  tail p := [lit "5gc", mncLabel p.mnc, mccLabel p.mcc, lit "3gppnetwork", lit "org"]
  two p := decide (p.mnc.length = 2)
  parseTail two ls := match ls with
    | [g, m, c, d, o] => do
      expect g (lit "5gc")
      let mnc ← parseMncLabel? two m
      let mcc ← parseMccLabel? c
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      pure ⟨mcc, mnc⟩
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label p := by
    simp +decide [mncLabel_valid, mccLabel_valid, lit]
  tail_len_le p := by simp [joinDots, lit]
  roundtrip p := by
    obtain ⟨mcc, mnc⟩ := p
    simp [parseMncLabel?_mncLabel, parseMccLabel?_mccLabel]

/-- `5gc.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def homeSnpn : Fmt SnpnId where
  tailLen := 6
  maxLen := 48
  tail s := [lit "5gc", nidLabel s.nid, mncLabel s.plmn.mnc, mccLabel s.plmn.mcc,
    lit "3gppnetwork", lit "org"]
  two s := decide (s.plmn.mnc.length = 2)
  parseTail two ls := match ls with
    | [g, n, m, c, d, o] => do
      expect g (lit "5gc")
      let nid ← parseNidLabel? n
      let mnc ← parseMncLabel? two m
      let mcc ← parseMccLabel? c
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      pure ⟨⟨mcc, mnc⟩, nid⟩
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label p := by
    simp +decide [mncLabel_valid, mccLabel_valid, nidLabel_valid, lit]
  tail_len_le p := by simp [joinDots, lit]
  roundtrip s := by
    obtain ⟨⟨mcc, mnc⟩, nid⟩ := s
    simp [parseMncLabel?_mncLabel, parseMccLabel?_mccLabel, parseNidLabel?_nidLabel]

theorem homePlmn_print_nil (p : PlmnId) : homePlmn.print [] p = homeNetworkDomain p := by
  simp [Fmt.print, homePlmn, joinDots, homeNetworkDomain, PlmnId.labels, mncLabel, mccLabel, lit]

theorem homeSnpn_print_nil (s : SnpnId) : homeSnpn.print [] s = snpnHomeNetworkDomain s := by
  simp [Fmt.print, homeSnpn, joinDots, snpnHomeNetworkDomain, PlmnId.labels, mncLabel,
    mccLabel, nidLabel, lit]

/-- Pre-configured or structured, the Home Network Domain of an SNPN is in the domain
name format of RFC 1035 / RFC 1123. -/
@[req "REQ-23003-28.2-003"]
theorem snpnHomeNetworkDomainFor_isDomainName
    (preconfigured : Option {d : List Char // isDomainName d = true}) (s : SnpnId) :
    isDomainName (snpnHomeNetworkDomainFor preconfigured s) = true := by
  cases preconfigured with
  | some d => exact d.property
  | none =>
    change isDomainName (snpnHomeNetworkDomain s) = true
    rw [← homeSnpn_print_nil]
    exact homeSnpn.tail_isDomainName s (by decide)


/-! ## 5GS TAI FQDN (clause 28.3.2.6) -/

/-- `tac-lb<..>.tac-mb<..>.tac-hb<..>.5gstac.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def tai5gs : Fmt (PlmnTac 24) where
  tailLen := 9
  maxLen := 67
  tail t := [hexLabel "tac-lb" 2 (t.tac.val % 256), hexLabel "tac-mb" 2 (t.tac.val / 256 % 256),
    hexLabel "tac-hb" 2 (t.tac.val / 65536), lit "5gstac", lit "5gc",
    mncLabel t.plmn.mnc, mccLabel t.plmn.mcc, lit "3gppnetwork", lit "org"]
  two t := decide (t.plmn.mnc.length = 2)
  parseTail two ls := match ls with
    | [lb, mb, hb, s, g, m, c, d, o] => do
      let lo ← parseHexLabel? "tac-lb" 2 8 lb
      let mi ← parseHexLabel? "tac-mb" 2 8 mb
      let hi ← parseHexLabel? "tac-hb" 2 8 hb
      expect s (lit "5gstac")
      expect g (lit "5gc")
      let mnc ← parseMncLabel? two m
      let mcc ← parseMccLabel? c
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      have h1 := lo.isLt
      have h2 := mi.isLt
      have h3 := hi.isLt
      pure ⟨⟨mcc, mnc⟩, ⟨hi.val * 65536 + mi.val * 256 + lo.val, by omega⟩⟩
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label t := by
    simp +decide [mncLabel_valid, mccLabel_valid, hexLabel_valid_lb, hexLabel_valid_mb,
      hexLabel_valid_hb, lit]
  tail_len_le t := by simp [joinDots, lit]
  roundtrip t := by
    obtain ⟨⟨mcc, mnc⟩, ⟨v, hv⟩⟩ := t
    have hv' : v < 2 ^ 24 := hv
    have e1 := parseHexLabel?_hexLabel "tac-lb" 2 8 (v % 256) (by omega) (by decide)
    have e2 := parseHexLabel?_hexLabel "tac-mb" 2 8 (v / 256 % 256) (by omega) (by decide)
    have e3 := parseHexLabel?_hexLabel "tac-hb" 2 8 (v / 65536) (by omega) (by decide)
    simp [e1, e2, e3, parseMncLabel?_mncLabel, parseMccLabel?_mccLabel, PlmnTac.mk.injEq,
      Fin.ext_iff]
    omega

/-! ## AMF Set, AMF Instance (clauses 28.3.2.7 and 28.3.2.8) -/

/-- `set<AMF Set Id>.region<AMF Region Id>.amfset.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def amfSetPlmn : Fmt (AmfSetKey PlmnId) where
  tailLen := 8
  maxLen := 56
  tail k := [hexLabel "set" 3 k.setId.val, hexLabel "region" 2 k.region.val, lit "amfset",
    lit "5gc", mncLabel k.net.mnc, mccLabel k.net.mcc, lit "3gppnetwork", lit "org"]
  two k := decide (k.net.mnc.length = 2)
  parseTail two ls := match ls with
    | [s, r, a, g, m, c, d, o] => do
      let setId ← parseHexLabel? "set" 3 10 s
      let region ← parseHexLabel? "region" 2 8 r
      expect a (lit "amfset")
      expect g (lit "5gc")
      let mnc ← parseMncLabel? two m
      let mcc ← parseMccLabel? c
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      pure ⟨⟨mcc, mnc⟩, setId, region⟩
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label t := by
    simp +decide [mncLabel_valid, mccLabel_valid, hexLabel_valid_set, hexLabel_valid_region, lit]
  tail_len_le t := by simp [joinDots, lit]
  roundtrip k := by
    obtain ⟨⟨mcc, mnc⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ := k
    have e1 := parseHexLabel?_hexLabel "set" 3 10 a ha (by decide)
    have e2 := parseHexLabel?_hexLabel "region" 2 8 b hb (by decide)
    simp [e1, e2, parseMncLabel?_mncLabel, parseMccLabel?_mccLabel]

/-- `set<..>.region<..>.amfset.5gc.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def amfSetSnpn : Fmt (AmfSetKey SnpnId) where
  tailLen := 9
  maxLen := 71
  tail k := [hexLabel "set" 3 k.setId.val, hexLabel "region" 2 k.region.val, lit "amfset",
    lit "5gc", nidLabel k.net.nid, mncLabel k.net.plmn.mnc, mccLabel k.net.plmn.mcc,
    lit "3gppnetwork", lit "org"]
  two k := decide (k.net.plmn.mnc.length = 2)
  parseTail two ls := match ls with
    | [s, r, a, g, n, m, c, d, o] => do
      let setId ← parseHexLabel? "set" 3 10 s
      let region ← parseHexLabel? "region" 2 8 r
      expect a (lit "amfset")
      expect g (lit "5gc")
      let nid ← parseNidLabel? n
      let mnc ← parseMncLabel? two m
      let mcc ← parseMccLabel? c
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      pure ⟨⟨⟨mcc, mnc⟩, nid⟩, setId, region⟩
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label t := by
    simp +decide [mncLabel_valid, mccLabel_valid, nidLabel_valid, hexLabel_valid_set,
      hexLabel_valid_region, lit]
  tail_len_le t := by simp [joinDots, lit]
  roundtrip k := by
    obtain ⟨⟨⟨mcc, mnc⟩, nid⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ := k
    have e1 := parseHexLabel?_hexLabel "set" 3 10 a ha (by decide)
    have e2 := parseHexLabel?_hexLabel "region" 2 8 b hb (by decide)
    simp [e1, e2, parseMncLabel?_mncLabel, parseMccLabel?_mccLabel, parseNidLabel?_nidLabel]

/-- `pt<AMF Pointer>.set<AMF Set Id>.region<AMF Region Id>.amfi.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def amfInstance : Fmt AmfInstanceKey where
  tailLen := 9
  maxLen := 59
  tail k := [hexLabel "pt" 2 k.pointer.val, hexLabel "set" 3 k.setId.val,
    hexLabel "region" 2 k.region.val, lit "amfi", lit "5gc", mncLabel k.plmn.mnc,
    mccLabel k.plmn.mcc, lit "3gppnetwork", lit "org"]
  two k := decide (k.plmn.mnc.length = 2)
  parseTail two ls := match ls with
    | [p, s, r, a, g, m, c, d, o] => do
      let pointer ← parseHexLabel? "pt" 2 6 p
      let setId ← parseHexLabel? "set" 3 10 s
      let region ← parseHexLabel? "region" 2 8 r
      expect a (lit "amfi")
      expect g (lit "5gc")
      let mnc ← parseMncLabel? two m
      let mcc ← parseMccLabel? c
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      pure ⟨⟨mcc, mnc⟩, pointer, setId, region⟩
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label t := by
    simp +decide [mncLabel_valid, mccLabel_valid, hexLabel_valid_pt, hexLabel_valid_set,
      hexLabel_valid_region, lit]
  tail_len_le t := by simp [joinDots, lit]
  roundtrip k := by
    obtain ⟨⟨mcc, mnc⟩, ⟨p, hp⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ := k
    have e0 := parseHexLabel?_hexLabel "pt" 2 6 p hp (by decide)
    have e1 := parseHexLabel?_hexLabel "set" 3 10 a ha (by decide)
    have e2 := parseHexLabel?_hexLabel "region" 2 8 b hb (by decide)
    simp [e0, e1, e2, parseMncLabel?_mncLabel, parseMccLabel?_mccLabel]


/-! ## SMF Set (clause 28.3.2.9) -/

/-- An SMF Set within a network `N`: the `<Set Id>` is the Set ID part of the NF
Set ID (clause 28.12), a string such that `set<Set Id>` is a DNS label. -/
structure SmfSetKey (N : Type) where
  net : N
  setId : List Char
  valid : isDnsLabel (lit "set" ++ setId) = true

instance {N : Type} [DecidableEq N] : DecidableEq (SmfSetKey N) := fun a b =>
  if h : a.net = b.net ∧ a.setId = b.setId then
    isTrue (by obtain ⟨n, s, v⟩ := a; obtain ⟨n', s', v'⟩ := b; simp_all)
  else isFalse (by intro e; subst e; exact h ⟨rfl, rfl⟩)

/-- Reads `set<Set Id>` as a valid label. -/
def parseSetIdLabel? (l : List Char) : Option { s : List Char // isDnsLabel (lit "set" ++ s) = true } :=
  match stripPrefix? (lit "set") l with
  | some r => if h : isDnsLabel (lit "set" ++ r) = true then some ⟨r, h⟩ else none
  | none => none

theorem parseSetIdLabel?_cat (s : List Char) (h : isDnsLabel (lit "set" ++ s) = true) :
    parseSetIdLabel? (lit "set" ++ s) = some ⟨s, h⟩ := by
  simp [parseSetIdLabel?, stripPrefix?_append, h]

/-- `set<Set Id>.smfset.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def smfSetPlmn : Fmt (SmfSetKey PlmnId) where
  tailLen := 7
  maxLen := 104
  tail k := [lit "set" ++ k.setId, lit "smfset", lit "5gc", mncLabel k.net.mnc,
    mccLabel k.net.mcc, lit "3gppnetwork", lit "org"]
  two k := decide (k.net.mnc.length = 2)
  parseTail two ls := match ls with
    | [s, a, g, m, c, d, o] => do
      let id ← parseSetIdLabel? s
      expect a (lit "smfset")
      expect g (lit "5gc")
      let mnc ← parseMncLabel? two m
      let mcc ← parseMccLabel? c
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      pure ⟨⟨mcc, mnc⟩, id.val, id.property⟩
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label k := by
    have hv : isDnsLabel ('s' :: 'e' :: 't' :: k.setId) = true := by simpa [lit] using k.valid
    simp +decide [mncLabel_valid, mccLabel_valid, hv, lit]
  tail_len_le k := by
    have := isDnsLabel_length_le k.valid
    simp [joinDots, lit] at this ⊢
    omega
  roundtrip k := by
    obtain ⟨⟨mcc, mnc⟩, s, hs⟩ := k
    have e := parseSetIdLabel?_cat s hs
    simp [lit] at e
    simp [lit, e, parseMncLabel?_mncLabel, parseMccLabel?_mccLabel]

/-- `set<Set Id>.smfset.5gc.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def smfSetSnpn : Fmt (SmfSetKey SnpnId) where
  tailLen := 8
  maxLen := 119
  tail k := [lit "set" ++ k.setId, lit "smfset", lit "5gc", nidLabel k.net.nid,
    mncLabel k.net.plmn.mnc, mccLabel k.net.plmn.mcc, lit "3gppnetwork", lit "org"]
  two k := decide (k.net.plmn.mnc.length = 2)
  parseTail two ls := match ls with
    | [s, a, g, n, m, c, d, o] => do
      let id ← parseSetIdLabel? s
      expect a (lit "smfset")
      expect g (lit "5gc")
      let nid ← parseNidLabel? n
      let mnc ← parseMncLabel? two m
      let mcc ← parseMccLabel? c
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      pure ⟨⟨⟨mcc, mnc⟩, nid⟩, id.val, id.property⟩
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label k := by
    have hv : isDnsLabel ('s' :: 'e' :: 't' :: k.setId) = true := by simpa [lit] using k.valid
    simp +decide [mncLabel_valid, mccLabel_valid, nidLabel_valid, hv, lit]
  tail_len_le k := by
    have := isDnsLabel_length_le k.valid
    simp [joinDots, lit] at this ⊢
    omega
  roundtrip k := by
    obtain ⟨⟨⟨mcc, mnc⟩, nid⟩, s, hs⟩ := k
    have e := parseSetIdLabel?_cat s hs
    simp [lit] at e
    simp [lit, e, parseMncLabel?_mncLabel, parseMccLabel?_mccLabel, parseNidLabel?_nidLabel]

/-! ## 5G DDNMF FQDN (clause 28.3.2.11) and OCS home network domain (clause 25.2) -/

/-- `ddnmf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
def ddnmf : Fmt PlmnId where
  tailLen := 7
  maxLen := 43
  tail p := [lit "ddnmf", lit "5gc", mncLabel p.mnc, mccLabel p.mcc, lit "pub",
    lit "3gppnetwork", lit "org"]
  two p := decide (p.mnc.length = 2)
  parseTail two ls := match ls with
    | [a, g, m, c, u, d, o] => do
      expect a (lit "ddnmf")
      expect g (lit "5gc")
      let mnc ← parseMncLabel? two m
      let mcc ← parseMccLabel? c
      expect u (lit "pub")
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      pure ⟨mcc, mnc⟩
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label p := by
    simp +decide [mncLabel_valid, mccLabel_valid, lit]
  tail_len_le p := by simp [joinDots, lit]
  roundtrip p := by
    obtain ⟨mcc, mnc⟩ := p
    simp [parseMncLabel?_mncLabel, parseMccLabel?_mccLabel]

/-- `ocs.mnc<MNC>.mcc<MCC>.3gppnetwork.org` (no `5gc` label, clause 25.2). -/
def ocs : Fmt PlmnId where
  tailLen := 5
  maxLen := 33
  tail p := [lit "ocs", mncLabel p.mnc, mccLabel p.mcc, lit "3gppnetwork", lit "org"]
  two p := decide (p.mnc.length = 2)
  parseTail two ls := match ls with
    | [a, m, c, d, o] => do
      expect a (lit "ocs")
      let mnc ← parseMncLabel? two m
      let mcc ← parseMccLabel? c
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      pure ⟨mcc, mnc⟩
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label p := by
    simp +decide [mncLabel_valid, mccLabel_valid, lit]
  tail_len_le p := by simp [joinDots, lit]
  roundtrip p := by
    obtain ⟨mcc, mnc⟩ := p
    simp [parseMncLabel?_mncLabel, parseMccLabel?_mccLabel]


/-! ## Padding lemmas shared by all formats -/

/-- A two digit MNC is printed in every FQDN with one `0` inserted at the left. -/
theorem mncLabel_two (a b : Digit) :
    mncLabel (.two a b) = lit "mnc" ++ digitsToChars [0, a, b] := rfl

/-- A three digit MNC is printed unchanged. -/
theorem mncLabel_three (a b c : Digit) :
    mncLabel (.three a b c) = lit "mnc" ++ digitsToChars [a, b, c] := rfl

/-- The MNC and MCC labels have exactly three digits. -/
theorem mnc_mcc_three_digits (m : Mnc) (c : Mcc) :
    m.toChars3.length = 3 ∧ c.toChars.length = 3 :=
  ⟨mnc_toChars3_length m, mcc_toChars_length c⟩

/-- A hexadecimal label field has exactly `w` digits: shorter values get `0` digits
inserted at the left side. -/
theorem hexLabel_fixed_width (w n : Nat) :
    (hexFixed w n).length = w := hexFixed_length w n

theorem hexLabel_zero_padded : hexFixed 2 1 = ['0', '1'] ∧ hexFixed 3 1 = ['0', '0', '1'] := by
  decide

/-! ## Domain-name validity helpers -/

theorem joinDots_append_singleton (xs : List (List Char)) (l : List Char) (h : xs ≠ []) :
    (joinDots (xs ++ [l])).length = (joinDots xs).length + 1 + l.length := by
  rw [joinDots_append xs [l] h (by simp)]
  simp [joinDots]
  omega

namespace Fmt
variable {α : Type} (f : Fmt α)

theorem print_idKw_isDomainName (kw : String) (hkw : isDnsLabel (lit kw) = true)
    (x : Labels) (a : α)
    (hlen : x.toChars.length + 1 + (lit kw).length + 1 + f.maxLen ≤ 255) :
    isDomainName (f.print (x.labels ++ [lit kw]) a) = true := by
  apply f.print_isDomainName _ a (by simp [x.ne])
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact x.valid l h
    · simp at h; subst h; exact hkw
  · rw [joinDots_append_singleton _ _ x.ne]
    unfold Labels.toChars at hlen
    omega

end Fmt

/-! ## NRF and NSSF FQDN, API root (clauses 28.3.2.3 and 28.3.2.4) -/

/-- `<nf>.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`: the Home Network Domain of the PLMN
prefixed with the label of the network function. -/
def nfFqdn (nf : String) (p : PlmnId) : List Char := homePlmn.print [lit nf] p

/-- The same for an SNPN: `<nf>.5gc.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def nfFqdnSnpn (nf : String) (s : SnpnId) : List Char := homeSnpn.print [lit nf] s

theorem nfFqdn_eq (nf : String) (p : PlmnId) :
    nfFqdn nf p = lit nf ++ '.' :: homeNetworkDomain p := by
  rw [nfFqdn, homePlmn.print_prefix _ p (by simp), homePlmn_print_nil]
  simp [joinDots]

theorem nfFqdnSnpn_eq (nf : String) (s : SnpnId) :
    nfFqdnSnpn nf s = lit nf ++ '.' :: snpnHomeNetworkDomain s := by
  rw [nfFqdnSnpn, homeSnpn.print_prefix _ s (by simp), homeSnpn_print_nil]
  simp [joinDots]

/-- Reads an NF FQDN of a PLMN. -/
def parseNfFqdn? (nf : String) (two : Bool) (cs : List Char) : Option PlmnId :=
  homePlmn.parseExact? [lit nf] two cs

/-- Reads an NF FQDN of an SNPN. -/
def parseNfFqdnSnpn? (nf : String) (two : Bool) (cs : List Char) : Option SnpnId :=
  homeSnpn.parseExact? [lit nf] two cs

theorem parseNfFqdn?_nfFqdn (nf : String) (h : isDnsLabel (lit nf) = true) (p : PlmnId) :
    parseNfFqdn? nf (decide (p.mnc.length = 2)) (nfFqdn nf p) = some p :=
  homePlmn.parseExact?_print [lit nf] p (by simpa using h)

theorem parseNfFqdnSnpn?_nfFqdnSnpn (nf : String) (h : isDnsLabel (lit nf) = true) (s : SnpnId) :
    parseNfFqdnSnpn? nf (decide (s.plmn.mnc.length = 2)) (nfFqdnSnpn nf s) = some s :=
  homeSnpn.parseExact?_print [lit nf] s (by simpa using h)

/-- Different PLMNs (with the same MNC length) have different NF FQDNs: the FQDN
identifies the PLMN. -/
theorem nfFqdn_injective (nf : String) (h : isDnsLabel (lit nf) = true) {p q : PlmnId}
    (hl : p.mnc.length = q.mnc.length) (he : nfFqdn nf p = nfFqdn nf q) : p = q := by
  have := homePlmn.print_injective (by simpa using h) (by simpa using h)
    (by simp [homePlmn, hl]) he
  exact this.2

/-- NRF FQDN of a PLMN (clause 28.3.2.3.2). -/
def nrfFqdn (p : PlmnId) : List Char := nfFqdn "nrf" p

/-- NRF FQDN of an SNPN for scenarios where the NID is available. -/
def nrfFqdnSnpn (s : SnpnId) : List Char := nfFqdnSnpn "nrf" s

/-- The NRF FQDN of an SNPN: the one pre-configured in the NF if there is one. Otherwise
the SUPI type decides how it is constructed (clause 28.3.2.3.2): for an IMSI the NID is
not available and the NRF is the one of the PLMN that owns the MCC and MNC; for another
SUPI type (for example an NSI) with NID the SNPN NRF FQDN is used. -/
@[req "REQ-23003-28.3.2.3.2-003"]
def nrfFqdnForSupi (preconfigured : Option (List Char)) (supiIsImsi : Bool) (s : SnpnId) :
    List Char :=
  preconfigured.getD (if supiIsImsi then nrfFqdn s.plmn else nrfFqdnSnpn s)

/-- For an NSI-style SUPI (`user@operator.com`) the NRF is `nrf.operator.com`. -/
def nrfFqdnOfRealm (realm : List Char) : List Char := lit "nrf" ++ '.' :: realm

/-- NSSF FQDN of a PLMN (clause 28.3.2.4.2). -/
def nssfFqdn (p : PlmnId) : List Char := nfFqdn "nssf" p

/-- The constructed NSSF FQDN of an SNPN. -/
def nssfFqdnSnpn (s : SnpnId) : List Char := nfFqdnSnpn "nssf" s

/-- The NSSF FQDN of an SNPN used by an NF: the one pre-configured in the NF if there is
one, otherwise the constructed one. -/
@[req "REQ-23003-28.3.2.4.2-003"]
def nssfFqdnSnpnFor (preconfigured : Option (List Char)) (s : SnpnId) : List Char :=
  preconfigured.getD (nssfFqdnSnpn s)

/-- The NRF FQDN is the Home Network Domain Name of the PLMN prefixed with the label `nrf.`. -/
@[req "REQ-23003-28.3.2.3.2-001"]
theorem nrfFqdn_eq (p : PlmnId) : nrfFqdn p = "nrf.".toList ++ homeNetworkDomain p := by
  rw [nrfFqdn, nfFqdn_eq]; rfl

/-- The NSSF FQDN is the Home Network Domain Name prefixed with the label `nssf.`. -/
@[req "REQ-23003-28.3.2.4.2-001"]
theorem nssfFqdn_eq (p : PlmnId) : nssfFqdn p = "nssf.".toList ++ homeNetworkDomain p := by
  rw [nssfFqdn, nfFqdn_eq]; rfl

theorem nrfFqdnSnpn_eq (s : SnpnId) :
    nrfFqdnSnpn s = "nrf.".toList ++ snpnHomeNetworkDomain s := by
  rw [nrfFqdnSnpn, nfFqdnSnpn_eq]; rfl

theorem nssfFqdnSnpn_eq (s : SnpnId) :
    nssfFqdnSnpn s = "nssf.".toList ++ snpnHomeNetworkDomain s := by
  rw [nssfFqdnSnpn, nfFqdnSnpn_eq]; rfl

/-- IMSI based discovery: the NRF FQDN of an SNPN is the one of the PLMN. -/
theorem nrfFqdnForSupi_imsi (s : SnpnId) : nrfFqdnForSupi none true s = nrfFqdn s.plmn := rfl

theorem nrfFqdnForSupi_other (s : SnpnId) : nrfFqdnForSupi none false s = nrfFqdnSnpn s := rfl

/-- Reads an NRF FQDN. -/
def parseNrfFqdn? (two : Bool) (cs : List Char) : Option PlmnId := parseNfFqdn? "nrf" two cs

theorem parseNrfFqdn?_nrfFqdn (p : PlmnId) :
    parseNrfFqdn? (decide (p.mnc.length = 2)) (nrfFqdn p) = some p :=
  parseNfFqdn?_nfFqdn "nrf" (by decide) p

/-- Reads an NSSF FQDN. -/
def parseNssfFqdn? (two : Bool) (cs : List Char) : Option PlmnId := parseNfFqdn? "nssf" two cs

theorem parseNssfFqdn?_nssfFqdn (p : PlmnId) :
    parseNssfFqdn? (decide (p.mnc.length = 2)) (nssfFqdn p) = some p :=
  parseNfFqdn?_nfFqdn "nssf" (by decide) p

theorem parseNrfFqdnSnpn?_nrfFqdnSnpn (s : SnpnId) :
    parseNfFqdnSnpn? "nrf" (decide (s.plmn.mnc.length = 2)) (nrfFqdnSnpn s) = some s :=
  parseNfFqdnSnpn?_nfFqdnSnpn "nrf" (by decide) s

theorem parseNssfFqdnSnpn?_nssfFqdnSnpn (s : SnpnId) :
    parseNfFqdnSnpn? "nssf" (decide (s.plmn.mnc.length = 2)) (nssfFqdnSnpn s) = some s :=
  parseNfFqdnSnpn?_nfFqdnSnpn "nssf" (by decide) s

theorem nrfFqdn_isDomainName (p : PlmnId) : isDomainName (nrfFqdn p) = true :=
  homePlmn.print_isDomainName _ p (by simp) (by decide) (by decide)

theorem nssfFqdn_isDomainName (p : PlmnId) : isDomainName (nssfFqdn p) = true :=
  homePlmn.print_isDomainName _ p (by simp) (by decide) (by decide)

theorem nrfFqdnSnpn_isDomainName (s : SnpnId) : isDomainName (nrfFqdnSnpn s) = true :=
  homeSnpn.print_isDomainName _ s (by simp) (by decide) (by decide)

theorem nssfFqdnSnpn_isDomainName (s : SnpnId) : isDomainName (nssfFqdnSnpn s) = true :=
  homeSnpn.print_isDomainName _ s (by simp) (by decide) (by decide)

/-- The PLMN level NRF an NF of PLMN `home` registers with and queries to discover other
NF instances: the one provisioned into the NF if there is one, otherwise the
self-constructed NRF FQDN (clause 28.3.2.3.1). For another PLMN, that NRF constructs the
FQDN of the target NRF (`vnrfSelfConstruct`). -/
@[req "REQ-23003-28.3.2.3.1-001" "REQ-23003-28.3.2.3.1-002"]
def nrfTarget (home : PlmnId) (provisioned : Option (List Char)) : List Char :=
  provisioned.getD (nrfFqdn home)

/-- The vNSSF reaches the hNSSF at the NSSF FQDN of the home PLMN (clause 28.3.2.4.1). -/
def nssfRoamingTarget (hplmn : PlmnId) : List Char := nssfFqdn hplmn

/-- An API root (TS 29.501): scheme `https`, an authority, an optional port and an
optional API prefix. -/
structure ApiRoot where
  authority : List Char
  port : Option Nat := none
  apiPrefix : Option (List Char) := none

namespace ApiRoot

/-- The effective port: the default port of the `https` scheme is 443. -/
def effectivePort (r : ApiRoot) : Nat := r.port.getD 443

/-- The text of the API root: `https://<authority>[:<port>][/<prefix>]/`. -/
def toChars (r : ApiRoot) : List Char :=
  lit "https://" ++ r.authority ++
    (match r.port with | none => [] | some n => ':' :: (toString n).toList) ++
    (match r.apiPrefix with | none => [] | some p => '/' :: p) ++ ['/']

/-- Reads the derived API root `https://<authority>/`. -/
def parseDerived? (cs : List Char) : Option (List Char) :=
  match stripPrefix? (lit "https://") cs with
  | some r => if r.getLast? = some '/' then some r.dropLast else none
  | none => none

end ApiRoot

/-- The API root derived by a vNRF or vNSSF in absence of local configuration: the
authority is the NF FQDN, the scheme is `https`, the port is the default one and the
optional API prefix is not used. -/
def derivedApiRoot (authority : List Char) : ApiRoot := { authority := authority }

theorem derivedApiRoot_defaults (a : List Char) :
    (derivedApiRoot a).port = none ∧ (derivedApiRoot a).apiPrefix = none ∧
    (derivedApiRoot a).effectivePort = 443 := ⟨rfl, rfl, rfl⟩

theorem derivedApiRoot_toChars (a : List Char) :
    (derivedApiRoot a).toChars = lit "https://" ++ a ++ ['/'] := by
  simp [derivedApiRoot, ApiRoot.toChars]

theorem parseDerived?_toChars (a : List Char) :
    ApiRoot.parseDerived? (derivedApiRoot a).toChars = some a := by
  rw [derivedApiRoot_toChars]
  simp only [ApiRoot.parseDerived?, List.append_assoc, stripPrefix?_append]
  simp

/-- The API root of the hNRF services. -/
def nrfApiRoot (p : PlmnId) : ApiRoot := derivedApiRoot (nrfFqdn p)

/-- The API root of the hNSSF services. -/
def nssfApiRoot (p : PlmnId) : ApiRoot := derivedApiRoot (nssfFqdn p)

/-- A vNRF that has not obtained the NRF FQDN of the target PLMN constructs that FQDN
and the hNRF URI itself. -/
@[req "REQ-23003-28.3.2.3.1-003"]
def vnrfSelfConstruct (obtained : Option (List Char)) (target : PlmnId) :
    Option (List Char × ApiRoot) :=
  match obtained with
  | none => some (nrfFqdn target, nrfApiRoot target)
  | some _ => none

/-- Without other local configuration in the vNRF, the API root of the hNRF is the one
derived from its FQDN. -/
@[req "REQ-23003-28.3.2.3.3-001"]
def hNrfApiRoot (configured : Option ApiRoot) (p : PlmnId) : ApiRoot :=
  configured.getD (nrfApiRoot p)

/-- Without other local configuration in the vNSSF, the API root of the hNSSF is the one
derived from its FQDN. -/
@[req "REQ-23003-28.3.2.4.3-001"]
def hNssfApiRoot (configured : Option ApiRoot) (p : PlmnId) : ApiRoot :=
  configured.getD (nssfApiRoot p)

theorem nrfApiRoot_parse (p : PlmnId) :
    (ApiRoot.parseDerived? (nrfApiRoot p).toChars).bind
      (parseNrfFqdn? (decide (p.mnc.length = 2))) = some p := by
  simp [nrfApiRoot, parseDerived?_toChars, parseNrfFqdn?_nrfFqdn]

theorem nssfApiRoot_parse (p : PlmnId) :
    (ApiRoot.parseDerived? (nssfApiRoot p).toChars).bind
      (parseNssfFqdn? (decide (p.mnc.length = 2))) = some p := by
  simp [nssfApiRoot, parseDerived?_toChars, parseNssfFqdn?_nssfFqdn]

/-- The default API root of the services of a vNRF/vNSSF peer is a URI without port,
without API prefix and with scheme `https`. -/
@[req "REQ-23003-28.3.2.3.3-006" "REQ-23003-28.3.2.4.3-006"]
theorem apiRoot_example :
    String.ofList (nrfApiRoot ⟨⟨0, 1, 2⟩, .three 3 4 5⟩).toChars =
      "https://nrf.5gc.mnc345.mcc012.3gppnetwork.org/" ∧
    String.ofList (nssfApiRoot ⟨⟨0, 1, 2⟩, .three 3 4 5⟩).toChars =
      "https://nssf.5gc.mnc345.mcc012.3gppnetwork.org/" := by
  decide


/-! ## AMF Name FQDN (clause 28.3.2.5) -/

/-- `<AMF-id>.amf.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`, with an `<AMF-id>` of at
least one label. -/
def amfNameFqdn (id : Labels) (p : PlmnId) : List Char :=
  homePlmn.print (id.labels ++ [lit "amf"]) p

/-- `<AMF-id>.amf.5gc.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org` within an SNPN. -/
def amfNameFqdnSnpn (id : Labels) (s : SnpnId) : List Char :=
  homeSnpn.print (id.labels ++ [lit "amf"]) s

/-- The AMF Name FQDN of an SNPN used by an NF: the one pre-configured in the NF if there
is one, otherwise the constructed one. -/
@[req "REQ-23003-28.3.2.5-006"]
def amfNameFqdnSnpnFor (preconfigured : Option (List Char)) (id : Labels) (s : SnpnId) :
    List Char :=
  preconfigured.getD (amfNameFqdnSnpn id s)

/-- Reads an AMF Name FQDN of a PLMN. -/
def parseAmfName? (two : Bool) (cs : List Char) : Option (Labels × PlmnId) :=
  homePlmn.parseIdKw? "amf" two cs

/-- Reads an AMF Name FQDN of an SNPN. -/
def parseAmfNameSnpn? (two : Bool) (cs : List Char) : Option (Labels × SnpnId) :=
  homeSnpn.parseIdKw? "amf" two cs

theorem parseAmfName?_amfNameFqdn (id : Labels) (p : PlmnId) :
    parseAmfName? (decide (p.mnc.length = 2)) (amfNameFqdn id p) = some (id, p) :=
  homePlmn.parseIdKw?_print "amf" (by decide) id p

theorem parseAmfNameSnpn?_amfNameFqdnSnpn (id : Labels) (s : SnpnId) :
    parseAmfNameSnpn? (decide (s.plmn.mnc.length = 2)) (amfNameFqdnSnpn id s) = some (id, s) :=
  homeSnpn.parseIdKw?_print "amf" (by decide) id s

/-- The AMF Name FQDN uniquely identifies an AMF: the AMF-id and the PLMN are
recovered from it. -/
@[req "REQ-23003-28.3.2.5-001"]
theorem amfNameFqdn_injective {id id' : Labels} {p q : PlmnId}
    (hn : p.mcc = q.mcc → ¬ Mnc.Overlaps p.mnc q.mnc) (h : amfNameFqdn id p = amfNameFqdn id' q) :
    id = id' ∧ p = q := by
  have hw : ∀ (i : Labels) (r : PlmnId), amfNameFqdn i r = amfNameFqdn i r.widen := by
    intro i r
    obtain ⟨c, m⟩ := r
    cases m <;> rfl
  have hlen : p.widen.mnc.length = q.widen.mnc.length := by
    obtain ⟨c, m⟩ := p
    obtain ⟨d, n⟩ := q
    cases m <;> cases n <;> rfl
  have e1 := parseAmfName?_amfNameFqdn id p.widen
  have e2 := parseAmfName?_amfNameFqdn id' q.widen
  rw [← hw, h, hlen, hw] at e1
  have := Option.some.inj (e1.symm.trans e2)
  exact ⟨congrArg Prod.fst this, PlmnId.eq_of_widen_eq hn (congrArg Prod.snd this)⟩

theorem amfNameFqdn_isDomainName (id : Labels) (p : PlmnId)
    (hlen : id.toChars.length + 4 + 1 + 33 ≤ 255) :
    isDomainName (amfNameFqdn id p) = true :=
  homePlmn.print_idKw_isDomainName "amf" (by decide) id p (by
    have h33 : homePlmn.maxLen = 33 := rfl
    simp only [lit, h33]; simp at hlen ⊢; omega)

/-! ## 5GS TAI FQDN (clause 28.3.2.6) -/

/-- The 5GS TAI FQDN. -/
def taiFqdn (t : PlmnTac 24) : List Char := tai5gs.print [] t

theorem parseTaiFqdn (t : PlmnTac 24) :
    tai5gs.parseExact? [] (decide (t.plmn.mnc.length = 2)) (taiFqdn t) = some t :=
  tai5gs.parseExact?_print [] t (by simp)

/-- Different 5GS TAIs (with the same MNC length) have different TAI FQDNs. -/
theorem taiFqdn_injective {t u : PlmnTac 24} (hl : t.plmn.mnc.length = u.plmn.mnc.length)
    (h : taiFqdn t = taiFqdn u) : t = u :=
  (tai5gs.print_injective (by simp) (by simp) (by simp [tai5gs, hl]) h).2

theorem taiFqdn_isDomainName (t : PlmnTac 24) : isDomainName (taiFqdn t) = true :=
  tai5gs.tail_isDomainName t (by decide)

/-! ## AMF Set and AMF Instance (clauses 28.3.2.7 and 28.3.2.8) -/

/-- The subdomain of the AMF Sets of a PLMN: `amfset` before the Home Network Domain. -/
@[req "REQ-23003-28.3.2.7-001"]
def amfSetSubdomain (p : PlmnId) : List Char := lit "amfset" ++ '.' :: homeNetworkDomain p

/-- The AMF Set FQDN of a PLMN. -/
def amfSetFqdn (k : AmfSetKey PlmnId) : List Char := amfSetPlmn.print [] k

/-- The AMF Set FQDN of an SNPN with a NID. -/
def amfSetFqdnSnpn (k : AmfSetKey SnpnId) : List Char := amfSetSnpn.print [] k

/-- An AMF Set of an SNPN identified by an SNPN domain name pre-configured in the NF:
`set<AMF Set Id>.region<AMF Region Id>.amfset.<SNPN domain name>`. -/
def amfSetFqdnDomain (setId : AmfSetId) (region : AmfRegionId) (dom : Labels) : List Char :=
  joinDots ([hexLabel "set" 3 setId.val, hexLabel "region" 2 region.val, lit "amfset"] ++ dom.labels)

/-- Reads the SNPN domain name variant. -/
def parseAmfSetFqdnDomain? (cs : List Char) : Option (AmfSetId × AmfRegionId × Labels) :=
  match cs.splitOn '.' with
  | s :: r :: a :: rest => do
    let setId ← parseHexLabel? "set" 3 10 s
    let region ← parseHexLabel? "region" 2 8 r
    expect a (lit "amfset")
    let dom ← Labels.ofLabels? rest
    pure (setId, region, dom)
  | _ => none

theorem parseAmfSetFqdnDomain?_amfSetFqdnDomain (setId : AmfSetId) (region : AmfRegionId)
    (dom : Labels) :
    parseAmfSetFqdnDomain? (amfSetFqdnDomain setId region dom) = some (setId, region, dom) := by
  have hne : [hexLabel "set" 3 setId.val, hexLabel "region" 2 region.val, lit "amfset"] ++
      dom.labels ≠ [] := by simp
  have hsplit := splitOn_joinDots _ hne (by
    intro l hl
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with (rfl | rfl | rfl) | hl
    · exact noDot_of_isDnsLabel (hexLabel_valid_set _)
    · exact noDot_of_isDnsLabel (hexLabel_valid_region _)
    · exact noDot_of_isDnsLabel (by decide)
    · exact noDot_of_isDnsLabel (dom.valid l hl))
  have e1 := parseHexLabel?_hexLabel "set" 3 10 setId.val setId.isLt (by decide)
  have e2 := parseHexLabel?_hexLabel "region" 2 8 region.val region.isLt (by decide)
  simp only [parseAmfSetFqdnDomain?, amfSetFqdnDomain]
  rw [hsplit]
  simp [e1, e2, Labels.ofLabels?_labels]

/-- The AMF Instance FQDN. -/
def amfInstanceFqdn (k : AmfInstanceKey) : List Char := amfInstance.print [] k

/-- The AMF Instance FQDN uniquely identifies an AMF instance, when the MNCs of one MCC do
not overlap (clause 2.2). -/
@[req "REQ-23003-28.3.2.8-001"]
theorem amfInstanceFqdn_injective {k l : AmfInstanceKey}
    (hn : k.plmn.mcc = l.plmn.mcc → ¬ Mnc.Overlaps k.plmn.mnc l.plmn.mnc)
    (h : amfInstanceFqdn k = amfInstanceFqdn l) : k = l := by
  have hw : ∀ x : AmfInstanceKey,
      amfInstanceFqdn x = amfInstanceFqdn { x with plmn := x.plmn.widen } := by
    intro x
    obtain ⟨⟨c, m⟩, i, s, r⟩ := x
    cases m <;> rfl
  have hlen : k.plmn.widen.mnc.length = l.plmn.widen.mnc.length := by
    obtain ⟨⟨_, m⟩, _, _, _⟩ := k
    obtain ⟨⟨_, n⟩, _, _, _⟩ := l
    cases m <;> cases n <;> rfl
  rw [hw k, hw l] at h
  have e := (amfInstance.print_injective (a := { k with plmn := k.plmn.widen })
    (a' := { l with plmn := l.plmn.widen }) (by simp) (by simp) (by simp [amfInstance, hlen]) h).2
  obtain ⟨p, i, s, r⟩ := k
  obtain ⟨q, i', s', r'⟩ := l
  simp only [AmfInstanceKey.mk.injEq] at e ⊢
  exact ⟨PlmnId.eq_of_widen_eq hn e.1, e.2.1, e.2.2.1, e.2.2.2⟩

theorem amfSetFqdn_injective {k l : AmfSetKey PlmnId}
    (hl : k.net.mnc.length = l.net.mnc.length) (h : amfSetFqdn k = amfSetFqdn l) : k = l :=
  (amfSetPlmn.print_injective (by simp) (by simp) (by simp [amfSetPlmn, hl]) h).2

theorem amfSetFqdnSnpn_injective {k l : AmfSetKey SnpnId}
    (hl : k.net.plmn.mnc.length = l.net.plmn.mnc.length)
    (h : amfSetFqdnSnpn k = amfSetFqdnSnpn l) : k = l :=
  (amfSetSnpn.print_injective (by simp) (by simp) (by simp [amfSetSnpn, hl]) h).2

theorem amfSetFqdn_isDomainName (k : AmfSetKey PlmnId) : isDomainName (amfSetFqdn k) = true :=
  amfSetPlmn.tail_isDomainName k (by decide)

theorem amfSetFqdnSnpn_isDomainName (k : AmfSetKey SnpnId) :
    isDomainName (amfSetFqdnSnpn k) = true :=
  amfSetSnpn.tail_isDomainName k (by decide)

theorem amfInstanceFqdn_isDomainName (k : AmfInstanceKey) :
    isDomainName (amfInstanceFqdn k) = true :=
  amfInstance.tail_isDomainName k (by decide)


/-! ## SMF Set FQDN (clause 28.3.2.9) -/

/-- The SMF Set FQDN of a PLMN: `set<Set Id>.smfset.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def smfSetFqdn (k : SmfSetKey PlmnId) : List Char := smfSetPlmn.print [] k

/-- The SMF Set FQDN of an SNPN with a NID. -/
def smfSetFqdnSnpn (k : SmfSetKey SnpnId) : List Char := smfSetSnpn.print [] k

/-- The SMF Set FQDN of an SNPN identified by a pre-configured SNPN domain name:
`set<Set Id>.smfset.<SNPN domain name>`. -/
def smfSetFqdnDomain (k : SmfSetKey Labels) : List Char :=
  joinDots ([lit "set" ++ k.setId, lit "smfset"] ++ k.net.labels)

/-- Reads the SNPN domain name variant. -/
def parseSmfSetFqdnDomain? (cs : List Char) : Option (SmfSetKey Labels) :=
  match cs.splitOn '.' with
  | s :: a :: rest => do
    let id ← parseSetIdLabel? s
    expect a (lit "smfset")
    let dom ← Labels.ofLabels? rest
    pure ⟨dom, id.val, id.property⟩
  | _ => none

theorem parseSmfSetFqdnDomain?_smfSetFqdnDomain (k : SmfSetKey Labels) :
    parseSmfSetFqdnDomain? (smfSetFqdnDomain k) = some k := by
  obtain ⟨dom, s, hs⟩ := k
  have hv : isDnsLabel ('s' :: 'e' :: 't' :: s) = true := by simpa [lit] using hs
  have hne : [lit "set" ++ s, lit "smfset"] ++ dom.labels ≠ [] := by simp
  have hsplit := splitOn_joinDots _ hne (by
    intro l hl
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with (rfl | rfl) | hl
    · exact noDot_of_isDnsLabel hs
    · exact noDot_of_isDnsLabel (by decide)
    · exact noDot_of_isDnsLabel (dom.valid l hl))
  have e := parseSetIdLabel?_cat s hs
  simp only [parseSmfSetFqdnDomain?, smfSetFqdnDomain]
  rw [hsplit]
  simp [e, Labels.ofLabels?_labels]

theorem smfSetFqdn_injective {k l : SmfSetKey PlmnId}
    (hl : k.net.mnc.length = l.net.mnc.length) (h : smfSetFqdn k = smfSetFqdn l) :
    k.net = l.net ∧ k.setId = l.setId := by
  have := (smfSetPlmn.print_injective (by simp) (by simp) (by simp [smfSetPlmn, hl]) h).2
  subst this; exact ⟨rfl, rfl⟩

theorem smfSetFqdn_isDomainName (k : SmfSetKey PlmnId) : isDomainName (smfSetFqdn k) = true :=
  smfSetPlmn.tail_isDomainName k (by decide)

theorem smfSetFqdnSnpn_isDomainName (k : SmfSetKey SnpnId) :
    isDomainName (smfSetFqdnSnpn k) = true :=
  smfSetSnpn.tail_isDomainName k (by decide)

/-! ## SMSF FQDN (clause 28.3.2.10) and 5G DDNMF FQDN (clause 28.3.2.11) -/

/-- `<label(s) assigned by a PLMN>.smsf.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`, used as
the Diameter identity of an SMSF. -/
def smsfFqdn (ids : Labels) (p : PlmnId) : List Char :=
  homePlmn.print (ids.labels ++ [lit "smsf"]) p

/-- The Diameter realm of an SMSF is the Home Network Domain Name. -/
@[req "REQ-23003-28.3.2.10-004"]
def smsfDiameterRealm (p : PlmnId) : List Char := homeNetworkDomain p

/-- The Diameter realm is the trailing part of the Diameter identity. -/
theorem smsfDiameterRealm_suffix (ids : Labels) (p : PlmnId) :
    smsfDiameterRealm p <:+ smsfFqdn ids p := by
  rw [smsfDiameterRealm, ← homePlmn_print_nil]
  exact homePlmn.print_suffix _ p (by simp)

/-- Reads an SMSF FQDN. -/
def parseSmsfFqdn? (two : Bool) (cs : List Char) : Option (Labels × PlmnId) :=
  homePlmn.parseIdKw? "smsf" two cs

theorem parseSmsfFqdn?_smsfFqdn (ids : Labels) (p : PlmnId) :
    parseSmsfFqdn? (decide (p.mnc.length = 2)) (smsfFqdn ids p) = some (ids, p) :=
  homePlmn.parseIdKw?_print "smsf" (by decide) ids p

/-- The 5G DDNMF FQDN. -/
@[req "REQ-23003-28.3.2.11-001"]
def ddnmfFqdn (p : PlmnId) : List Char := ddnmf.print [] p

theorem parseDdnmfFqdn (p : PlmnId) :
    ddnmf.parseExact? [] (decide (p.mnc.length = 2)) (ddnmfFqdn p) = some p :=
  ddnmf.parseExact?_print [] p (by simp)

theorem ddnmfFqdn_injective {p q : PlmnId} (hl : p.mnc.length = q.mnc.length)
    (h : ddnmfFqdn p = ddnmfFqdn q) : p = q :=
  (ddnmf.print_injective (by simp) (by simp) (by simp [ddnmf, hl]) h).2

theorem ddnmfFqdn_isDomainName (p : PlmnId) : isDomainName (ddnmfFqdn p) = true :=
  ddnmf.tail_isDomainName p (by decide)

/-- Every FQDN of this module that codes an MNC pads a two digit MNC to three digits
(`mnc012` for MNC 12): requirements on the three digit coding of the MNC in the 5G
DDNMF, AMF Name, TAI, AMF Set, AMF Instance, SMF Set and N3IWF FQDNs. -/
theorem mnc_three_digit_coding (a b : Digit) :
    mncLabel (.two a b) = lit "mnc" ++ digitsToChars [0, a, b] ∧
    (mncLabel (.two a b)).length = 6 :=
  ⟨mncLabel_two a b, mncLabel_length _⟩

/-- Hexadecimal fields (TAC bytes, AMF Set Id, AMF Region Id, AMF Pointer) are
printed with a fixed number of digits, shorter values get `0` digits inserted at the
left side. -/
theorem hex_fields_fixed_width :
    (∀ n, (hexFixed 2 n).length = 2) ∧ (∀ n, (hexFixed 3 n).length = 3) ∧
    hexFixed 2 1 = ['0', '1'] ∧ hexFixed 3 1 = ['0', '0', '1'] :=
  ⟨fun n => hexFixed_length 2 n, fun n => hexFixed_length 3 n, by decide, by decide⟩


/-! ## OCS home network domain name (clause 25.2) -/

/-- Characterization of a DNS label (RFC 1035 clause 2.3.1, RFC 1123 clause 2.1): only
letters, digits and hyphens, beginning and ending with a letter or a digit. -/
theorem isDnsLabel_chars {l : List Char} (h : isDnsLabel l = true) :
    (∀ c ∈ l, c.isAlphanum = true ∨ c = '-') ∧
    (∃ a, l.head? = some a ∧ a.isAlphanum = true) ∧
    (∃ z, l.getLast? = some z ∧ z.isAlphanum = true) := by
  unfold isDnsLabel at h
  split at h
  · rename_i a z ha hz
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨_, hall⟩, hA⟩, hZ⟩ := h
    exact ⟨hall, ⟨a, ha, hA⟩, ⟨z, hz, hZ⟩⟩
  · cases h

/-- The home network domain name of the OCS is an Internet domain name as specified in
RFC 1035 and RFC 1123 (dot-separated labels of at most 63 characters). -/
@[req "REQ-23003-25.2-001"]
def OcsDomainName (s : List Char) : Prop := isDomainName s = true

/-- Every label of an OCS home network domain name consists of letters, digits and
hyphens and begins and ends with a letter or a digit. -/
theorem OcsDomainName.labels {s : List Char} (h : OcsDomainName s) :
    ∀ l ∈ s.splitOn '.', (∀ c ∈ l, c.isAlphanum = true ∨ c = '-') ∧
      (∃ a, l.head? = some a ∧ a.isAlphanum = true) ∧
      (∃ z, l.getLast? = some z ∧ z.isAlphanum = true) := by
  intro l hl
  unfold OcsDomainName isDomainName at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact isDnsLabel_chars (h.2 l hl)

/-- Every label of an OCS home network domain name consists of alphabetic characters, digits
and the hyphen. -/
@[req "REQ-23003-25.2-002"]
theorem OcsDomainName.label_chars {s : List Char} (h : OcsDomainName s) :
    ∀ l ∈ s.splitOn '.', ∀ c ∈ l, c.isAlpha = true ∨ c.isDigit = true ∨ c = '-' := by
  intro l hl c hc
  have := (OcsDomainName.labels h l hl).1 c hc
  simpa [Char.isAlphanum, or_assoc] using this

/-- Every label of an OCS home network domain name begins and ends with an alphabetic
character or a digit. -/
@[req "REQ-23003-25.2-003"]
theorem OcsDomainName.label_ends {s : List Char} (h : OcsDomainName s) :
    ∀ l ∈ s.splitOn '.',
      (∃ a, l.head? = some a ∧ (a.isAlpha = true ∨ a.isDigit = true)) ∧
      (∃ z, l.getLast? = some z ∧ (z.isAlpha = true ∨ z.isDigit = true)) := by
  intro l hl
  have := (OcsDomainName.labels h l hl).2
  simpa [Char.isAlphanum] using this

/-- The OCS home network domain name `ocs.mnc<MNC>.mcc<MCC>.3gppnetwork.org` of a PLMN. -/
def ocsDomain (p : PlmnId) : List Char := ocs.print [] p

@[req "REQ-23003-25.2-005"]
theorem ocsDomain_eq (p : PlmnId) :
    ocsDomain p = lit "ocs." ++ (PlmnId.labels p ++ lit ".3gppnetwork.org") := by
  simp [ocsDomain, Fmt.print, ocs, joinDots, PlmnId.labels, mncLabel, mccLabel, lit]

/-- Both the `<MNC>` and the `<MCC>` fields are 3 digits long. -/
@[req "REQ-23003-25.2-006"]
theorem ocsDomain_digits (p : PlmnId) :
    p.mnc.toChars3.length = 3 ∧ p.mcc.toChars.length = 3 ∧
    ocsDomain p = lit "ocs." ++ ("mnc".toList ++ p.mnc.toChars3 ++ ".mcc".toList ++
      p.mcc.toChars ++ lit ".3gppnetwork.org") :=
  ⟨by cases p.mnc <;> rfl, rfl, ocsDomain_eq p⟩

/-- A zero is added at the beginning of a 2 digit MNC. -/
@[req "REQ-23003-25.2-007"]
theorem ocsDomain_pads_mnc (mcc : Mcc) (d e : Digit) :
    ocsDomain ⟨mcc, .two d e⟩ = lit "ocs." ++ ("mnc".toList ++ ['0', d.toChar, e.toChar] ++
      ".mcc".toList ++ mcc.toChars ++ lit ".3gppnetwork.org") :=
  ocsDomain_eq _

theorem ocsDomain_name (p : PlmnId) : OcsDomainName (ocsDomain p) :=
  ocs.tail_isDomainName p (by decide)

theorem parseOcsDomain (p : PlmnId) :
    ocs.parseExact? [] (decide (p.mnc.length = 2)) (ocsDomain p) = some p :=
  ocs.parseExact?_print [] p (by simp)

theorem ocsDomain_injective {p q : PlmnId} (hl : p.mnc.length = q.mnc.length)
    (h : ocsDomain p = ocsDomain q) : p = q :=
  (ocs.print_injective (by simp) (by simp) (by simp [ocs, hl]) h).2

/-- Step 1: the first 5 or 6 digits of the IMSI are split into MCC and MNC, depending
on the length of the MNC (which is implementation dependent, NOTE of clause 25.2). -/
def plmnOfImsi (twoDigitMnc : Bool) (imsi : List Digit) : Option PlmnId :=
  match twoDigitMnc, imsi with
  | true, a :: b :: c :: d :: e :: _ => some ⟨⟨a, b, c⟩, .two d e⟩
  | false, a :: b :: c :: d :: e :: f :: _ => some ⟨⟨a, b, c⟩, .three d e f⟩
  | _, _ => none

/-- Step 1: the first 5 digits are the MCC and a 2 digit MNC, the first 6 are the MCC and a
3 digit MNC; a zero is added at the beginning of a 2 digit MNC. -/
@[req "REQ-23003-25.2-008"]
theorem plmnOfImsi_split (a b c d e f : Digit) (rest : List Digit) :
    plmnOfImsi true (a :: b :: c :: d :: e :: rest) = some ⟨⟨a, b, c⟩, .two d e⟩ ∧
    plmnOfImsi false (a :: b :: c :: d :: e :: f :: rest) = some ⟨⟨a, b, c⟩, .three d e f⟩ ∧
    (Mnc.two d e).toChars3 = ['0', d.toChar, e.toChar] := ⟨rfl, rfl, rfl⟩

theorem plmnOfImsi_digits (p : PlmnId) (msin : List Digit) :
    plmnOfImsi (decide (p.mnc.length = 2)) (p.digits ++ msin) = some p := by
  obtain ⟨⟨a, b, c⟩, mnc⟩ := p
  cases mnc <;> simp [plmnOfImsi, PlmnId.digits, Mcc.digits, Mnc.digits, Mnc.length]

/-- The OCS home network domain derived from the IMSI (steps 1 to 3): MCC and MNC, the
domain `mnc<MNC>.mcc<MCC>.3gppnetwork.org`, then the label `ocs` at the beginning. -/
@[req "REQ-23003-25.2-009" "REQ-23003-25.2-010"]
def ocsFromImsi (twoDigitMnc : Bool) (imsi : List Digit) : Option (List Char) :=
  (plmnOfImsi twoDigitMnc imsi).map fun p =>
    lit "ocs." ++ (PlmnId.labels p ++ lit ".3gppnetwork.org")

theorem ocsFromImsi_eq (twoDigitMnc : Bool) (imsi : List Digit) :
    ocsFromImsi twoDigitMnc imsi = (plmnOfImsi twoDigitMnc imsi).map ocsDomain := by
  unfold ocsFromImsi
  congr 1
  funext p
  exact (ocsDomain_eq p).symm

/-- The home network domain of the OCS: a known domain (static address or received from
another node) is used as is; otherwise the domain is derived from the IMSI. -/
@[req "REQ-23003-25.2-004"]
def ocsHomeDomain (known : Option (List Char)) (twoDigitMnc : Bool) (imsi : List Digit) :
    Option (List Char) :=
  match known with
  | some d => some d
  | none => ocsFromImsi twoDigitMnc imsi

theorem ocsHomeDomain_known (d : List Char) (t : Bool) (i : List Digit) :
    ocsHomeDomain (some d) t i = some d := rfl

theorem ocsHomeDomain_unknown (t : Bool) (i : List Digit) :
    ocsHomeDomain none t i = ocsFromImsi t i := rfl

/-- IMSI 234150999999999 with a two digit MNC gives `ocs.mnc015.mcc234.3gppnetwork.org`. -/
example : (ocsFromImsi true [2, 3, 4, 1, 5, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9]).map String.ofList =
    some "ocs.mnc015.mcc234.3gppnetwork.org" := by decide

/-! ## DNS subdomain for operator usage (clause 28.17) -/

/-- `node.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def nodeZone (p : PlmnId) : List Char := homePlmn.print [lit "node"] p

@[req "REQ-23003-28.17-001"]
theorem nodeZone_eq (p : PlmnId) : nodeZone p = "node.".toList ++ homeNetworkDomain p := by
  rw [nodeZone, homePlmn.print_prefix _ p (by simp), homePlmn_print_nil]
  simp [joinDots, lit]

/-- A zone is reserved for the operator: no name defined by 3GPP lies at or below it. -/
def OperatorZone (zone : List Char) (threeGppNames : List (List Char)) : Prop :=
  ∀ n ∈ threeGppNames, ¬ zone <:+ n

theorem homeNetworkDomain_length (p : PlmnId) : (homeNetworkDomain p).length = 33 := by
  simp [homeNetworkDomain, PlmnId.labels, mnc_toChars3_length, mcc_toChars_length]

/-- The NRF and NSSF FQDNs, defined by 3GPP, are not within the operator's node zone. -/
theorem nodeZone_operatorZone (p q : PlmnId) :
    OperatorZone (nodeZone p) [nrfFqdn q, nssfFqdn q] := by
  intro n hn hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · have hl := hs.length_le
    simp [nodeZone_eq, nrfFqdn_eq, homeNetworkDomain_length] at hl
  · have heq := hs.eq_of_length (by simp [nodeZone_eq, nssfFqdn_eq, homeNetworkDomain_length])
    rw [nodeZone_eq, nssfFqdn_eq] at heq
    exact absurd (List.append_inj heq rfl).1 (by decide)

/-! ## Routing to other PLMNs and SNPNs (clauses 28.5.1, 28.5.2, 28.18.1) -/

/-- The Home Network Domain `dom` is the trailing part of `fqdn`. -/
def HasTrailing (dom fqdn : List Char) : Prop := dom <:+ fqdn

/-- Routing HTTP/2 requests to an NF in a different PLMN `p`: the FQDN of the target NF
has the Home Network Domain of that PLMN as trailing part. -/
@[req "REQ-23003-28.5.1-001"]
def RoutableToPlmn (target : List Char) (p : PlmnId) : Prop :=
  HasTrailing (homeNetworkDomain p) target

/-- Routing HTTP/2 requests to an NF in a different SNPN `s` (clause 28.18.1): the FQDN of
the target NF has the Home Network Domain of the SNPN (clause 28.2), pre-configured if there
is one, as trailing part. -/
@[req "REQ-23003-28.18.1-001"]
def RoutableToSnpn (preconfigured : Option {d : List Char // isDomainName d = true})
    (target : List Char) (s : SnpnId) : Prop :=
  HasTrailing (snpnHomeNetworkDomainFor preconfigured s) target

/-- The NF FQDNs of this module with at least one prefix label are routable to their PLMN. -/
theorem plmn_nf_fqdn_routable (pre : List (List Char)) (hne : pre ≠ []) (p : PlmnId) :
    HasTrailing (homeNetworkDomain p) (homePlmn.print pre p) := by
  rw [← homePlmn_print_nil]; exact homePlmn.print_suffix pre p hne

/-- The NF FQDNs of an SNPN with at least one prefix label are routable to their SNPN. -/
theorem snpn_nf_fqdn_routable (pre : List (List Char)) (hne : pre ≠ []) (s : SnpnId) :
    HasTrailing (snpnHomeNetworkDomain s) (homeSnpn.print pre s) := by
  rw [← homeSnpn_print_nil]; exact homeSnpn.print_suffix pre s hne

theorem nrfFqdn_routable (p : PlmnId) : HasTrailing (homeNetworkDomain p) (nrfFqdn p) :=
  plmn_nf_fqdn_routable _ (by simp) p

theorem amfNameFqdn_routable (id : Labels) (p : PlmnId) :
    HasTrailing (homeNetworkDomain p) (amfNameFqdn id p) :=
  plmn_nf_fqdn_routable _ (by simp) p

theorem nrfFqdnSnpn_routable (s : SnpnId) :
    HasTrailing (snpnHomeNetworkDomain s) (nrfFqdnSnpn s) :=
  snpn_nf_fqdn_routable _ (by simp) s

/-- The label that a SEPP puts in place of the FQDN of the other PLMN: a single DNS
label, whatever the implementation specific construction is (NOTE 1 of clause 28.5.2,
the replacement avoids multiple subdomains in the FQDN, as only one level is allowed in
a wildcard certificate, RFC 2818). -/
@[req "REQ-23003-28.5.2-004"]
def SeppLabelReplacement (replace : List Char → List Char) : Prop :=
  ∀ fqdn, isDnsLabel (replace fqdn) = true

/-- The Telescopic FQDN `<label representing FQDN from other PLMN>.<FQDN of the SEPP in
the request initiating PLMN>`. -/
@[req "REQ-23003-28.5.2-002"]
def telescopic (label sepp : List Char) : List Char := label ++ '.' :: sepp

/-- The Telescopic FQDN ends with the PLMN Network Domain of the request initiating PLMN,
the trailing part of the FQDN of its SEPP. -/
@[req "REQ-23003-28.5.2-001"]
theorem telescopic_trailing (label sepp dom : List Char) (h : HasTrailing dom sepp) :
    HasTrailing dom (telescopic label sepp) :=
  h.trans ((List.suffix_cons '.' sepp).trans (List.suffix_append label ('.' :: sepp)))

/-- The Telescopic FQDN built from the FQDN of the other PLMN (possibly rewritten by the
other PLMN SEPP for topology hiding). -/
def telescopicOf (replace : List Char → List Char) (otherPlmnFqdn sepp : List Char) :
    List Char := telescopic (replace otherPlmnFqdn) sepp

/-- Reads a Telescopic FQDN: the first label and the SEPP FQDN. -/
def parseTelescopic? (cs : List Char) : Option (List Char × List Char) :=
  match cs.dropWhile (fun c => c != '.') with
  | '.' :: sepp => some (cs.takeWhile (fun c => c != '.'), sepp)
  | _ => none

theorem takeWhile_dropWhile_noDot (label sepp : List Char) (h : ∀ c ∈ label, c ≠ '.') :
    (label ++ '.' :: sepp).takeWhile (fun c => c != '.') = label ∧
    (label ++ '.' :: sepp).dropWhile (fun c => c != '.') = '.' :: sepp := by
  induction label with
  | nil => simp
  | cons c l ih =>
    have hc : c ≠ '.' := h c (by simp)
    have := ih (fun d hd => h d (by simp [hd]))
    simp [hc, this.1, this.2]

theorem parseTelescopic?_telescopic (label sepp : List Char) (h : ∀ c ∈ label, c ≠ '.') :
    parseTelescopic? (telescopic label sepp) = some (label, sepp) := by
  have := takeWhile_dropWhile_noDot label sepp h
  unfold telescopic parseTelescopic?
  rw [this.2, this.1]
  rfl

/-- The Telescopic FQDN adds exactly one label (one subdomain level) to the FQDN of the
SEPP. -/
theorem telescopic_splitOn (label sepp : List Char) (h : ∀ c ∈ label, c ≠ '.') :
    (telescopic label sepp).splitOn '.' = label :: sepp.splitOn '.' :=
  splitOn_cons_dot label sepp h

/-- A Telescopic FQDN is a domain name when its label is a DNS label, the SEPP FQDN is a
domain name and the total length is within the limit. -/
theorem telescopic_isDomainName (label sepp : List Char) (hl : isDnsLabel label = true)
    (hs : isDomainName sepp = true) (hlen : label.length + 1 + sepp.length ≤ 255) :
    isDomainName (telescopic label sepp) = true := by
  unfold isDomainName at hs ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs ⊢
  refine ⟨by simp [telescopic]; omega, ?_⟩
  rw [telescopic_splitOn label sepp (noDot_of_isDnsLabel hl)]
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hl
  · exact hs.2 x hx

/-- With a valid label replacement, the Telescopic FQDN is a single level subdomain of
the SEPP FQDN. -/
theorem telescopicOf_single_level {replace : List Char → List Char}
    (hr : SeppLabelReplacement replace) (other sepp : List Char) :
    (telescopicOf replace other sepp).splitOn '.' = replace other :: sepp.splitOn '.' :=
  telescopic_splitOn _ _ (noDot_of_isDnsLabel (hr other))


/-! ## Slice-specific prefix label -/

/-- A `<Prefix>` label from a Slice-specific N3IWF prefix configuration (TS 24.526): a
single DNS label. -/
structure SlicePrefix where
  label : List Char
  valid : isDnsLabel label = true

namespace Fmt
variable {α : Type} (f : Fmt α)

/-- Reads an FQDN with exactly one prefix label. -/
def parsePrefixed? (two : Bool) (cs : List Char) : Option (SlicePrefix × α) :=
  match f.parse? two cs with
  | some ([l], a) => if h : isDnsLabel l = true then some (⟨l, h⟩, a) else none
  | _ => none

theorem parsePrefixed?_print (pfx : SlicePrefix) (a : α) :
    f.parsePrefixed? (f.two a) (f.print [pfx.label] a) = some (pfx, a) := by
  obtain ⟨l, hl⟩ := pfx
  have := f.parse?_print [l] a (by simpa using hl)
  simp only [parsePrefixed?, this]
  simp [hl]

end Fmt

/-! ## Official examples -/

/-- MCC 345, MNC 12. -/
def plmn345_12 : PlmnId := ⟨⟨3, 4, 5⟩, .two 1 2⟩

/-- MCC 345, MNC 12, NID 000007ed9d5 (mode 0, PEN 00007ed9, NID code d5). -/
def snpn345_12 : SnpnId :=
  ⟨plmn345_12, Nid.ofPen ⟨32473, by decide⟩ ⟨0xd5, by decide⟩⟩

/-- Lower-cases ASCII letters: DNS names are case-insensitive (RFC 4343), the
specification examples write the NID with upper-case hexadecimal digits. -/
def foldCase (cs : List Char) : List Char := cs.map Char.toLower

/-- `<AMF-id>` = `amf1.cluster1.net2`. -/
def exampleAmfId : Labels := ⟨[lit "amf1", lit "cluster1", lit "net2"], by decide, by decide⟩

example : String.ofList (amfNameFqdn exampleAmfId plmn345_12) =
    "amf1.cluster1.net2.amf.5gc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (amfNameFqdnSnpn exampleAmfId snpn345_12) =
    "amf1.cluster1.net2.amf.5gc.nid000007ed9d5.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (taiFqdn ⟨plmn345_12, ⟨0x0B1A21, by decide⟩⟩) =
    "tac-lb21.tac-mb1a.tac-hb0b.5gstac.5gc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (amfSetFqdn ⟨plmn345_12, ⟨1, by decide⟩, ⟨0x48, by decide⟩⟩) =
    "set001.region48.amfset.5gc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (amfSetFqdnSnpn ⟨snpn345_12, ⟨1, by decide⟩, ⟨0x48, by decide⟩⟩) =
    "set001.region48.amfset.5gc.nid000007ed9d5.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (amfInstanceFqdn ⟨plmn345_12, ⟨0x12, by decide⟩, ⟨1, by decide⟩,
    ⟨0x48, by decide⟩⟩) = "pt12.set001.region48.amfi.5gc.mnc012.mcc345.3gppnetwork.org" := by
  decide

example : String.ofList (smfSetFqdn ⟨plmn345_12, lit "12", by decide⟩) =
    "set12.smfset.5gc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (smfSetFqdnSnpn ⟨snpn345_12, lit "12", by decide⟩) =
    "set12.smfset.5gc.nid000007ed9d5.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (nrfFqdn plmn345_12) = "nrf.5gc.mnc012.mcc345.3gppnetwork.org" := by
  decide

example : String.ofList (nssfFqdnSnpn snpn345_12) =
    "nssf.5gc.nid000007ed9d5.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (ddnmfFqdn plmn345_12) =
    "ddnmf.5gc.mnc012.mcc345.pub.3gppnetwork.org" := by decide

example : String.ofList (nodeZone plmn345_12) = "node.5gc.mnc012.mcc345.3gppnetwork.org" := by
  decide

example : String.ofList (smsfFqdn ⟨[lit "sms1"], by decide, by decide⟩ plmn345_12) =
    "sms1.smsf.5gc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (smsfDiameterRealm plmn345_12) = "5gc.mnc012.mcc345.3gppnetwork.org" := by
  decide

example : String.ofList (ocsDomain ⟨⟨2, 3, 4⟩, .two 1 5⟩) =
    "ocs.mnc015.mcc234.3gppnetwork.org" := by decide

example : String.ofList (telescopic (lit "x1y2") (lit "sepp.visited.example.org")) =
    "x1y2.sepp.visited.example.org" := by decide

example : isDomainName (amfNameFqdn exampleAmfId plmn345_12) = true := by decide
example : isDomainName (taiFqdn ⟨plmn345_12, ⟨0x0B1A21, by decide⟩⟩) = true := by decide

#guard String.ofList (amfSetFqdnDomain ⟨1, by decide⟩ ⟨0x48, by decide⟩
  ⟨[lit "snpn", lit "example", lit "org"], by decide, by decide⟩) =
  "set001.region48.amfset.snpn.example.org"

#guard parseAmfSetFqdnDomain? (lit "set001.region48.amfset.snpn.example.org") =
  some (⟨1, by decide⟩, ⟨0x48, by decide⟩,
    ⟨[lit "snpn", lit "example", lit "org"], by decide, by decide⟩)

#guard parseNrfFqdn? true (lit "nrf.5gc.mnc012.mcc345.3gppnetwork.org") = some plmn345_12
#guard parseNrfFqdn? false (lit "nrf.5gc.mnc012.mcc345.3gppnetwork.org") =
  some ⟨⟨3, 4, 5⟩, .three 0 1 2⟩
#guard parseNrfFqdn? true (lit "nrf.5gc.mnc112.mcc345.3gppnetwork.org") = none
#guard parseNrfFqdn? true (lit "nssf.5gc.mnc012.mcc345.3gppnetwork.org") = none

/-! ## Written-out forms of the NRF and NSSF FQDN and API roots -/

/-- `nrf.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.3.2-002"]
theorem nrfFqdn_form (p : PlmnId) :
    nrfFqdn p = "nrf.5gc.".toList ++ p.labels ++ ".3gppnetwork.org".toList := by
  rw [nrfFqdn_eq]
  simp [homeNetworkDomain]

/-- `nssf.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.4.2-002"]
theorem nssfFqdn_form (p : PlmnId) :
    nssfFqdn p = "nssf.5gc.".toList ++ p.labels ++ ".3gppnetwork.org".toList := by
  rw [nssfFqdn_eq]
  simp [homeNetworkDomain]

/-- `nssf.5gc.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.4.2-004"]
theorem nssfFqdnSnpn_form (s : SnpnId) :
    nssfFqdnSnpn s = "nssf.5gc.nid".toList ++ s.nid.toChars ++ ".".toList ++ s.plmn.labels ++
      ".3gppnetwork.org".toList := by
  rw [nssfFqdnSnpn_eq]
  simp [snpnHomeNetworkDomain]

/-- The API root of the hNRF: the authority is the NRF FQDN, the scheme is `https`, the port
is the default one, 443, and no API prefix is used. -/
@[req "REQ-23003-28.3.2.3.3-002" "REQ-23003-28.3.2.3.3-003" "REQ-23003-28.3.2.3.3-004"
  "REQ-23003-28.3.2.3.3-005"]
theorem nrfApiRoot_components (p : PlmnId) :
    (nrfApiRoot p).authority = nrfFqdn p ∧
    (nrfApiRoot p).toChars = "https://".toList ++ nrfFqdn p ++ ['/'] ∧
    (nrfApiRoot p).port = none ∧ (nrfApiRoot p).effectivePort = 443 ∧
    (nrfApiRoot p).apiPrefix = none :=
  ⟨rfl, derivedApiRoot_toChars _, rfl, rfl, rfl⟩

/-- The API root of the hNSSF: the authority is the NSSF FQDN, the scheme is `https`, the port
is the default one, 443, and no API prefix is used. -/
@[req "REQ-23003-28.3.2.4.3-002" "REQ-23003-28.3.2.4.3-003" "REQ-23003-28.3.2.4.3-004"
  "REQ-23003-28.3.2.4.3-005"]
theorem nssfApiRoot_components (p : PlmnId) :
    (nssfApiRoot p).authority = nssfFqdn p ∧
    (nssfApiRoot p).toChars = "https://".toList ++ nssfFqdn p ++ ['/'] ∧
    (nssfApiRoot p).port = none ∧ (nssfApiRoot p).effectivePort = 443 ∧
    (nssfApiRoot p).apiPrefix = none :=
  ⟨rfl, derivedApiRoot_toChars _, rfl, rfl, rfl⟩

/-- The Diameter realm of an SMSF is `5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.10-005"]
theorem smsfDiameterRealm_form (p : PlmnId) :
    smsfDiameterRealm p = "5gc.".toList ++ p.labels ++ ".3gppnetwork.org".toList := rfl

/-! ## Written-out forms of the FQDN formats (clauses 28.3.2 and 28.17) -/

/-- The AMF Name FQDN is `<AMF-id>.amf.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`, with the MNC and
MCC of the PLMN of the AMF, both on 3 digits. -/
@[req "REQ-23003-28.3.2.5-002" "REQ-23003-28.3.2.5-003"]
theorem amfNameFqdn_form (id : Labels) (p : PlmnId) :
    amfNameFqdn id p = joinDots id.labels ++ ".amf.5gc.".toList ++ p.labels ++
      ".3gppnetwork.org".toList ∧ p.mnc.toChars3.length = 3 ∧ p.mcc.toChars.length = 3 := by
  refine ⟨?_, mnc_toChars3_length _, mcc_toChars_length _⟩
  rw [amfNameFqdn, homePlmn.print_prefix _ _ (by simp),
    joinDots_append id.labels [lit "amf"] id.ne (by simp)]
  simp [Fmt.print, homePlmn, joinDots, PlmnId.labels, mncLabel, mccLabel, lit]

/-- A 2 digit MNC gets one `0` inserted at the left side in the AMF Name FQDN. -/
@[req "REQ-23003-28.3.2.5-004"]
theorem amfNameFqdn_pads_mnc (id : Labels) (mcc : Mcc) (d e : Digit) :
    amfNameFqdn id ⟨mcc, .two d e⟩ = joinDots id.labels ++ ".amf.5gc.mnc".toList ++
      ['0', d.toChar, e.toChar] ++ ".mcc".toList ++ mcc.toChars ++ ".3gppnetwork.org".toList := by
  rw [(amfNameFqdn_form id _).1]
  simp [PlmnId.labels, Mnc.toChars3, Mnc.padded, digitsToChars, show Digit.toChar 0 = '0' from rfl]

/-- The `<AMF-id>` contains at least one label. -/
@[req "REQ-23003-28.3.2.5-005"]
theorem amfId_has_label (id : Labels) : 1 ≤ id.labels.length :=
  List.length_pos_iff.mpr id.ne

/-- In the SNPN AMF Name FQDN the MNC and MCC are on 3 digits, a 2 digit MNC getting a `0`
at the left side. -/
@[req "REQ-23003-28.3.2.5-007"]
theorem amfNameFqdnSnpn_mnc_mcc (s : SnpnId) (mcc : Mcc) (d e : Digit) (nid : Nid)
    (id : Labels) :
    s.plmn.mnc.toChars3.length = 3 ∧ s.plmn.mcc.toChars.length = 3 ∧
    amfNameFqdnSnpn id ⟨⟨mcc, .two d e⟩, nid⟩ = joinDots id.labels ++ ".amf.5gc.nid".toList ++
      nid.toChars ++ ".mnc".toList ++ ['0', d.toChar, e.toChar] ++ ".mcc".toList ++
      mcc.toChars ++ ".3gppnetwork.org".toList := by
  refine ⟨mnc_toChars3_length _, mcc_toChars_length _, ?_⟩
  rw [amfNameFqdnSnpn, homeSnpn.print_prefix _ _ (by simp),
    joinDots_append id.labels [lit "amf"] id.ne (by simp)]
  simp [Fmt.print, homeSnpn, joinDots, mncLabel, mccLabel, nidLabel, lit, Mnc.toChars3, Mnc.padded,
    digitsToChars, show Digit.toChar 0 = '0' from rfl]

/-- The NID is encoded as 11 hexadecimal digits. -/
@[req "REQ-23003-28.3.2.5-008"]
theorem amfNameFqdnSnpn_nid (id : Labels) (s : SnpnId) :
    amfNameFqdnSnpn id s = joinDots id.labels ++ ".amf.5gc.nid".toList ++
      (hexFixed 1 s.nid.mode.val ++ hexFixed 10 s.nid.value.val) ++ ".".toList ++
      s.plmn.labels ++ ".3gppnetwork.org".toList ∧
    (hexFixed 1 s.nid.mode.val ++ hexFixed 10 s.nid.value.val).length = 11 := by
  refine ⟨?_, by simp⟩
  rw [amfNameFqdnSnpn, homeSnpn.print_prefix _ _ (by simp),
    joinDots_append id.labels [lit "amf"] id.ne (by simp)]
  simp [Fmt.print, homeSnpn, joinDots, PlmnId.labels, mncLabel, mccLabel, nidLabel,
    Nid.toChars, lit]

/-- The 5GS TAI FQDN is
`tac-lb<lb>.tac-mb<mb>.tac-hb<hb>.5gstac.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`, built from the
TAC, the MNC and the MCC of the TAI. -/
@[req "REQ-23003-28.3.2.6-001" "REQ-23003-28.3.2.6-002"]
theorem taiFqdn_form (t : PlmnTac 24) :
    taiFqdn t = "tac-lb".toList ++ hexFixed 2 (t.tac.val % 256) ++ ".tac-mb".toList ++
      hexFixed 2 (t.tac.val / 256 % 256) ++ ".tac-hb".toList ++ hexFixed 2 (t.tac.val / 65536) ++
      ".5gstac.5gc.".toList ++ t.plmn.labels ++ ".3gppnetwork.org".toList := by
  simp [taiFqdn, Fmt.print, tai5gs, joinDots, PlmnId.labels, mncLabel, mccLabel, hexLabel, lit]

/-- The MNC and the MCC of the 5GS TAI FQDN are 3 digits. -/
@[req "REQ-23003-28.3.2.6-003" "REQ-23003-28.3.2.6-004"]
theorem taiFqdn_digits (t : PlmnTac 24) :
    t.plmn.mnc.toChars3.length = 3 ∧ t.plmn.mcc.toChars.length = 3 :=
  ⟨mnc_toChars3_length _, mcc_toChars_length _⟩

/-- A 2 digit MNC gets one `0` inserted at the left side in the 5GS TAI FQDN. -/
@[req "REQ-23003-28.3.2.6-005"]
theorem taiFqdn_pads_mnc (mcc : Mcc) (d e : Digit) (tac : Fin (2 ^ 24)) :
    taiFqdn ⟨⟨mcc, .two d e⟩, tac⟩ = "tac-lb".toList ++ hexFixed 2 (tac.val % 256) ++
      ".tac-mb".toList ++ hexFixed 2 (tac.val / 256 % 256) ++ ".tac-hb".toList ++
      hexFixed 2 (tac.val / 65536) ++ ".5gstac.5gc.mnc".toList ++ ['0', d.toChar, e.toChar] ++
      ".mcc".toList ++ mcc.toChars ++ ".3gppnetwork.org".toList := by
  rw [taiFqdn_form]
  simp [PlmnId.labels, Mnc.toChars3, Mnc.padded, digitsToChars, show Digit.toChar 0 = '0' from rfl]

/-- Each TAC byte is printed on 2 digits, a `0` being inserted at the left side of a byte with
less than 2 significant digits. -/
@[req "REQ-23003-28.3.2.6-006"]
theorem taiFqdn_pads_tac (t : PlmnTac 24) :
    (t.tac.val % 256 < 16 →
      hexFixed 2 (t.tac.val % 256) = '0' :: hexFixed 1 (t.tac.val % 256)) ∧
    (t.tac.val / 256 % 256 < 16 →
      hexFixed 2 (t.tac.val / 256 % 256) = '0' :: hexFixed 1 (t.tac.val / 256 % 256)) ∧
    (t.tac.val / 65536 < 16 →
      hexFixed 2 (t.tac.val / 65536) = '0' :: hexFixed 1 (t.tac.val / 65536)) :=
  ⟨hexFixed_succ_of_lt 1 _, hexFixed_succ_of_lt 1 _, hexFixed_succ_of_lt 1 _⟩

/-- The AMF Set FQDN is
`set<AMF Set Id>.region<AMF Region Id>.amfset.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.7-002"]
theorem amfSetFqdn_form (k : AmfSetKey PlmnId) :
    amfSetFqdn k = "set".toList ++ hexFixed 3 k.setId.val ++ ".region".toList ++
      hexFixed 2 k.region.val ++ ".amfset.5gc.".toList ++ k.net.labels ++
      ".3gppnetwork.org".toList := by
  simp [amfSetFqdn, Fmt.print, amfSetPlmn, joinDots, PlmnId.labels, mncLabel, mccLabel,
    hexLabel, lit]

/-- A 2 digit MNC gets one `0` inserted at the left side in the AMF Set FQDN. -/
@[req "REQ-23003-28.3.2.7-003"]
theorem amfSetFqdn_pads_mnc (mcc : Mcc) (d e : Digit) (s : AmfSetId) (r : AmfRegionId) :
    amfSetFqdn ⟨⟨mcc, .two d e⟩, s, r⟩ = "set".toList ++ hexFixed 3 s.val ++
      ".region".toList ++ hexFixed 2 r.val ++ ".amfset.5gc.mnc".toList ++
      ['0', d.toChar, e.toChar] ++ ".mcc".toList ++ mcc.toChars ++
      ".3gppnetwork.org".toList := by
  rw [amfSetFqdn_form]
  simp [PlmnId.labels, Mnc.toChars3, Mnc.padded, digitsToChars, show Digit.toChar 0 = '0' from rfl]

/-- The `<AMF Region Id>` is printed on 2 digits, with `0` inserted at the left side. -/
@[req "REQ-23003-28.3.2.7-004"]
theorem amfSetFqdn_pads_region (r : AmfRegionId) :
    (hexFixed 2 r.val).length = 2 ∧
    (r.val < 16 → hexFixed 2 r.val = '0' :: hexFixed 1 r.val) :=
  ⟨hexFixed_length _ _, hexFixed_succ_of_lt 1 _⟩

/-- The `<AMF Set Id>` is printed on 3 digits, with `0` digits inserted at the left side. -/
@[req "REQ-23003-28.3.2.7-005"]
theorem amfSetFqdn_pads_setId (s : AmfSetId) :
    (hexFixed 3 s.val).length = 3 ∧
    (s.val < 256 → hexFixed 3 s.val = '0' :: hexFixed 2 s.val) ∧
    (s.val < 16 → hexFixed 3 s.val = '0' :: '0' :: hexFixed 1 s.val) :=
  ⟨hexFixed_length _ _, hexFixed_succ_of_lt 2 _, fun h => by
    rw [hexFixed_succ_of_lt 2 _ (Nat.lt_trans h (by decide)), hexFixed_succ_of_lt 1 _ h]⟩

/-- An AMF Set of an SNPN is identified by its AMF Set ID, AMF Region ID and either its NID,
MNC and MCC or an SNPN domain name: the FQDN is
`set<..>.region<..>.amfset.5gc.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org` or
`set<..>.region<..>.amfset.<SNPN domain name>`. -/
@[req "REQ-23003-28.3.2.7-006" "REQ-23003-28.3.2.7-007"]
theorem amfSetFqdnSnpn_or_domain (k : AmfSetKey SnpnId) (dom : Labels) :
    amfSetFqdnSnpn k = "set".toList ++ hexFixed 3 k.setId.val ++ ".region".toList ++
      hexFixed 2 k.region.val ++ ".amfset.5gc.nid".toList ++ k.net.nid.toChars ++ ".".toList ++
      k.net.plmn.labels ++ ".3gppnetwork.org".toList ∧
    amfSetFqdnDomain k.setId k.region dom = "set".toList ++ hexFixed 3 k.setId.val ++
      ".region".toList ++ hexFixed 2 k.region.val ++ ".amfset.".toList ++
      joinDots dom.labels := by
  constructor
  · simp [amfSetFqdnSnpn, Fmt.print, amfSetSnpn, joinDots, PlmnId.labels, mncLabel, mccLabel,
      nidLabel, hexLabel, lit]
  · rw [amfSetFqdnDomain, joinDots_append _ _ (by simp) dom.ne]
    simp [joinDots, hexLabel, lit]

/-- The MNC and MCC of the SNPN AMF Set FQDN are 3 digits, a 2 digit MNC getting a `0` at the
left side. -/
@[req "REQ-23003-28.3.2.7-008"]
theorem amfSetFqdnSnpn_mnc_mcc (k : AmfSetKey SnpnId) (mcc : Mcc) (d e : Digit) (nid : Nid) :
    k.net.plmn.mnc.toChars3.length = 3 ∧ k.net.plmn.mcc.toChars.length = 3 ∧
    amfSetFqdnSnpn ⟨⟨⟨mcc, .two d e⟩, nid⟩, k.setId, k.region⟩ = "set".toList ++
      hexFixed 3 k.setId.val ++ ".region".toList ++ hexFixed 2 k.region.val ++
      ".amfset.5gc.nid".toList ++ nid.toChars ++ ".mnc".toList ++ ['0', d.toChar, e.toChar] ++
      ".mcc".toList ++ mcc.toChars ++ ".3gppnetwork.org".toList := by
  refine ⟨mnc_toChars3_length _, mcc_toChars_length _, ?_⟩
  simp [amfSetFqdnSnpn, Fmt.print, amfSetSnpn, joinDots, mncLabel, mccLabel, nidLabel,
    hexLabel, lit, Mnc.toChars3, Mnc.padded, digitsToChars, show Digit.toChar 0 = '0' from rfl]

/-- The NID of the SNPN AMF Set FQDN is encoded as 11 hexadecimal digits. -/
@[req "REQ-23003-28.3.2.7-009"]
theorem amfSetFqdnSnpn_nid (k : AmfSetKey SnpnId) :
    nidLabel k.net.nid = "nid".toList ++
      (hexFixed 1 k.net.nid.mode.val ++ hexFixed 10 k.net.nid.value.val) ∧
    (hexFixed 1 k.net.nid.mode.val ++ hexFixed 10 k.net.nid.value.val).length = 11 ∧
    nidLabel k.net.nid ∈ (amfSetFqdnSnpn k).splitOn '.' :=
  ⟨rfl, by simp, by
    rw [amfSetFqdnSnpn, amfSetSnpn.print_splitOn [] k (by simp)]
    simp [amfSetSnpn]⟩

/-- The AMF Instance FQDN is
`pt<AMF Pointer>.set<AMF Set Id>.region<AMF Region Id>.amfi.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`.
-/
@[req "REQ-23003-28.3.2.8-002"]
theorem amfInstanceFqdn_form (k : AmfInstanceKey) :
    amfInstanceFqdn k = "pt".toList ++ hexFixed 2 k.pointer.val ++ ".set".toList ++
      hexFixed 3 k.setId.val ++ ".region".toList ++ hexFixed 2 k.region.val ++
      ".amfi.5gc.".toList ++ k.plmn.labels ++ ".3gppnetwork.org".toList := by
  simp [amfInstanceFqdn, Fmt.print, amfInstance, joinDots, PlmnId.labels, mncLabel, mccLabel,
    hexLabel, lit]

/-- A 2 digit MNC gets one `0` inserted at the left side in the AMF Instance FQDN. -/
@[req "REQ-23003-28.3.2.8-003"]
theorem amfInstanceFqdn_pads_mnc (mcc : Mcc) (d e : Digit) (p : AmfPointer) (s : AmfSetId)
    (r : AmfRegionId) :
    amfInstanceFqdn ⟨⟨mcc, .two d e⟩, p, s, r⟩ = "pt".toList ++ hexFixed 2 p.val ++
      ".set".toList ++ hexFixed 3 s.val ++ ".region".toList ++ hexFixed 2 r.val ++
      ".amfi.5gc.mnc".toList ++ ['0', d.toChar, e.toChar] ++ ".mcc".toList ++ mcc.toChars ++
      ".3gppnetwork.org".toList := by
  rw [amfInstanceFqdn_form]
  simp [PlmnId.labels, Mnc.toChars3, Mnc.padded, digitsToChars, show Digit.toChar 0 = '0' from rfl]

/-- The AMF Pointer and the AMF Region Id are printed on 2 digits, with `0` inserted at the
left side. -/
@[req "REQ-23003-28.3.2.8-004"]
theorem amfInstanceFqdn_pads_pointer_region (p : AmfPointer) (r : AmfRegionId) :
    (hexFixed 2 p.val).length = 2 ∧ (hexFixed 2 r.val).length = 2 ∧
    (p.val < 16 → hexFixed 2 p.val = '0' :: hexFixed 1 p.val) ∧
    (r.val < 16 → hexFixed 2 r.val = '0' :: hexFixed 1 r.val) :=
  ⟨hexFixed_length _ _, hexFixed_length _ _, hexFixed_succ_of_lt 1 _, hexFixed_succ_of_lt 1 _⟩

/-- The AMF Set Id of the AMF Instance FQDN is printed on 3 digits, with `0` digits inserted at
the left side. -/
@[req "REQ-23003-28.3.2.8-005"]
theorem amfInstanceFqdn_pads_setId (s : AmfSetId) :
    (hexFixed 3 s.val).length = 3 ∧
    (s.val < 256 → hexFixed 3 s.val = '0' :: hexFixed 2 s.val) ∧
    (s.val < 16 → hexFixed 3 s.val = '0' :: '0' :: hexFixed 1 s.val) :=
  amfSetFqdn_pads_setId s

/-- The SMF Set FQDN is `set<Set Id>.smfset.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.9-002"]
theorem smfSetFqdn_form (k : SmfSetKey PlmnId) :
    smfSetFqdn k = "set".toList ++ k.setId ++ ".smfset.5gc.".toList ++ k.net.labels ++
      ".3gppnetwork.org".toList := by
  simp [smfSetFqdn, Fmt.print, smfSetPlmn, joinDots, PlmnId.labels, mncLabel, mccLabel, lit]

/-- The label `smfset` is added at the beginning of the Home Network Domain, after the label
of the set. -/
@[req "REQ-23003-28.3.2.9-001"]
theorem smfSetFqdn_subdomain (k : SmfSetKey PlmnId) :
    smfSetFqdn k = "set".toList ++ k.setId ++ ".smfset.".toList ++
      homeNetworkDomain k.net := by
  rw [smfSetFqdn_form]
  simp [homeNetworkDomain]

/-- A 2 digit MNC gets one `0` inserted at the left side in the SMF Set FQDN. -/
@[req "REQ-23003-28.3.2.9-003"]
theorem smfSetFqdn_pads_mnc (mcc : Mcc) (d e : Digit) (s : List Char)
    (h : isDnsLabel (lit "set" ++ s) = true) :
    smfSetFqdn ⟨⟨mcc, .two d e⟩, s, h⟩ = "set".toList ++ s ++ ".smfset.5gc.mnc".toList ++
      ['0', d.toChar, e.toChar] ++ ".mcc".toList ++ mcc.toChars ++
      ".3gppnetwork.org".toList := by
  rw [smfSetFqdn_form]
  simp [PlmnId.labels, Mnc.toChars3, Mnc.padded, digitsToChars, show Digit.toChar 0 = '0' from rfl]

/-- The SMF Set FQDN of an SNPN is constructed from its NID, MNC and MCC, or from an SNPN
domain name. -/
@[req "REQ-23003-28.3.2.9-004"]
theorem smfSetFqdnSnpn_or_domain (k : SmfSetKey SnpnId) (d : SmfSetKey Labels) :
    smfSetFqdnSnpn k = "set".toList ++ k.setId ++ ".smfset.5gc.nid".toList ++
      k.net.nid.toChars ++ ".".toList ++ k.net.plmn.labels ++ ".3gppnetwork.org".toList ∧
    smfSetFqdnDomain d = "set".toList ++ d.setId ++ ".smfset.".toList ++
      joinDots d.net.labels := by
  constructor
  · simp [smfSetFqdnSnpn, Fmt.print, smfSetSnpn, joinDots, PlmnId.labels, mncLabel, mccLabel,
      nidLabel, lit]
  · rw [smfSetFqdnDomain, joinDots_append _ _ (by simp) d.net.ne]
    simp [joinDots, lit]

/-- The MNC and MCC of the SNPN SMF Set FQDN are 3 digits, a 2 digit MNC getting a `0` at the
left side. -/
@[req "REQ-23003-28.3.2.9-005"]
theorem smfSetFqdnSnpn_mnc_mcc (k : SmfSetKey SnpnId) (mcc : Mcc) (d e : Digit) (nid : Nid) :
    k.net.plmn.mnc.toChars3.length = 3 ∧ k.net.plmn.mcc.toChars.length = 3 ∧
    smfSetFqdnSnpn ⟨⟨⟨mcc, .two d e⟩, nid⟩, k.setId, k.valid⟩ = "set".toList ++ k.setId ++
      ".smfset.5gc.nid".toList ++ nid.toChars ++ ".mnc".toList ++ ['0', d.toChar, e.toChar] ++
      ".mcc".toList ++ mcc.toChars ++ ".3gppnetwork.org".toList := by
  refine ⟨mnc_toChars3_length _, mcc_toChars_length _, ?_⟩
  simp [smfSetFqdnSnpn, Fmt.print, smfSetSnpn, joinDots, mncLabel, mccLabel, nidLabel, lit,
    Mnc.toChars3, Mnc.padded, digitsToChars, show Digit.toChar 0 = '0' from rfl]

/-- The NID of the SNPN SMF Set FQDN is encoded as 11 hexadecimal digits. -/
@[req "REQ-23003-28.3.2.9-006"]
theorem smfSetFqdnSnpn_nid (k : SmfSetKey SnpnId) :
    nidLabel k.net.nid = "nid".toList ++
      (hexFixed 1 k.net.nid.mode.val ++ hexFixed 10 k.net.nid.value.val) ∧
    (hexFixed 1 k.net.nid.mode.val ++ hexFixed 10 k.net.nid.value.val).length = 11 ∧
    nidLabel k.net.nid ∈ (smfSetFqdnSnpn k).splitOn '.' :=
  ⟨rfl, by simp, by
    rw [smfSetFqdnSnpn, smfSetSnpn.print_splitOn [] k (by simp)]
    simp [smfSetSnpn]⟩

/-- The SMSF FQDN is its Home Network Domain Name prefixed with the label `smsf` and the
labels assigned by the PLMN. -/
@[req "REQ-23003-28.3.2.10-001" "REQ-23003-28.3.2.10-002"]
theorem smsfFqdn_form (ids : Labels) (p : PlmnId) :
    smsfFqdn ids p = joinDots ids.labels ++ ".smsf.".toList ++ homeNetworkDomain p ∧
    smsfFqdn ids p = joinDots ids.labels ++ ".smsf.5gc.".toList ++ p.labels ++
      ".3gppnetwork.org".toList := by
  have h : smsfFqdn ids p = joinDots ids.labels ++ ".smsf.".toList ++ homeNetworkDomain p := by
    rw [smsfFqdn, homePlmn.print_prefix _ _ (by simp),
      joinDots_append ids.labels [lit "smsf"] ids.ne (by simp), homePlmn_print_nil]
    simp [joinDots, lit]
  refine ⟨h, ?_⟩
  rw [h]
  simp [homeNetworkDomain]

/-- The 5G DDNMF FQDN is `ddnmf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.11-002"]
theorem ddnmfFqdn_form (p : PlmnId) :
    ddnmfFqdn p = "ddnmf.5gc.".toList ++ p.labels ++ ".pub.3gppnetwork.org".toList := by
  simp [ddnmfFqdn, Fmt.print, ddnmf, joinDots, PlmnId.labels, mncLabel, mccLabel, lit]

/-- The MCC and MNC identify the PLMN of the 5G DDNMF, both fields being 3 digits. -/
@[req "REQ-23003-28.3.2.11-003"]
theorem ddnmfFqdn_identifies (p q : PlmnId) (hl : p.mnc.length = q.mnc.length)
    (h : ddnmfFqdn p = ddnmfFqdn q) :
    p = q ∧ p.mnc.toChars3.length = 3 ∧ p.mcc.toChars.length = 3 :=
  ⟨ddnmfFqdn_injective hl h, mnc_toChars3_length _, mcc_toChars_length _⟩

/-- A 2 digit MNC gets one `0` inserted at the left side in the 5G DDNMF FQDN. -/
@[req "REQ-23003-28.3.2.11-004"]
theorem ddnmfFqdn_pads_mnc (mcc : Mcc) (d e : Digit) :
    ddnmfFqdn ⟨mcc, .two d e⟩ = "ddnmf.5gc.mnc".toList ++ ['0', d.toChar, e.toChar] ++
      ".mcc".toList ++ mcc.toChars ++ ".pub.3gppnetwork.org".toList := by
  rw [ddnmfFqdn_form]
  simp [PlmnId.labels, Mnc.toChars3, Mnc.padded, digitsToChars, show Digit.toChar 0 = '0' from rfl]

end FiveGLean.TS23003.Fqdn5Gc
