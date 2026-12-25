/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn

/-!
# TS 23.003 clause 28.7: NAI formats of the 5G System

A Network Access Identifier is `username@realm` (RFC 7542 clause 2.2). This
module models

* the raw NAI and the generic `username@realm` pair of typed parts
  (`UserRealm`), clauses 28.7.1 to 28.7.3;
* the SUCI username (`type<t>.rid<r>.schid<s>...`) with the null scheme, the
  ECIES schemes and HPLMN proprietary schemes, clause 28.7.3, including the
  anonymous SUCI with modified username;
* the realms of the 5GC (`<label>.[nid<NID>.]mnc<MNC>.mcc<MCC>.3gppnetwork.org`)
  and the NAIs built on them (`NetNai`): the SUCI NAI of an IMSI, the NAIs of
  trusted non-3GPP access (clause 28.7.6) including the TNGF variants, the N5CW
  NAIs (28.7.7.0), the 5G-GUTI username (28.7.8), the NAIs of 5G NSWO
  (28.7.9.2 and 28.7.12), the UP-PRUK and CP-PRUK ID NAIs (28.7.10, 28.7.11);
* the decorated NAIs `homerealm!username@otherrealm` (28.7.7.1, 28.7.7.2,
  28.7.9.1, 28.7.9.2);
* the emergency NAI (28.7.4), the alternative NAI (28.7.5) and the "#mps"
  decoration (28.7.6).

Wireline identities (GCI, GLI) are in `FiveGLean.TS23003.NaiWireline`.

Modelling notes. The RFC 7542 username is approximated by a string of `atext`
characters and dots (no `@`, no escapes, no UTF-8); a realm is any string. Every
parser splits at the first `@` or `!`, which is unambiguous because a username
never contains `@`. The MNC in a realm is always the three digit padded form
(clause 28.2), so the realm types store three digits; `Plmn3.ofPlmnId` maps a
`PlmnId` to it.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Nai

open FiveGLean.Spec

/-! ## Text helpers -/

/-- Splits a string at the first occurrence of `c`. -/
def splitFirst (c : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | x :: xs =>
    if x = c then some ([], xs)
    else (splitFirst c xs).map (fun p => (x :: p.1, p.2))

theorem splitFirst_append (c : Char) (a b : List Char) (h : c ∉ a) :
    splitFirst c (a ++ c :: b) = some (a, b) := by
  induction a with
  | nil => simp [splitFirst]
  | cons x xs ih =>
    have hx : x ≠ c := fun e => h (e ▸ List.mem_cons_self)
    have hxs : c ∉ xs := fun m => h (List.mem_cons_of_mem _ m)
    simp [splitFirst, hx, ih hxs]

theorem splitFirst_eq {c : Char} {l a b : List Char} (h : splitFirst c l = some (a, b)) :
    a ++ c :: b = l := by
  induction l generalizing a b with
  | nil => simp [splitFirst] at h
  | cons x xs ih =>
    simp only [splitFirst] at h
    split at h
    · rename_i hx
      simp at h; obtain ⟨rfl, rfl⟩ := h; simp [hx]
    · cases hs : splitFirst c xs with
      | none => simp [hs] at h
      | some p =>
        simp [hs] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [ih hs]

theorem stripPrefix?_ne_head {a b : Char} {as bs : List Char} (h : a ≠ b) :
    stripPrefix? (a :: as) (b :: bs) = none := by
  simp [stripPrefix?, List.isPrefixOf, h]

/-- Characters allowed in the username of a NAI: ASCII letters and digits, the
RFC 7542 `atext` specials, every non-ASCII character (`UTF8-xtra-char`) and the
dot separating the strings of a dot-string (but not `@`). -/
def isAtext (c : Char) : Bool :=
  c.isAlphanum || "!#$%&'*+-/=?^_`{|}~.".toList.contains c || decide (128 ≤ c.toNat)

theorem isAtext_at : isAtext '@' = false := by decide

/-- A username of a NAI. -/
def Username := { s : List Char // s.all isAtext = true }

instance : DecidableEq Username := inferInstanceAs (DecidableEq (Subtype _))

instance : Repr Username where
  reprPrec s _ := repr (String.ofList s.val)

namespace Username

/-- The empty username (an anonymous NAI, RFC 7542 clause 2.4). -/
def empty : Username := ⟨[], rfl⟩

/-- Reads a username. -/
def parse? (cs : List Char) : Option Username :=
  if h : cs.all isAtext = true then some ⟨cs, h⟩ else none

/-- A username from a string literal, checked by `decide`. -/
def ofString (s : String) (h : s.toList.all isAtext = true := by decide) : Username :=
  ⟨s.toList, h⟩

theorem parse?_val (u : Username) : parse? u.val = some u := by
  obtain ⟨s, h⟩ := u
  simp [parse?, h]

theorem no_at (u : Username) : '@' ∉ u.val := by
  intro m
  have := List.all_eq_true.1 u.property '@' m
  rw [isAtext_at] at this
  cases this

end Username

/-- A typed part of a NAI with a total printer and a parser inverse to it. The
printed form never contains `@`. -/
class UserCodec (α : Type) where
  print : α → List Char
  parse? : List Char → Option α
  parse_print : ∀ x, parse? (print x) = some x
  no_at : ∀ x, '@' ∉ print x

theorem UserCodec.print_injective {α : Type} [UserCodec α] : Function.Injective (UserCodec.print (α := α)) := by
  intro a b h
  have ha := UserCodec.parse_print a
  rw [h, UserCodec.parse_print] at ha
  exact (Option.some.inj ha).symm

instance : UserCodec Username where
  print u := u.val
  parse? := Username.parse?
  parse_print := Username.parse?_val
  no_at := Username.no_at

/-! ## The raw NAI -/

/-- A NAI as `username@realm`, both parts raw strings. -/
structure Nai where
  username : List Char
  realm : List Char
  deriving DecidableEq

namespace Nai

/-- `username@realm`. -/
def toChars (n : Nai) : List Char := n.username ++ '@' :: n.realm

/-- Splits at the first `@`. -/
def parse? (cs : List Char) : Option Nai :=
  (splitFirst '@' cs).map (fun p => ⟨p.1, p.2⟩)

theorem parse?_toChars (n : Nai) (h : '@' ∉ n.username) : parse? n.toChars = some n := by
  simp [parse?, toChars, splitFirst_append _ _ _ h]

theorem toChars_of_parse? {cs : List Char} {n : Nai} (h : parse? cs = some n) :
    n.toChars = cs := by
  unfold parse? at h
  cases hs : splitFirst '@' cs with
  | none => simp [hs] at h
  | some p =>
    simp [hs] at h
    subst h
    exact splitFirst_eq hs

end Nai

/-- A NAI whose username has a typed structure. The realm is a raw string. -/
structure UserRealm (U : Type) where
  user : U
  realm : List Char
  deriving DecidableEq

namespace UserRealm

variable {U : Type} [UserCodec U]

/-- `username@realm`. -/
def toChars (n : UserRealm U) : List Char := UserCodec.print n.user ++ '@' :: n.realm

/-- The raw NAI. -/
def toNai (n : UserRealm U) : Nai := ⟨UserCodec.print n.user, n.realm⟩

/-- Reads `username@realm`. -/
def parse? (cs : List Char) : Option (UserRealm U) := do
  let (u, r) ← splitFirst '@' cs
  let user ← UserCodec.parse? u
  pure ⟨user, r⟩

theorem parse?_toChars (n : UserRealm U) : parse? n.toChars = some n := by
  obtain ⟨u, r⟩ := n
  simp [parse?, toChars, splitFirst_append _ _ _ (UserCodec.no_at u), UserCodec.parse_print]

theorem toChars_injective : Function.Injective (toChars (U := U)) := by
  intro a b h
  have ha := parse?_toChars a
  rw [h, parse?_toChars] at ha
  exact (Option.some.inj ha).symm

end UserRealm


/-! ## Character classes of realms and numerals -/

/-- Characters of the realms built in this clause: letters, digits, `.` and `-`. -/
def isLabelChar (c : Char) : Bool := c.isAlphanum || c == '.' || c == '-'

/-- A text made only of label characters. -/
def LabelText (l : List Char) : Prop := l.all isLabelChar = true

instance : DecidablePred LabelText := fun _ => inferInstanceAs (Decidable (_ = true))

theorem LabelText.append {a b : List Char} (ha : LabelText a) (hb : LabelText b) :
    LabelText (a ++ b) := by
  unfold LabelText at *
  simp [List.all_append, ha, hb]

theorem LabelText.not_mem {l : List Char} (h : LabelText l) (c : Char)
    (hc : isLabelChar c = false) : c ∉ l := fun m => by
  have := List.all_eq_true.1 h c m
  rw [hc] at this
  cases this

theorem LabelText.no_at {l : List Char} (h : LabelText l) : '@' ∉ l :=
  h.not_mem '@' (by decide)

theorem LabelText.no_bang {l : List Char} (h : LabelText l) : '!' ∉ l :=
  h.not_mem '!' (by decide)

theorem LabelText.no_dot_of {l : List Char} (h : l.all (fun c => c.isAlphanum) = true) :
    '.' ∉ l := fun m => by
  have := List.all_eq_true.1 h '.' m
  revert this; decide

theorem digit_toChar_alnum : ∀ d : Digit, d.toChar.isAlphanum = true := by decide

theorem hex_toChar_alnum : ∀ d : HexDigit, d.toChar.isAlphanum = true := by decide

theorem digitsToChars_alnum (ds : List Digit) : (digitsToChars ds).all (fun c => c.isAlphanum) = true := by
  simp [digitsToChars, List.all_map, Function.comp_def, digit_toChar_alnum]

theorem hexToChars_alnum (ds : List HexDigit) : (hexToChars ds).all (fun c => c.isAlphanum) = true := by
  simp [hexToChars, List.all_map, Function.comp_def, hex_toChar_alnum]

theorem hexFixed_alnum (w n : Nat) : (hexFixed w n).all (fun c => c.isAlphanum) = true :=
  hexToChars_alnum _

@[simp] theorem dot_not_mem_digits (ds : List Digit) : '.' ∉ digitsToChars ds :=
  LabelText.no_dot_of (digitsToChars_alnum ds)

@[simp] theorem dot_not_mem_hex (ds : List HexDigit) : '.' ∉ hexToChars ds :=
  LabelText.no_dot_of (hexToChars_alnum ds)

theorem labelText_of_alnum {l : List Char} (h : l.all (fun c => c.isAlphanum) = true) :
    LabelText l := by
  unfold LabelText
  rw [List.all_eq_true] at *
  intro c hc
  simp [isLabelChar, h c hc]

theorem labelText_digits (ds : List Digit) : LabelText (digitsToChars ds) :=
  labelText_of_alnum (digitsToChars_alnum ds)

theorem labelText_hex (ds : List HexDigit) : LabelText (hexToChars ds) :=
  labelText_of_alnum (hexToChars_alnum ds)

@[simp] theorem dot_not_mem_digitString {lo hi : Nat} (s : DigitString lo hi) :
    '.' ∉ s.toChars := dot_not_mem_digits _

theorem labelText_digitString {lo hi : Nat} (s : DigitString lo hi) : LabelText s.toChars :=
  labelText_digits _

/-! ## Realms of the 5GC -/

/-- The MCC and the three digit padded MNC of a realm. -/
structure Plmn3 where
  mcc : Mcc
  m1 : Digit
  m2 : Digit
  m3 : Digit
  deriving DecidableEq, Repr

namespace Plmn3

/-- The realm form of a PLMN-Id: the MNC is padded to three digits. -/
def ofPlmnId (p : PlmnId) : Plmn3 :=
  match p.mnc with
  | .two a b => ⟨p.mcc, 0, a, b⟩
  | .three a b c => ⟨p.mcc, a, b, c⟩

/-- `mnc<MNC>.mcc<MCC>`. -/
def labels (p : Plmn3) : List Char :=
  ['m', 'n', 'c'] ++ digitsToChars [p.m1, p.m2, p.m3] ++ ['.', 'm', 'c', 'c'] ++ p.mcc.toChars

/-- Reads exactly `mnc<3 digits>.mcc<3 digits>`. -/
def parse? (cs : List Char) : Option Plmn3 := do
  let r ← stripPrefix? ['m', 'n', 'c'] cs
  let ds ← parseDigits (r.take 3)
  let r ← stripPrefix? ['.', 'm', 'c', 'c'] (r.drop 3)
  let mcc ← Mcc.parse? r
  match ds with
  | [a, b, c] => some ⟨mcc, a, b, c⟩
  | _ => none

theorem labels_length (p : Plmn3) : p.labels.length = 13 := by
  simp [labels, digitsToChars_length, Mcc.toChars, Mcc.digits]

theorem parse?_labels (p : Plmn3) : parse? p.labels = some p := by
  obtain ⟨mcc, a, b, c⟩ := p
  have h3 : (digitsToChars [a, b, c]).length = 3 := by simp [digitsToChars_length]
  simp only [parse?, labels, List.append_assoc, stripPrefix?_append, Option.bind_eq_bind,
    Option.bind_some]
  rw [List.take_left' h3, List.drop_left' h3, stripPrefix?_append]
  simp [parseDigits_digitsToChars, Mcc.parse?_toChars]

/-- The realm form is the same as the `PlmnId` labels of clause 28.2. -/
theorem labels_ofPlmnId (p : PlmnId) : (ofPlmnId p).labels = p.labels := by
  obtain ⟨mcc, mnc⟩ := p
  cases mnc <;> rfl

theorem labelText_labels (p : Plmn3) : LabelText p.labels := by
  unfold labels
  refine LabelText.append (LabelText.append (LabelText.append (by decide) (labelText_digits _))
    (by decide)) ?_
  exact labelText_digits _

end Plmn3

/-- The suffix of every realm of the 5GC. -/
def realmSuffix : List Char := ".3gppnetwork.org".toList

theorem labelText_realmSuffix : LabelText realmSuffix := by decide

/-- A PLMN or SNPN identity as it appears in a realm: the optional NID, the
MNC (three digits) and the MCC. -/
structure NetId where
  plmn : Plmn3
  nid : Option Nid
  deriving DecidableEq

namespace NetId

/-- `[nid<NID>.]mnc<MNC>.mcc<MCC>`. -/
def core (n : NetId) : List Char :=
  match n.nid with
  | none => n.plmn.labels
  | some d => ['n', 'i', 'd'] ++ d.toChars ++ '.' :: n.plmn.labels

/-- `<pre>[nid<NID>.]mnc<MNC>.mcc<MCC>.3gppnetwork.org`, where `pre` is the
leading label(s), with their trailing dot. -/
def realm (pre : List Char) (n : NetId) : List Char := pre ++ n.core ++ realmSuffix

theorem nid_toChars_length (d : Nid) : d.toChars.length = 11 := by
  simp [Nid.toChars]

theorem strip_nid (r : List Char) : stripPrefix? ['n', 'i', 'd'] ('n' :: 'i' :: 'd' :: r) = some r :=
  stripPrefix?_append ['n', 'i', 'd'] r

theorem strip_dot (r : List Char) : stripPrefix? ['.'] ('.' :: r) = some r :=
  stripPrefix?_append ['.'] r

/-- Reads the part after the leading labels. -/
def parseCore? (r : List Char) : Option NetId :=
  match stripPrefix? ['n', 'i', 'd'] r with
  | some r' => do
    let nid ← Nid.parse? (r'.take 11)
    let r'' ← stripPrefix? ['.'] (r'.drop 11)
    let p ← Plmn3.parse? (r''.take 13)
    if r''.drop 13 = realmSuffix then some ⟨p, some nid⟩ else none
  | none => do
    let p ← Plmn3.parse? (r.take 13)
    if r.drop 13 = realmSuffix then some ⟨p, none⟩ else none

/-- Reads a realm with the given leading label(s). -/
def parseRealm? (pre : List Char) (cs : List Char) : Option NetId := do
  let r ← stripPrefix? pre cs
  parseCore? r

theorem parseCore?_core (n : NetId) : parseCore? (n.core ++ realmSuffix) = some n := by
  obtain ⟨p, nid⟩ := n
  have hl := Plmn3.labels_length p
  cases nid with
  | none =>
    obtain ⟨t, ht⟩ : ∃ t, p.labels = 'm' :: t := ⟨_, rfl⟩
    have hnone : stripPrefix? ['n', 'i', 'd'] (p.labels ++ realmSuffix) = none := by
      rw [ht]; exact stripPrefix?_ne_head (by decide)
    have e1 : (p.labels ++ realmSuffix).take 13 = p.labels := List.take_left' hl
    have e2 : (p.labels ++ realmSuffix).drop 13 = realmSuffix := List.drop_left' hl
    simp only [core, parseCore?, hnone, e1, e2, Plmn3.parse?_labels]
    simp
  | some d =>
    have h11 := nid_toChars_length d
    have e1 : (d.toChars ++ '.' :: (p.labels ++ realmSuffix)).take 11 = d.toChars :=
      List.take_left' h11
    have e2 : (d.toChars ++ '.' :: (p.labels ++ realmSuffix)).drop 11 =
        '.' :: (p.labels ++ realmSuffix) := List.drop_left' h11
    have e3 : (p.labels ++ realmSuffix).take 13 = p.labels := List.take_left' hl
    have e4 : (p.labels ++ realmSuffix).drop 13 = realmSuffix := List.drop_left' hl
    simp only [core, List.append_assoc, List.cons_append, List.nil_append]
    unfold parseCore?
    rw [strip_nid]
    simp only [e1, e2, Nid.parse?_toChars, strip_dot, Option.bind_eq_bind, Option.bind_some, e3, e4,
      Plmn3.parse?_labels, ite_true]

theorem parseRealm?_realm (pre : List Char) (n : NetId) :
    parseRealm? pre (n.realm pre) = some n := by
  simp only [parseRealm?, realm, List.append_assoc, stripPrefix?_append]
  exact parseCore?_core n

theorem realm_injective (pre : List Char) : Function.Injective (realm pre) := by
  intro a b h
  have ha := parseRealm?_realm pre a
  rw [h, parseRealm?_realm] at ha
  exact (Option.some.inj ha).symm

theorem labelText_core (n : NetId) : LabelText n.core := by
  unfold core
  cases hn : n.nid with
  | none => exact Plmn3.labelText_labels _
  | some d =>
    have h0 : LabelText ['.'] := by decide
    have h1 : LabelText ('.' :: n.plmn.labels) :=
      LabelText.append (a := ['.']) (b := n.plmn.labels) h0 (Plmn3.labelText_labels n.plmn)
    refine LabelText.append (LabelText.append (by decide) ?_) h1
    unfold Nid.toChars
    exact LabelText.append (labelText_hex _) (labelText_hex _)

theorem labelText_realm {pre : List Char} (h : LabelText pre) (n : NetId) :
    LabelText (n.realm pre) :=
  (h.append (labelText_core n)).append labelText_realmSuffix

/-- The Home Network Domain of clause 28.2 for a PLMN is the realm with the
label `5gc`. -/
theorem realm_homeNetworkDomain (p : PlmnId) :
    NetId.realm "5gc.".toList ⟨Plmn3.ofPlmnId p, none⟩ = homeNetworkDomain p := by
  simp [realm, core, Plmn3.labels_ofPlmnId, homeNetworkDomain, realmSuffix]

/-- The Home Network Domain of clause 28.2 for an SNPN. -/
theorem realm_snpnHomeNetworkDomain (s : SnpnId) :
    NetId.realm "5gc.".toList ⟨Plmn3.ofPlmnId s.plmn, some s.nid⟩ = snpnHomeNetworkDomain s := by
  simp [realm, core, Plmn3.labels_ofPlmnId, snpnHomeNetworkDomain, realmSuffix]

end NetId


/-! ## Generic NAIs over a 5GC realm -/

/-- `username@<pre>[nid<NID>.]mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
structure NetNai (pre : List Char) (U : Type) where
  user : U
  net : NetId
  deriving DecidableEq

namespace NetNai

variable {pre : List Char} {U : Type} [UserCodec U]

/-- The printed NAI. -/
def toChars (n : NetNai pre U) : List Char :=
  UserCodec.print n.user ++ '@' :: n.net.realm pre

/-- Reads the NAI. -/
def parse? (cs : List Char) : Option (NetNai pre U) := do
  let (u, r) ← splitFirst '@' cs
  let user ← UserCodec.parse? u
  let net ← NetId.parseRealm? pre r
  pure ⟨user, net⟩

theorem parse?_toChars (n : NetNai pre U) : parse? n.toChars = some n := by
  obtain ⟨u, net⟩ := n
  simp [parse?, toChars, splitFirst_append _ _ _ (UserCodec.no_at u), UserCodec.parse_print,
    NetId.parseRealm?_realm]

theorem toChars_injective : Function.Injective (toChars (pre := pre) (U := U)) := by
  intro a b h
  have ha := parse?_toChars a
  rw [h, parse?_toChars] at ha
  exact (Option.some.inj ha).symm

/-- The NAI as a `UserRealm` (typed username, raw realm). -/
def toUserRealm (n : NetNai pre U) : UserRealm U := ⟨n.user, n.net.realm pre⟩

theorem toUserRealm_toChars (n : NetNai pre U) : n.toUserRealm.toChars = n.toChars := rfl

end NetNai

/-- Decorated NAI `<home realm>!username@<visited realm>` (RFC 7542 clause
2.7). Both realms carry the same leading label(s) `pre`. -/
structure DecoratedNai (pre : List Char) (U : Type) where
  home : NetId
  user : U
  visited : NetId
  deriving DecidableEq

namespace DecoratedNai

variable {pre : List Char} {U : Type} [UserCodec U]

/-- The printed decorated NAI. -/
def toChars (n : DecoratedNai pre U) : List Char :=
  n.home.realm pre ++ '!' :: (UserCodec.print n.user ++ '@' :: n.visited.realm pre)

/-- Reads a decorated NAI: split at the first `!`, then at the first `@`. -/
def parse? (cs : List Char) : Option (DecoratedNai pre U) := do
  let (h, r) ← splitFirst '!' cs
  let (u, v) ← splitFirst '@' r
  let home ← NetId.parseRealm? pre h
  let user ← UserCodec.parse? u
  let visited ← NetId.parseRealm? pre v
  pure ⟨home, user, visited⟩

theorem parse?_toChars (hpre : LabelText pre) (n : DecoratedNai pre U) :
    parse? n.toChars = some n := by
  obtain ⟨h, u, v⟩ := n
  have hb : '!' ∉ h.realm pre := (NetId.labelText_realm hpre h).no_bang
  simp [parse?, toChars, splitFirst_append _ _ _ hb, splitFirst_append _ _ _ (UserCodec.no_at u),
    UserCodec.parse_print, NetId.parseRealm?_realm]

theorem toChars_injective (hpre : LabelText pre) :
    Function.Injective (toChars (pre := pre) (U := U)) := by
  intro a b h
  have ha := parse?_toChars hpre a
  rw [h, parse?_toChars hpre] at ha
  exact (Option.some.inj ha).symm

end DecoratedNai

/-! ## Literals

Fixed texts are named constants so that the proofs can rewrite them as units. -/

/-- The text `userid`. -/
def kUserid : List Char := "userid".toList

/-- The text `hnkey`. -/
def kHnkey : List Char := "hnkey".toList

/-- The text `ecckey`. -/
def kEcckey : List Char := "ecckey".toList

/-- The text `cip`. -/
def kCip : List Char := "cip".toList

/-- The text `mac`. -/
def kMac : List Char := "mac".toList

/-- The text `out`. -/
def kOut : List Char := "out".toList

/-- The text `type`. -/
def kType : List Char := "type".toList

/-- The text `.rid`. -/
def kRid : List Char := ".rid".toList

/-- The text `schid`. -/
def kSchid : List Char := "schid".toList

/-! ## SUCI username (clause 28.7.3, clause 2.2B) -/

/-- Builds a digit string from a literal, checked by `decide`. -/
def digs (lo hi : Nat) (s : String)
    (h : (DigitString.ofString? lo hi s).isSome = true := by decide) : DigitString lo hi :=
  (DigitString.ofString? lo hi s).get h

/-- The scheme output of a SUCI in its NAI username form. -/
inductive SchemeOutput where
  /-- Null scheme: `userid<MSIN or username>`. -/
  | null (userid : Username)
  /-- ECIES Profile A or B: `hnkey<id>.ecckey<hex>.cip<hex>.mac<hex>`. -/
  | ecies (hnkey : DigitString 1 3) (ecckey cip mac : List HexDigit)
  /-- HPLMN proprietary scheme: `hnkey<id>.out<HPLMN defined output>`. -/
  | proprietary (hnkey : DigitString 1 3) (out : Username)
  deriving DecidableEq

namespace SchemeOutput

/-- The printed scheme output. -/
def toChars : SchemeOutput → List Char
  | null u => kUserid ++ u.val
  | ecies k e c m =>
    kHnkey ++ k.toChars ++ '.' :: (kEcckey ++ hexToChars e ++
      '.' :: (kCip ++ hexToChars c ++ '.' :: (kMac ++ hexToChars m)))
  | proprietary k o => kHnkey ++ k.toChars ++ '.' :: (kOut ++ o.val)

/-- Reads the scheme output. -/
def parse? (r : List Char) : Option SchemeOutput :=
  match stripPrefix? kUserid r with
  | some u => (Username.parse? u).map null
  | none => do
    let r ← stripPrefix? kHnkey r
    let (k, r) ← splitFirst '.' r
    let k ← DigitString.parse? 1 3 k
    match stripPrefix? kEcckey r with
    | some r => do
      let (e, r) ← splitFirst '.' r
      let e ← parseHex e
      let r ← stripPrefix? kCip r
      let (c, r) ← splitFirst '.' r
      let c ← parseHex c
      let r ← stripPrefix? kMac r
      let m ← parseHex r
      pure (ecies k e c m)
    | none => do
      let r ← stripPrefix? kOut r
      let o ← Username.parse? r
      pure (proprietary k o)

theorem strip_userid_hnkey (r : List Char) :
    stripPrefix? kUserid (kHnkey ++ r) = none :=
  stripPrefix?_ne_head (a := 'u') (b := 'h') (by decide) (as := ['s', 'e', 'r', 'i', 'd'])
    (bs := ['n', 'k', 'e', 'y'] ++ r)

theorem strip_ecckey_out (r : List Char) :
    stripPrefix? kEcckey (kOut ++ r) = none :=
  stripPrefix?_ne_head (a := 'e') (b := 'o') (by decide) (as := ['c', 'c', 'k', 'e', 'y'])
    (bs := ['u', 't'] ++ r)

theorem parse?_toChars (o : SchemeOutput) : parse? o.toChars = some o := by
  cases o with
  | null u =>
    simp [toChars, parse?, stripPrefix?_append, Username.parse?_val]
  | ecies k e c m =>
    simp [toChars, parse?, strip_userid_hnkey, stripPrefix?_append,
      splitFirst_append, parseHex_hexToChars, DigitString.parse?_toChars]
  | proprietary k o =>
    simp [toChars, parse?, strip_userid_hnkey, strip_ecckey_out, stripPrefix?_append,
      splitFirst_append, DigitString.parse?_toChars, Username.parse?_val]

end SchemeOutput

/-- The username part of a SUCI in NAI format:
`type<supi type>.rid<routing indicator>.schid<protection scheme id>.<output>`. -/
structure SuciUsername where
  /-- SUPI type digit (0 IMSI, 1 NSI, 2 GLI, 3 GCI). -/
  supiType : Digit
  /-- Routing Indicator: 1 to 4 digits, all significant. -/
  rid : DigitString 1 4
  /-- Protection scheme identifier: decimal, 0 to 15. -/
  schid : DigitString 1 2
  output : SchemeOutput
  deriving DecidableEq

namespace SuciUsername

/-- The printed username: `type<type>.rid<RI>.schid<id>.` followed by the form of
the protection scheme (`userid…`, `hnkey…ecckey….cip….mac…` or `hnkey….out…`). -/
@[req "REQ-23003-28.7.3-007"]
def toChars (u : SuciUsername) : List Char :=
  kType ++ u.supiType.toChar :: (kRid ++ u.rid.toChars ++
    '.' :: (kSchid ++ u.schid.toChars ++ '.' :: u.output.toChars))

/-- Reads the username. -/
def parse? (cs : List Char) : Option SuciUsername := do
  let r ← stripPrefix? kType cs
  match r with
  | [] => none
  | t :: r => do
    let ty ← Digit.ofChar? t
    let r ← stripPrefix? kRid r
    let (rid, r) ← splitFirst '.' r
    let rid ← DigitString.parse? 1 4 rid
    let r ← stripPrefix? kSchid r
    let (sch, r) ← splitFirst '.' r
    let sch ← DigitString.parse? 1 2 sch
    let out ← SchemeOutput.parse? r
    pure ⟨ty, rid, sch, out⟩

theorem parse?_toChars (u : SuciUsername) : parse? u.toChars = some u := by
  obtain ⟨t, r, s, o⟩ := u
  simp [parse?, toChars, stripPrefix?_append, Digit.ofChar?_toChar, splitFirst_append,
    DigitString.parse?_toChars, SchemeOutput.parse?_toChars]


theorem labelText_digitString' {lo hi : Nat} (d : DigitString lo hi) : '@' ∉ d.toChars :=
  (labelText_digitString d).no_at

theorem SchemeOutput.no_at (o : SchemeOutput) : '@' ∉ o.toChars := by
  cases o with
  | null u =>
    have := Username.no_at u
    simp [SchemeOutput.toChars, kUserid, this]
  | ecies k e c m =>
    have h1 := (labelText_hex e).no_at
    have h2 := (labelText_hex c).no_at
    have h3 := (labelText_hex m).no_at
    have h4 := labelText_digitString' k
    simp [SchemeOutput.toChars, kHnkey, kEcckey, kCip, kMac, h1, h2, h3, h4]
  | proprietary k o =>
    have h4 := labelText_digitString' k
    have := Username.no_at o
    simp [SchemeOutput.toChars, kHnkey, kOut, h4, this]

theorem no_at (u : SuciUsername) : '@' ∉ u.toChars := by
  have h1 := (labelText_digitString u.rid).no_at
  have h2 := (labelText_digitString u.schid).no_at
  have h3 := SchemeOutput.no_at u.output
  have h4 : '@' ≠ u.supiType.toChar := by
    have := digit_toChar_alnum u.supiType
    intro e; rw [← e] at this; revert this; decide
  simp [toChars, kType, kRid, kSchid, h1, h2, h3, h4]

instance : UserCodec SuciUsername where
  print := toChars
  parse? := parse?
  parse_print := parse?_toChars
  no_at := no_at

end SuciUsername


/-! ### Validity and anonymous SUCI -/

/-- The numeric value of a decimal digit string. -/
def dsValue {lo hi : Nat} (d : DigitString lo hi) : Nat := ofDigitsBE 10 d.val

namespace SchemeOutput

/-- The protection scheme identifier class of a scheme output: 0 for the null
scheme, 1 and 2 for ECIES Profile A and B, 3 to 15 otherwise (clause 2.2B,
TS 33.501 Annex C). -/
def SchemeIdOk (o : SchemeOutput) (schid : Nat) : Prop :=
  match o with
  | null _ => schid = 0
  | ecies _ _ _ _ => schid = 1 ∨ schid = 2
  | proprietary _ _ => 3 ≤ schid ∧ schid ≤ 15

/-- The Home Network Public Key Identifier is 0 if and only if the null
scheme is used. -/
def HnkeyOk (o : SchemeOutput) : Prop :=
  match o with
  | null _ => True
  | ecies k _ _ _ => dsValue k ≤ 255 ∧ dsValue k ≠ 0
  | proprietary k _ => dsValue k ≤ 255 ∧ dsValue k ≠ 0

end SchemeOutput

/-- Range checks of the SUCI fields of clause 2.2B: SUPI type 0 to 7,
protection scheme identifier 0 to 15, consistent with the scheme output. -/
def SuciUsername.Valid (u : SuciUsername) : Prop :=
  u.supiType.val ≤ 7 ∧ dsValue u.schid ≤ 15 ∧ u.output.SchemeIdOk (dsValue u.schid) ∧ u.output.HnkeyOk

/-- Is the output of the null scheme? -/
def SuciUsername.isNull (u : SuciUsername) : Prop :=
  match u.output with
  | .null _ => True
  | _ => False

/-- The username `anonymous` (RFC 7542 clause 2.4). -/
def anonymousName : Username := Username.ofString "anonymous"

theorem atext_of_alnum {c : Char} (h : c.isAlphanum = true) : isAtext c = true := by
  simp [isAtext, h]

/-- `anonymous` followed by a 64-bit random number as 16 hexadecimal digits:
the modified username of an anonymous SUCI in trusted non-3GPP access to the
5GCN of an SNPN (clause 28.7.3). -/
@[req "REQ-23003-28.7.3-008"]
def anonymousRandom (r : Fin (2 ^ 64)) : Username :=
  ⟨"anonymous".toList ++ hexFixed 16 r.val, by
    rw [List.all_append]
    have h1 : "anonymous".toList.all isAtext = true := by decide
    have h2 : (hexFixed 16 r.val).all isAtext = true := by
      have := hexFixed_alnum 16 r.val
      rw [List.all_eq_true] at *
      intro c hc
      exact atext_of_alnum (this c hc)
    rw [h1, h2]; rfl⟩

/-- An anonymous SUCI: SUPI type 1, null scheme, username `anonymous` or empty. -/
def anonymousSuci (rid : DigitString 1 4) (name : Username) : SuciUsername :=
  ⟨1, rid, digs 1 2 "0", .null name⟩

theorem anonymousSuci_valid (rid : DigitString 1 4) (name : Username) :
    (anonymousSuci rid name).Valid := by
  simp [anonymousSuci, SuciUsername.Valid, SchemeOutput.SchemeIdOk, SchemeOutput.HnkeyOk,
    dsValue, digs, DigitString.ofString?, DigitString.parse?, parseDigits, ofDigitsBE]
  decide

/-! ## 5G-GUTI username (clause 28.7.8) -/

/-- The text `tmsi`. -/
def kTmsi : List Char := "tmsi".toList
/-- The text `.pt`. -/
def kPt : List Char := ".pt".toList
/-- The text `.set`. -/
def kSet : List Char := ".set".toList
/-- The text `.region`. -/
def kRegion : List Char := ".region".toList

/-- The 5G-GUTI fields that appear in its NAI username: 5G-TMSI (32 bits),
AMF Pointer (6 bits), AMF Set ID (10 bits) and AMF Region ID (8 bits). -/
structure GutiUsername where
  tmsi : Fin (2 ^ 32)
  pointer : Fin (2 ^ 6)
  set : Fin (2 ^ 10)
  region : Fin (2 ^ 8)
  deriving DecidableEq, Repr

namespace GutiUsername

/-- The 5G-TMSI as exactly 8 hexadecimal digits (leading zeros inserted). -/
@[req "REQ-23003-28.7.8-003"]
def tmsiChars (u : GutiUsername) : List Char := hexFixed 8 u.tmsi.val

/-- The AMF Pointer as exactly 2 hexadecimal digits (leading zeros inserted). -/
def pointerChars (u : GutiUsername) : List Char := hexFixed 2 u.pointer.val

/-- The AMF Region ID as exactly 2 hexadecimal digits (leading zeros inserted). -/
def regionChars (u : GutiUsername) : List Char := hexFixed 2 u.region.val

/-- The AMF Set ID as exactly 3 hexadecimal digits (leading zeros inserted). -/
@[req "REQ-23003-28.7.8-005"]
def setChars (u : GutiUsername) : List Char := hexFixed 3 u.set.val

/-- `tmsi<5G-TMSI>.pt<AMF Pointer>.set<AMF Set Id>.region<AMF Region Id>`, with
the AMF Pointer and AMF Region ID padded to 2 hexadecimal digits. -/
@[req "REQ-23003-28.7.8-002"]
def toChars (u : GutiUsername) : List Char :=
  kTmsi ++ u.tmsiChars ++ kPt ++ u.pointerChars ++ kSet ++ u.setChars ++ kRegion ++ u.regionChars

/-- Reads the username (hexadecimal digits of either case). -/
def parse? (cs : List Char) : Option GutiUsername := do
  let r ← stripPrefix? kTmsi cs
  let t ← parseHexFixed 8 (r.take 8)
  let r ← stripPrefix? kPt (r.drop 8)
  let p ← parseHexFixed 2 (r.take 2)
  let r ← stripPrefix? kSet (r.drop 2)
  let s ← parseHexFixed 3 (r.take 3)
  let r ← stripPrefix? kRegion (r.drop 3)
  let g ← parseHexFixed 2 r
  if h : t < 2 ^ 32 ∧ p < 2 ^ 6 ∧ s < 2 ^ 10 ∧ g < 2 ^ 8 then
    some ⟨⟨t, h.1⟩, ⟨p, h.2.1⟩, ⟨s, h.2.2.1⟩, ⟨g, h.2.2.2⟩⟩
  else none

theorem take_hexFixed (w n : Nat) (rest : List Char) : (hexFixed w n ++ rest).take w = hexFixed w n :=
  List.take_left' (hexFixed_length w n)

theorem drop_hexFixed (w n : Nat) (rest : List Char) : (hexFixed w n ++ rest).drop w = rest :=
  List.drop_left' (hexFixed_length w n)

theorem parse?_toChars (u : GutiUsername) : parse? u.toChars = some u := by
  obtain ⟨⟨t, ht⟩, ⟨p, hp⟩, ⟨s, hs⟩, ⟨g, hg⟩⟩ := u
  have h8 : t < 16 ^ 8 := by have : (2 : Nat) ^ 32 = 16 ^ 8 := by decide
                             omega
  have h2 : p < 16 ^ 2 := by have : (2 : Nat) ^ 6 = 64 := by decide
                             have : (16 : Nat) ^ 2 = 256 := by decide
                             omega
  have h3 : s < 16 ^ 3 := by have : (2 : Nat) ^ 10 = 1024 := by decide
                             have : (16 : Nat) ^ 3 = 4096 := by decide
                             omega
  have h2' : g < 16 ^ 2 := by have : (2 : Nat) ^ 8 = 256 := by decide
                              have : (16 : Nat) ^ 2 = 256 := by decide
                              omega
  simp only [parse?, toChars, tmsiChars, pointerChars, setChars, regionChars, List.append_assoc,
    stripPrefix?_append, Option.bind_eq_bind, Option.bind_some, take_hexFixed, drop_hexFixed,
    parseHexFixed_hexFixed 8 t h8, parseHexFixed_hexFixed 2 p h2, parseHexFixed_hexFixed 3 s h3,
    parseHexFixed_hexFixed 2 g h2']
  simp [ht, hp, hs, hg]

theorem no_at (u : GutiUsername) : '@' ∉ u.toChars := by
  have a := fun w n => (labelText_hex (toFixed 16 w n)).no_at
  have h1 : '@' ∉ hexFixed 8 u.tmsi.val := a 8 _
  have h2 : '@' ∉ hexFixed 2 u.pointer.val := a 2 _
  have h3 : '@' ∉ hexFixed 3 u.set.val := a 3 _
  have h4 : '@' ∉ hexFixed 2 u.region.val := a 2 _
  simp [toChars, tmsiChars, pointerChars, setChars, regionChars, kTmsi, kPt, kSet, kRegion,
    h1, h2, h3, h4]

instance : UserCodec GutiUsername where
  print := toChars
  parse? := parse?
  parse_print := parse?_toChars
  no_at := no_at

end GutiUsername


/-! ## SUPI and SUCI in NAI format (clauses 28.7.2 and 28.7.3) -/

/-- The NAI of a SUPI containing a network specific identifier:
`username@realm`. -/
abbrev SupiNai := UserRealm Username

/-- The printed SUPI NAI, `username@realm`. -/
def SupiNai.toChars (n : SupiNai) : List Char := n.user.val ++ '@' :: n.realm

theorem SupiNai.parse?_toChars (n : SupiNai) :
    (UserRealm.parse? (SupiNai.toChars n) : Option SupiNai) = some n :=
  UserRealm.parse?_toChars n

/-- In SNPN scenarios the realm part of the SUPI NAI may be the Home Network
Domain of the SNPN (clause 28.2). -/
@[req "REQ-23003-28.7.2-003"]
def SupiNai.ofSnpn (u : Username) (s : SnpnId) : SupiNai := ⟨u, snpnHomeNetworkDomain s⟩

/-- The NAI of a SUCI: `username@realm` with the typed SUCI username. -/
abbrev SuciNai := UserRealm SuciUsername

/-- The SUCI of a network specific identifier SUPI (SUPI type 1) is a NAI whose
realm part is identical to the realm of the SUPI. -/
def SuciNai.ofNsi (s : SupiNai) (rid : DigitString 1 4) (schid : DigitString 1 2)
    (output : SchemeOutput) : SuciNai :=
  ⟨⟨1, rid, schid, output⟩, s.realm⟩

/-- In an SNPN the realm of the SUCI may include the MCC, the MNC and the NID of the
SNPN: the realm of the SUPI that uses the Home Network Domain of the SNPN. -/
def SuciNai.ofNsiSnpn (u : Username) (s : SnpnId) (rid : DigitString 1 4)
    (schid : DigitString 1 2) (output : SchemeOutput) : SuciNai :=
  SuciNai.ofNsi (SupiNai.ofSnpn u s) rid schid output

/-- The SUCI of a network specific identifier SUPI under the null scheme. -/
def SuciNai.ofNsiNull (s : SupiNai) (rid : DigitString 1 4) : SuciNai :=
  SuciNai.ofNsi s rid (digs 1 2 "0") (.null s.user)

theorem SuciNai.ofNsiNull_realm (s : SupiNai) (rid : DigitString 1 4) :
    (SuciNai.ofNsiNull s rid).realm = s.realm := rfl

/-- The leading label of the realm of a SUCI of an IMSI. -/
def k5gc : List Char := "5gc.".toList

/-- The NAI of the SUCI of an IMSI: its realm is
`5gc.[nid<NID>.]mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
abbrev ImsiSuciNai := NetNai k5gc SuciUsername

/-- The SUCI NAI of an IMSI of PLMN `p`: the realm is built from the MNC and MCC
of the IMSI, with the NID of the SNPN when it is available. -/
def ImsiSuciNai.ofImsi (p : PlmnId) (nid : Option Nid) (u : SuciUsername) : ImsiSuciNai :=
  ⟨u, ⟨Plmn3.ofPlmnId p, nid⟩⟩

/-- The IMSI realm without NID is the Home Network Domain of the PLMN. -/
theorem ImsiSuciNai.realm_plmn (p : PlmnId) (u : SuciUsername) :
    (UserRealm.toChars (⟨u, homeNetworkDomain p⟩ : SuciNai)) =
      (NetNai.toChars (⟨u, ⟨Plmn3.ofPlmnId p, none⟩⟩ : ImsiSuciNai)) := by
  simp only [UserRealm.toChars, NetNai.toChars]
  rw [← NetId.realm_homeNetworkDomain p]
  rfl

/-! ## Emergency NAI (clause 28.7.4) -/

/-- The text `imei`. -/
def kImei : List Char := "imei".toList
/-- The text `mac`. -/
def kMacp : List Char := "mac".toList
/-- The realm `sos.invalid`. -/
def kSos : List Char := "sos.invalid".toList

/-- The identity of an emergency NAI: the IMEI (15 digits) or, if there is no
IMEI, the MAC address (12 hexadecimal digits without separators). -/
inductive EmergencyId where
  | imei (digits : DigitString 15 15)
  | mac (addr : Fin (2 ^ 48))
  deriving DecidableEq

namespace EmergencyId

/-- `imei<IMEI>` or `mac<MAC>`. -/
def toChars : EmergencyId → List Char
  | imei d => kImei ++ d.toChars
  | mac a => kMacp ++ hexFixed 12 a.val

/-- Reads the username. -/
def parse? (cs : List Char) : Option EmergencyId :=
  match stripPrefix? kImei cs with
  | some r => (DigitString.parse? 15 15 r).map imei
  | none => do
    let r ← stripPrefix? kMacp cs
    let a ← parseHexFixed 12 r
    if h : a < 2 ^ 48 then some (mac ⟨a, h⟩) else none

theorem strip_imei_mac (r : List Char) : stripPrefix? kImei (kMacp ++ r) = none :=
  stripPrefix?_ne_head (a := 'i') (b := 'm') (by decide) (as := ['m', 'e', 'i'])
    (bs := ['a', 'c'] ++ r)

theorem parse?_toChars (e : EmergencyId) : parse? e.toChars = some e := by
  cases e with
  | imei d => simp [toChars, parse?, stripPrefix?_append, DigitString.parse?_toChars]
  | mac a =>
    obtain ⟨a, ha⟩ := a
    have h : a < 16 ^ 12 := by
      have : (2 : Nat) ^ 48 = 16 ^ 12 := by decide
      omega
    simp [toChars, parse?, strip_imei_mac, stripPrefix?_append, parseHexFixed_hexFixed 12 a h, ha]

theorem no_at (e : EmergencyId) : '@' ∉ e.toChars := by
  cases e with
  | imei d => simp [toChars, kImei, (labelText_digitString d).no_at]
  | mac a =>
    have h : '@' ∉ hexFixed 12 a.val := (labelText_hex (toFixed 16 12 a.val)).no_at
    simp [toChars, kMacp, h]

instance : UserCodec EmergencyId where
  print := toChars
  parse? := parse?
  parse_print := parse?_toChars
  no_at := no_at

end EmergencyId

/-- The Emergency NAI for Limited Service State: `imei<IMEI>@sos.invalid` or
`mac<MAC>@sos.invalid`. -/
@[req "REQ-23003-28.7.4-001"]
def EmergencyNai.toChars (e : EmergencyId) : List Char :=
  UserCodec.print e ++ '@' :: kSos

/-- Reads an emergency NAI. -/
def EmergencyNai.parse? (cs : List Char) : Option EmergencyId := do
  let n ← (UserRealm.parse? cs : Option (UserRealm EmergencyId))
  if n.realm = kSos then some n.user else none

theorem EmergencyNai.parse?_toChars (e : EmergencyId) :
    EmergencyNai.parse? (EmergencyNai.toChars e) = some e := by
  have := UserRealm.parse?_toChars (⟨e, kSos⟩ : UserRealm EmergencyId)
  simp only [EmergencyNai.parse?, EmergencyNai.toChars]
  have h : (UserRealm.toChars (⟨e, kSos⟩ : UserRealm EmergencyId)) = UserCodec.print e ++ '@' :: kSos := rfl
  rw [← h, this]
  simp

/-! ## Alternative NAI (clause 28.7.5) -/

/-- The realm `unreachable.3gppnetwork.org`. -/
def kUnreachable : List Char := "unreachable.3gppnetwork.org".toList

/-- The Alternative NAI: any non-null username with the realm
`unreachable.3gppnetwork.org`. -/
@[req "REQ-23003-28.7.5-003"]
structure AlternativeNai where
  user : Username
  nonNull : user.val ≠ []

namespace AlternativeNai

/-- The Alternative NAI as a NAI `any_username@unreachable.3gppnetwork.org`. -/
def toNai (n : AlternativeNai) : Nai := ⟨n.user.val, kUnreachable⟩

/-- `<any_non_null_string>@unreachable.3gppnetwork.org`. -/
def toChars (n : AlternativeNai) : List Char := n.user.val ++ '@' :: kUnreachable

theorem toNai_toChars (n : AlternativeNai) : n.toNai.toChars = n.toChars := rfl

/-- Reads an Alternative NAI. -/
def parse? (cs : List Char) : Option AlternativeNai := do
  let n ← (UserRealm.parse? cs : Option (UserRealm Username))
  if h : n.realm = kUnreachable ∧ n.user.val ≠ [] then some ⟨n.user, h.2⟩ else none

theorem parse?_toChars (n : AlternativeNai) : parse? n.toChars = some n := by
  obtain ⟨u, h⟩ := n
  have := UserRealm.parse?_toChars (⟨u, kUnreachable⟩ : UserRealm Username)
  have e : (UserRealm.toChars (⟨u, kUnreachable⟩ : UserRealm Username)) = u.val ++ '@' :: kUnreachable := rfl
  simp only [parse?, toChars]
  rw [← e, this]
  simp [h]

/-- The Alternative NAI shall not be routable from any AAA server: no AAA
routing function (given abstractly as a predicate on realms) routes its realm. -/
@[req "REQ-23003-28.7.5-002"]
def NotRoutable (routable : List Char → Prop) (_ : AlternativeNai) : Prop :=
  ¬ routable kUnreachable

end AlternativeNai

/-! ## NAIs for trusted non-3GPP access (clause 28.7.6) -/

/-- The leading label `nai.5gc.`. -/
def kNai5gc : List Char := "nai.5gc.".toList

/-- The NAI derived by a UE for EAP authentication via a trusted non-3GPP
access network: `<any_non_null_string>@nai.5gc.[nid<NID>.]mnc<MNC>.mcc<MCC>.3gppnetwork.org`
for a selected PLMN (no NID) or SNPN (with NID). -/
abbrev TnapNai := NetNai kNai5gc Username

/-- The NAI derived from the identity of the selected PLMN. -/
def TnapNai.ofPlmn (u : Username) (_ : u.val ≠ []) (p : PlmnId) : TnapNai :=
  ⟨u, ⟨Plmn3.ofPlmnId p, none⟩⟩

/-- The NAI derived from the identity of the selected SNPN. -/
def TnapNai.ofSnpn (u : Username) (_ : u.val ≠ []) (s : SnpnId) : TnapNai :=
  ⟨u, ⟨Plmn3.ofPlmnId s.plmn, some s.nid⟩⟩

/-- The text `tngfid`. -/
def kTngfid : List Char := "tngfid".toList

/-- A `utf8-rtext` character of IETF RFC 7542 clause 2.2: an ASCII letter or
digit, or a non-ASCII character. -/
def isNaiRtext (c : Char) : Bool := c.isAlphanum || decide (128 ≤ c.toNat)

/-- A `label` of a NAI realm (IETF RFC 7542 clause 2.2): non-empty, made of
`utf8-rtext` characters and hyphens, not starting or ending with a hyphen. -/
def isNaiLabel (l : List Char) : Bool :=
  (l.head?.map isNaiRtext).getD false && (l.getLast?.map isNaiRtext).getD false &&
    l.all (fun c => isNaiRtext c || c == '-')

/-- A TNGF ID: it complies with the syntax of a label in the realm part of a
NAI. -/
@[req "REQ-23003-28.7.6-004" "REQ-23003-28.7.6-006"]
def TngfId := { l : List Char // isNaiLabel l = true }

instance : DecidableEq TngfId := inferInstanceAs (DecidableEq (Subtype _))

theorem TngfId.no_dot (t : TngfId) : '.' ∉ t.val := fun m => by
  have h := t.property
  simp only [isNaiLabel, Bool.and_eq_true] at h
  have := List.all_eq_true.1 h.2 '.' m
  revert this; decide

/-- The NAI derived for a selected TNGF (and PLMN or SNPN):
`<any_non_null_string>@tngfid<TNGF ID>.nai.5gc.[nid<NID>.]mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
structure TngfNai where
  user : Username
  nonNull : user.val ≠ []
  tngf : TngfId
  net : NetId
  deriving DecidableEq

namespace TngfNai

/-- The printed NAI. -/
def toChars (n : TngfNai) : List Char :=
  n.user.val ++ '@' :: (kTngfid ++ n.tngf.val ++ '.' :: n.net.realm kNai5gc)

/-- Reads the NAI. -/
def parse? (cs : List Char) : Option TngfNai := do
  let (u, r) ← splitFirst '@' cs
  let user ← Username.parse? u
  let r ← stripPrefix? kTngfid r
  let (t, r) ← splitFirst '.' r
  let net ← NetId.parseRealm? kNai5gc r
  if h : user.val ≠ [] ∧ isNaiLabel t = true then some ⟨user, h.1, ⟨t, h.2⟩, net⟩ else none

theorem parse?_toChars (n : TngfNai) : parse? n.toChars = some n := by
  obtain ⟨u, hu, ⟨t, ht⟩, net⟩ := n
  have hd : '.' ∉ t := TngfId.no_dot ⟨t, ht⟩
  simp [parse?, toChars, splitFirst_append _ _ _ (Username.no_at u), Username.parse?_val,
    stripPrefix?_append, splitFirst_append _ _ _ hd, NetId.parseRealm?_realm, hu, ht]

end TngfNai

/-- The username of the NAI, with `"#mps"` appended when the UE is configured
with access identity 1 (TS 24.501) and to apply NAI decoration for MPS
(TS 24.368). -/
@[req "REQ-23003-28.7.6-007"]
def Username.withMps (u : Username) (accessIdentity1 mpsDecoration : Bool) : Username :=
  if accessIdentity1 && mpsDecoration then
    ⟨u.val ++ "#mps".toList, by
      rw [List.all_append, u.property]
      rfl⟩
  else u

theorem Username.withMps_val (u : Username) :
    (u.withMps true true).val = u.val ++ "#mps".toList := rfl

theorem Username.withMps_of_not (u : Username) (a m : Bool) (h : (a && m) = false) :
    u.withMps a m = u := by
  simp [Username.withMps, h]

/-! ## NAI of the 5G-GUTI (clause 28.7.8) -/

/-- The NAI of the 5G-GUTI: `username@realm` with the GUTI username. -/
abbrev GutiNai := UserRealm GutiUsername

/-- The printed 5G-GUTI NAI, `username@realm`. -/
def GutiNai.toChars (n : GutiNai) : List Char := n.user.toChars ++ '@' :: n.realm

theorem GutiNai.parse?_toChars (n : GutiNai) :
    (UserRealm.parse? (GutiNai.toChars n) : Option GutiNai) = some n :=
  UserRealm.parse?_toChars n

/-! ## N5CW devices (clauses 28.7.7.0 to 28.7.7.2) -/

/-- The 5G device unique identity of an N5CW device: the SUCI username of
clause 28.7.3, or the 5G-GUTI username of clause 28.7.8 when the device is
registered to the 5GCN via NG-RAN. -/
inductive DeviceId where
  | suci (u : SuciUsername)
  | guti (u : GutiUsername)
  deriving DecidableEq

namespace DeviceId

/-- The printed identity. -/
def toChars : DeviceId → List Char
  | suci u => u.toChars
  | guti u => u.toChars

/-- Reads an identity: a SUCI username starts with `type`, a GUTI username with
`tmsi`. -/
def parse? (cs : List Char) : Option DeviceId :=
  match SuciUsername.parse? cs with
  | some u => some (suci u)
  | none => (GutiUsername.parse? cs).map guti

theorem strip_type_tmsi (r : List Char) : stripPrefix? kType (kTmsi ++ r) = none := by
  simp [stripPrefix?, kType, kTmsi, List.isPrefixOf]

theorem parse?_toChars (d : DeviceId) : parse? d.toChars = some d := by
  cases d with
  | suci u => simp [toChars, parse?, SuciUsername.parse?_toChars]
  | guti u =>
    have h : SuciUsername.parse? u.toChars = none := by
      simp [GutiUsername.toChars, SuciUsername.parse?, strip_type_tmsi]
    simp [toChars, parse?, h, GutiUsername.parse?_toChars]

theorem no_at (d : DeviceId) : '@' ∉ d.toChars := by
  cases d with
  | suci u => exact SuciUsername.no_at u
  | guti u => exact GutiUsername.no_at u

instance : UserCodec DeviceId where
  print := toChars
  parse? := parse?
  parse_print := parse?_toChars
  no_at := no_at

end DeviceId

/-- The leading label `nai.5gc-nn.` (N5CW devices). -/
def kNai5gcNn : List Char := "nai.5gc-nn.".toList

/-- The NAI of an N5CW device in a selected PLMN or SNPN:
`<5G_device_unique_identity>@nai.5gc-nn.[nid<NID>.]mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
abbrev N5cwNai := NetNai kNai5gcNn DeviceId

/-- The NAI derived from the identity of the selected PLMN. -/
def N5cwNai.ofPlmn (d : DeviceId) (p : PlmnId) : N5cwNai := ⟨d, ⟨Plmn3.ofPlmnId p, none⟩⟩

/-- The NAI derived from the identity of the selected SNPN. -/
def N5cwNai.ofSnpn (d : DeviceId) (s : SnpnId) : N5cwNai :=
  ⟨d, ⟨Plmn3.ofPlmnId s.plmn, some s.nid⟩⟩

/-- Choice of the device identity of an N5CW device: a 5G-GUTI if the device
is registered to the 5GCN via NG-RAN, otherwise a SUCI. -/
def N5cwNai.IdentityRule (registeredViaNgRan : Bool) (n : N5cwNai) : Prop :=
  match n.user with
  | .suci _ => registeredViaNgRan = false
  | .guti _ => registeredViaNgRan = true

/-- Decorated NAI of an N5CW device in roaming scenarios:
`nai.5gc-nn.[nid<NID_Home>.]mnc<homeMNC>.mcc<homeMCC>.3gppnetwork.org!<id>@nai.5gc-nn.[nid<NID_visited>.]mnc<visitedMNC>.mcc<visitedMCC>.3gppnetwork.org`. -/
abbrev N5cwDecoratedNai := DecoratedNai kNai5gcNn DeviceId

/-- The printed NAI of an N5CW device: without a visited network it is the NAI
of clause 28.7.7.0; in roaming it is the decorated NAI of clauses 28.7.7.1 and
28.7.7.2. -/
@[req "REQ-23003-28.7.7.0-003"]
def N5cwNai.chars (home : NetId) (visited : Option NetId) (d : DeviceId) : List Char :=
  match visited with
  | none => NetNai.toChars (⟨d, home⟩ : N5cwNai)
  | some v => DecoratedNai.toChars (⟨home, d, v⟩ : N5cwDecoratedNai)

/-- PLMN roaming: home and visited networks are PLMNs. -/
def N5cwDecoratedNai.ofPlmnRoaming (d : DeviceId) (home visited : PlmnId) : N5cwDecoratedNai :=
  ⟨⟨Plmn3.ofPlmnId home, none⟩, d, ⟨Plmn3.ofPlmnId visited, none⟩⟩

/-- Credentials holder based on an SNPN, visited network an SNPN. -/
def N5cwDecoratedNai.ofSnpnRoaming (d : DeviceId) (home visited : SnpnId) : N5cwDecoratedNai :=
  ⟨⟨Plmn3.ofPlmnId home.plmn, some home.nid⟩, d, ⟨Plmn3.ofPlmnId visited.plmn, some visited.nid⟩⟩

/-- Credentials holder based on a PLMN, visited network an SNPN. -/
def N5cwDecoratedNai.ofPlmnHolderInSnpn (d : DeviceId) (home : PlmnId) (visited : SnpnId) :
    N5cwDecoratedNai :=
  ⟨⟨Plmn3.ofPlmnId home, none⟩, d, ⟨Plmn3.ofPlmnId visited.plmn, some visited.nid⟩⟩

namespace DecoratedNai

variable {pre : List Char} {U : Type}

/-- PLMN scenario: home and visited networks are PLMNs (clause 28.7.7.1). -/
def IsPlmnRoaming (d : DecoratedNai pre U) : Prop := d.home.nid = none ∧ d.visited.nid = none

/-- Credentials holder is a subscribed SNPN, visited network is an SNPN
(clause 28.7.7.2, first form; 28.7.9.1 and 28.7.9.2 SNPN scenarios). -/
def IsSnpnHolder (d : DecoratedNai pre U) : Prop := d.home.nid ≠ none ∧ d.visited.nid ≠ none

/-- Credentials holder is a PLMN, visited network is an SNPN (clause 28.7.7.2,
second form). -/
def IsPlmnHolderInSnpn (d : DecoratedNai pre U) : Prop := d.home.nid = none ∧ d.visited.nid ≠ none

end DecoratedNai

/-! ## Decorated NAI for SUCI (clause 28.7.9.1) -/

/-- The decorated NAI format for SUCI `<labels>.mnc<homeMNC>.mcc<homeMCC>.3gppnetwork.org!<username of SUCI>@<labels>.mnc<visitedMNC>.mcc<visitedMCC>.3gppnetwork.org`
(the leading labels `pre` are the use case specific labels, for instance
`5gc-nswo.`), also for SNPN scenarios with the NIDs. -/
abbrev DecoratedSuciNai (pre : List Char) := DecoratedNai pre SuciUsername

/-- A decorated NAI built from the NAI format of a SUCI (clause 28.7.3): the
username is the username of the SUCI NAI, the home realm is built from the
network of its realm and `pre` are the use case specific labels. -/
@[req "REQ-23003-28.7.9.1-002" "REQ-23003-28.7.9.1-003" "REQ-23003-28.7.9.1-004"]
def DecoratedSuciNai.ofSuci (pre : List Char) (s : ImsiSuciNai) (visited : NetId) :
    DecoratedSuciNai pre :=
  ⟨s.net, s.user, visited⟩

/-- PLMN scenario: home and visited networks are PLMNs. -/
def DecoratedSuciNai.ofPlmnRoaming (pre : List Char) (u : SuciUsername) (home visited : PlmnId) :
    DecoratedSuciNai pre :=
  ⟨⟨Plmn3.ofPlmnId home, none⟩, u, ⟨Plmn3.ofPlmnId visited, none⟩⟩

/-- SNPN scenario with a subscribed SNPN as credentials holder. -/
def DecoratedSuciNai.ofSubscribedSnpn (pre : List Char) (u : SuciUsername)
    (home visited : SnpnId) : DecoratedSuciNai pre :=
  ⟨⟨Plmn3.ofPlmnId home.plmn, some home.nid⟩, u,
    ⟨Plmn3.ofPlmnId visited.plmn, some visited.nid⟩⟩

/-- SNPN scenario with an HPLMN as credentials holder. -/
def DecoratedSuciNai.ofHplmnHolder (pre : List Char) (u : SuciUsername) (home : PlmnId)
    (visited : SnpnId) : DecoratedSuciNai pre :=
  ⟨⟨Plmn3.ofPlmnId home, none⟩, u, ⟨Plmn3.ofPlmnId visited.plmn, some visited.nid⟩⟩

theorem DecoratedSuciNai.ofSuci_user (pre : List Char) (s : ImsiSuciNai) (v : NetId) :
    (DecoratedSuciNai.ofSuci pre s v).user = s.user := rfl

theorem DecoratedSuciNai.ofSuci_home (s : ImsiSuciNai) (v : NetId) :
    (DecoratedSuciNai.ofSuci k5gc s v).home.realm k5gc = s.net.realm k5gc := rfl

/-! ## 5G NSWO (clauses 28.7.9.2 and 28.7.12) -/

/-- The leading label `5gc-nswo.` of PLMN realms and of the non-decorated SNPN
NAI of 5G NSWO. -/
def k5gcNswo : List Char := "5gc-nswo.".toList

/-- The leading label `5g-nswo.` of the decorated SNPN NAIs of 5G NSWO (as
printed in clause 28.7.9.2). -/
def k5gNswo : List Char := "5g-nswo.".toList

/-- The NAI of 5G NSWO without registration:
`<username>@5gc-nswo.[nid<NID>.]mnc<MNC>.mcc<MCC>.3gppnetwork.org`, for a PLMN
(no NID) or an SNPN. -/
def nswoNaiChars (username : List Char) (net : NetId) : List Char :=
  username ++ '@' :: net.realm k5gcNswo

/-- The NAI of 5G NSWO with a SUCI username (clause 28.7.12). -/
abbrev NswoSuciNai := NetNai k5gcNswo SuciUsername

/-- The anonymous SUCI in the 5G NSWO use case: the username of the SUCI is
`anonymous` or empty. -/
def NswoSuciNai.anonymous (rid : DigitString 1 4) (name : Username) (net : NetId) : NswoSuciNai :=
  ⟨anonymousSuci rid name, net⟩

/-- The NAI of an anonymous SUCI in 5G NSWO: the username of the SUCI is `anonymous`, or
empty. -/
def NswoSuciNai.anonymousOrEmpty (rid : DigitString 1 4) (empty : Bool) (net : NetId) :
    NswoSuciNai :=
  NswoSuciNai.anonymous rid (if empty then ⟨[], rfl⟩ else anonymousName) net

/-- The NAI of 5G NSWO with a SUPI username (clause 28.7.12, SNPN access with
an indication to use the SUPI): the username of clause 28.7.2. -/
abbrev NswoSupiNai := NetNai k5gcNswo Username

/-- The anonymous SUPI in the 5G NSWO use case, with the empty username (the
`anonymous` form is the username `anonymous`). -/
def NswoSupiNai.anonymous (name : Username) (_ : name = anonymousName ∨ name = Username.empty)
    (net : NetId) : NswoSupiNai :=
  ⟨name, net⟩

theorem NswoSuciNai.toChars_eq (n : NswoSuciNai) :
    NetNai.toChars n = nswoNaiChars n.user.toChars n.net := rfl

theorem NswoSupiNai.toChars_eq (n : NswoSupiNai) :
    NetNai.toChars n = nswoNaiChars n.user.val n.net := rfl

/-- Decorated NAI of 5G NSWO roaming of a PLMN credentials holder:
`5gc-nswo.mnc<homeMNC>.mcc<homeMCC>.3gppnetwork.org!<SUCI username>@5gc-nswo.mnc<visitedMNC>.mcc<visitedMCC>.3gppnetwork.org`. -/
abbrev NswoRoamingPlmnNai := DecoratedNai k5gcNswo SuciUsername

/-- Decorated NAI of 5G NSWO roaming for SNPN scenarios (subscribed SNPN or
HPLMN credentials holder, non-subscribed SNPN visited), with the label
`5g-nswo.` of clause 28.7.9.2. -/
abbrev NswoRoamingSnpnNai := DecoratedNai k5gNswo SuciUsername

/-- 5G NSWO roaming, the credentials holder is a subscribed SNPN. -/
def NswoRoamingSnpnNai.ofSubscribedSnpn (u : SuciUsername) (home visited : SnpnId) :
    NswoRoamingSnpnNai :=
  DecoratedSuciNai.ofSubscribedSnpn k5gNswo u home visited

/-- 5G NSWO roaming, the credentials holder is an HPLMN. -/
def NswoRoamingSnpnNai.ofHplmnHolder (u : SuciUsername) (home : PlmnId) (visited : SnpnId) :
    NswoRoamingSnpnNai :=
  DecoratedSuciNai.ofHplmnHolder k5gNswo u home visited

/-- A realm made of letters, digits, dots and hyphens. -/
def PlainRealm := { r : List Char // LabelText r }

instance : DecidableEq PlainRealm := inferInstanceAs (DecidableEq (Subtype _))

/-- Decorated NAI of 5G NSWO for an SNPN credentials holder with AAA server:
`5g-nswo.<realm of SUPI>!<username of SUPI>@5g-nswo.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org`.
The username is the SUPI username, `anonymous` or empty. -/
structure NswoAaaNai where
  supiRealm : PlainRealm
  user : Username
  visited : NetId
  deriving DecidableEq

namespace NswoAaaNai

/-- The printed NAI (configured SUPI username, `anonymous` or empty). -/
def toChars (n : NswoAaaNai) : List Char :=
  k5gNswo ++ n.supiRealm.val ++ '!' :: (n.user.val ++ '@' :: n.visited.realm k5gNswo)

/-- Reads the NAI. -/
def parse? (cs : List Char) : Option NswoAaaNai := do
  let r ← stripPrefix? k5gNswo cs
  let (h, r) ← splitFirst '!' r
  let (u, v) ← splitFirst '@' r
  let user ← Username.parse? u
  let visited ← NetId.parseRealm? k5gNswo v
  if hh : LabelText h then some ⟨⟨h, hh⟩, user, visited⟩ else none

theorem parse?_toChars (n : NswoAaaNai) : parse? n.toChars = some n := by
  obtain ⟨⟨h, hh⟩, u, v⟩ := n
  simp [parse?, toChars, stripPrefix?_append, splitFirst_append _ _ _ hh.no_bang,
    splitFirst_append _ _ _ (Username.no_at u), Username.parse?_val, NetId.parseRealm?_realm, hh]

/-- The decorated NAI based on a configured SUPI: the visited network is an SNPN, whose
realm carries the NID. -/
@[req "REQ-23003-28.7.9.2-003"]
def configuredChars (supiRealm : PlainRealm) (user : Username) (visited : SnpnId) : List Char :=
  toChars ⟨supiRealm, user, ⟨Plmn3.ofPlmnId visited.plmn, some visited.nid⟩⟩

/-- The decorated NAI based on an anonymous SUPI: its username is `anonymous`, or empty, and
the visited network is an SNPN. -/
@[req "REQ-23003-28.7.9.2-004"]
def anonymousChars (supiRealm : PlainRealm) (empty : Bool) (visited : SnpnId) : List Char :=
  configuredChars supiRealm (if empty then ⟨[], rfl⟩ else anonymousName) visited

end NswoAaaNai

/-- The realm of the SUPI is preserved: a decorated NAI based on a configured
SUPI `user@example.com`. -/
def NswoAaaNai.ofSupi (s : SupiNai) (hs : LabelText s.realm) (visited : NetId) : NswoAaaNai :=
  ⟨⟨s.realm, hs⟩, s.user, visited⟩

/-! ## UP-PRUK ID and CP-PRUK ID (clauses 28.7.10 and 28.7.11) -/

/-- The leading label `prose-up.5gc.`. -/
def kProseUp : List Char := "prose-up.5gc.".toList

/-- The leading label `prose-cp.5gc.`. -/
def kProseCp : List Char := "prose-cp.5gc.".toList

/-- The NAI format of a UP-PRUK ID: `username@prose-up.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
abbrev UpPrukNai := NetNai kProseUp Username

/-- The UP-PRUK ID in NAI format of PLMN `p`. -/
def UpPrukNai.ofPlmn (u : Username) (p : PlmnId) : UpPrukNai :=
  ⟨u, ⟨Plmn3.ofPlmnId p, none⟩⟩

/-- Constraints on a UP-PRUK ID in NAI format: PLMN realm (no NID), a non-empty
username, at most 254 octets. -/
def UpPrukNai.Valid (n : UpPrukNai) : Prop :=
  n.net.nid = none ∧ n.user.val ≠ [] ∧ (String.ofList n.toChars).utf8ByteSize ≤ 254

/-- An allocation of UP-PRUK IDs to UEs: every username is non-empty and unique
in its realm. -/
@[req "REQ-23003-28.7.10-003"]
def UpPrukNai.AllocationOk {UE : Type} (alloc : UE → UpPrukNai → Prop) : Prop :=
  (∀ a x, alloc a x → x.user.val ≠ []) ∧
    ∀ a b x y, alloc a x → alloc b y → x.net = y.net → x.user = y.user → a = b

/-- The text `rid`. -/
def kRidw : List Char := "rid".toList
/-- The text `pid`. -/
def kPid : List Char := "pid".toList

/-- The username of a CP-PRUK ID NAI: `rid<routing indicator>.pid<CP-PRUK ID*>`
with the CP-PRUK ID* in hexadecimal. -/
structure CpPrukUser where
  rid : DigitString 1 4
  pid : List HexDigit
  deriving DecidableEq

namespace CpPrukUser

/-- The printed username. -/
@[req "REQ-23003-28.7.11-003"]
def toChars (u : CpPrukUser) : List Char :=
  kRidw ++ u.rid.toChars ++ '.' :: (kPid ++ hexToChars u.pid)

/-- Reads the username. -/
def parse? (cs : List Char) : Option CpPrukUser := do
  let r ← stripPrefix? kRidw cs
  let (rid, r) ← splitFirst '.' r
  let rid ← DigitString.parse? 1 4 rid
  let r ← stripPrefix? kPid r
  let pid ← parseHex r
  pure ⟨rid, pid⟩

theorem parse?_toChars (u : CpPrukUser) : parse? u.toChars = some u := by
  obtain ⟨r, p⟩ := u
  simp [parse?, toChars, stripPrefix?_append, splitFirst_append, DigitString.parse?_toChars,
    parseHex_hexToChars]

theorem no_at (u : CpPrukUser) : '@' ∉ u.toChars := by
  have h1 := (labelText_digitString u.rid).no_at
  have h2 := (labelText_hex u.pid).no_at
  simp [toChars, kRidw, kPid, h1, h2]

instance : UserCodec CpPrukUser where
  print := toChars
  parse? := parse?
  parse_print := parse?_toChars
  no_at := no_at

end CpPrukUser

/-- The NAI format of a CP-PRUK ID: `rid<RI>.pid<CP-PRUK ID*>@prose-cp.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
abbrev CpPrukNai := NetNai kProseCp CpPrukUser

/-- The CP-PRUK ID in NAI format of PLMN `p`. -/
def CpPrukNai.ofPlmn (u : CpPrukUser) (p : PlmnId) : CpPrukNai :=
  ⟨u, ⟨Plmn3.ofPlmnId p, none⟩⟩

/-- Maximum length (254 octets) of a CP-PRUK ID in NAI format. -/
def CpPrukNai.LengthOk (n : CpPrukNai) : Prop := (String.ofList n.toChars).utf8ByteSize ≤ 254

/-! ## Examples of the specification -/

section Examples

/-- MCC 234, MNC 15 of the IMSI 234150999999999 (clause 28.7.3). -/
private def plmn234 : Plmn3 := Plmn3.ofPlmnId ⟨⟨2, 3, 4⟩, .two 1 5⟩
private def plmn345 : Plmn3 := Plmn3.ofPlmnId ⟨⟨3, 4, 5⟩, .two 1 2⟩
private def plmn610 : Plmn3 := Plmn3.ofPlmnId ⟨⟨6, 1, 0⟩, .two 7 1⟩
private def plmn999 : Plmn3 := Plmn3.ofPlmnId ⟨⟨9, 9, 9⟩, .two 1 2⟩

/-- The NID 000007ed9d5 of the examples of clauses 28.2 and 28.7.6. -/
private def nid1 : Nid := Nid.ofPen ⟨32473, by decide⟩ ⟨0xd5, by decide⟩

private def rid678 : DigitString 1 4 := digs 1 4 "678"

private def nullSuci (u : Username) : SuciUsername :=
  ⟨0, rid678, digs 1 2 "0", .null u⟩

/-- Clause 28.7.3: IMSI 234150999999999, Routing Indicator 678, null scheme. -/
example : String.ofList (NetNai.toChars
    (⟨nullSuci (Username.ofString "0999999999"), ⟨plmn234, none⟩⟩ : ImsiSuciNai)) =
    "type0.rid678.schid0.userid0999999999@5gc.mnc015.mcc234.3gppnetwork.org" := by decide

example : NetNai.parse?
    "type0.rid678.schid0.userid0999999999@5gc.mnc015.mcc234.3gppnetwork.org".toList =
    some (⟨nullSuci (Username.ofString "0999999999"), ⟨plmn234, none⟩⟩ : ImsiSuciNai) := by decide

/-- Clause 28.7.3: anonymous SUCI with modified username (SNPN, trusted non-3GPP
access): the username of the example, with upper-case hexadecimal digits. -/
example : String.ofList (UserRealm.toChars
    (⟨⟨1, rid678, digs 1 2 "0", .null (Username.ofString "anonymous0123456789ABCDEF")⟩,
      "example.com".toList⟩ : SuciNai)) =
    "type1.rid678.schid0.useridanonymous0123456789ABCDEF@example.com" := by decide

/-- The generated modified username uses lower-case hexadecimal digits and
always has 16 digits after `anonymous`. -/
example : String.ofList (anonymousRandom ⟨0x0123456789ABCDEF, by decide⟩).val =
    "anonymous0123456789abcdef" := by decide

theorem anonymousRandom_length (r : Fin (2 ^ 64)) :
    (anonymousRandom r).val.length = 9 + 16 := by
  simp [anonymousRandom]

/-- Clause 28.7.3: ECIES Profile A with Home Network Public Key Identifier 27
(the key, ciphertext and MAC values are placeholders). -/
example : String.ofList (NetNai.toChars
    (⟨⟨0, rid678, digs 1 2 "1",
      .ecies (digs 1 3 "27") [0xa, 0xb] [1, 2, 3, 4] [0xf, 0xf]⟩, ⟨plmn234, none⟩⟩ :
      ImsiSuciNai)) =
    "type0.rid678.schid1.hnkey27.ecckeyab.cip1234.macff@5gc.mnc015.mcc234.3gppnetwork.org" := by
  decide

/-- Clause 28.7.3: HPLMN proprietary scheme. -/
example : String.ofList (SuciUsername.toChars
    ⟨0, rid678, digs 1 2 "12", .proprietary (digs 1 3 "27") (Username.ofString "xyz")⟩) =
    "type0.rid678.schid12.hnkey27.outxyz" := by decide

/-- Clause 28.7.3: network specific identifier user17@example.com. -/
example : String.ofList (UserRealm.toChars
    (SuciNai.ofNsiNull ⟨Username.ofString "user17", "example.com".toList⟩ rid678)) =
    "type1.rid678.schid0.useriduser17@example.com" := by decide

example : String.ofList (UserRealm.toChars
    (⟨anonymousSuci rid678 anonymousName, "example.com".toList⟩ : SuciNai)) =
    "type1.rid678.schid0.useridanonymous@example.com" := by decide

example : String.ofList (UserRealm.toChars
    (⟨anonymousSuci rid678 Username.empty, "example.com".toList⟩ : SuciNai)) =
    "type1.rid678.schid0.userid@example.com" := by decide

example : String.ofList (UserRealm.toChars
    (⟨⟨1, rid678, digs 1 2 "1", .ecies (digs 1 3 "27") [0xa] [0xb] [0xc]⟩,
      "example.com".toList⟩ : SuciNai)) =
    "type1.rid678.schid1.hnkey27.ecckeya.cipb.macc@example.com" := by decide

/-- Clause 28.7.4: Emergency NAI for Limited Service State. -/
example : String.ofList (EmergencyNai.toChars (.imei (digs 15 15 "219551288888888"))) =
    "imei219551288888888@sos.invalid" := by decide

/-- Clause 28.7.4: MAC address 44-45-53-54-00-AB (the printer uses lower-case
hexadecimal digits; the parser accepts the upper-case form of the example). -/
example : String.ofList (EmergencyNai.toChars (.mac ⟨0x4445535400AB, by decide⟩)) =
    "mac4445535400ab@sos.invalid" := by decide

example : EmergencyNai.parse? "mac4445535400AB@sos.invalid".toList =
    some (.mac ⟨0x4445535400AB, by decide⟩) := by decide

/-- Clause 28.7.5. -/
example : String.ofList (AlternativeNai.toChars ⟨Username.ofString "anyname", by decide⟩) =
    "anyname@unreachable.3gppnetwork.org" := by decide

/-- Clause 28.7.6: access identity 1 with NAI decoration for MPS. -/
example : String.ofList (NetNai.toChars
    (⟨(Username.ofString "ABCXYZ").withMps true true, ⟨plmn345, some nid1⟩⟩ : TnapNai)) =
    "ABCXYZ#mps@nai.5gc.nid000007ed9d5.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (NetNai.toChars
    (TnapNai.ofPlmn (Username.ofString "any") (by decide) ⟨⟨3, 4, 5⟩, .two 1 2⟩)) =
    "any@nai.5gc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (TngfNai.toChars
    ⟨Username.ofString "any", by decide, ⟨"tngf1".toList, by decide⟩, ⟨plmn345, some nid1⟩⟩) =
    "any@tngfidtngf1.nai.5gc.nid000007ed9d5.mnc012.mcc345.3gppnetwork.org" := by decide

/-- Clause 28.7.8: the username of the 5G-GUTI NAI. -/
private def gutiEx : GutiUsername := ⟨⟨0x06666666, by decide⟩, ⟨0x12, by decide⟩,
  ⟨0x001, by decide⟩, ⟨0x48, by decide⟩⟩

example : String.ofList gutiEx.toChars = "tmsi06666666.pt12.set001.region48" := by decide

example : GutiUsername.parse? "tmsi06666666.pt12.set001.region48".toList = some gutiEx := by
  decide

/-- Clause 28.7.8: the NAI of an N5CW device in the PLMN with MNC 012 and MCC 345. -/
example : String.ofList (NetNai.toChars
    (⟨.guti gutiEx, ⟨plmn345, none⟩⟩ : N5cwNai)) =
    "tmsi06666666.pt12.set001.region48@nai.5gc-nn.mnc012.mcc345.3gppnetwork.org" := by decide

example : NetNai.parse?
    "tmsi06666666.pt12.set001.region48@nai.5gc-nn.mnc012.mcc345.3gppnetwork.org".toList =
    some (⟨.guti gutiEx, ⟨plmn345, none⟩⟩ : N5cwNai) := by decide

/-- Clause 28.7.7.1: decorated NAI of an N5CW device, home PLMN 234/15,
visited PLMN 610/71. -/
example : String.ofList (DecoratedNai.toChars (N5cwDecoratedNai.ofPlmnRoaming
    (.suci (nullSuci (Username.ofString "0999999999"))) ⟨⟨2, 3, 4⟩, .two 1 5⟩
    ⟨⟨6, 1, 0⟩, .two 7 1⟩)) =
    "nai.5gc-nn.mnc015.mcc234.3gppnetwork.org!type0.rid678.schid0.userid0999999999@nai.5gc-nn.mnc071.mcc610.3gppnetwork.org" := by
  decide

/-- Clause 28.7.9.2: 5G NSWO roaming, IMSI 234150999999999, visited PLMN 610/71. -/
example : String.ofList (DecoratedNai.toChars
    (⟨⟨plmn234, none⟩, nullSuci (Username.ofString "0999999999"), ⟨plmn610, none⟩⟩ : NswoRoamingPlmnNai)) =
    "5gc-nswo.mnc015.mcc234.3gppnetwork.org!type0.rid678.schid0.userid0999999999@5gc-nswo.mnc071.mcc610.3gppnetwork.org" := by
  decide

example : String.ofList (NetNai.toChars
    (⟨nullSuci (Username.ofString "0999999999"), ⟨plmn234, none⟩⟩ : NswoSuciNai)) =
    "type0.rid678.schid0.userid0999999999@5gc-nswo.mnc015.mcc234.3gppnetwork.org" := by decide

/-- Clause 28.7.9.2, SNPN scenarios. The NIDs of the specification
(`345678ABCD`, `45678ABCDE`) have ten digits and so cannot be 11-digit NIDs
(clause 12.7); the examples use NIDs with a leading `0` mode digit. -/
private def nidA : Nid := ⟨0, ⟨0x345678ABCD, by decide⟩⟩
private def nidB : Nid := ⟨0, ⟨0x45678ABCDE, by decide⟩⟩

example : String.ofList (DecoratedNai.toChars (NswoRoamingSnpnNai.ofSubscribedSnpn
    (nullSuci (Username.ofString "0999999999")) ⟨⟨⟨2, 3, 4⟩, .two 1 5⟩, nidA⟩
    ⟨⟨⟨9, 9, 9⟩, .two 1 2⟩, nidB⟩)) =
    "5g-nswo.nid0345678abcd.mnc015.mcc234.3gppnetwork.org!type0.rid678.schid0.userid0999999999@5g-nswo.nid045678abcde.mnc012.mcc999.3gppnetwork.org" := by
  decide

example : DecoratedNai.parse?
    "5g-nswo.nid0345678ABCD.mnc015.mcc234.3gppnetwork.org!type0.rid678.schid0.userid0999999999@5g-nswo.nid045678ABCDE.mnc012.mcc999.3gppnetwork.org".toList =
    some (⟨⟨plmn234, some nidA⟩, nullSuci (Username.ofString "0999999999"), ⟨plmn999, some nidB⟩⟩ :
      NswoRoamingSnpnNai) := by decide

/-- Clause 28.7.9.2: credentials holder with AAA server, configured SUPI,
anonymous SUPI and empty username. -/
example : String.ofList (NswoAaaNai.toChars
    ⟨⟨"example.com".toList, by decide⟩, Username.ofString "user", ⟨plmn999, some nidB⟩⟩) =
    "5g-nswo.example.com!user@5g-nswo.nid045678abcde.mnc012.mcc999.3gppnetwork.org" := by decide

example : String.ofList (NswoAaaNai.toChars
    ⟨⟨"example.com".toList, by decide⟩, anonymousName, ⟨plmn999, some nidB⟩⟩) =
    "5g-nswo.example.com!anonymous@5g-nswo.nid045678abcde.mnc012.mcc999.3gppnetwork.org" := by
  decide

example : String.ofList (NswoAaaNai.toChars
    ⟨⟨"example.com".toList, by decide⟩, Username.empty, ⟨plmn999, some nidB⟩⟩) =
    "5g-nswo.example.com!@5g-nswo.nid045678abcde.mnc012.mcc999.3gppnetwork.org" := by decide

/-- Clause 28.7.12: anonymous SUCI in the 5G NSWO use case. -/
example : String.ofList (NetNai.toChars
    (⟨anonymousSuci rid678 anonymousName, ⟨plmn234, some nid1⟩⟩ : NswoSuciNai)) =
    "type1.rid678.schid0.useridanonymous@5gc-nswo.nid000007ed9d5.mnc015.mcc234.3gppnetwork.org" := by
  decide

/-- Clause 28.7.12: anonymous SUPI (empty username). -/
example : String.ofList (NetNai.toChars
    (⟨Username.empty, ⟨plmn234, some nid1⟩⟩ : NswoSupiNai)) =
    "@5gc-nswo.nid000007ed9d5.mnc015.mcc234.3gppnetwork.org" := by decide

/-- Clause 28.7.10: UP-PRUK ID. -/
example : String.ofList (NetNai.toChars
    (UpPrukNai.ofPlmn (Username.ofString "pruk-0001") ⟨⟨3, 4, 5⟩, .two 1 2⟩)) =
    "pruk-0001@prose-up.5gc.mnc012.mcc345.3gppnetwork.org" := by decide

/-- Clause 28.7.11: CP-PRUK ID. -/
example : String.ofList (NetNai.toChars
    (CpPrukNai.ofPlmn ⟨digs 1 4 "0", [0xa, 0xb, 1, 2]⟩ ⟨⟨3, 4, 5⟩, .two 1 2⟩)) =
    "rid0.pidab12@prose-cp.5gc.mnc012.mcc345.3gppnetwork.org" := by decide

/-- RFC 7542 labels of a TNGF ID: non-ASCII letters are allowed, a leading or
trailing hyphen is not. -/
example : isNaiLabel "tngf-été".toList = true := by decide
example : isNaiLabel "-tngf".toList = false := by decide
example : isNaiLabel "tngf-".toList = false := by decide

#guard (EmergencyNai.parse? "imei219551288888888@sos.invalid".toList).isSome
#guard (EmergencyNai.parse? "imei2195512888888@sos.invalid".toList).isNone
#guard (AlternativeNai.parse? "@unreachable.3gppnetwork.org".toList).isNone
#guard (GutiUsername.parse? "tmsi06666666.pt12.set001.region48x".toList).isNone
#guard (GutiUsername.parse? "tmsi06666666.pt7f.set001.region48".toList).isNone

end Examples

/-! ## Written-out NAI forms (clauses 28.7.3 to 28.7.6) -/

/-- In an SNPN the realm of the SUCI of a network specific identifier may include MCC, MNC
and NID: it is then the Home Network Domain of the SNPN. -/
@[req "REQ-23003-28.7.3-003"]
theorem SuciNai.ofNsiSnpn_realm (u : Username) (s : SnpnId) (rid : DigitString 1 4)
    (schid : DigitString 1 2) (output : SchemeOutput) :
    (SuciNai.ofNsiSnpn u s rid schid output).realm = snpnHomeNetworkDomain s := rfl

/-- The SUCI of an IMSI in NAI format is `username@realm`, the realm being
`5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`, or
`5gc.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org` for an SNPN whose NID is available. -/
@[req "REQ-23003-28.7.3-004" "REQ-23003-28.7.3-006"]
theorem ImsiSuciNai.ofImsi_toChars (p : PlmnId) (d : Nid) (u : SuciUsername) :
    NetNai.toChars (ImsiSuciNai.ofImsi p none u) = UserCodec.print u ++ '@' ::
      ("5gc.".toList ++ p.labels ++ ".3gppnetwork.org".toList) ∧
    NetNai.toChars (ImsiSuciNai.ofImsi p (some d) u) = UserCodec.print u ++ '@' ::
      ("5gc.nid".toList ++ d.toChars ++ ".".toList ++ p.labels ++ ".3gppnetwork.org".toList) := by
  constructor <;>
    simp [ImsiSuciNai.ofImsi, NetNai.toChars, NetId.realm, NetId.core, Plmn3.labels_ofPlmnId,
      realmSuffix, k5gc]

/-- In an SNPN the realm part additionally includes the NID, when it is available. -/
@[req "REQ-23003-28.7.3-005"]
theorem ImsiSuciNai.ofImsi_realm_nid (p : PlmnId) (d : Nid) (u : SuciUsername) :
    (ImsiSuciNai.ofImsi p (some d) u).net.realm k5gc =
      "5gc.nid".toList ++ d.toChars ++ ".".toList ++ p.labels ++ ".3gppnetwork.org".toList := by
  simp [ImsiSuciNai.ofImsi, NetId.realm, NetId.core, Plmn3.labels_ofPlmnId, realmSuffix, k5gc]

/-- The exact format of the Emergency NAI: `imei<IMEI>@sos.invalid`, or
`mac<MAC>@sos.invalid` when there is no IMEI. -/
@[req "REQ-23003-28.7.4-002"]
theorem EmergencyNai.toChars_form (d : DigitString 15 15) (a : Fin (2 ^ 48)) :
    EmergencyNai.toChars (.imei d) = "imei".toList ++ d.toChars ++ "@sos.invalid".toList ∧
    EmergencyNai.toChars (.mac a) = "mac".toList ++ hexFixed 12 a.val ++
      "@sos.invalid".toList := by
  constructor <;>
    simp [EmergencyNai.toChars, UserCodec.print, EmergencyId.toChars, kImei, kMacp, kSos]

/-- The realm part of the Alternative NAI is `unreachable.3gppnetwork.org`, and the NAI is
`any_username@unreachable.3gppnetwork.org`. -/
@[req "REQ-23003-28.7.5-004" "REQ-23003-28.7.5-005"]
theorem AlternativeNai.toNai_form (n : AlternativeNai) :
    n.toNai.realm = "unreachable.3gppnetwork.org".toList ∧
    n.toNai.toChars = n.user.val ++ "@unreachable.3gppnetwork.org".toList := by
  constructor <;> simp [AlternativeNai.toNai, Nai.toChars, kUnreachable]

/-- The NAI derived from a selected PLMN is
`<any_non_null_string>@nai.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.7.6-001"]
theorem TnapNai.ofPlmn_toChars (u : Username) (h : u.val ≠ []) (p : PlmnId) :
    NetNai.toChars (TnapNai.ofPlmn u h p) =
      u.val ++ "@nai.5gc.".toList ++ p.labels ++ ".3gppnetwork.org".toList := by
  simp [TnapNai.ofPlmn, NetNai.toChars, UserCodec.print, NetId.realm, NetId.core,
    Plmn3.labels_ofPlmnId, realmSuffix, kNai5gc]

/-- The NAI derived from a selected SNPN is
`<any_non_null_string>@nai.5gc.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.7.6-002"]
theorem TnapNai.ofSnpn_toChars (u : Username) (h : u.val ≠ []) (s : SnpnId) :
    NetNai.toChars (TnapNai.ofSnpn u h s) = u.val ++ "@nai.5gc.nid".toList ++ s.nid.toChars ++
      ".".toList ++ s.plmn.labels ++ ".3gppnetwork.org".toList := by
  simp [TnapNai.ofSnpn, NetNai.toChars, UserCodec.print, NetId.realm, NetId.core,
    Plmn3.labels_ofPlmnId, realmSuffix, kNai5gc]

/-- The NAI derived from a selected TNGF of a PLMN is
`<any_non_null_string>@tngfid<TNGF ID>.nai.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.7.6-003"]
theorem TngfNai.toChars_plmn (u : Username) (h : u.val ≠ []) (t : TngfId) (p : PlmnId) :
    TngfNai.toChars ⟨u, h, t, ⟨Plmn3.ofPlmnId p, none⟩⟩ = u.val ++ "@tngfid".toList ++ t.val ++
      ".nai.5gc.".toList ++ p.labels ++ ".3gppnetwork.org".toList := by
  simp [TngfNai.toChars, NetId.realm, NetId.core, Plmn3.labels_ofPlmnId, realmSuffix, kNai5gc,
    kTngfid]

/-- The NAI derived from a selected SNPN and TNGF is
`<any_non_null_string>@tngfid<TNGF ID>.nai.5gc.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.7.6-005"]
theorem TngfNai.toChars_snpn (u : Username) (h : u.val ≠ []) (t : TngfId) (s : SnpnId) :
    TngfNai.toChars ⟨u, h, t, ⟨Plmn3.ofPlmnId s.plmn, some s.nid⟩⟩ =
      u.val ++ "@tngfid".toList ++ t.val ++ ".nai.5gc.nid".toList ++ s.nid.toChars ++
      ".".toList ++ s.plmn.labels ++ ".3gppnetwork.org".toList := by
  simp [TngfNai.toChars, NetId.realm, NetId.core, Plmn3.labels_ofPlmnId, realmSuffix, kNai5gc,
    kTngfid]

/-! ## Written-out NAI forms (clauses 28.7.7 to 28.7.11) -/

/-- The NAI of an N5CW device for a selected PLMN is
`<5G_device_unique_identity>@nai.5gc-nn.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.7.7.0-001"]
theorem N5cwNai.ofPlmn_toChars (d : DeviceId) (p : PlmnId) :
    NetNai.toChars (N5cwNai.ofPlmn d p) = UserCodec.print d ++ "@nai.5gc-nn.".toList ++
      p.labels ++ ".3gppnetwork.org".toList := by
  simp [N5cwNai.ofPlmn, NetNai.toChars, NetId.realm, NetId.core,
    Plmn3.labels_ofPlmnId, realmSuffix, kNai5gcNn]

/-- The NAI of an N5CW device for a selected SNPN is
`<5G_device_unique_identity>@nai.5gc-nn.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.7.7.0-002"]
theorem N5cwNai.ofSnpn_toChars (d : DeviceId) (s : SnpnId) :
    NetNai.toChars (N5cwNai.ofSnpn d s) = UserCodec.print d ++ "@nai.5gc-nn.nid".toList ++
      s.nid.toChars ++ ".".toList ++ s.plmn.labels ++ ".3gppnetwork.org".toList := by
  simp [N5cwNai.ofSnpn, NetNai.toChars, NetId.realm, NetId.core,
    Plmn3.labels_ofPlmnId, realmSuffix, kNai5gcNn]

/-- The decorated NAI of an N5CW device in PLMN roaming is
`nai.5gc-nn.<home>.3gppnetwork.org!<identity>@nai.5gc-nn.<visited>.3gppnetwork.org`. -/
@[req "REQ-23003-28.7.7.1-001"]
theorem N5cwDecoratedNai.ofPlmnRoaming_toChars (d : DeviceId) (home visited : PlmnId) :
    DecoratedNai.toChars (N5cwDecoratedNai.ofPlmnRoaming d home visited) =
      "nai.5gc-nn.".toList ++ home.labels ++ ".3gppnetwork.org!".toList ++ UserCodec.print d ++
      "@nai.5gc-nn.".toList ++ visited.labels ++ ".3gppnetwork.org".toList := by
  simp [N5cwDecoratedNai.ofPlmnRoaming, DecoratedNai.toChars, NetId.realm, NetId.core,
    Plmn3.labels_ofPlmnId, realmSuffix, kNai5gcNn]

/-- SNPN based credentials holder: the decorated NAI is
`nai.5gc-nn.nid<NID_Home>.<home>.3gppnetwork.org!<identity>@nai.5gc-nn.nid<NID_visited>.<visited>.3gppnetwork.org`,
the NIDs being hexadecimal digits and the home NID, MNC and MCC identifying the holder. -/
@[req "REQ-23003-28.7.7.2-001" "REQ-23003-28.7.7.2-002"]
theorem N5cwDecoratedNai.ofSnpnRoaming_toChars (d : DeviceId) (home visited : SnpnId) :
    DecoratedNai.toChars (N5cwDecoratedNai.ofSnpnRoaming d home visited) =
      "nai.5gc-nn.nid".toList ++ home.nid.toChars ++ ".".toList ++ home.plmn.labels ++
      ".3gppnetwork.org!".toList ++ UserCodec.print d ++ "@nai.5gc-nn.nid".toList ++
      visited.nid.toChars ++ ".".toList ++ visited.plmn.labels ++ ".3gppnetwork.org".toList ∧
    home.nid.toChars = hexFixed 1 home.nid.mode.val ++ hexFixed 10 home.nid.value.val ∧
    visited.nid.toChars = hexFixed 1 visited.nid.mode.val ++ hexFixed 10 visited.nid.value.val := by
  refine ⟨?_, rfl, rfl⟩
  simp [N5cwDecoratedNai.ofSnpnRoaming, DecoratedNai.toChars, NetId.realm, NetId.core,
    Plmn3.labels_ofPlmnId, realmSuffix, kNai5gcNn]

/-- PLMN based credentials holder visiting an SNPN: the decorated NAI is
`nai.5gc-nn.<home>.3gppnetwork.org!<identity>@nai.5gc-nn.nid<NID_visited>.<visited>.3gppnetwork.org`,
the visited NID being hexadecimal digits. -/
@[req "REQ-23003-28.7.7.2-003" "REQ-23003-28.7.7.2-004"]
theorem N5cwDecoratedNai.ofPlmnHolderInSnpn_toChars (d : DeviceId) (home : PlmnId)
    (visited : SnpnId) :
    DecoratedNai.toChars (N5cwDecoratedNai.ofPlmnHolderInSnpn d home visited) =
      "nai.5gc-nn.".toList ++ home.labels ++ ".3gppnetwork.org!".toList ++ UserCodec.print d ++
      "@nai.5gc-nn.nid".toList ++ visited.nid.toChars ++ ".".toList ++ visited.plmn.labels ++
      ".3gppnetwork.org".toList ∧
    visited.nid.toChars = hexFixed 1 visited.nid.mode.val ++ hexFixed 10 visited.nid.value.val := by
  refine ⟨?_, rfl⟩
  simp [N5cwDecoratedNai.ofPlmnHolderInSnpn, DecoratedNai.toChars, NetId.realm, NetId.core,
    Plmn3.labels_ofPlmnId, realmSuffix, kNai5gcNn]

/-- The AMF Pointer and the AMF Region Id are on 2 digits, `0` digits being inserted at the
left side. -/
@[req "REQ-23003-28.7.8-004"]
theorem GutiUsername.pointer_region_padded (u : GutiUsername) :
    u.pointerChars.length = 2 ∧ u.regionChars.length = 2 ∧
    (u.pointer.val < 16 → u.pointerChars = '0' :: hexFixed 1 u.pointer.val) ∧
    (u.region.val < 16 → u.regionChars = '0' :: hexFixed 1 u.region.val) := ⟨hexFixed_length _ _, hexFixed_length _ _, hexFixed_succ_of_lt 1 _, hexFixed_succ_of_lt 1 _⟩

/-- The decorated NAI of a SUCI in PLMN roaming is
`<labels>.<home>.3gppnetwork.org!<username of SUCI>@<labels>.<visited>.3gppnetwork.org`. -/
@[req "REQ-23003-28.7.9.1-005"]
theorem DecoratedSuciNai.ofPlmnRoaming_toChars (pre : List Char) (u : SuciUsername)
    (home visited : PlmnId) :
    DecoratedNai.toChars (DecoratedSuciNai.ofPlmnRoaming pre u home visited) =
      pre ++ home.labels ++ ".3gppnetwork.org!".toList ++ UserCodec.print u ++ '@' ::
      (pre ++ visited.labels ++ ".3gppnetwork.org".toList) := by
  simp [DecoratedSuciNai.ofPlmnRoaming, DecoratedNai.toChars, NetId.realm, NetId.core,
    Plmn3.labels_ofPlmnId, realmSuffix]

/-- With a subscribed SNPN as credentials holder the decorated NAI is
`<labels>.nid<NID>.<home>.3gppnetwork.org!<username>@<labels>.nid<NID>.<visited>.3gppnetwork.org`. -/
@[req "REQ-23003-28.7.9.1-006"]
theorem DecoratedSuciNai.ofSubscribedSnpn_toChars (pre : List Char) (u : SuciUsername)
    (home visited : SnpnId) :
    DecoratedNai.toChars (DecoratedSuciNai.ofSubscribedSnpn pre u home visited) =
      pre ++ "nid".toList ++ home.nid.toChars ++ ".".toList ++ home.plmn.labels ++
      ".3gppnetwork.org!".toList ++ UserCodec.print u ++ '@' :: (pre ++ "nid".toList ++
      visited.nid.toChars ++ ".".toList ++ visited.plmn.labels ++ ".3gppnetwork.org".toList) := by
  simp [DecoratedSuciNai.ofSubscribedSnpn, DecoratedNai.toChars, NetId.realm, NetId.core,
    Plmn3.labels_ofPlmnId, realmSuffix]

/-- With an HPLMN as credentials holder the decorated NAI is
`<labels>.<home>.3gppnetwork.org!<username>@<labels>.nid<NID>.<visited>.3gppnetwork.org`. -/
@[req "REQ-23003-28.7.9.1-007"]
theorem DecoratedSuciNai.ofHplmnHolder_toChars (pre : List Char) (u : SuciUsername) (home : PlmnId)
    (visited : SnpnId) :
    DecoratedNai.toChars (DecoratedSuciNai.ofHplmnHolder pre u home visited) =
      pre ++ home.labels ++ ".3gppnetwork.org!".toList ++ UserCodec.print u ++ '@' ::
      (pre ++ "nid".toList ++ visited.nid.toChars ++ ".".toList ++ visited.plmn.labels ++
      ".3gppnetwork.org".toList) := by
  simp [DecoratedSuciNai.ofHplmnHolder, DecoratedNai.toChars, NetId.realm, NetId.core,
    Plmn3.labels_ofPlmnId, realmSuffix]

/-- 5G NSWO roaming of a subscribed SNPN:
`5g-nswo.nid<NID>.<home>.3gppnetwork.org!<username>@5g-nswo.nid<NID>.<visited>.3gppnetwork.org`. -/
@[req "REQ-23003-28.7.9.2-001"]
theorem NswoRoamingSnpnNai.ofSubscribedSnpn_toChars (u : SuciUsername) (home visited : SnpnId) :
    DecoratedNai.toChars (NswoRoamingSnpnNai.ofSubscribedSnpn u home visited) =
      "5g-nswo.nid".toList ++ home.nid.toChars ++ ".".toList ++ home.plmn.labels ++
      ".3gppnetwork.org!".toList ++ UserCodec.print u ++ "@5g-nswo.nid".toList ++
      visited.nid.toChars ++ ".".toList ++ visited.plmn.labels ++ ".3gppnetwork.org".toList := by
  simp [NswoRoamingSnpnNai.ofSubscribedSnpn, DecoratedSuciNai.ofSubscribedSnpn, k5gNswo,
    DecoratedNai.toChars, NetId.realm, NetId.core,
    Plmn3.labels_ofPlmnId, realmSuffix]

/-- 5G NSWO roaming with an HPLMN as credentials holder:
`5g-nswo.<home>.3gppnetwork.org!<username>@5g-nswo.nid<NID>.<visited>.3gppnetwork.org`. -/
@[req "REQ-23003-28.7.9.2-002"]
theorem NswoRoamingSnpnNai.ofHplmnHolder_toChars (u : SuciUsername) (home : PlmnId)
    (visited : SnpnId) :
    DecoratedNai.toChars (NswoRoamingSnpnNai.ofHplmnHolder u home visited) =
      "5g-nswo.".toList ++ home.labels ++ ".3gppnetwork.org!".toList ++ UserCodec.print u ++
      "@5g-nswo.nid".toList ++ visited.nid.toChars ++ ".".toList ++ visited.plmn.labels ++
      ".3gppnetwork.org".toList := by
  simp [NswoRoamingSnpnNai.ofHplmnHolder, DecoratedSuciNai.ofHplmnHolder, k5gNswo,
    DecoratedNai.toChars, NetId.realm, NetId.core,
    Plmn3.labels_ofPlmnId, realmSuffix]

/-- The realm part of a UP-PRUK ID is `prose-up.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.7.10-002"]
theorem UpPrukNai.ofPlmn_realm (u : Username) (p : PlmnId) :
    (UpPrukNai.ofPlmn u p).net.realm kProseUp =
      "prose-up.5gc.".toList ++ p.labels ++ ".3gppnetwork.org".toList := by
  simp [UpPrukNai.ofPlmn, NetId.realm, NetId.core, Plmn3.labels_ofPlmnId, realmSuffix, kProseUp]

/-- A CP-PRUK ID in NAI format has the form `username@realm`. -/
@[req "REQ-23003-28.7.11-001"]
theorem CpPrukNai.ofPlmn_toChars (u : CpPrukUser) (p : PlmnId) :
    NetNai.toChars (CpPrukNai.ofPlmn u p) =
      u.toChars ++ '@' :: (CpPrukNai.ofPlmn u p).net.realm kProseCp := rfl

/-- The realm part of a CP-PRUK ID is `prose-cp.5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.7.11-002"]
theorem CpPrukNai.ofPlmn_realm (u : CpPrukUser) (p : PlmnId) :
    (CpPrukNai.ofPlmn u p).net.realm kProseCp =
      "prose-cp.5gc.".toList ++ p.labels ++ ".3gppnetwork.org".toList := by
  simp [CpPrukNai.ofPlmn, NetId.realm, NetId.core, Plmn3.labels_ofPlmnId, realmSuffix, kProseCp]

/-- The NAI of an anonymous SUCI in 5G NSWO for an SNPN is
`type1.rid<RI>.schid0.userid<username>@5gc-nswo.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org`,
the username being `anonymous` or the empty string. -/
@[req "REQ-23003-28.7.12-002"]
theorem NswoSuciNai.anonymousOrEmpty_toChars (rid : DigitString 1 4) (empty : Bool) (s : SnpnId) :
    NetNai.toChars (NswoSuciNai.anonymousOrEmpty rid empty
      ⟨Plmn3.ofPlmnId s.plmn, some s.nid⟩) =
      "type1.rid".toList ++ rid.toChars ++ ".schid0.userid".toList ++
      (if empty then [] else "anonymous".toList) ++ "@5gc-nswo.nid".toList ++ s.nid.toChars ++
      ".".toList ++ s.plmn.labels ++ ".3gppnetwork.org".toList := by
  have h : NetNai.toChars (NswoSuciNai.anonymousOrEmpty rid empty
      ⟨Plmn3.ofPlmnId s.plmn, some s.nid⟩) =
      SuciUsername.toChars (anonymousSuci rid
        (if empty then ⟨[], rfl⟩ else anonymousName)) ++ '@' ::
      NetId.realm k5gcNswo ⟨Plmn3.ofPlmnId s.plmn, some s.nid⟩ := rfl
  have h0 : (digs 1 2 "0").toChars = ['0'] := by decide
  have h1 : Digit.toChar 1 = '1' := by decide
  have ha : anonymousName.val = "anonymous".toList := by decide
  rw [h]
  cases empty <;> simp [anonymousSuci, SuciUsername.toChars, SchemeOutput.toChars, h0, h1, ha,
    kType, kRid, kSchid, kUserid, NetId.realm, NetId.core, Plmn3.labels_ofPlmnId, realmSuffix,
    k5gcNswo]

/-- The NAI of an anonymous SUPI in 5G NSWO for an SNPN is
`<username>@5gc-nswo.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org`, the username being
`anonymous` or the empty string. -/
@[req "REQ-23003-28.7.12-003"]
theorem NswoSupiNai.anonymous_toChars (name : Username)
    (hn : name = anonymousName ∨ name = Username.empty) (s : SnpnId) :
    NetNai.toChars (NswoSupiNai.anonymous name hn ⟨Plmn3.ofPlmnId s.plmn, some s.nid⟩) =
      name.val ++ "@5gc-nswo.nid".toList ++ s.nid.toChars ++ ".".toList ++ s.plmn.labels ++
      ".3gppnetwork.org".toList ∧
    (name.val = "anonymous".toList ∨ name.val = []) := by
  refine ⟨?_, ?_⟩
  · have h : NetNai.toChars (NswoSupiNai.anonymous name hn
        ⟨Plmn3.ofPlmnId s.plmn, some s.nid⟩) =
        name.val ++ '@' :: NetId.realm k5gcNswo ⟨Plmn3.ofPlmnId s.plmn, some s.nid⟩ := rfl
    rw [h]
    simp [NetId.realm, NetId.core, Plmn3.labels_ofPlmnId, realmSuffix, k5gcNswo]
  · rcases hn with rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr rfl

end FiveGLean.TS23003.Nai
