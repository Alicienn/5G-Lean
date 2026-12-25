/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn
import FiveGLean.TS23003.Apn

/-!
# TS 23.003 clause 13: identification of IP multimedia services

* 13.2 Home network domain name (ISIM-less derivation from the IMSI, SNPN variants).
* 13.3 Private user identity (NAI), IMSI-derived form.
* 13.4, 13.4A, 13.4B Public user identity (SIP URI, Tel URI, canonical forms,
  comparison), wildcarded identities, temporary public user identity.
* 13.5 Public service identity and wildcarded PSI.
* 13.6, 13.7, 13.11 Anonymous, Unavailable and Unknown user identities.
* 13.8 Instance-id (IMEI URN or UUID URN).
* 13.9 XCAP root URI, 13.12 default WWSF URI.
* 13.10 Default conference factory URI for MMTel.
* 13.13 IMEI based identity.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Ims

open FiveGLean.Spec
open FiveGLean.TS23003.Apn (Label Labels wellFormed splitDots joinDots_cons_cons mncLabel mccLabel)

/-! ## Text helpers -/

/-- Splits a text at the first occurrence of `c`. -/
def breakAt? (c : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | x :: xs =>
    if x = c then some ([], xs)
    else (breakAt? c xs).map (fun p => (x :: p.1, p.2))

theorem breakAt?_append (c : Char) (u rest : List Char) (h : c ∉ u) :
    breakAt? c (u ++ c :: rest) = some (u, rest) := by
  induction u with
  | nil => simp [breakAt?]
  | cons x xs ih =>
    have hx : x ≠ c := fun e => h (e ▸ List.mem_cons_self)
    have hxs : c ∉ xs := fun e => h (List.mem_cons_of_mem _ e)
    simp [breakAt?, hx, ih hxs]

theorem breakAt?_eq {c : Char} {l u r : List Char} (h : breakAt? c l = some (u, r)) :
    l = u ++ c :: r ∧ c ∉ u := by
  induction l generalizing u with
  | nil => simp [breakAt?] at h
  | cons x xs ih =>
    simp only [breakAt?] at h
    split at h
    · rename_i hx
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      simp [hx]
    · rename_i hx
      cases hb : breakAt? c xs with
      | none => simp [hb] at h
      | some q =>
        obtain ⟨u', r'⟩ := q
        simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := ih hb
        refine ⟨by simp [h1], ?_⟩
        simp only [List.mem_cons, not_or]
        exact ⟨fun e => hx e.symm, h2⟩

/-- Text of dotted labels. -/
def text (ls : Labels) : List Char := joinDots ls

/-! ## IMSI (local view, clause 2.2) -/

/-- An IMSI: PLMN-Id followed by the MSIN. -/
structure Imsi where
  plmn : PlmnId
  msin : List Digit
  deriving DecidableEq, Repr

namespace Imsi

/-- All digits of the IMSI. -/
def digits (i : Imsi) : List Digit := i.plmn.digits ++ i.msin

/-- At most 15 digits and a non-empty MSIN. -/
def Valid (i : Imsi) : Prop := i.msin ≠ [] ∧ i.digits.length ≤ 15

/-- Step 1 of clause 13.2: take the first 5 or 6 digits, depending on whether a
2 or 3 digit MNC is used, and separate them into MCC and MNC. -/
def ofDigits? (isTwo : Bool) : List Digit → Option Imsi
  | m1 :: m2 :: m3 :: rest =>
    if isTwo then
      match rest with
      | a :: b :: msin => some ⟨⟨⟨m1, m2, m3⟩, .two a b⟩, msin⟩
      | _ => none
    else
      match rest with
      | a :: b :: c :: msin => some ⟨⟨⟨m1, m2, m3⟩, .three a b c⟩, msin⟩
      | _ => none
  | _ => none

theorem ofDigits?_digits (i : Imsi) : ofDigits? (decide (i.plmn.mnc.length = 2)) i.digits = some i := by
  obtain ⟨⟨⟨m1, m2, m3⟩, mnc⟩, msin⟩ := i
  cases mnc <;> simp [ofDigits?, digits, PlmnId.digits, Mcc.digits, Mnc.digits, Mnc.length]

/-- The IMSI as text. -/
def toChars (i : Imsi) : List Char := digitsToChars i.digits

end Imsi

/-! ## Clause 13.2: home network domain name -/

/-- The label `ims`. -/
def imsLabel : Label := "ims".toList

/-- The label `3gppnetwork`. -/
def l3gppLabel : Label := "3gppnetwork".toList

/-- The label `org`. -/
def orgLabel : Label := "org".toList

/-- The label prefix `nid`. -/
def nidPrefix : Label := "nid".toList

/-- The label `nid<NID>`. -/
def nidLabel (nid : Nid) : Label := nidPrefix ++ nid.toChars

/-- The two trailing labels `3gppnetwork.org`. -/
def tail3gpp : Labels := [l3gppLabel, orgLabel]

/-- Step 2 of clause 13.2: `mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-13.2-006"]
def mncMccDomain (p : PlmnId) : Labels := [mncLabel p, mccLabel p] ++ tail3gpp

/-- Step 3 of clause 13.2: add the label `ims.` to the beginning. -/
@[req "REQ-23003-13.2-007"]
def addImsLabel (ls : Labels) : Labels := imsLabel :: ls

/-- Home network domain name derived from the IMSI of a UE without ISIM
application (clause 13.2): `ims.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def homeDomain (p : PlmnId) : Labels := addImsLabel (mncMccDomain p)

/-- The home network domain name used by the UE: the one of the ISIM
application when there is one (`isimDomain`), otherwise the one derived from the
IMSI. -/
@[req "REQ-23003-13.2-004"]
def homeDomainFor (isimDomain : Option Labels) (p : PlmnId) : Labels :=
  isimDomain.getD (homeDomain p)

theorem homeDomainFor_no_isim (p : PlmnId) : homeDomainFor none p = homeDomain p := rfl

/-- Step 1 of clause 13.2 applied to the IMSI digits, then steps 2 and 3. -/
@[req "REQ-23003-13.2-005"]
def homeDomainOfDigits? (isTwo : Bool) (ds : List Digit) : Option Labels :=
  (Imsi.ofDigits? isTwo ds).map (fun i => homeDomain i.plmn)

/-- SNPN subscriber with an IMSI-based SUPI: `nid<NID>` appended between the
`ims.` and `mnc<MNC>` labels. -/
@[req "REQ-23003-13.2-008"]
def snpnHomeDomain (nid : Nid) (p : PlmnId) : Labels :=
  imsLabel :: nidLabel nid :: mncMccDomain p

/-- SNPN subscriber with an NAI-type SUPI: `ims.` appended with the realm of
the NAI. -/
def naiSnpnHomeDomain (realm : Labels) : Labels := addImsLabel realm

/-- The SNPN domain is the PLMN domain with the NID label inserted after `ims`. -/
theorem snpnHomeDomain_insert (nid : Nid) (p : PlmnId) :
    snpnHomeDomain nid p =
      imsLabel :: nidLabel nid :: (homeDomain p).tail := rfl

/-- The home network domain name is an Internet domain name as in RFC 1035 and
RFC 1123: labels of letters, digits and hyphens, beginning and ending with a
letter or a digit, at most 255 octets in total. The case of letters is not
significant. -/
@[req "REQ-23003-13.2-001" "REQ-23003-13.2-002" "REQ-23003-13.2-003"]
def HomeDomainValid (ls : Labels) : Prop :=
  wellFormed ls = true ∧ (text ls).length ≤ 255

theorem isDnsLabel_fixed :
    isDnsLabel imsLabel = true ∧ isDnsLabel l3gppLabel = true ∧ isDnsLabel orgLabel = true := by
  decide

theorem isDnsLabel_nidLabel (nid : Nid) : isDnsLabel (nidLabel nid) = true := by
  have hn : ∀ c ∈ nidPrefix, c.isAlphanum = true := by decide
  apply Apn.isDnsLabel_intro
  · simp [nidLabel, nidPrefix]
  · simp [nidLabel, nidPrefix, Nid.toChars]
  · intro c hc
    simp only [nidLabel, List.mem_append, Nid.toChars] at hc
    rcases hc with hc | hc | hc
    · exact hn c hc
    · exact Apn.alnum_hexToChars _ c hc
    · exact Apn.alnum_hexToChars _ c hc

theorem wellFormed_homeDomain (p : PlmnId) : wellFormed (homeDomain p) = true := by
  have h1 := Apn.isDnsLabel_mncLabel p
  have h2 := Apn.isDnsLabel_mccLabel p
  obtain ⟨h3, h4, h5⟩ := isDnsLabel_fixed
  simp [wellFormed, homeDomain, addImsLabel, mncMccDomain, tail3gpp, h1, h2, h3, h4, h5]

theorem wellFormed_snpnHomeDomain (nid : Nid) (p : PlmnId) :
    wellFormed (snpnHomeDomain nid p) = true := by
  have h1 := Apn.isDnsLabel_mncLabel p
  have h2 := Apn.isDnsLabel_mccLabel p
  obtain ⟨h3, h4, h5⟩ := isDnsLabel_fixed
  have h6 := isDnsLabel_nidLabel nid
  simp [wellFormed, snpnHomeDomain, mncMccDomain, tail3gpp, h1, h2, h3, h4, h5, h6]

theorem homeDomain_length (p : PlmnId) : (text (homeDomain p)).length ≤ 255 := by
  have h := Apn.defaultOi_coding p
  simp [text, homeDomain, addImsLabel, mncMccDomain, tail3gpp, joinDots, imsLabel, l3gppLabel,
    orgLabel, h.1, h.2.1]

theorem homeDomainValid (p : PlmnId) : HomeDomainValid (homeDomain p) :=
  ⟨wellFormed_homeDomain p, homeDomain_length p⟩

/-- Example of clause 13.2: IMSI 234150999999999 (MCC 234, MNC 15, MSIN
0999999999) gives `ims.mnc015.mcc234.3gppnetwork.org`. -/
theorem example_home_domain :
    (homeDomainOfDigits? true [2, 3, 4, 1, 5, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9]).map
      (fun ls => String.ofList (text ls)) = some "ims.mnc015.mcc234.3gppnetwork.org" := by decide

/-- SNPN example of clause 13.2: NID 000007ed9d5. -/
theorem example_snpn_home_domain :
    String.ofList (text (snpnHomeDomain (Nid.ofPen ⟨32473, by decide⟩ ⟨0xd5, by decide⟩)
      ⟨⟨2, 3, 4⟩, .two 1 5⟩)) = "ims.nid000007ed9d5.mnc015.mcc234.3gppnetwork.org" := by decide

/-- Parses the derived domain back (case-insensitive labels), given whether the
MNC has two digits. -/
def parseHomeDomain? (isTwo : Bool) (ls : Labels) : Option PlmnId :=
  match ls.map Apn.lower with
  | [i, a, b, g, o] =>
    if i = imsLabel ∧ g = l3gppLabel ∧ o = orgLabel then
      PlmnId.parseLabels? isTwo (a ++ '.' :: b) else none
  | _ => none

theorem parseHomeDomain?_homeDomain (p : PlmnId) :
    parseHomeDomain? (decide (p.mnc.length = 2)) (homeDomain p) = some p := by
  have e : Apn.lower imsLabel = imsLabel := by decide
  have e2 : Apn.lower l3gppLabel = l3gppLabel := by decide
  have e3 : Apn.lower orgLabel = orgLabel := by decide
  simp only [parseHomeDomain?, homeDomain, addImsLabel, mncMccDomain, tail3gpp, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, e, e2, e3, Apn.lower_mncLabel,
    Apn.lower_mccLabel, and_self, ↓reduceIte, Apn.defaultOi_labels]
  exact PlmnId.parseLabels?_labels p

/-- Different PLMNs (with MNCs of the same length) have different home network
domains. -/
theorem homeDomain_injective {p q : PlmnId} (hl : p.mnc.length = q.mnc.length)
    (h : homeDomain p = homeDomain q) : p = q := by
  have hp := parseHomeDomain?_homeDomain p
  have hq := parseHomeDomain?_homeDomain q
  rw [h, hl] at hp
  exact Option.some.inj (hp.symm.trans hq)

/-! ## Clause 13.3: private user identity -/

/-- Network Access Identifier `username@realm` (RFC 4282, clause 2.1). -/
structure Nai where
  username : List Char
  realm : List Char
  deriving DecidableEq, Repr

namespace Nai

/-- The text `username@realm`. -/
def toChars (n : Nai) : List Char := n.username ++ '@' :: n.realm

/-- Splits at the first `@`. -/
def parse? (cs : List Char) : Option Nai :=
  (breakAt? '@' cs).map (fun p => ⟨p.1, p.2⟩)

/-- A well-formed NAI: a non-empty username without `@` and a realm that is a
domain name. -/
@[req "REQ-23003-13.3-001"]
def Valid (n : Nai) : Prop :=
  n.username ≠ [] ∧ '@' ∉ n.username ∧ ∃ ls, wellFormed ls = true ∧ n.realm = text ls

theorem parse?_toChars (n : Nai) (h : '@' ∉ n.username) : parse? n.toChars = some n := by
  simp [parse?, toChars, breakAt?_append _ _ _ h]

theorem toChars_of_parse? {cs : List Char} {n : Nai} (h : parse? cs = some n) :
    n.toChars = cs := by
  unfold parse? at h
  cases hb : breakAt? '@' cs with
  | none => simp [hb] at h
  | some q =>
    obtain ⟨u, r⟩ := q
    simp only [hb, Option.map_some, Option.some.injEq] at h
    subst h
    exact (breakAt?_eq hb).1.symm

theorem toChars_injective_on (a b : Nai) (ha : '@' ∉ a.username) (hb : '@' ∉ b.username)
    (h : a.toChars = b.toChars) : a = b := by
  have := parse?_toChars a ha
  rw [h, parse?_toChars b hb] at this
  exact (Option.some.inj this).symm

end Nai

theorem not_at_digits (ds : List Digit) : '@' ∉ digitsToChars ds := by
  intro h
  simp only [digitsToChars, List.mem_map] at h
  obtain ⟨d, _, hd⟩ := h
  have : ∀ d : Digit, d.toChar ≠ '@' := by decide
  exact this d hd

/-- The private user identity derived from the IMSI of a UE without ISIM
(clause 13.3): the whole digit string as username and the home network domain
of clause 13.2 as realm. -/
def privateIdOfImsi (i : Imsi) : Nai :=
  ⟨i.toChars, text (homeDomain i.plmn)⟩

/-- Private user identity for an SNPN subscriber with an IMSI-based SUPI: the
NID is inserted between `ims.` and `mnc<MNC>`. -/
@[req "REQ-23003-13.3-004"]
def privateIdOfImsiSnpn (nid : Nid) (i : Imsi) : Nai :=
  ⟨i.toChars, text (snpnHomeDomain nid i.plmn)⟩

/-- Private user identity of an SNPN subscriber with an NAI-type SUPI: same
username, realm identical with the home domain (`ims.` and the SUPI realm). -/
def privateIdOfNaiSupi (supi : Nai) : Nai :=
  ⟨supi.username, "ims.".toList ++ supi.realm⟩

/-- Private user identity used by the UE: the one provisioned (TS 24.229,
TS 23.228 Annex E.3.1) when known, otherwise the IMSI-derived one. -/
@[req "REQ-23003-13.3-003"]
def privateId (provisioned : Option Nai) (i : Imsi) : Nai :=
  provisioned.getD (privateIdOfImsi i)

theorem privateId_known (n : Nai) (i : Imsi) : privateId (some n) i = n := rfl
theorem privateId_unknown (i : Imsi) : privateId none i = privateIdOfImsi i := rfl

theorem privateIdOfImsi_valid (i : Imsi) : (privateIdOfImsi i).Valid := by
  refine ⟨?_, not_at_digits _, homeDomain i.plmn, wellFormed_homeDomain _, rfl⟩
  show i.toChars ≠ []
  intro h
  have := congrArg List.length h
  simp [Imsi.toChars, Imsi.digits, PlmnId.digits, Mcc.digits, digitsToChars_length] at this

theorem privateIdOfImsi_username (i : Imsi) : (privateIdOfImsi i).username = i.toChars := rfl

theorem privateIdOfImsi_roundtrip (i : Imsi) :
    Nai.parse? (privateIdOfImsi i).toChars = some (privateIdOfImsi i) :=
  Nai.parse?_toChars _ (not_at_digits _)

/-- Examples of clause 13.3: IMSI 234150999999999 (MCC 234, MNC 15). -/
def exampleImsi : Imsi := ⟨⟨⟨2, 3, 4⟩, .two 1 5⟩, [0, 9, 9, 9, 9, 9, 9, 9, 9, 9]⟩

theorem example_private_id :
    String.ofList (privateIdOfImsi exampleImsi).toChars =
      "234150999999999@ims.mnc015.mcc234.3gppnetwork.org" := by decide

theorem example_private_id_snpn :
    String.ofList (privateIdOfImsiSnpn (Nid.ofPen ⟨32473, by decide⟩ ⟨0xd5, by decide⟩)
      exampleImsi).toChars =
      "234150999999999@ims.nid000007ed9d5.mnc015.mcc234.3gppnetwork.org" := by decide

theorem breakAt?_none_of_not_mem (c : Char) (l : List Char) (h : c ∉ l) : breakAt? c l = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ c := fun e => h (e ▸ List.mem_cons_self)
    have hxs : c ∉ xs := fun e => h (List.mem_cons_of_mem _ e)
    simp [breakAt?, hx, ih hxs]

/-! ## Clause 13.4: SIP URI and Tel URI -/

/-- The scheme `sip:`. -/
def sipScheme : List Char := "sip:".toList

/-- The scheme `tel:`. -/
def telScheme : List Char := "tel:".toList

/-- The parameter `phone-context=` of a local number. -/
def phoneContextParam : List Char := "phone-context=".toList

/-- The parameter `user=phone`. -/
def userPhoneParam : List Char := "user=phone".toList

/-- A SIP URI `sip:user@host` (canonical form, clause 10.3 of RFC 3261: no
parameters, no port in the model of the identities below). -/
structure SipUri where
  user : List Char
  host : List Char
  deriving DecidableEq, Repr

namespace SipUri

/-- The canonical text `sip:username@domain`. -/
@[req "REQ-23003-13.4-006"]
def toChars (u : SipUri) : List Char := sipScheme ++ u.user ++ '@' :: u.host

/-- Reads `sip:user@host`, splitting at the first `@`. -/
def parse? (cs : List Char) : Option SipUri := do
  let r ← stripPrefix? sipScheme cs
  let p ← breakAt? '@' r
  pure ⟨p.1, p.2⟩

theorem parse?_toChars (u : SipUri) (h : '@' ∉ u.user) : parse? u.toChars = some u := by
  obtain ⟨user, host⟩ := u
  simp only [toChars, parse?, List.append_assoc, stripPrefix?_append]
  simp [breakAt?_append _ _ _ h]

/-- The reserved characters of RFC 3261 (clause 25.1). -/
def isReserved (c : Char) : Bool := [';', '/', '?', ':', '@', '&', '=', '+', '$', ','].contains c

/-- Normalises the percent-encoding of a URI part for comparison (RFC 3261,
clause 19.1.4): an encoded ASCII character outside the reserved set is replaced
by the character itself; other encodings are kept with upper case hexadecimal
digits. -/
def pctNormalize : List Char → List Char
  | [] => []
  | '%' :: a :: b :: r =>
    match parseHexFixed 2 [a, b] with
    | some n =>
      if n < 128 ∧ isReserved (Char.ofNat n) = false ∧ Char.ofNat n ≠ '%' then
        Char.ofNat n :: pctNormalize r
      else '%' :: a.toUpper :: b.toUpper :: pctNormalize r
    | none => '%' :: a :: b :: pctNormalize r
  | c :: r => c :: pctNormalize r

/-- SIP URI comparison (RFC 3261, clause 19.1.4): the user part is compared
case-sensitively and the host part without case, after normalising the
percent-encoding. -/
@[req "REQ-23003-13.4-007"]
def Equiv (a b : SipUri) : Prop :=
  pctNormalize a.user = pctNormalize b.user ∧ Apn.lower a.host = Apn.lower b.host

/-- The example of RFC 3261, clause 19.1.4 (without the URI parameters). -/
example : pctNormalize "%61lice".toList = "alice".toList ∧
    Apn.lower "atlanta.com".toList = Apn.lower "AtLanTa.CoM".toList := by decide

/-- The user part is case-sensitive: `ALICE` and `alice` differ. -/
example : pctNormalize "ALICE".toList ≠ pctNormalize "alice".toList := by decide

/-- A reserved character is not equivalent to its encoding. -/
example : pctNormalize "a%3ab".toList = "a%3Ab".toList := by decide

theorem Equiv.refl (a : SipUri) : Equiv a a := ⟨rfl, rfl⟩
theorem Equiv.symm {a b : SipUri} (h : Equiv a b) : Equiv b a := ⟨h.1.symm, h.2.symm⟩
theorem Equiv.trans {a b c : SipUri} (h : Equiv a b) (h' : Equiv b c) : Equiv a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

end SipUri

/-- A local number of a Tel URI: digits (with visual separators) and the
mandatory `phone-context` parameter identifying the scope of its validity. -/
structure LocalNumber where
  number : List Char
  context : List Char
  deriving DecidableEq, Repr

/-- A local number is valid when the number is non-empty, does not look like a
global number, and the `phone-context` is present (non-empty). -/
@[req "REQ-23003-13.4-003"]
def LocalNumber.Valid (n : LocalNumber) : Prop :=
  n.number ≠ [] ∧ n.number.head? ≠ some '+' ∧ ';' ∉ n.number ∧ '@' ∉ n.number ∧
  n.context ≠ [] ∧ ';' ∉ n.context ∧ '@' ∉ n.context

/-- A telephone number: a global number (E.164, at most 15 digits) or a local
number. -/
inductive TelNumber where
  | global (digits : DigitString 1 15)
  | local (n : LocalNumber)
  deriving DecidableEq

namespace TelNumber

/-- The subscriber part: `+<digits>` or `<number>;phone-context=<context>`. -/
def subscriber : TelNumber → List Char
  | .global d => '+' :: d.toChars
  | .local n => n.number ++ ';' :: (phoneContextParam ++ n.context)

/-- Valid telephone number. -/
def Valid : TelNumber → Prop
  | .global _ => True
  | .local n => n.Valid

/-- Reads the subscriber part. -/
def parseSubscriber? (cs : List Char) : Option TelNumber :=
  match cs with
  | '+' :: r => (DigitString.parse? 1 15 r).map .global
  | _ => do
    let p ← breakAt? ';' cs
    let ctx ← stripPrefix? phoneContextParam p.2
    pure (.local ⟨p.1, ctx⟩)

theorem parseSubscriber?_subscriber (t : TelNumber) (h : t.Valid) :
    parseSubscriber? t.subscriber = some t := by
  cases t with
  | global d => simp [subscriber, parseSubscriber?, DigitString.parse?_toChars]
  | «local» n =>
    obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := h
    obtain ⟨num, ctx⟩ := n
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil n1
    have hx : x ≠ '+' := fun e => n2 (by simp [e])
    simp only at n3
    simp only [subscriber, parseSubscriber?, List.cons_append]
    split
    · rename_i r hr
      simp at hr
      exact absurd hr.1 hx
    · rw [show x :: (xs ++ ';' :: (phoneContextParam ++ ctx)) =
          (x :: xs) ++ ';' :: (phoneContextParam ++ ctx) from rfl, breakAt?_append _ _ _ n3]
      simp [stripPrefix?_append]

/-- Visual separators of RFC 3966. -/
def isSeparator (c : Char) : Bool := c == '-' || c == '.' || c == '(' || c == ')'

/-- A phone number without its visual separators, in lower case. -/
def phoneDigits (s : List Char) : List Char := Apn.lower (s.filter (fun c => !isSeparator c))

/-- A `phone-context` value in comparison form: a global number (starting with
`+`) without visual separators, a domain name in lower case. -/
def contextForm (c : List Char) : List Char :=
  if c.head? = some '+' then phoneDigits c else Apn.lower c

/-- Canonical equivalence of telephone numbers (RFC 3966, clause 4): a local
number never equals a global one; global numbers are compared by their digits;
local numbers by their phone digits (visual separators ignored, `*`, `#` and
hexadecimal digits significant, without case) and their context. -/
@[req "REQ-23003-13.4-009"]
def Equiv : TelNumber → TelNumber → Prop
  | .global a, .global b => a = b
  | .local a, .local b => phoneDigits a.number = phoneDigits b.number ∧
      contextForm a.context = contextForm b.context
  | _, _ => False

/-- `*` and `#` are significant, visual separators are not. -/
example : phoneDigits "*1-2(3)".toList = phoneDigits "*123".toList ∧
    phoneDigits "*123".toList ≠ phoneDigits "123".toList := by decide

theorem Equiv.refl : ∀ t : TelNumber, Equiv t t
  | .global _ => rfl
  | .local _ => ⟨rfl, rfl⟩

theorem Equiv.symm : ∀ {a b : TelNumber}, Equiv a b → Equiv b a
  | .global _, .global _, h => Eq.symm h
  | .local _, .local _, h => ⟨Eq.symm h.1, Eq.symm h.2⟩

end TelNumber

/-- The Tel URI text `tel:<subscriber>`. -/
def telUriChars (t : TelNumber) : List Char := telScheme ++ t.subscriber

/-- Canonical Tel URI of a Public User Identity: `tel:+<CC><NDC><SN>`, at most
15 digits, a global number without parameters and visual separators. -/
@[req "REQ-23003-13.4-008"]
def canonicalTelChars (d : DigitString 1 15) : List Char := telUriChars (.global d)

/-- Visual separators of RFC 3966. -/
def isVisualSeparator (c : Char) : Bool := c == '-' || c == '.' || c == '(' || c == ')'

/-- Canonicalises a global Tel URI: removes the parameters and the visual
separators. -/
def canonicalTel? (cs : List Char) : Option (DigitString 1 15) := do
  let r ← stripPrefix? (telScheme ++ ['+']) cs
  let body := match breakAt? ';' r with
    | some p => p.1
    | none => r
  DigitString.parse? 1 15 (body.filter (fun c => !isVisualSeparator c))

theorem canonicalTel?_canonicalTelChars (d : DigitString 1 15) :
    canonicalTel? (canonicalTelChars d) = some d := by
  have hnd : ';' ∉ d.toChars := by
    intro h; simp only [DigitString.toChars, digitsToChars, List.mem_map] at h
    obtain ⟨x, _, hx⟩ := h
    have : ∀ d : Digit, d.toChar ≠ ';' := by decide
    exact this x hx
  have hf : d.toChars.filter (fun c => !isVisualSeparator c) = d.toChars := by
    rw [List.filter_eq_self]
    intro c hc
    simp only [DigitString.toChars, digitsToChars, List.mem_map] at hc
    obtain ⟨x, _, rfl⟩ := hc
    have : ∀ d : Digit, (!isVisualSeparator d.toChar) = true := by decide
    exact this x
  have e : canonicalTelChars d = (telScheme ++ ['+']) ++ d.toChars := by
    simp [canonicalTelChars, telUriChars, TelNumber.subscriber]
  rw [e]
  simp only [canonicalTel?, stripPrefix?_append]
  simp [breakAt?_none_of_not_mem _ _ hnd, hf, DigitString.parse?_toChars]

/-- Example: `tel:+1-201-555-0123;ext=1` canonicalises to `tel:+12015550123`. -/
example : (canonicalTel? "tel:+1-201-555-0123;ext=1".toList).map (fun d => String.ofList d.toChars) =
    some "12015550123" := by decide

/-- A Public User Identity (clause 13.4): a SIP URI, a Tel URI, or a SIP URI
with `user=phone` whose userinfo has the format of the Tel URI (used when the
identity is a telephone number). -/
@[req "REQ-23003-13.4-001"]
inductive PublicUserId where
  | sip (u : SipUri)
  | tel (t : TelNumber)
  | sipPhone (t : TelNumber) (host : List Char)
  deriving DecidableEq

namespace PublicUserId

/-- Text of the identity. -/
@[req "REQ-23003-13.4-002"]
def toChars : PublicUserId → List Char
  | .sip u => u.toChars
  | .tel t => telUriChars t
  | .sipPhone t host => sipScheme ++ t.subscriber ++ '@' :: (host ++ ';' :: userPhoneParam)

/-- Valid identity: no `@` in the userinfo, no parameters in the host of a plain
SIP URI (canonical form), valid telephone numbers. -/
def Valid : PublicUserId → Prop
  | .sip u => '@' ∉ u.user ∧ ';' ∉ u.host
  | .tel t => t.Valid
  | .sipPhone t host => t.Valid ∧ ';' ∉ host ∧ '@' ∉ t.subscriber

/-- Reads the part after `sip:`. -/
def parseSipRest? (r : List Char) : Option PublicUserId := do
  let p ← breakAt? '@' r
  match breakAt? ';' p.2 with
  | some q => if q.2 = userPhoneParam then (TelNumber.parseSubscriber? p.1).map (.sipPhone · q.1)
              else none
  | none => some (.sip ⟨p.1, p.2⟩)

/-- Reads a public user identity. -/
def parse? (cs : List Char) : Option PublicUserId :=
  match stripPrefix? telScheme cs with
  | some r => (TelNumber.parseSubscriber? r).map .tel
  | none =>
    match stripPrefix? sipScheme cs with
    | some r => parseSipRest? r
    | none => none

theorem parse?_toChars (p : PublicUserId) (h : p.Valid) : parse? p.toChars = some p := by
  have hs : ∀ l : List Char, stripPrefix? telScheme (sipScheme ++ l) = none := by
    intro l
    simp [stripPrefix?, telScheme, sipScheme]
  cases p with
  | sip u =>
    obtain ⟨user, host⟩ := u
    obtain ⟨h1, h2⟩ := h
    simp only [toChars, SipUri.toChars, List.append_assoc, hs, parse?, stripPrefix?_append,
      parseSipRest?]
    simp [breakAt?_append _ _ _ h1, breakAt?_none_of_not_mem _ _ h2]
  | tel t =>
    have : stripPrefix? telScheme (telUriChars t) = some t.subscriber := by
      simp [telUriChars, stripPrefix?_append]
    simp [parse?, toChars, this, TelNumber.parseSubscriber?_subscriber t h]
  | sipPhone t host =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [toChars, List.append_assoc, hs, parse?, stripPrefix?_append, parseSipRest?]
    rw [breakAt?_append _ _ _ h3]
    simp [breakAt?_append _ _ _ h2, TelNumber.parseSubscriber?_subscriber t h1]

end PublicUserId

/-- When a Public User Identity is conveyed over a non-roaming II-NNI
(TS 29.165), a global number is used in a tel-URI or in the user portion of a
SIP URI with the user=phone parameter, except when the operators agree to
allow other kinds of numbers. No restriction applies on a roaming II-NNI. -/
@[req "REQ-23003-13.4-004"]
def IiNniAllowed (roaming otherNumbersAgreed : Bool) : PublicUserId → Prop
  | .sip _ => True
  | .tel (.global _) => True
  | .tel (.local _) => roaming = true ∨ otherNumbersAgreed = true
  | .sipPhone (.global _) _ => True
  | .sipPhone (.local _) _ => roaming = true ∨ otherNumbersAgreed = true

/-- Does the host part carry a port? (A colon after the last `]`.) -/
def hasPort (host : List Char) : Bool := (host.reverse.takeWhile (· != ']')).contains ':'

/-- Over the Diameter interfaces (TS 29.229, TS 29.329) the canonical forms of
SIP URI and Tel URI are used: a SIP URI `sip:username@domain` without
parameters, port or escaped characters, a Tel URI with a global number only. -/
@[req "REQ-23003-13.4-005"]
def IsCanonical : PublicUserId → Prop
  | .sip u => ';' ∉ u.host ∧ '@' ∉ u.user ∧ '%' ∉ u.user ∧ '%' ∉ u.host ∧ hasPort u.host = false
  | .tel (.global _) => True
  | _ => False

/-- A wildcarded identity: userinfo `pre ! regex ! post`. The regular
expression is delimited by the exclamation mark `!` (clause 13.5); if more than
two exclamation marks are present, the outside pair is the pair of
delimiters, so the fixed parts contain none. -/
structure WildcardedUserinfo where
  pre : List Char
  regex : List Char
  post : List Char
  hpre : '!' ∉ pre
  hpost : '!' ∉ post

/-- The delimiter of the regular expression of a wildcarded PSI: the
exclamation mark. -/
def psiDelimiter : Char := '!'

/-- The stored form of the wildcarded userinfo: it includes the delimiters. -/
@[req "REQ-23003-13.5-003" "REQ-23003-13.5-004"]
def WildcardedUserinfo.toChars (w : WildcardedUserinfo) : List Char :=
  w.pre ++ psiDelimiter :: (w.regex ++ psiDelimiter :: w.post)

/-- Reads the stored form: the first and the last `!` are the delimiters. -/
def WildcardedUserinfo.parse? (cs : List Char) : Option WildcardedUserinfo :=
  match breakAt? psiDelimiter cs with
  | some (pre, rest) =>
    match breakAt? psiDelimiter rest.reverse with
    | some (postR, regexR) =>
      if h : '!' ∉ pre ∧ '!' ∉ postR.reverse then
        some ⟨pre, regexR.reverse, postR.reverse, h.1, h.2⟩
      else none
    | none => none
  | none => none

theorem WildcardedUserinfo.parse?_toChars (w : WildcardedUserinfo) :
    WildcardedUserinfo.parse? w.toChars = some w := by
  obtain ⟨pre, regex, post, h1, h2⟩ := w
  have h2' : '!' ∉ post.reverse := by simpa using h2
  simp only [toChars, parse?, psiDelimiter]
  rw [breakAt?_append _ _ _ h1]
  dsimp only
  have : (regex ++ '!' :: post).reverse = post.reverse ++ '!' :: regex.reverse := by simp
  rw [this, breakAt?_append _ _ _ h2']
  simp [h1, h2]

/-- Wildcarded Public User Identities have the same format as wildcarded PSIs
(clause 13.4A). -/
abbrev WildcardedPublicUserId := WildcardedUserinfo

/-- The Extended Regular Expression semantics (IEEE 1003.1-2004 Part 1, clause
9) is a parameter: `matches regex text`. -/
structure EreSemantics where
  matches_ : List Char → List Char → Prop

/-- A userinfo matches a wildcarded PSI when it consists of the fixed prefix, a
text matched by the regular expression and the fixed suffix. -/
def WildcardedUserinfo.Matches (ere : EreSemantics) (w : WildcardedUserinfo) (user : List Char) :
    Prop :=
  ∃ x, user = w.pre ++ x ++ w.post ∧ ere.matches_ w.regex x

/-- When used on an interface the exclamation mark characters of a PSI are not
interpreted as delimiters: a PSI is compared as plain text. -/
def psiOnInterfaceEq (a b : SipUri) : Prop := a = b

/-- A public service identity: a SIP URI or a Tel URI. -/
@[req "REQ-23003-13.5-001"]
inductive PublicServiceId where
  | sip (u : SipUri)
  | tel (t : TelNumber)

/-- A PSI used by an application server to identify a specific resource over
the II-NNI should be a SIP URI without a port number. -/
@[req "REQ-23003-13.5-006"]
def PsiForIiNni : PublicServiceId → Prop
  | .sip u => hasPort u.host = false
  | .tel _ => False

/-- The example of clause 13.5: `sip:chatlist!.*!@example.com` stored in the HSS
matches `sip:chatlist!1@example.com` but is a different PSI. -/
def examplePsi : WildcardedUserinfo :=
  ⟨"chatlist".toList, ".*".toList, [], by decide, by decide⟩

/-- Regular expression `.*` matches any text. -/
def anyText : EreSemantics := ⟨fun r _ => r = ".*".toList⟩

theorem example_psi_matches :
    examplePsi.Matches anyText "chatlist!1".toList ∧ examplePsi.Matches anyText "chatlistAbC".toList ∧
    examplePsi.Matches anyText "chatlist1".toList := by
  refine ⟨⟨"!1".toList, ?_, rfl⟩, ⟨"AbC".toList, ?_, rfl⟩, ⟨"1".toList, ?_, rfl⟩⟩ <;>
    simp [examplePsi]

theorem example_psi_distinct :
    ("chatlist1".toList : List Char) ≠ "chatlist!1".toList := by decide

theorem example_psi_stored :
    String.ofList (examplePsi.toChars) = "chatlist!.*!" := by decide

theorem mem_joinDots (c : Char) : ∀ ls : Labels, c ∈ joinDots ls → c = '.' ∨ ∃ l ∈ ls, c ∈ l
  | [], h => by simp [joinDots] at h
  | [l], h => by simp [joinDots] at h; exact Or.inr ⟨l, by simp, h⟩
  | l :: l2 :: t, h => by
    rw [Apn.joinDots_cons_cons] at h
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact Or.inr ⟨l, by simp, h⟩
    · exact Or.inl h
    · rcases mem_joinDots c (l2 :: t) h with h | ⟨x, hx, hc⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hc⟩

/-- A character that is neither a dot, a hyphen nor a letter or a digit does
not occur in the text of well-formed domain labels. -/
theorem not_mem_text (c : Char) (hdot : c ≠ '.') (hh : c ≠ '-') (ha : c.isAlphanum = false)
    (ls : Labels) (h : wellFormed ls = true) : c ∉ text ls := by
  intro hc
  rcases mem_joinDots c ls hc with e | ⟨l, hl, hcl⟩
  · exact hdot e
  · simp only [wellFormed, Bool.and_eq_true, List.all_eq_true] at h
    rcases Apn.label_chars l (h.2 l hl) c hcl with h1 | h1
    · rw [ha] at h1; exact Bool.false_ne_true h1
    · exact hh h1

/-! ## Clause 13.4B: temporary public user identity -/

/-- The Temporary Public User Identity of a UE without ISIM application: the
string `sip:` followed by the username and domain of the IMSI-derived Private
User Identity (clause 13.2). -/
@[req "REQ-23003-13.4B-002"]
def tempPublicId (i : Imsi) : SipUri :=
  ⟨(privateIdOfImsi i).username, (privateIdOfImsi i).realm⟩

/-- For an SNPN subscriber with an IMSI-based SUPI: the NID is inserted between
`ims.` and `mnc<MNC>`. -/
def tempPublicIdSnpn (nid : Nid) (i : Imsi) : SipUri :=
  ⟨(privateIdOfImsiSnpn nid i).username, (privateIdOfImsiSnpn nid i).realm⟩

/-- The SNPN temporary identity is the IMSI-based one with `nid<NID>` inserted
between the `ims.` and `mnc<MNC>` labels. -/
@[req "REQ-23003-13.4B-003"]
theorem tempPublicIdSnpn_labels (nid : Nid) (i : Imsi) :
    tempPublicIdSnpn nid i =
      ⟨i.toChars, text ("ims".toList :: ("nid".toList ++ nid.toChars) ::
        mncMccDomain i.plmn)⟩ := rfl

/-- For an SNPN subscriber with an NAI-type SUPI: `sip:` followed by the
private user identity derived from the NAI. -/
def tempPublicIdNaiSupi (supi : Nai) : SipUri :=
  ⟨(privateIdOfNaiSupi supi).username, (privateIdOfNaiSupi supi).realm⟩

/-- Public User Identity used by the UE: the one hosted by the ISIM when there
is an ISIM application, otherwise the temporary one derived from the IMSI. -/
@[req "REQ-23003-13.4B-001"]
def publicIdOf (isimPui : Option SipUri) (i : Imsi) : SipUri :=
  isimPui.getD (tempPublicId i)

theorem tempPublicId_chars (i : Imsi) :
    (tempPublicId i).toChars = sipScheme ++ (privateIdOfImsi i).toChars := by
  simp [tempPublicId, SipUri.toChars, Nai.toChars]

theorem tempPublicId_valid (i : Imsi) : PublicUserId.Valid (.sip (tempPublicId i)) := by
  refine ⟨not_at_digits _, ?_⟩
  exact not_mem_text ';' (by decide) (by decide) (by decide) _ (wellFormed_homeDomain _)

/-- Example of clause 13.4B. -/
theorem example_temp_public_id :
    String.ofList (tempPublicId exampleImsi).toChars =
      "sip:234150999999999@ims.mnc015.mcc234.3gppnetwork.org" := by decide

theorem example_temp_public_id_snpn :
    String.ofList (tempPublicIdSnpn (Nid.ofPen ⟨32473, by decide⟩ ⟨0xd5, by decide⟩) exampleImsi).toChars =
      "sip:234150999999999@ims.nid000007ed9d5.mnc015.mcc234.3gppnetwork.org" := by decide

/-! ## Clauses 13.6, 13.7 and 13.11: Anonymous, Unavailable and Unknown identities -/

/-- `sip:anonymous@anonymous.invalid`. -/
@[req "REQ-23003-13.6-001" "REQ-23003-13.6-002" "REQ-23003-13.6-003"]
def anonymousUser : SipUri := ⟨"anonymous".toList, "anonymous.invalid".toList⟩

/-- `sip:unavailable@unknown.invalid`. -/
@[req "REQ-23003-13.7-001" "REQ-23003-13.7-002" "REQ-23003-13.7-003"]
def unavailableUser : SipUri := ⟨"unavailable".toList, "unknown.invalid".toList⟩

/-- `sip:unknown@unknown.invalid`. -/
@[req "REQ-23003-13.11-001" "REQ-23003-13.11-002" "REQ-23003-13.11-003"]
def unknownUser : SipUri := ⟨"unknown".toList, "unknown.invalid".toList⟩

example : String.ofList anonymousUser.toChars = "sip:anonymous@anonymous.invalid" := by decide
example : String.ofList unavailableUser.toChars = "sip:unavailable@unknown.invalid" := by decide
example : String.ofList unknownUser.toChars = "sip:unknown@unknown.invalid" := by decide

/-- The three special identities are distinct and parse back. -/
theorem special_users_distinct :
    anonymousUser ≠ unavailableUser ∧ anonymousUser ≠ unknownUser ∧ unavailableUser ≠ unknownUser := by
  decide

theorem special_users_roundtrip :
    SipUri.parse? anonymousUser.toChars = some anonymousUser ∧
    SipUri.parse? unavailableUser.toChars = some unavailableUser ∧
    SipUri.parse? unknownUser.toChars = some unknownUser := by decide

/-! ## Clause 13.8: instance-id -/

/-- Reads a fixed-width hexadecimal chunk and returns the rest. -/
def chunk (w : Nat) (cs : List Char) : Option (Nat × List Char) :=
  if w ≤ cs.length then (parseHexFixed w (cs.take w)).map (fun n => (n, cs.drop w)) else none

theorem chunk_hexFixed (w n : Nat) (h : n < 16 ^ w) (rest : List Char) :
    chunk w (hexFixed w n ++ rest) = some (n, rest) := by
  have hl : (hexFixed w n).length = w := hexFixed_length w n
  simp only [chunk, List.length_append, hl]
  have hle : w ≤ w + rest.length := by omega
  simp only [hle, ↓reduceIte]
  rw [List.take_left' hl, List.drop_left' hl, parseHexFixed_hexFixed w n h]
  rfl

theorem chunk_hexFixed_end (w n : Nat) (h : n < 16 ^ w) :
    chunk w (hexFixed w n) = some (n, []) := by
  simpa using chunk_hexFixed w n h []

/-- Reads a hyphen. -/
def dash : List Char → Option (List Char)
  | '-' :: r => some r
  | _ => none

/-- Reads a fixed-width decimal chunk and returns the rest. -/
def decChunk (w : Nat) (cs : List Char) : Option (Nat × List Char) :=
  if w ≤ cs.length then (parseDecFixed w (cs.take w)).map (fun n => (n, cs.drop w)) else none

theorem decChunk_decFixed (w n : Nat) (h : n < 10 ^ w) (rest : List Char) :
    decChunk w (decFixed w n ++ rest) = some (n, rest) := by
  have hl : (decFixed w n).length = w := decFixed_length w n
  simp only [decChunk, List.length_append, hl]
  have hle : w ≤ w + rest.length := by omega
  simp only [hle, ↓reduceIte]
  rw [List.take_left' hl, List.drop_left' hl, parseDecFixed_decFixed w n h]
  rfl

/-- `imeival` of RFC 7254: TAC (8 decimal digits), SNR (6) and spare or check
digit (1), separated by hyphens. -/
structure Imeival where
  tac : Fin (10 ^ 8)
  snr : Fin (10 ^ 6)
  chk : Digit
  deriving DecidableEq, Repr

namespace Imeival

/-- `tac-snr-chk`. -/
def toChars (v : Imeival) : List Char :=
  decFixed 8 v.tac.val ++ '-' :: (decFixed 6 v.snr.val ++ '-' :: [v.chk.toChar])

/-- Reads `tac-snr-chk` (exactly; no optional parameters are accepted). -/
def parse? (cs : List Char) : Option Imeival := do
  let (t, r1) ← decChunk 8 cs
  let r1 ← dash r1
  let (s, r2) ← decChunk 6 r1
  let r2 ← dash r2
  match r2 with
  | [c] =>
    let c ← Digit.ofChar? c
    if h : t < 10 ^ 8 ∧ s < 10 ^ 6 then some ⟨⟨t, h.1⟩, ⟨s, h.2⟩, c⟩ else none
  | _ => none

theorem parse?_toChars (v : Imeival) : parse? v.toChars = some v := by
  obtain ⟨⟨t, ht⟩, ⟨s, hs⟩, c⟩ := v
  simp only [toChars, parse?, decChunk_decFixed 8 t ht, Option.bind_eq_bind, Option.bind_some,
    dash, decChunk_decFixed 6 s hs, Digit.ofChar?_toChar]
  simp [ht, hs]

end Imeival

/-- UUID (RFC 9562): fields `time_low`, `time_mid`, `time_hi_and_version`,
`clock_seq` and `node`. -/
structure Uuid where
  timeLow : Fin (16 ^ 8)
  timeMid : Fin (16 ^ 4)
  timeHi : Fin (16 ^ 4)
  clockSeq : Fin (16 ^ 4)
  node : Fin (16 ^ 12)
  deriving DecidableEq, Repr

namespace Uuid

/-- The canonical text `8-4-4-4-12` hexadecimal digits. -/
def toChars (u : Uuid) : List Char :=
  hexFixed 8 u.timeLow.val ++ '-' :: (hexFixed 4 u.timeMid.val ++ '-' :: (hexFixed 4 u.timeHi.val ++
    '-' :: (hexFixed 4 u.clockSeq.val ++ '-' :: hexFixed 12 u.node.val)))

/-- Reads the canonical text. -/
def parse? (cs : List Char) : Option Uuid := do
  let (a, r1) ← chunk 8 cs
  let r1 ← dash r1
  let (b, r2) ← chunk 4 r1
  let r2 ← dash r2
  let (c, r3) ← chunk 4 r2
  let r3 ← dash r3
  let (d, r4) ← chunk 4 r3
  let r4 ← dash r4
  let (e, r5) ← chunk 12 r4
  if h : a < 16 ^ 8 ∧ b < 16 ^ 4 ∧ c < 16 ^ 4 ∧ d < 16 ^ 4 ∧ e < 16 ^ 12 ∧ r5 = [] then
    some ⟨⟨a, h.1⟩, ⟨b, h.2.1⟩, ⟨c, h.2.2.1⟩, ⟨d, h.2.2.2.1⟩, ⟨e, h.2.2.2.2.1⟩⟩
  else none

theorem parse?_toChars (u : Uuid) : parse? u.toChars = some u := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩⟩ := u
  simp only [toChars]
  simp [parse?, chunk_hexFixed 8 a ha, chunk_hexFixed 4 b hb, chunk_hexFixed 4 c hc,
    chunk_hexFixed 4 d hd, chunk_hexFixed_end 12 e he, dash, ha, hb, hc, hd, he]

end Uuid

/-- The instance-id of a SIP UA: the IMEI URN `urn:gsma:imei:<imeival>` when an
IMEI is available (the optional `sw-version` and `imei-version` parameters are
not included), otherwise a UUID URN `urn:uuid:<uuid>`. -/
inductive InstanceId where
  | imei (v : Imeival)
  | uuid (u : Uuid)
  deriving DecidableEq

namespace InstanceId

/-- `urn:gsma:imei:`. -/
def imeiUrnPrefix : List Char := "urn:gsma:imei:".toList

/-- `urn:uuid:`. -/
def uuidUrnPrefix : List Char := "urn:uuid:".toList

/-- The text of the instance-id: `urn:gsma:imei:<imeival>` without the optional
`sw-version` and `imei-version` parameters, or `urn:uuid:<uuid>`. -/
@[req "REQ-23003-13.8-002" "REQ-23003-13.8-003"]
def toChars : InstanceId → List Char
  | .imei v => imeiUrnPrefix ++ v.toChars
  | .uuid u => uuidUrnPrefix ++ u.toChars

def parse? (cs : List Char) : Option InstanceId :=
  match stripPrefix? imeiUrnPrefix cs with
  | some r => (Imeival.parse? r).map .imei
  | none =>
    match stripPrefix? uuidUrnPrefix cs with
    | some r => (Uuid.parse? r).map .uuid
    | none => none

theorem parse?_toChars (i : InstanceId) : parse? i.toChars = some i := by
  cases i with
  | imei v => simp [toChars, parse?, stripPrefix?_append, Imeival.parse?_toChars]
  | uuid u =>
    have : stripPrefix? imeiUrnPrefix (uuidUrnPrefix ++ u.toChars) = none := by
      simp [stripPrefix?, imeiUrnPrefix, uuidUrnPrefix]
    simp [toChars, parse?, this, stripPrefix?_append, Uuid.parse?_toChars]

/-- The instance-id used by a UE: the IMEI URN when an IMEI is available,
otherwise the UUID URN. -/
@[req "REQ-23003-13.8-001" "REQ-23003-13.8-004"]
def choose (imei : Option Imeival) (uuid : Uuid) : InstanceId :=
  match imei with
  | some v => .imei v
  | none => .uuid uuid

/-- Example: `urn:gsma:imei:90420156-025763-0`. -/
example : String.ofList (InstanceId.imei ⟨90420156, 25763, 0⟩).toChars =
    "urn:gsma:imei:90420156-025763-0" := by decide

/-- Example: `urn:uuid:f81d4fae-7dec-11d0-a765-00a0c91e6bf6`. -/
example : String.ofList (InstanceId.uuid ⟨0xf81d4fae, 0x7dec, 0x11d0, 0xa765, 0x00a0c91e6bf6⟩).toChars =
    "urn:uuid:f81d4fae-7dec-11d0-a765-00a0c91e6bf6" := by decide

/-- The optional parameters are not accepted: a text with `;svn=...` is rejected. -/
example : parse? "urn:gsma:imei:90420156-025763-0;svn=01".toList = none := by decide

end InstanceId

/-! ## Clauses 13.9 and 13.12: XCAP root URI and default WWSF URI -/

/-- The label `pub`. -/
def pubLabel : Label := "pub".toList

/-- The label `xcap`. -/
def xcapLabel : Label := "xcap".toList

/-- The label `wwsf`. -/
def wwsfLabel : Label := "wwsf".toList

/-- Are the last two labels `3gppnetwork.org` (case-insensitive)? -/
def endsIn3gpp (ls : Labels) : Bool :=
  ((ls.map Apn.lower).reverse.take 2) == [orgLabel, l3gppLabel]

/-- Home network labels of the service URI when the UE has an ISIM: the domain
name from the IMPI. If its last two labels are `3gppnetwork.org`, all labels
apart from the last two are kept and `pub.3gppnetwork.org` follows; otherwise
all labels of the domain are used. -/
@[req "REQ-23003-13.9.1.2-007" "REQ-23003-13.9.1.2-008" "REQ-23003-13.9.1.2-009"
  "REQ-23003-13.12.2-007" "REQ-23003-13.12.2-008" "REQ-23003-13.12.2-009"]
def serviceDomainOfImpi (impiDomain : Labels) : Labels :=
  if endsIn3gpp impiDomain then
    impiDomain.take (impiDomain.length - 2) ++ [pubLabel, l3gppLabel, orgLabel]
  else impiDomain

/-- Home network labels when the UE has a USIM and no ISIM:
`ims.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`, the MNC padded with a leading `0`
to three digits when it has two significant digits. -/
def usimOnlyDomain (p : PlmnId) : Labels :=
  [imsLabel, mncLabel p, mccLabel p, pubLabel, l3gppLabel, orgLabel]

/-- The domain name of the IMPI (the realm of the NAI). -/
def impiDomain (impi : Nai) : Labels := splitDots impi.realm

/-- Labels of a service host created by the UE: the first label, then the home
network (from the IMPI domain when there is an ISIM, from the IMSI otherwise). -/
@[req "REQ-23003-13.9.1.2-005" "REQ-23003-13.12.2-005"]
def serviceHostLabels (first : Label) (impi : Option Nai) (imsi : Imsi) : Labels :=
  first :: (match impi with
    | some n => serviceDomainOfImpi (impiDomain n)
    | none => usimOnlyDomain imsi.plmn)

/-- The home network domain that the UE derives: from the domain name of the IMPI when
there is an ISIM, from the IMSI otherwise. -/
@[req "REQ-23003-13.9.1.2-006" "REQ-23003-13.12.2-006"]
def homeNetworkLabels (impi : Option Nai) (imsi : Imsi) : Labels :=
  match impi with
  | some n => serviceDomainOfImpi (impiDomain n)
  | none => usimOnlyDomain imsi.plmn

/-- `http://` prefix. -/
def httpScheme : List Char := "http://".toList

/-- The HTTP URI of a service: a preconfigured or provisioned one when
available, else `http://<first label>.<home network>`. -/
def serviceUri (first : Label) (preconfigured : Option (List Char)) (impi : Option Nai)
    (imsi : Imsi) : List Char :=
  preconfigured.getD (httpScheme ++ text (serviceHostLabels first impi imsi))

/-- The XCAP Root URI `http://xcap.<domain>`. -/
def xcapRootUri (preconfigured : Option (List Char)) (impi : Option Nai) (imsi : Imsi) :
    List Char :=
  serviceUri xcapLabel preconfigured impi imsi

/-- The Default WWSF URI `http://wwsf.<domain>`. -/
def wwsfUri (preconfigured : Option (List Char)) (impi : Option Nai) (imsi : Imsi) :
    List Char :=
  serviceUri wwsfLabel preconfigured impi imsi

/-- A preconfigured or provisioned XCAP Root URI is used when available. -/
@[req "REQ-23003-13.9.1.2-002"]
theorem xcapRootUri_preconfigured (u : List Char) (impi : Option Nai) (imsi : Imsi) :
    xcapRootUri (some u) impi imsi = u := rfl

/-- A preconfigured or provisioned WWSF URI is used when available. -/
@[req "REQ-23003-13.12.2-002"]
theorem wwsfUri_preconfigured (u : List Char) (impi : Option Nai) (imsi : Imsi) :
    wwsfUri (some u) impi imsi = u := rfl

/-- Without a preconfigured or provisioned value, the UE creates the XCAP Root
URI `http://<host>`, the host starting with `xcap`. -/
@[req "REQ-23003-13.9.1.2-001" "REQ-23003-13.9.1.2-003"]
theorem xcapRootUri_created (impi : Option Nai) (imsi : Imsi) :
    xcapRootUri none impi imsi =
      "http://".toList ++ text (serviceHostLabels "xcap".toList impi imsi) := rfl

/-- Without a preconfigured or provisioned value, the UE creates the Default
WWSF URI `http://<host>`, the host starting with `wwsf`. -/
@[req "REQ-23003-13.12.2-001" "REQ-23003-13.12.2-003"]
theorem wwsfUri_created (impi : Option Nai) (imsi : Imsi) :
    wwsfUri none impi imsi =
      "http://".toList ++ text (serviceHostLabels "wwsf".toList impi imsi) := rfl

/-- A UE with a USIM and no ISIM uses the home network
`ims.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`, MNC and MCC taken from its IMSI. -/
@[req "REQ-23003-13.9.1.2-010" "REQ-23003-13.12.2-010"]
theorem homeNetworkLabels_usim_only (imsi : Imsi) :
    homeNetworkLabels none imsi =
      ["ims".toList, mncLabel imsi.plmn, mccLabel imsi.plmn, "pub".toList,
        "3gppnetwork".toList, "org".toList] := rfl

/-- A two-digit MNC gets a `0` on the left in the second label of that name. -/
@[req "REQ-23003-13.9.1.2-011" "REQ-23003-13.12.2-011"]
theorem usimOnlyDomain_two_digit_mnc (mcc : Mcc) (d1 d2 : Digit) :
    (usimOnlyDomain ⟨mcc, .two d1 d2⟩)[1]? =
      some ("mnc".toList ++ ['0', d1.toChar, d2.toChar]) := rfl

/-- The first label of the created XCAP root host is `xcap`. -/
@[req "REQ-23003-13.9.1.2-004"]
theorem xcap_first_label (impi : Option Nai) (imsi : Imsi) :
    (serviceHostLabels xcapLabel impi imsi).head? = some "xcap".toList := rfl

/-- The first label of the created WWSF host is `wwsf`. -/
@[req "REQ-23003-13.12.2-004"]
theorem wwsf_first_label (impi : Option Nai) (imsi : Imsi) :
    (serviceHostLabels wwsfLabel impi imsi).head? = some "wwsf".toList := rfl

/-- An IMPI derived from the IMSI leads to the same home network as the
USIM-only derivation. -/
theorem serviceDomain_of_derived_impi (p : PlmnId) :
    serviceDomainOfImpi (homeDomain p) = usimOnlyDomain p := by
  have e1 : Apn.lower l3gppLabel = l3gppLabel := by decide
  have e2 : Apn.lower orgLabel = orgLabel := by decide
  simp [serviceDomainOfImpi, endsIn3gpp, homeDomain, addImsLabel, mncMccDomain, tail3gpp,
    Apn.lower_mncLabel, Apn.lower_mccLabel, e1, e2, usimOnlyDomain, imsLabel]

theorem wellFormed_usimOnlyDomain (p : PlmnId) : wellFormed (usimOnlyDomain p) = true := by
  have h1 := Apn.isDnsLabel_mncLabel p
  have h2 := Apn.isDnsLabel_mccLabel p
  obtain ⟨h3, h4, h5⟩ := isDnsLabel_fixed
  have h6 : isDnsLabel pubLabel = true := by decide
  simp [wellFormed, usimOnlyDomain, h1, h2, h3, h4, h5, h6]

/-- Examples. ISIM with IMPI `user@operator.com`. -/
theorem example_xcap_isim_plain :
    String.ofList (xcapRootUri none (some ⟨"user".toList, "operator.com".toList⟩) exampleImsi) =
      "http://xcap.operator.com" := by decide

/-- ISIM with IMPI `234150999999999@ims.mnc015.mcc234.3gppnetwork.org`. The
specification text prints this example without the `http://` prefix. -/
theorem example_xcap_isim_3gpp :
    String.ofList (xcapRootUri none (some (privateIdOfImsi exampleImsi)) exampleImsi) =
      "http://xcap.ims.mnc015.mcc234.pub.3gppnetwork.org" := by decide

/-- USIM without ISIM, MCC 345 and MNC 12. -/
theorem example_xcap_usim_only :
    String.ofList (xcapRootUri none none ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, [0, 0, 0, 0, 0, 0, 1]⟩) =
      "http://xcap.ims.mnc012.mcc345.pub.3gppnetwork.org" := by decide

theorem example_wwsf_isim_plain :
    String.ofList (wwsfUri none (some ⟨"user".toList, "operator.com".toList⟩) exampleImsi) =
      "http://wwsf.operator.com" := by decide

theorem example_wwsf_isim_3gpp :
    String.ofList (wwsfUri none (some (privateIdOfImsi exampleImsi)) exampleImsi) =
      "http://wwsf.ims.mnc015.mcc234.pub.3gppnetwork.org" := by decide

theorem example_wwsf_usim_only :
    String.ofList (wwsfUri none none ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, [0, 0, 0, 0, 0, 0, 1]⟩) =
      "http://wwsf.ims.mnc012.mcc345.pub.3gppnetwork.org" := by decide

/-! ## Clause 13.10: Default Conference Factory URI for MMTel -/

/-- The label prefix `conf-factory`. -/
def confFactoryLabel : Label := "conf-factory".toList

/-- `sip:mmtel@conf-factory.<home network domain name>`, with the home network
domain name of clause 13.2. -/
@[req "REQ-23003-13.10-001" "REQ-23003-13.10-002"]
def confFactoryUri (isimDomain : Option Labels) (p : PlmnId) : SipUri :=
  ⟨"mmtel".toList, text (confFactoryLabel :: homeDomainFor isimDomain p)⟩

example : String.ofList (confFactoryUri (some ["operator".toList, "com".toList])
    exampleImsi.plmn).toChars = "sip:mmtel@conf-factory.operator.com" := by decide

example : String.ofList (confFactoryUri none exampleImsi.plmn).toChars =
    "sip:mmtel@conf-factory.ims.mnc015.mcc234.3gppnetwork.org" := by decide

theorem confFactoryUri_user (d : Option Labels) (p : PlmnId) :
    (confFactoryUri d p).user = "mmtel".toList := rfl

/-! ## Clause 13.13: IMEI based identity -/

/-- `sip:<imeival>@<home network domain name>`: the user part holds the IMEI
encoded as the `imeival` of RFC 7254, the domain part the home network domain
name of clause 13.2. -/
@[req "REQ-23003-13.13-001" "REQ-23003-13.13-002" "REQ-23003-13.13-003" "REQ-23003-13.13-004"]
def imeiIdentity (v : Imeival) (isimDomain : Option Labels) (p : PlmnId) : SipUri :=
  ⟨v.toChars, text (homeDomainFor isimDomain p)⟩

theorem imeiIdentity_roundtrip (v : Imeival) (d : Option Labels) (p : PlmnId) :
    SipUri.parse? (imeiIdentity v d p).toChars = some (imeiIdentity v d p) := by
  apply SipUri.parse?_toChars
  have h : '@' ∉ v.toChars := by
    have hd : ∀ d : Digit, d.toChar ≠ '@' := by decide
    intro hm
    simp only [Imeival.toChars, decFixed, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm | hm
    · exact not_at_digits _ hm
    · cases hm
    · exact not_at_digits _ hm
    · cases hm
    · exact hd _ hm.symm
  exact h

example : String.ofList (imeiIdentity ⟨90420156, 25763, 0⟩ (some ["operator".toList, "com".toList])
    exampleImsi.plmn).toChars = "sip:90420156-025763-0@operator.com" := by decide

example : String.ofList (imeiIdentity ⟨90420156, 25763, 0⟩ none exampleImsi.plmn).toChars =
    "sip:90420156-025763-0@ims.mnc015.mcc234.3gppnetwork.org" := by decide

/-! ## Executable checks -/

#guard String.ofList (privateIdOfImsi exampleImsi).toChars ==
  "234150999999999@ims.mnc015.mcc234.3gppnetwork.org"
#guard (PublicUserId.parse? "tel:+12015550123".toList).isSome
#guard (PublicUserId.parse? "sip:+12015550123@example.com;user=phone".toList) ==
  some (.sipPhone (.global ⟨"12015550123".toList.filterMap Digit.ofChar?, by decide⟩) "example.com".toList)
#guard (InstanceId.parse? "urn:uuid:f81d4fae-7dec-11d0-a765-00a0c91e6bf6".toList).isSome
#guard (InstanceId.parse? "urn:gsma:imei:90420156-025763-0".toList).isSome
#guard (WildcardedUserinfo.parse? "chatlist!.*!".toList).isSome
#guard (WildcardedUserinfo.parse? "chatlist1".toList).isNone

end FiveGLean.TS23003.Ims
