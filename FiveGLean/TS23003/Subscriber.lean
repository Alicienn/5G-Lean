/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn
import FiveGLean.TS23003.Numbering

/-!
# TS 23.003 clauses 2.1, 2.2A, 2.2B, 2.3 and 28.8: subscriber identities

* 2.1 and 2.3: the IMSI (decimal digits, at most 15, MCC / MNC / MSIN) and the
  temporary identities TMSI, P-TMSI, M-TMSI and LMSI.
* 2.2A: SUPI types IMSI, NSI, GLI and GCI.
* 2.2B: the SUCI (SUPI type, home network identifier, routing indicator,
  protection scheme identifier, home network public key identifier, scheme
  output for the null scheme, ECIES profile A and B and proprietary schemes),
  the derivation of the SUPI from a null-scheme SUCI, the anonymous SUCI and
  the example of the clause.
* 28.8: the GPSI as MSISDN or External Identifier.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Subscriber

open FiveGLean.Spec

/-! ## IMSI (clauses 2.1 and 2.3) -/

/-- The International Mobile Subscription Identity: MCC, MNC and MSIN, all
decimal digits (clause 2.3), at most 15 digits in total. The MSIN is the third
field of the IMSI. -/
@[req "REQ-23003-2.3-001" "REQ-23003-2.3-002"]
structure Imsi where
  mcc : Mcc
  mnc : Mnc
  msin : List Digit
  maxLen : 3 + mnc.length + msin.length ≤ 15
  deriving DecidableEq

namespace Imsi

/-- All digits of the IMSI. -/
def digits (i : Imsi) : List Digit := i.mcc.digits ++ i.mnc.digits ++ i.msin

/-- The IMSI as characters. -/
def toChars (i : Imsi) : List Char := digitsToChars i.digits

theorem digits_length (i : Imsi) : i.digits.length = 3 + i.mnc.length + i.msin.length := by
  cases i with
  | mk mcc mnc msin h => cases mnc <;> simp [digits, Mcc.digits, Mnc.digits, Mnc.length] <;> omega

/-- The IMSI has at most 15 digits. -/
@[req "REQ-23003-2.3-002"]
theorem digits_length_le (i : Imsi) : i.digits.length ≤ 15 := by
  rw [digits_length]; exact i.maxLen

/-- Reads an IMSI whose MNC length (2 or 3) is known from the MCC allocation. -/
def parse? (mncLen : Nat) (cs : List Char) : Option Imsi :=
  match parseDigits cs with
  | some (a :: b :: c :: rest) =>
    match mncLen, rest with
    | 2, x :: y :: m =>
      if h : 5 + m.length ≤ 15 then
        some ⟨⟨a, b, c⟩, .two x y, m, by simp [Mnc.length, Mnc.digits]; omega⟩
      else none
    | 3, x :: y :: z :: m =>
      if h : 6 + m.length ≤ 15 then
        some ⟨⟨a, b, c⟩, .three x y z, m, by simp [Mnc.length, Mnc.digits]; omega⟩
      else none
    | _, _ => none
  | _ => none

theorem parse?_toChars (i : Imsi) : parse? i.mnc.length i.toChars = some i := by
  obtain ⟨⟨a, b, c⟩, mnc, msin, h⟩ := i
  cases mnc with
  | two x y =>
    have h' : 5 + msin.length ≤ 15 := by simpa [Mnc.length, Mnc.digits] using h
    simp [parse?, toChars, digits, Mcc.digits, Mnc.digits, Mnc.length, parseDigits_digitsToChars,
      h']
  | three x y z =>
    have h' : 6 + msin.length ≤ 15 := by simpa [Mnc.length, Mnc.digits] using h
    simp [parse?, toChars, digits, Mcc.digits, Mnc.digits, Mnc.length, parseDigits_digitsToChars,
      h']

theorem toChars_of_parse? {n : Nat} {cs : List Char} {i : Imsi} (h : parse? n cs = some i) :
    i.toChars = cs := by
  unfold parse? at h
  split at h
  · rename_i ds a b c rest hp
    split at h
    · rename_i x y m
      split at h
      · cases h
        simp only [toChars, digits, Mcc.digits, Mnc.digits]
        rw [← digitsToChars_of_parseDigits hp]; rfl
      · cases h
    · rename_i x y z m
      split at h
      · cases h
        simp only [toChars, digits, Mcc.digits, Mnc.digits]
        rw [← digitsToChars_of_parseDigits hp]; rfl
      · cases h
    · cases h
  · cases h

/-- The home PLMN of the IMSI. -/
def plmn (i : Imsi) : PlmnId := ⟨i.mcc, i.mnc⟩

/-- The home PLMN is the digit prefix of the IMSI of length 3 + MNC length. -/
theorem plmn_prefix (i : Imsi) : i.plmn.digits <+: i.digits := by
  simp [plmn, PlmnId.digits, digits]

/-- The part of the IMSI analysed by a foreign PLMN for information transfer. -/
def analysedDigits (i : Imsi) : List Digit := i.digits.take (3 + i.mnc.length)

theorem analysedDigits_eq_plmn (i : Imsi) : i.analysedDigits = i.plmn.digits := by
  have : i.plmn.digits.length = 3 + i.mnc.length := by
    cases i with
    | mk mcc mnc msin h => cases mnc <;> simp [plmn, PlmnId.digits, Mcc.digits, Mnc.digits,
      Mnc.length]
  unfold analysedDigits
  rw [← this]
  exact (List.prefix_iff_eq_take.1 (plmn_prefix i)).symm

/-- Clause 2.3: IMSIs should be allocated so that a foreign PLMN has to analyse no
more than MCC + MNC for information transfer. `homes` pairs each allocated IMSI
with the destination of information about it: IMSIs with the same MCC and MNC
digits have the same destination. A recommendation, hence a predicate. -/
@[req "REQ-23003-2.3-004"]
def MccMncSuffices {H : Type} (homes : List (Imsi × H)) : Prop :=
  ∀ a ∈ homes, ∀ b ∈ homes, a.1.analysedDigits = b.1.analysedDigits → a.2 = b.2

/-- Two IMSIs with the same MCC and MNC and different MSIN differ only in the
MSIN, which the MNC assignee administers. -/
theorem eq_of_plmn_msin {a b : Imsi} (h1 : a.plmn = b.plmn) (h2 : a.msin = b.msin) : a = b := by
  obtain ⟨m, n, s, _⟩ := a
  obtain ⟨m', n', s', _⟩ := b
  simp only [plmn, PlmnId.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  simp only at h2
  subst h2
  rfl

end Imsi

/-- Clause 2.1: a unique IMSI is allocated to each mobile subscriber: the
allocation from subscribers to IMSIs is injective. -/
@[req "REQ-23003-2.1-001"]
def UniqueImsiAllocation {S : Type} (alloc : S → Imsi) : Prop := Function.Injective alloc

/-! ## Temporary identities (clause 2.1) -/

/-- The node that allocates a temporary identity. -/
inductive TmsiAllocator where
  | vlr
  | sgsn
  | mme
  deriving DecidableEq

/-- The three TMSIs an MS may hold, with the service they belong to. -/
inductive TmsiKind where
  | tmsi
  | ptmsi
  | mtmsi
  deriving DecidableEq

/-- Clause 2.1: the VLR, SGSN and MME may allocate TMSIs to visiting mobile
subscribers (subscriber identity confidentiality). -/
@[req "REQ-23003-2.1-002"]
def TmsiKind.allocator : TmsiKind → TmsiAllocator
  | .tmsi => .vlr
  | .ptmsi => .sgsn
  | .mtmsi => .mme

/-- Clause 2.1: an MS may be allocated three TMSIs, one through the MSC (TMSI),
one through the SGSN (P-TMSI) and one through the MME (M-TMSI, part of the
GUTI). Each is a 32-bit value. -/
@[req "REQ-23003-2.1-003"]
structure TemporaryIdentities where
  tmsi : Option (Fin (2 ^ 32))
  ptmsi : Option (Fin (2 ^ 32))
  mtmsi : Option (Fin (2 ^ 32))

/-- The three allocators are distinct, so the three TMSIs are independent. -/
theorem TmsiKind.allocator_injective : Function.Injective TmsiKind.allocator := by
  intro a b h; cases a <;> cases b <;> simp_all [TmsiKind.allocator]

/-- What the VLR sends to the HLR at location updating. -/
structure LocationUpdateToHlr where
  imsi : Imsi
  lmsi : Option (Fin (2 ^ 32))

/-- Clause 2.1: the LMSI may be allocated by the VLR at location updating and
is then sent to the HLR together with the IMSI. -/
@[req "REQ-23003-2.1-004"]
def locationUpdateToHlr (imsi : Imsi) (allocated : Option (Fin (2 ^ 32))) :
    LocationUpdateToHlr :=
  { imsi := imsi, lmsi := allocated }

/-! ## NAI-shaped identifiers -/

/-- An identifier of the form `username@realm` (NAI, RFC 7542 clause 2.2). The
username may be empty and contains no `@`; the realm is a domain name. -/
structure Nai where
  username : List Char
  realm : List Char
  valid : '@' ∉ username ∧ isDomainName realm = true

namespace Nai

instance : DecidableEq Nai := fun a b =>
  if h : a.username = b.username ∧ a.realm = b.realm then
    isTrue (by obtain ⟨u, r, _⟩ := a; obtain ⟨u', r', _⟩ := b; simp at h; obtain ⟨rfl, rfl⟩ := h; rfl)
  else isFalse (fun e => h (by subst e; exact ⟨rfl, rfl⟩))

/-- `username@realm`. -/
def toChars (n : Nai) : List Char := n.username ++ '@' :: n.realm

/-- Reads `username@realm`. -/
def parse? (cs : List Char) : Option Nai :=
  match cs.dropWhile (· != '@') with
  | '@' :: r =>
    if hv : '@' ∉ cs.takeWhile (· != '@') ∧ isDomainName r = true then
      some ⟨cs.takeWhile (· != '@'), r, hv⟩
    else none
  | _ => none

theorem takeWhile_noAt (u r : List Char) (hu : '@' ∉ u) :
    (u ++ '@' :: r).takeWhile (· != '@') = u ∧ (u ++ '@' :: r).dropWhile (· != '@') = '@' :: r := by
  induction u with
  | nil => simp
  | cons c u ih =>
    have hc : c ≠ '@' := fun h => hu (by simp [h])
    have hu' : '@' ∉ u := fun h => hu (List.mem_cons_of_mem _ h)
    obtain ⟨h1, h2⟩ := ih hu'
    simp [hc, h1, h2]

theorem parse?_toChars (n : Nai) : parse? n.toChars = some n := by
  obtain ⟨u, r, hv⟩ := n
  obtain ⟨h1, h2⟩ := takeWhile_noAt u r hv.1
  unfold parse? toChars
  simp only at *
  split
  · rename_i r' hr
    rw [h2] at hr
    simp at hr
    subst hr
    simp [h1, hv]
  · rename_i hne
    rw [h2] at hne
    simp at hne

theorem toChars_of_parse? {cs : List Char} {n : Nai} (h : parse? cs = some n) :
    n.toChars = cs := by
  unfold parse? at h
  split at h
  · rename_i r hr
    split at h
    · cases h
      simp only [toChars]
      have := List.takeWhile_append_dropWhile (p := (· != '@')) (l := cs)
      rw [hr] at this
      exact this
    · cases h
  · cases h

end Nai

/-! ## SUPI (clause 2.2A) -/

/-- The SUPI type. Values 0 to 3 are assigned, 4 to 7 are spare for future use
(clause 2.2B). -/
@[req "REQ-23003-2.2A-001"]
inductive SupiType where
  | imsi
  | nsi
  | gli
  | gci
  | spare (v : Fin 8) (isSpare : 4 ≤ v.val)
  deriving DecidableEq

namespace SupiType

/-- The 3-bit code of a SUPI type (clause 2.2B). -/
def code : SupiType → Fin 8
  | imsi => 0
  | nsi => 1
  | gli => 2
  | gci => 3
  | spare v _ => v

/-- Decodes a SUPI type. -/
def ofCode (v : Fin 8) : SupiType :=
  if _h0 : v.val = 0 then imsi
  else if _h1 : v.val = 1 then nsi
  else if _h2 : v.val = 2 then gli
  else if _h3 : v.val = 3 then gci
  else spare v (by omega)

theorem ofCode_code (t : SupiType) : ofCode t.code = t := by
  cases t with
  | spare v h =>
    show ofCode v = spare v h
    unfold ofCode
    simp only [show ¬ v.val = 0 by omega, show ¬ v.val = 1 by omega,
      show ¬ v.val = 2 by omega, show ¬ v.val = 3 by omega, dite_false]
  | _ => rfl

theorem code_injective : Function.Injective code := by
  intro a b h
  rw [← ofCode_code a, ← ofCode_code b, h]

end SupiType

/-- The SUPI: a SUPI type and a value that depends on the type: an IMSI, or a
Network Specific Identifier, Global Line Identifier or Global Cable Identifier
in NAI form. -/
@[req "REQ-23003-2.2A-001"]
inductive Supi where
  | imsi (i : Imsi)
  | nsi (n : Nai)
  | gli (n : Nai)
  | gci (n : Nai)
  deriving DecidableEq

namespace Supi

/-- The SUPI type of a SUPI. -/
def type : Supi → SupiType
  | imsi _ => .imsi
  | nsi _ => .nsi
  | gli _ => .gli
  | gci _ => .gci

/-- The realm of a SUPI in NAI form. -/
def realm? : Supi → Option (List Char)
  | imsi _ => none
  | nsi n => some n.realm
  | gli n => some n.realm
  | gci n => some n.realm

end Supi

/-! ## SUCI (clause 2.2B) -/

/-- Home Network Identifier: MCC and MNC for an IMSI, otherwise a domain name
(clause 2 of RFC 7542). -/
inductive HomeNetworkId where
  | plmn (p : PlmnId)
  | domain (d : List Char) (valid : isDomainName d = true)

namespace HomeNetworkId

instance : DecidableEq HomeNetworkId := fun a b =>
  match a, b with
  | plmn p, plmn q => if h : p = q then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | domain d _, domain e _ =>
    if h : d = e then isTrue (by subst h; rfl) else isFalse (by intro e'; cases e'; exact h rfl)
  | plmn _, domain _ _ => isFalse (by intro e; cases e)
  | domain _ _, plmn _ => isFalse (by intro e; cases e)

/-- The domain name of a domain-valued home network identifier. -/
def domain? : HomeNetworkId → Option (List Char)
  | plmn _ => none
  | domain d _ => some d

end HomeNetworkId

/-- A list of `n` hexadecimal digits. -/
abbrev HexN (n : Nat) := { l : List HexDigit // l.length = n }

/-- The scheme output (clause 2.2B, figures 2.2B-2 to 2.2B-5). -/
inductive SchemeOutput where
  /-- Null scheme, SUPI type IMSI: the MSIN. -/
  | nullMsin (msin : List Digit)
  /-- Null scheme, other SUPI types: the username of the NAI. -/
  | nullUsername (username : List Char)
  /-- ECIES profile A: ephemeral public key (64 hexadecimal digits), ciphertext
  (variable), MAC tag (16 hexadecimal digits). -/
  | profileA (key : HexN 64) (cipher : List HexDigit) (mac : HexN 16)
  /-- ECIES profile B: key of 66 hexadecimal digits. -/
  | profileB (key : HexN 66) (cipher : List HexDigit) (mac : HexN 16)
  /-- Home network proprietary scheme: variable length hexadecimal digits. -/
  | proprietary (out : List HexDigit)
  deriving DecidableEq

/-- The routing indicator: 1 to 4 decimal digits, every digit meaningful. -/
abbrev RoutingIndicator := DigitString 1 4

/-- Clause 2.2B: if no routing indicator is configured, the field is the single
digit `0`. -/
def defaultRi : RoutingIndicator := ⟨[0], by decide⟩

/-- The routing indicator sent for an optional configured value. -/
@[req "REQ-23003-2.2B-003"]
def riOfConfig (cfg : Option RoutingIndicator) : RoutingIndicator := cfg.getD defaultRi

theorem riOfConfig_none : riOfConfig none = defaultRi := rfl

/-- Clause 2.2B: every digit of the routing indicator is meaningful, `012` is
not `12`. A routing indicator is its digit list, so equality compares digits. -/
theorem ri_leading_zero_meaningful :
    (⟨[0, 1, 2], by decide⟩ : RoutingIndicator) ≠ ⟨[1, 2], by decide⟩ := by decide

/-- Clause 2.2B: every decimal digit present in the routing indicator is meaningful. Two
strings that read as the same routing indicator are the same string, so reading drops no
digit, leading zeros included. -/
@[req "REQ-23003-2.2B-002"]
theorem ri_every_digit_meaningful {cs ds : List Char} {ri : RoutingIndicator}
    (hc : DigitString.parse? 1 4 cs = some ri) (hd : DigitString.parse? 1 4 ds = some ri) :
    cs = ds :=
  (DigitString.toChars_of_parse? hc).symm.trans (DigitString.toChars_of_parse? hd)

theorem ri_digits_injective (a b : RoutingIndicator) (h : a.toChars = b.toChars) : a = b := by
  have := DigitString.parse?_toChars a
  rw [h, DigitString.parse?_toChars] at this
  exact (Option.some.inj this).symm

/-- The Suci structure of figure 2.2B-1. -/
structure Suci where
  supiType : SupiType
  hni : HomeNetworkId
  ri : RoutingIndicator
  /-- Protection Scheme Identifier, `0..15`; 0 is the null scheme. -/
  scheme : Fin 16
  /-- Home Network Public Key Identifier, `0..255`. -/
  keyId : Fin 256
  output : SchemeOutput
  deriving DecidableEq

namespace Suci

/-- The SUPI type and home network identifier agree: an IMSI has a PLMN, the
other types have a domain name. -/
def hniOk (st : SupiType) (h : HomeNetworkId) : Bool :=
  match st, h with
  | .imsi, .plmn _ => true
  | .nsi, .domain _ _ => true
  | .gli, .domain _ _ => true
  | .gci, .domain _ _ => true
  | .spare _ _, _ => true
  | _, _ => false

/-- Clause 2.2B item 4: the null scheme is used if the SUPI type is GLI or GCI. -/
@[req "REQ-23003-2.2B-004"]
def schemeOk (st : SupiType) (sch : Fin 16) : Bool :=
  match st with
  | .gli => decide (sch.val = 0)
  | .gci => decide (sch.val = 0)
  | _ => true

/-- Clause 2.2B item 5: the key identifier is 0 if and only if the null scheme
is used. -/
@[req "REQ-23003-2.2B-005"]
def keyOk (sch : Fin 16) (key : Fin 256) : Bool := decide (sch.val = 0 ↔ key.val = 0)

/-- The scheme output has the shape of the protection scheme: the null scheme
gives the MSIN (IMSI) or the username, scheme 1 is profile A, scheme 2 profile B,
the other values proprietary or HPLMN-specified schemes. -/
def outputOk (st : SupiType) (sch : Fin 16) (o : SchemeOutput) : Bool :=
  match sch.val, o with
  | 0, .nullMsin _ => decide (st = .imsi)
  | 0, .nullUsername _ => !decide (st = .imsi)
  | 1, .profileA _ _ _ => true
  | 2, .profileB _ _ _ => true
  | _ + 3, .proprietary _ => true
  | _, _ => false

/-- A well-formed SUCI. -/
def isValid (s : Suci) : Bool :=
  hniOk s.supiType s.hni && schemeOk s.supiType s.scheme && keyOk s.scheme s.keyId &&
    outputOk s.supiType s.scheme s.output

/-- Validity as a proposition. -/
def Valid (s : Suci) : Prop := s.isValid = true

instance (s : Suci) : Decidable s.Valid := inferInstanceAs (Decidable (s.isValid = true))

/-- Clause 2.2B item 4: GLI and GCI SUCIs use the null protection scheme. -/
@[req "REQ-23003-2.2B-004"]
theorem scheme_null_of_gli_gci {s : Suci} (h : s.Valid) (ht : s.supiType = .gli ∨ s.supiType = .gci) :
    s.scheme.val = 0 := by
  unfold Valid isValid at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, h2⟩, _⟩, _⟩ := h
  rcases ht with ht | ht <;> rw [ht] at h2 <;> simpa [schemeOk] using h2

/-- Clause 2.2B item 5: key identifier 0 if and only if the null scheme. -/
@[req "REQ-23003-2.2B-005"]
theorem keyId_zero_iff {s : Suci} (h : s.Valid) : s.keyId.val = 0 ↔ s.scheme.val = 0 := by
  unfold Valid isValid at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, _⟩, h3⟩, _⟩ := h
  unfold keyOk at h3
  exact (of_decide_eq_true h3).symm

/-- The null scheme: scheme identifier 0, key identifier 0. -/
def nullScheme : Fin 16 × Fin 256 := (0, 0)

/-- The null-scheme SUCI of a SUPI: the SUPI is carried in clear in the scheme
output (MSIN for an IMSI, username for the NAI types). -/
def ofSupi (ri : RoutingIndicator) : Supi → Suci
  | .imsi i => ⟨.imsi, .plmn i.plmn, ri, 0, 0, .nullMsin i.msin⟩
  | .nsi n => ⟨.nsi, .domain n.realm n.valid.2, ri, 0, 0, .nullUsername n.username⟩
  | .gli n => ⟨.gli, .domain n.realm n.valid.2, ri, 0, 0, .nullUsername n.username⟩
  | .gci n => ⟨.gci, .domain n.realm n.valid.2, ri, 0, 0, .nullUsername n.username⟩

/-- The SUPI of a null-scheme SUCI, if there is one (NOTE 2 of clause 2.2B:
the NFs can derive SUPI from SUCI when the null scheme is used). -/
def toSupi? (s : Suci) : Option Supi :=
  if s.scheme.val = 0 then
    match s.supiType, s.hni, s.output with
    | .imsi, .plmn p, .nullMsin m =>
      if h : 3 + p.mnc.length + m.length ≤ 15 then some (.imsi ⟨p.mcc, p.mnc, m, h⟩) else none
    | .nsi, .domain d hd, .nullUsername u =>
      if h : '@' ∉ u then some (.nsi ⟨u, d, ⟨h, hd⟩⟩) else none
    | .gli, .domain d hd, .nullUsername u =>
      if h : '@' ∉ u then some (.gli ⟨u, d, ⟨h, hd⟩⟩) else none
    | .gci, .domain d hd, .nullUsername u =>
      if h : '@' ∉ u then some (.gci ⟨u, d, ⟨h, hd⟩⟩) else none
    | _, _, _ => none
  else none

theorem ofSupi_valid (ri : RoutingIndicator) (s : Supi) : (ofSupi ri s).Valid := by
  cases s <;> rfl

/-- A SUCI built from a SUPI with the null scheme gives the SUPI back. -/
theorem toSupi?_ofSupi (ri : RoutingIndicator) (s : Supi) : toSupi? (ofSupi ri s) = some s := by
  cases s with
  | imsi i =>
    obtain ⟨m, n, s, h⟩ := i
    simp [ofSupi, toSupi?, Imsi.plmn, h]
  | nsi n => obtain ⟨u, r, hu, hr⟩ := n; simp [ofSupi, toSupi?, hu]
  | gli n => obtain ⟨u, r, hu, hr⟩ := n; simp [ofSupi, toSupi?, hu]
  | gci n => obtain ⟨u, r, hu, hr⟩ := n; simp [ofSupi, toSupi?, hu]

/-- Null-scheme SUCI <-> SUPI derivation: a valid SUCI that yields a SUPI is the
null-scheme SUCI of that SUPI (with the same routing indicator). -/
theorem ofSupi_toSupi? {x : Suci} (hv : x.Valid) {s : Supi} (h : toSupi? x = some s) :
    ofSupi x.ri s = x := by
  have hk := keyId_zero_iff hv
  obtain ⟨st, hni, ri, sch, key, out⟩ := x
  simp only at hk
  unfold toSupi? at h
  by_cases h0 : sch.val = 0
  · have hk0 : key.val = 0 := hk.2 h0
    have hsch : sch = 0 := Fin.ext h0
    have hkey : key = 0 := Fin.ext hk0
    subst hsch hkey
    simp only [h0, ite_true] at h
    cases st <;> cases hni <;> cases out <;> simp at h <;> (obtain ⟨_, rfl⟩ := h; rfl)
  · simp only [h0, ite_false] at h; cases h

/-- Clause 2.2B item 2 and clause 2.2B first paragraph: for a GLI or a GCI (and
for the NSI) the domain name of the home network identifier is the realm of
the SUPI; for an IMSI it is the PLMN of the IMSI. -/
@[req "REQ-23003-2.2B-001"]
theorem hni_realm (ri : RoutingIndicator) (s : Supi) :
    (ofSupi ri s).hni.domain? = s.realm? := by
  cases s <;> rfl

@[req "REQ-23003-2.2B-001"]
theorem hni_gli_gci_realm (ri : RoutingIndicator) (n : Nai) :
    (ofSupi ri (.gli n)).hni.domain? = some n.realm ∧
    (ofSupi ri (.gci n)).hni.domain? = some n.realm := ⟨rfl, rfl⟩

theorem supiType_ofSupi (ri : RoutingIndicator) (s : Supi) : (ofSupi ri s).supiType = s.type := by
  cases s <;> rfl

/-- The null-scheme SUCI of a GLI or a GCI uses the null scheme. -/
theorem ofSupi_gli_scheme (ri : RoutingIndicator) (n : Nai) :
    (ofSupi ri (.gli n)).scheme = 0 ∧ (ofSupi ri (.gci n)).scheme = 0 := ⟨rfl, rfl⟩

/-- The key identifier is 0 for the null scheme. -/
theorem ofSupi_keyId (ri : RoutingIndicator) (s : Supi) :
    (ofSupi ri s).keyId = 0 ∧ (ofSupi ri s).scheme = 0 := by
  cases s <;> exact ⟨rfl, rfl⟩

/-! ### Anonymous SUCI -/

/-- An anonymous SUCI: SUPI type NSI, null protection scheme, and a username
that is the string `anonymous` or empty. -/
def IsAnonymous (x : Suci) : Prop :=
  x.supiType = .nsi ∧ x.scheme = 0 ∧
    ∃ u, x.output = .nullUsername u ∧ (u = "anonymous".toList ∨ u = [])

/-- Builds an anonymous SUCI for a home network realm. -/
def anonymous (ri : RoutingIndicator) (realm : List Char) (hr : isDomainName realm = true)
    (useEmpty : Bool) : Suci :=
  ⟨.nsi, .domain realm hr, ri, 0, 0,
    .nullUsername (if useEmpty then [] else "anonymous".toList)⟩

theorem anonymous_isAnonymous (ri : RoutingIndicator) (realm : List Char)
    (hr : isDomainName realm = true) (b : Bool) : (anonymous ri realm hr b).IsAnonymous := by
  refine ⟨rfl, rfl, _, rfl, ?_⟩
  cases b <;> simp

theorem anonymous_valid (ri : RoutingIndicator) (realm : List Char)
    (hr : isDomainName realm = true) (b : Bool) : (anonymous ri realm hr b).Valid := by
  cases b <;> rfl

/-- NOTE 2: an NF derives an anonymous SUPI (NAI whose username is `anonymous`
or omitted) from an anonymous SUCI. -/
theorem anonymous_toSupi (ri : RoutingIndicator) (realm : List Char)
    (hr : isDomainName realm = true) (b : Bool) :
    ∃ n : Nai, toSupi? (anonymous ri realm hr b) = some (.nsi n) ∧ n.realm = realm ∧
      (n.username = "anonymous".toList ∨ n.username = []) := by
  have hu : '@' ∉ "anonymous".toList := by decide
  cases b
  · exact ⟨⟨"anonymous".toList, realm, hu, hr⟩, by simp [toSupi?, anonymous], rfl, Or.inl rfl⟩
  · exact ⟨⟨[], realm, by simp, hr⟩, by simp [toSupi?, anonymous], rfl, Or.inr rfl⟩

/-- NOTE 2: the AMF derives the SUPI used for AUSF discovery from the SUCI when
the routing indicator is zero and the protection scheme is null. -/
def amfCanDerive (x : Suci) : Prop := x.ri = defaultRi ∧ x.scheme = 0

end Suci

/-! ### Scheme output text codec -/

namespace SchemeOutput

/-- Splits hexadecimal digits into key (`k` digits), ciphertext and a 16 digit
MAC tag. -/
def splitKCM (k : Nat) (ds : List HexDigit) :
    Option (List HexDigit × List HexDigit × List HexDigit) :=
  if k + 16 ≤ ds.length then
    some (ds.take k, (ds.drop k).take (ds.length - k - 16), ds.drop (ds.length - 16))
  else none

theorem splitKCM_append (k : Nat) (key cipher mac : List HexDigit) (hk : key.length = k)
    (hm : mac.length = 16) : splitKCM k (key ++ cipher ++ mac) = some (key, cipher, mac) := by
  have hl : (key ++ cipher ++ mac).length = k + cipher.length + 16 := by simp [hk, hm]; omega
  unfold splitKCM
  simp only [show k + 16 ≤ (key ++ cipher ++ mac).length by omega, ite_true]
  have e1 : (key ++ cipher ++ mac).take k = key := by
    rw [List.append_assoc, List.take_left' hk]
  have e2 : ((key ++ cipher ++ mac).drop k).take ((key ++ cipher ++ mac).length - k - 16) = cipher := by
    rw [hl, show k + cipher.length + 16 - k - 16 = cipher.length by omega, List.append_assoc,
      List.drop_left' hk, List.take_left' rfl]
  have e3 : (key ++ cipher ++ mac).drop ((key ++ cipher ++ mac).length - 16) = mac := by
    rw [hl, show k + cipher.length + 16 - 16 = (key ++ cipher).length by simp [hk]]
    exact List.drop_left' rfl
  rw [e1, e2, e3]

theorem splitKCM_lengths {k : Nat} {ds a b c : List HexDigit}
    (h : splitKCM k ds = some (a, b, c)) : a.length = k ∧ c.length = 16 := by
  unfold splitKCM at h
  split at h
  · cases h
    simp
    omega
  · cases h

/-- Prints the scheme output. -/
def toChars : SchemeOutput → List Char
  | .nullMsin m => digitsToChars m
  | .nullUsername u => u
  | .profileA k c m => hexToChars (k.1 ++ c ++ m.1)
  | .profileB k c m => hexToChars (k.1 ++ c ++ m.1)
  | .proprietary o => hexToChars o

/-- Reads the scheme output for a SUPI type and protection scheme. -/
def parse? (st : SupiType) (sch : Fin 16) (cs : List Char) : Option SchemeOutput :=
  match sch.val with
  | 0 => if st = .imsi then (parseDigits cs).map .nullMsin else some (.nullUsername cs)
  | 1 => do
    let ds ← parseHex cs
    let (a, b, c) ← splitKCM 64 ds
    if h : a.length = 64 ∧ c.length = 16 then pure (.profileA ⟨a, h.1⟩ b ⟨c, h.2⟩) else none
  | 2 => do
    let ds ← parseHex cs
    let (a, b, c) ← splitKCM 66 ds
    if h : a.length = 66 ∧ c.length = 16 then pure (.profileB ⟨a, h.1⟩ b ⟨c, h.2⟩) else none
  | _ => (parseHex cs).map .proprietary

/-- The printer and parser are inverse on the outputs that fit the SUPI type and
the protection scheme. -/
theorem parse?_toChars (st : SupiType) (sch : Fin 16) (o : SchemeOutput)
    (h : Suci.outputOk st sch o = true) : parse? st sch o.toChars = some o := by
  unfold Suci.outputOk at h
  cases o with
  | nullMsin m =>
    have hh : sch.val = 0 ∧ st = .imsi := by
      rcases hn : sch.val with _ | _ | _ | n <;> simp [hn] at h <;> exact ⟨by omega, h⟩
    simp [parse?, hh.1, hh.2, toChars, parseDigits_digitsToChars]
  | nullUsername u =>
    have hh : sch.val = 0 ∧ st ≠ .imsi := by
      rcases hn : sch.val with _ | _ | _ | n <;> simp [hn] at h <;> exact ⟨by omega, h⟩
    simp [parse?, hh.1, hh.2, toChars]
  | profileA k c m =>
    have hh : sch.val = 1 := by
      rcases hn : sch.val with _ | _ | _ | n <;> simp [hn] at h <;> omega
    have e := splitKCM_append 64 k.1 c m.1 k.2 m.2
    rw [List.append_assoc] at e
    simp [parse?, hh, toChars, parseHex_hexToChars, e, k.2, m.2]
  | profileB k c m =>
    have hh : sch.val = 2 := by
      rcases hn : sch.val with _ | _ | _ | n <;> simp [hn] at h <;> omega
    have e := splitKCM_append 66 k.1 c m.1 k.2 m.2
    rw [List.append_assoc] at e
    simp [parse?, hh, toChars, parseHex_hexToChars, e, k.2, m.2]
  | proprietary o =>
    have hh : ∃ n, sch.val = n + 3 := by
      rcases hn : sch.val with _ | _ | _ | n <;> simp [hn] at h <;> exact ⟨n, rfl⟩
    obtain ⟨n, hn⟩ := hh
    simp [parse?, hn, toChars, parseHex_hexToChars]

end SchemeOutput

/-! ## GPSI (clause 28.8) -/

/-- The External Identifier has the form `username@realm` (RFC 4282): a Local
Identifier and a Domain Identifier (clause 19.7.2). -/
abbrev ExternalId := Nai

/-- The GPSI type: in this release an MSISDN or an External Identifier. -/
@[req "REQ-23003-28.8-001"]
inductive GpsiType where
  | msisdn
  | externalId
  deriving DecidableEq

/-- The GPSI: a type and a value that depends on the type. -/
@[req "REQ-23003-28.8-001"]
inductive Gpsi where
  | msisdn (m : Numbering.Msisdn)
  | externalId (e : ExternalId)
  deriving DecidableEq

/-- The type of a GPSI. -/
def Gpsi.type : Gpsi → GpsiType
  | .msisdn _ => .msisdn
  | .externalId _ => .externalId

/-! ## Examples and tests -/

/-- Clause 2.2B example: IMSI 234150999999999, MCC 234, MNC 15, MSIN 0999999999. -/
def exampleImsi : Imsi where
  mcc := ⟨2, 3, 4⟩
  mnc := .two 1 5
  msin := [0, 9, 9, 9, 9, 9, 9, 9, 9, 9]
  maxLen := by decide

example : String.ofList exampleImsi.toChars = "234150999999999" := by decide

example : Imsi.parse? 2 "234150999999999".toList = some exampleImsi := by decide

example : exampleImsi.digits.length = 15 := by decide

/-- Routing indicator 678. -/
def exampleRi : RoutingIndicator := ⟨[6, 7, 8], by decide⟩

/-- The null-scheme SUCI of the example: `0, 234, 15, 678, 0, 0, 0999999999`. -/
def exampleSuciNull : Suci := Suci.ofSupi exampleRi (.imsi exampleImsi)

example : exampleSuciNull.supiType.code = 0 ∧ exampleSuciNull.scheme = 0 ∧
    exampleSuciNull.keyId = 0 := ⟨rfl, rfl, rfl⟩

example : exampleSuciNull.hni = .plmn ⟨⟨2, 3, 4⟩, .two 1 5⟩ := rfl

example : exampleSuciNull.ri = exampleRi := rfl

example : exampleSuciNull.output = .nullMsin [0, 9, 9, 9, 9, 9, 9, 9, 9, 9] := rfl

example : String.ofList exampleSuciNull.output.toChars = "0999999999" := by decide

example : exampleSuciNull.Valid := Suci.ofSupi_valid _ _

example : Suci.toSupi? exampleSuciNull = some (.imsi exampleImsi) := Suci.toSupi?_ofSupi _ _

/-- The Profile A SUCI of the example: `0, 234, 15, 678, 1, 27, <key>, <cipher>,
<MAC>`, with placeholder key, ciphertext and MAC values. -/
def exampleSuciA : Suci where
  supiType := .imsi
  hni := .plmn ⟨⟨2, 3, 4⟩, .two 1 5⟩
  ri := exampleRi
  scheme := 1
  keyId := 27
  output := .profileA ⟨List.replicate 64 0, by simp⟩ (List.replicate 10 1) ⟨List.replicate 16 2, by simp⟩

example : exampleSuciA.Valid := by decide

example : exampleSuciA.output.toChars.length = 64 + 10 + 16 := by decide

example : Suci.toSupi? exampleSuciA = none := by decide

/-- A GLI SUCI must use the null scheme: Profile A for a GLI is not valid. -/
def exampleGliProfileA : Suci where
  supiType := .gli
  hni := .domain "example.org".toList (by decide)
  ri := exampleRi
  scheme := 1
  keyId := 27
  output := exampleSuciA.output

example : ¬ exampleGliProfileA.Valid := by decide

example : (Gpsi.msisdn Numbering.example44).type = .msisdn := rfl

#guard exampleImsi.toChars.length == 15
#guard (Suci.toSupi? exampleSuciNull).isSome

end FiveGLean.TS23003.Subscriber
