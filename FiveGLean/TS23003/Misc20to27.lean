/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn
import FiveGLean.TS23003.FqdnCodec

/-!
# TS 23.003 clauses 20 to 24, 26 and 27: ICS, DSMIPv6, ANDSF, OAM, ProSe, MCS, V2X

* Clause 20: IMS Centralized Services (ICS): home network domain name derived
  from the IMSI, Private User Identity (NAI), Public User Identity (SIP URI),
  Conference Factory URI.
* Clause 21: DSMIPv6: HA-APN (Network Identifier and Operator Identifier), the
  octet encoding of an APN, Reserved Service Labels.
* Clause 22: ANDSF Server Name (ANDSF-SN).
* Clause 23: OAM System Realm/Domain, the EUTRAN OAM sub-domain, the relay
  node OAM FQDN, the MvPnC FQDNs (CA/RA, SeGW, EM).
* Clause 24: ProSe identifiers: Application ID (PLMN and SNPN forms, wild
  cards, country and global scope), Application Code (184 bits, PLMN ID part
  with scope, N and E bits), Prefix and Suffix, Restricted Code and its
  derivatives, EPC ProSe User ID, Discovery UE ID, UE ID, Relay UE ID, User
  Info ID, Relay Service Code, Discovery Group ID, Service ID, ProSe Function
  address.
* Clause 26: Mission Critical Services confidentiality domain name.
* Clause 27: V2X Control Function FQDN.

Every textual format has a printer `text`/`toChars`, a parser `parse?` and the
round trip theorems; every fixed-width bit string has `toBits`/`ofBits?`.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Misc20to27

open FiveGLean.Spec FiveGLean.TS23003 FiveGLean.TS23003.Fqdn

/-! ## A generic FQDN shape: `<pre>.mnc<MNC>.mcc<MCC>.<post>` -/

/-- The shape of an FQDN of the form `pre1. ... .preN.mnc<MNC>.mcc<MCC>.post1. ... .postM`
used by clauses 20 to 27. The MNC is always coded with three digits (a two
digit MNC gets a `0` inserted at the left side). -/
structure Shape where
  pre : List String
  post : List String
  deriving Repr

namespace Shape

/-- The text before the MNC label: every `pre` label followed by a dot. -/
def preText (s : Shape) : List Char := dotAfter (s.pre.map String.toList)

/-- The text after the MCC label: every `post` label preceded by a dot. -/
def postText (s : Shape) : List Char := dotBefore (s.post.map String.toList)

/-- The FQDN of a PLMN under this shape. -/
def text (s : Shape) (p : PlmnId) : List Char := s.preText ++ p.labels ++ s.postText

/-- Reads an FQDN of this shape. The flag tells whether the MNC has two digits
(it cannot be recovered from the three digit coding, clause 2.2 NOTE 1). -/
def parse? (s : Shape) (isTwo : Bool) (cs : List Char) : Option PlmnId := do
  let r ← stripPrefix? s.preText cs
  parseTail? s.postText isTwo r

/-- The labels of the FQDN, left to right. -/
def labels (s : Shape) (p : PlmnId) : List (List Char) := plmnLabels s.pre s.post p

theorem text_eq_printTail (s : Shape) (p : PlmnId) :
    s.text p = s.preText ++ printTail s.postText p := by
  simp [text, printTail]

/-- Round trip: reading the printed FQDN gives back the PLMN. -/
theorem parse?_text (s : Shape) (p : PlmnId) :
    s.parse? (decide (p.mnc.length = 2)) (s.text p) = some p := by
  rw [text_eq_printTail]
  simp [parse?, stripPrefix?_append, parseTail?_printTail]

/-- Converse: whatever is read is the canonical print of what was read. -/
theorem text_of_parse? {s : Shape} {t : Bool} {cs : List Char} {p : PlmnId}
    (h : s.parse? t cs = some p) : s.text p = cs := by
  unfold parse? at h
  cases h1 : stripPrefix? s.preText cs with
  | none => simp [h1] at h
  | some r =>
    simp only [h1] at h
    rw [text_eq_printTail, printTail_of_parseTail? h]
    exact eq_of_stripPrefix? h1

/-- The text of a shape is injective for PLMNs whose MNCs have the same length. -/
theorem text_injective (s : Shape) {p q : PlmnId} (hl : p.mnc.length = q.mnc.length)
    (h : s.text p = s.text q) : p = q := by
  have hp := parse?_text s p
  rw [h, hl] at hp
  have hq := parse?_text s q
  exact Option.some.inj (hp.symm.trans hq)

/-- Number of labels of the FQDN. -/
theorem labels_length (s : Shape) (p : PlmnId) :
    (s.labels p).length = s.pre.length + 2 + s.post.length := by
  simp [labels, plmnLabels]
  omega

/-- The FQDN is the dotted join of its labels. -/
theorem joinDots_labels (s : Shape) (p : PlmnId) : joinDots (s.labels p) = s.text p := by
  simp [labels, text, preText, postText, joinDots_plmnLabels]

/-- Well-formedness of a shape: every fixed label is an RFC 1035 / RFC 1123
label and the whole name stays within 255 octets. -/
def WellFormed (s : Shape) : Prop :=
  (s.pre ++ s.post).all (fun l => isDnsLabel l.toList) = true ∧
    s.preText.length + s.postText.length ≤ 242

instance (s : Shape) : Decidable s.WellFormed := inferInstanceAs (Decidable (_ ∧ _))

/-- Every label of a well-formed shape is a DNS label. -/
theorem labels_dns (s : Shape) (hs : s.WellFormed) (p : PlmnId) :
    ∀ l ∈ s.labels p, isDnsLabel l = true := by
  intro l hl
  simp only [labels, plmnLabels, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hl
  have hall := hs.1
  simp only [List.all_append, Bool.and_eq_true, List.all_eq_true] at hall
  rcases hl with (⟨x, hx, rfl⟩ | rfl | rfl) | ⟨x, hx, rfl⟩
  · exact hall.1 x hx
  · exact mncLabel_isDnsLabel p
  · exact mccLabel_isDnsLabel p
  · exact hall.2 x hx

/-- For a well-formed shape the FQDN of every PLMN is a valid domain name:
labels of letters, digits and hyphens that begin and end with a letter or a
digit, at most 255 octets. -/
theorem isFqdn (s : Shape) (hs : s.WellFormed) (p : PlmnId) : IsFqdn (s.text p) := by
  refine ⟨s.labels p, ?_, joinDots_labels s p, labels_dns s hs p, ?_⟩
  · simp [labels, plmnLabels]
  · have hl := Fqdn.labels_length p
    have := hs.2
    simp only [text, List.length_append]
    omega

end Shape

/-! ## IMSI and the derivation of a home network domain (clauses 20.3.2, 23.2, 24.5) -/

/-- An IMSI as used by the derivations of this part: PLMN (MCC and MNC) and
MSIN. The total length is checked by `Imsi.Valid`. -/
structure Imsi where
  plmn : PlmnId
  msin : List Digit
  deriving DecidableEq, Repr

namespace Imsi

/-- The digits of the IMSI. -/
def digits (i : Imsi) : List Digit := i.plmn.digits ++ i.msin

/-- At most 15 digits and a non-empty MSIN. -/
def Valid (i : Imsi) : Prop := i.digits.length ≤ 15 ∧ 1 ≤ i.msin.length

end Imsi

/-- Step 1 of the derivations: take the first 5 or 6 digits, depending on
whether a 2 or 3 digit MNC is used (the length comes from the USIM,
TS 31.102), and separate them into MCC and MNC. -/
def splitImsi (mncLen : Nat) (ds : List Digit) : Option Imsi :=
  if mncLen = 2 then
    match ds with
    | a :: b :: c :: d :: e :: rest => some ⟨⟨⟨a, b, c⟩, .two d e⟩, rest⟩
    | _ => none
  else if mncLen = 3 then
    match ds with
    | a :: b :: c :: d :: e :: f :: rest => some ⟨⟨⟨a, b, c⟩, .three d e f⟩, rest⟩
    | _ => none
  else none

theorem splitImsi_digits (i : Imsi) : splitImsi i.plmn.mnc.length i.digits = some i := by
  obtain ⟨⟨⟨a, b, c⟩, mnc⟩, msin⟩ := i
  cases mnc <;> simp [splitImsi, Imsi.digits, PlmnId.digits, Mcc.digits, Mnc.digits, Mnc.length]

/-- Steps 1 to 3 of the derivation of an FQDN from an IMSI: split the IMSI,
build `mnc<MNC>.mcc<MCC>` with the three digit MNC and add the fixed labels. -/
def deriveFromImsi (s : Shape) (mncLen : Nat) (ds : List Digit) : Option (List Char) :=
  (splitImsi mncLen ds).map fun i => s.text i.plmn

theorem deriveFromImsi_eq (s : Shape) (i : Imsi) :
    deriveFromImsi s i.plmn.mnc.length i.digits = some (s.text i.plmn) := by
  simp [deriveFromImsi, splitImsi_digits]

/-- Helper: IMSI digits as characters. -/
def imsiChars (i : Imsi) : List Char := digitsToChars i.digits

theorem digitsToChars_ne_at (ds : List Digit) : ∀ c ∈ digitsToChars ds, c ≠ '@' := by
  intro c hc
  simp only [digitsToChars, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  have : ∀ d : Digit, d.toChar ≠ '@' := by decide
  exact this d

/-! ## Clause 20: IMS Centralized Services -/

namespace Ics

/-- `ics.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def homeDomainShape : Shape := ⟨["ics"], ["3gppnetwork", "org"]⟩

/-- The home network domain name of the MSC Server enhanced for ICS. -/
def homeDomain (p : PlmnId) : List Char := homeDomainShape.text p

/-- Clause 20.3.2: the three steps applied to an IMSI. -/
theorem homeDomain_of_imsi (i : Imsi) :
    deriveFromImsi homeDomainShape i.plmn.mnc.length i.digits = some (homeDomain i.plmn) :=
  deriveFromImsi_eq _ i

/-- The three steps written out: MCC and MNC of the IMSI (a two digit MNC gets a zero),
the domain `mnc<MNC>.mcc<MCC>.3gppnetwork.org`, then the label `ics.` at the beginning. -/
@[req "REQ-23003-20.3.2-004" "REQ-23003-20.3.2-005" "REQ-23003-20.3.2-006"
  "REQ-23003-20.3.2-007"]
theorem homeDomain_steps (i : Imsi) :
    deriveFromImsi homeDomainShape i.plmn.mnc.length i.digits = some ("ics.mnc".toList ++
      i.plmn.mnc.toChars3 ++ ".mcc".toList ++ i.plmn.mcc.toChars ++
      ".3gppnetwork.org".toList) := by
  rw [deriveFromImsi_eq]
  simp [homeDomainShape, Shape.text, Shape.preText, Shape.postText, dotAfter, dotBefore,
    PlmnId.labels]

/-- The home network domain name is an Internet domain name with labels of
letters, digits and hyphens, beginning and ending with a letter or a digit. -/
@[req "REQ-23003-20.3.2-001"]
theorem homeDomain_isFqdn (p : PlmnId) : IsFqdn (homeDomain p) :=
  Shape.isFqdn homeDomainShape (by decide) p

/-- The home network domain name is made of labels of letters, digits and hyphens,
each beginning and ending with a letter or a digit. -/
@[req "REQ-23003-20.3.2-002" "REQ-23003-20.3.2-003"]
theorem homeDomain_labels (p : PlmnId) :
    joinDots (homeDomainShape.labels p) = homeDomain p ∧
      ∀ l ∈ homeDomainShape.labels p, (∀ c ∈ l, c.isAlphanum = true ∨ c = '-') ∧
        ∃ a z, l.head? = some a ∧ l.getLast? = some z ∧
          a.isAlphanum = true ∧ z.isAlphanum = true :=
  by
  refine ⟨Shape.joinDots_labels homeDomainShape p, fun l hl => ?_⟩
  have h := Shape.labels_dns homeDomainShape (by decide) p l hl
  unfold isDnsLabel at h
  split at h
  · rename_i a z ha hz
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h
    exact ⟨h.1.1.2, a, z, ha, hz, h.1.2, h.2⟩
  · simp at h

/-- Reads the home network domain name. -/
def parseHomeDomain? (isTwo : Bool) (cs : List Char) : Option PlmnId :=
  homeDomainShape.parse? isTwo cs

theorem parseHomeDomain?_homeDomain (p : PlmnId) :
    parseHomeDomain? (decide (p.mnc.length = 2)) (homeDomain p) = some p :=
  Shape.parse?_text _ p

/-- The home network domain name has five labels. -/
theorem homeDomain_labelCount (p : PlmnId) : (homeDomainShape.labels p).length = 5 := by
  rw [Shape.labels_length]; rfl

/-- Example of clause 20.3.2: IMSI 234150999999999 (MCC 234, MNC 15). -/
example : (parseDigits "234150999999999".toList).bind (deriveFromImsi homeDomainShape 2) =
    some "ics.mnc015.mcc234.3gppnetwork.org".toList := by decide

/-- Private User Identity: `<IMSI>@ics.mnc<MNC>.mcc<MCC>.3gppnetwork.org` (an NAI,
RFC 4282 clause 2.1). -/
@[req "REQ-23003-20.3.3-001" "REQ-23003-20.3.3-002" "REQ-23003-20.3.3-003"
  "REQ-23003-20.3.3-004"]
def privateId (i : Imsi) : List Char := imsiChars i ++ '@' :: homeDomain i.plmn

/-- Reads a Private User Identity. -/
def parsePrivateId? (isTwo : Bool) (cs : List Char) : Option Imsi := do
  let (u, d) ← breakAt '@' cs
  let ds ← parseDigits u
  let p ← parseHomeDomain? isTwo d
  if ds.take p.digits.length = p.digits then some ⟨p, ds.drop p.digits.length⟩ else none

theorem parsePrivateId?_privateId (i : Imsi) :
    parsePrivateId? (decide (i.plmn.mnc.length = 2)) (privateId i) = some i := by
  obtain ⟨p, msin⟩ := i
  simp only [parsePrivateId?, privateId, imsiChars]
  rw [breakAt_append _ _ _ (digitsToChars_ne_at _)]
  simp [parseDigits_digitsToChars, parseHomeDomain?_homeDomain, Imsi.digits]

/-- The Private User Identity determines the IMSI. -/
theorem privateId_injective {i j : Imsi} (hl : i.plmn.mnc.length = j.plmn.mnc.length)
    (h : privateId i = privateId j) : i = j := by
  have h1 := parsePrivateId?_privateId i
  rw [h, hl] at h1
  have h2 := parsePrivateId?_privateId j
  exact Option.some.inj (h1.symm.trans h2)

/-- Public User Identity: `sip:` followed by the Private User Identity. -/
@[req "REQ-23003-20.3.4-001" "REQ-23003-20.3.4-002" "REQ-23003-20.3.4-003"]
def publicId (i : Imsi) : List Char := "sip:".toList ++ privateId i

def parsePublicId? (isTwo : Bool) (cs : List Char) : Option Imsi := do
  let r ← stripPrefix? "sip:".toList cs
  parsePrivateId? isTwo r

theorem parsePublicId?_publicId (i : Imsi) :
    parsePublicId? (decide (i.plmn.mnc.length = 2)) (publicId i) = some i := by
  unfold parsePublicId? publicId
  rw [stripPrefix?_append]
  exact parsePrivateId?_privateId i

/-- The Conference Factory URI host: `conf-factory.` prefixed to the home network domain. -/
def confFactoryShape : Shape := ⟨["conf-factory", "ics"], ["3gppnetwork", "org"]⟩

theorem confFactoryShape_text (p : PlmnId) :
    confFactoryShape.text p = "conf-factory.".toList ++ homeDomain p := by
  simp [confFactoryShape, homeDomain, homeDomainShape, Shape.text, Shape.preText,
    Shape.postText, dotAfter, dotBefore]

/-- The Conference Factory URI `sip:[user@]conf-factory.ics.mnc<MNC>.mcc<MCC>.3gppnetwork.org`;
the user portion is optional and implementation specific (a parameter). -/
@[req "REQ-23003-20.3.5-001"]
def confFactoryUri (user : Option (List Char)) (p : PlmnId) : List Char :=
  "sip:".toList ++ (match user with | some u => u ++ ['@'] | none => []) ++ "conf-factory.".toList
    ++ homeDomain p

/-- Reads a Conference Factory URI without user portion. -/
def parseConfFactoryUri? (isTwo : Bool) (cs : List Char) : Option PlmnId := do
  let r ← stripPrefix? "sip:conf-factory.".toList cs
  parseHomeDomain? isTwo r

theorem parseConfFactoryUri?_none (p : PlmnId) :
    parseConfFactoryUri? (decide (p.mnc.length = 2)) (confFactoryUri none p) = some p := by
  have : confFactoryUri none p = "sip:conf-factory.".toList ++ homeDomain p := by
    simp [confFactoryUri]
  rw [this]
  unfold parseConfFactoryUri?
  rw [stripPrefix?_append]
  exact parseHomeDomain?_homeDomain p

/-- Example of clause 20.3.3: the Private User Identity of IMSI 234150999999999. -/
example : String.ofList (privateId ⟨⟨⟨2, 3, 4⟩, .two 1 5⟩, [0, 9, 9, 9, 9, 9, 9, 9, 9, 9]⟩) =
    "234150999999999@ics.mnc015.mcc234.3gppnetwork.org" := by decide

/-- Example of clause 20.3.4. -/
example : String.ofList (publicId ⟨⟨⟨2, 3, 4⟩, .two 1 5⟩, [0, 9, 9, 9, 9, 9, 9, 9, 9, 9]⟩) =
    "sip:234150999999999@ics.mnc015.mcc234.3gppnetwork.org" := by decide

/-- Example of clause 20.3.5. -/
example : String.ofList (confFactoryUri none ⟨⟨2, 3, 4⟩, .two 1 5⟩) =
    "sip:conf-factory.ics.mnc015.mcc234.3gppnetwork.org" := by decide

/-- Clause 20.2: an ICS capable UE reuses the identities of clause 13 (IMS
identities derived from the USIM). The identities used by the MSC Server
enhanced for ICS (20.3.1) must be different from them. Abstractly, with
`ueIds` the set of clause 13 identities and `mscIds` the ones of the MSC
Server. -/
@[req "REQ-23003-20.2-001"]
def UeReusesClause13 {α : Type} (ueIds clause13Ids : List α) : Prop :=
  ∀ x ∈ ueIds, x ∈ clause13Ids

/-- Clause 20.3.1: the MSC Server enhanced for ICS uses a Private User Identity and
a Temporary Public User Identity different from those of clause 13. -/
@[req "REQ-23003-20.3.1-001"]
def MscIdsDifferFromClause13 {α : Type} (mscPrivate mscTemporaryPublic clause13Private
    clause13TempPublic : α) : Prop :=
  mscPrivate ≠ clause13Private ∧ mscTemporaryPublic ≠ clause13TempPublic

end Ics

/-! ## Common facts about the PLMN labels -/

/-- The coding of the PLMN in every FQDN of this part: the MCC has three digits and the MNC is
coded with three digits, a two digit MNC getting a `0` at the left side. -/
def ThreeDigitCoding (p : PlmnId) : Prop :=
  p.mcc.toChars.length = 3 ∧ p.mnc.toChars3.length = 3 ∧
    (∀ a b, p.mnc = .two a b → p.mnc.padded = [0, a, b]) ∧
    (∀ a b c, p.mnc = .three a b c → p.mnc.padded = [a, b, c])

theorem threeDigitCoding (p : PlmnId) : ThreeDigitCoding p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨a, b, c⟩, _⟩ := p
    simp [Mcc.toChars, Mcc.digits, digitsToChars_length]
  · simp [Mnc.toChars3, digitsToChars_length, Mnc.length_padded]
  · intro a b h; rw [h]; rfl
  · intro a b c h; rw [h]; rfl

/-- The pair of labels `mnc<MNC>`, `mcc<MCC>` identifies the PLMN, two and three digit MNCs
included, provided the MNCs of one MCC do not overlap (clause 2.2). -/
theorem plmn_eq_of_labels {p q : PlmnId} (hn : p.mcc = q.mcc → ¬ Mnc.Overlaps p.mnc q.mnc)
    (h1 : mncLabel p = mncLabel q) (h2 : mccLabel p = mccLabel q) : p = q := by
  simp only [mncLabel, mccLabel] at h1 h2
  have hmnc := Mnc.widen_eq_of_toChars3_eq (List.append_cancel_left h1)
  have hmcc : p.mcc.digits = q.mcc.digits :=
    digitsToChars_injective (List.append_cancel_left h2)
  refine PlmnId.eq_of_widen_eq hn ?_
  obtain ⟨⟨a, b, c⟩, m⟩ := p
  obtain ⟨⟨a', b', c'⟩, n⟩ := q
  simp only [Mcc.digits, List.cons.injEq, and_true] at hmcc
  obtain ⟨rfl, rfl, rfl⟩ := hmcc
  simp [PlmnId.widen, hmnc]

namespace Shape

theorem labels_mnc (s : Shape) (p : PlmnId) :
    (s.labels p)[s.pre.length]? = some (mncLabel p) := by
  simp [labels, plmnLabels]

theorem labels_mcc (s : Shape) (p : PlmnId) :
    (s.labels p)[s.pre.length + 1]? = some (mccLabel p) := by
  simp [labels, plmnLabels]

/-- The two labels after the fixed prefix together identify the PLMN. -/
theorem identifies_plmn (s : Shape) {p q : PlmnId}
    (hn : p.mcc = q.mcc → ¬ Mnc.Overlaps p.mnc q.mnc)
    (h1 : (s.labels p)[s.pre.length]? = (s.labels q)[s.pre.length]?)
    (h2 : (s.labels p)[s.pre.length + 1]? = (s.labels q)[s.pre.length + 1]?) : p = q := by
  rw [labels_mnc, labels_mnc] at h1
  rw [labels_mcc, labels_mcc] at h2
  exact plmn_eq_of_labels hn (Option.some.inj h1) (Option.some.inj h2)

/-- No label of a shape contains a dot when its fixed labels do not. -/
theorem labels_dotfree (s : Shape) (hs : ∀ l ∈ s.pre ++ s.post, ∀ c ∈ l.toList, c ≠ '.')
    (p : PlmnId) : ∀ l ∈ s.labels p, ∀ c ∈ l, c ≠ '.' := by
  intro l hl c hc
  simp only [labels, plmnLabels, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hl
  rcases hl with (⟨x, hx, rfl⟩ | rfl | rfl) | ⟨x, hx, rfl⟩
  · exact hs x (by simp [hx]) c hc
  · simp only [mncLabel, List.mem_append] at hc
    rcases hc with hc | hc
    · revert c; decide
    · exact digitsToChars_ne_dot _ c hc
  · simp only [mccLabel, List.mem_append] at hc
    rcases hc with hc | hc
    · revert c; decide
    · exact digitsToChars_ne_dot _ c hc
  · exact hs x (by simp [hx]) c hc

end Shape

/-! ## Clause 21: Dual Stack Mobile IPv6 -/

namespace Dsmip

/-- Octet encoding of a name (clause 21.2.1): each label is a one octet length field followed
by that number of octets coded as 8 bit ASCII; there is no terminating zero length byte. -/
def encodeLabels (ls : List (List Char)) : List Nat :=
  ls.flatMap fun l => l.length :: l.map Char.toNat

/-- Decodes a sequence of octets into labels (fuel is the number of octets). -/
def decodeLabels? : Nat → List Nat → Option (List (List Char))
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => some []
  | f + 1, n :: bs =>
    if n ≤ bs.length then
      (decodeLabels? f (bs.drop n)).map fun r => (bs.take n).map Char.ofNat :: r
    else none

theorem decodeLabels?_encodeLabels (ls : List (List Char)) :
    ∀ f, ls.length ≤ f → decodeLabels? f (encodeLabels ls) = some ls := by
  induction ls with
  | nil => intro f _; cases f <;> rfl
  | cons l ls ih =>
    intro f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have he : encodeLabels (l :: ls) = l.length :: (l.map Char.toNat ++ encodeLabels ls) := by
      simp [encodeLabels]
    have hlen : (l.map Char.toNat).length = l.length := by simp
    rw [he]
    simp only [decodeLabels?]
    rw [ite_eq_left (by simp)]
    rw [List.drop_left' hlen, List.take_left' hlen, ih f' (by simp at hf; omega)]
    simp [Function.comp_def]

theorem length_le_encodeLabels (ls : List (List Char)) : ls.length ≤ (encodeLabels ls).length := by
  induction ls with
  | nil => simp
  | cons l ls ih => simp [encodeLabels] at ih ⊢; omega

/-- Decodes an APN given as octets. -/
def decodeApn? (bs : List Nat) : Option (List (List Char)) := decodeLabels? bs.length bs

theorem decodeApn?_encodeLabels (ls : List (List Char)) :
    decodeApn? (encodeLabels ls) = some ls :=
  decodeLabels?_encodeLabels ls _ (length_le_encodeLabels ls)

theorem joinDots_length_succ (l : List Char) (ls : List (List Char)) :
    (joinDots (l :: ls)).length + 1 = (encodeLabels (l :: ls)).length := by
  induction ls generalizing l with
  | nil => simp [joinDots, encodeLabels]
  | cons y ys ih =>
    have h : joinDots (l :: y :: ys) = l ++ '.' :: joinDots (y :: ys) := rfl
    have := ih y
    simp only [h, encodeLabels, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_map] at this ⊢
    omega

/-- The default HA-APN Operator Identifier `ha-apn.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
def oiShape : Shape := ⟨["ha-apn"], ["pub", "3gppnetwork", "org"]⟩

/-- The last three labels of the Operator Identifier are `pub.3gppnetwork.org`. -/
@[req "REQ-23003-21.2.3-001"]
theorem oi_lastThreeLabels (p : PlmnId) :
    (oiShape.labels p).drop 3 = ["pub".toList, "3gppnetwork".toList, "org".toList] := rfl

/-- The second and third labels identify the PLMN. -/
@[req "REQ-23003-21.2.3-002"]
theorem oi_identifiesPlmn {p q : PlmnId} (hn : p.mcc = q.mcc → ¬ Mnc.Overlaps p.mnc q.mnc)
    (h1 : (oiShape.labels p)[1]? = (oiShape.labels q)[1]?)
    (h2 : (oiShape.labels p)[2]? = (oiShape.labels q)[2]?) : p = q :=
  Shape.identifies_plmn oiShape hn h1 h2

/-- The first label is `ha-apn`, which distinguishes the name as a HA-APN. -/
theorem oi_firstLabel (p : PlmnId) : (oiShape.labels p)[0]? = some "ha-apn".toList := rfl

/-- The Operator Identifier has six labels. -/
theorem oi_sixLabels (p : PlmnId) : (oiShape.labels p).length = 6 := by
  rw [Shape.labels_length]; rfl

/-- Coding of MNC and MCC in the Operator Identifier. -/
theorem oi_coding (p : PlmnId) : ThreeDigitCoding p := threeDigitCoding p

/-- The default HA-APN OI derived from the IMSI components (clause 2.2). -/
def defaultOi (i : Imsi) : List Char := oiShape.text i.plmn

/-- `ha-apn.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`, with MNC and MCC coded on 3 digits. -/
@[req "REQ-23003-21.2.3-003" "REQ-23003-21.2.3-004" "REQ-23003-21.2.3-005"]
theorem defaultOi_digits (i : Imsi) :
    defaultOi i = "ha-apn.mnc".toList ++ i.plmn.mnc.toChars3 ++ ".mcc".toList ++
        i.plmn.mcc.toChars ++ ".pub.3gppnetwork.org".toList ∧
      i.plmn.mnc.toChars3.length = 3 ∧ i.plmn.mcc.toChars.length = 3 := by
  refine ⟨?_, ?_, rfl⟩
  · simp [defaultOi, oiShape, Shape.text, Shape.preText, Shape.postText, dotAfter, dotBefore,
      PlmnId.labels]
  · cases i.plmn.mnc <;> rfl

/-- A two digit MNC gets one `0` on the left in the HA-APN Operator Identifier. -/
@[req "REQ-23003-21.2.3-006"]
theorem defaultOi_zero (mcc : Mcc) (d1 d2 : Digit) (msin : List Digit) :
    defaultOi ⟨⟨mcc, .two d1 d2⟩, msin⟩ = "ha-apn.mnc".toList ++ ['0', d1.toChar, d2.toChar] ++
      ".mcc".toList ++ mcc.toChars ++ ".pub.3gppnetwork.org".toList :=
  (defaultOi_digits ⟨⟨mcc, .two d1 d2⟩, msin⟩).1

/-- Example of clause 21.2.3: MCC 345 and MNC 12. -/
example : String.ofList (oiShape.text ⟨⟨3, 4, 5⟩, .two 1 2⟩) =
    "ha-apn.mnc012.mcc345.pub.3gppnetwork.org" := by decide

/-- A HA-APN: Network Identifier labels followed by the Operator Identifier. -/
structure HaApn where
  ni : List (List Char)
  oi : PlmnId

namespace HaApn

/-- All labels of the HA-APN. -/
def labels (a : HaApn) : List (List Char) := a.ni ++ oiShape.labels a.oi

/-- Text form: labels separated by dots. -/
def text (a : HaApn) : List Char := joinDots a.labels

/-- Octet form. -/
def octets (a : HaApn) : List Nat := encodeLabels a.labels

/-- Reads the text form: the last six labels are the Operator Identifier. -/
def parse? (isTwo : Bool) (cs : List Char) : Option HaApn :=
  let ls := splitDots cs
  if 7 ≤ ls.length then
    (oiShape.parse? isTwo (joinDots (ls.drop (ls.length - 6)))).map fun p =>
      ⟨ls.take (ls.length - 6), p⟩
  else none

/-- A well-formed HA-APN: non-empty Network Identifier of dot-free labels of letters, digits
and hyphens beginning and ending with a letter or a digit, at most 100 octets once encoded. -/
@[req "REQ-23003-21.2.1-001"]
def WellFormed (a : HaApn) : Prop :=
  a.ni ≠ [] ∧ (∀ l ∈ a.ni, isDnsLabel l = true ∧ ∀ c ∈ l, c ≠ '.') ∧ a.octets.length ≤ 100

/-- The labels of the Network Identifier of a well-formed HA-APN hold letters, digits
and hyphens only, and begin and end with a letter or a digit. -/
@[req "REQ-23003-21.2.1-002" "REQ-23003-21.2.1-003"]
theorem ni_labels {a : HaApn} (h : WellFormed a) :
    ∀ l ∈ a.ni, (∀ c ∈ l, c.isAlphanum = true ∨ c = '-') ∧
      ∃ x z, l.head? = some x ∧ l.getLast? = some z ∧
        x.isAlphanum = true ∧ z.isAlphanum = true := by
  intro l hl
  have h' := (h.2.1 l hl).1
  unfold isDnsLabel at h'
  split at h'
  · rename_i x z hx hz
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h'
    exact ⟨h'.1.1.2, x, z, hx, hz, h'.1.2, h'.2⟩
  · simp at h'

theorem oiShape_dotfree : ∀ l ∈ oiShape.pre ++ oiShape.post, ∀ c ∈ l.toList, c ≠ '.' := by
  decide

theorem labels_length (a : HaApn) : a.labels.length = a.ni.length + 6 := by
  simp [labels, oi_sixLabels]

theorem parse?_text (a : HaApn) (hne : a.ni ≠ []) (hd : ∀ l ∈ a.ni, ∀ c ∈ l, c ≠ '.') :
    parse? (decide (a.oi.mnc.length = 2)) a.text = some a := by
  obtain ⟨ni, oi⟩ := a
  have hsplit : splitDots (joinDots (ni ++ oiShape.labels oi)) = ni ++ oiShape.labels oi := by
    apply splitDots_joinDots
    · intro h; exact hne (List.append_eq_nil_iff.mp h).1
    · intro l hl
      rcases List.mem_append.mp hl with h | h
      · exact hd l h
      · exact Shape.labels_dotfree oiShape oiShape_dotfree oi l h
  have h6 := oi_sixLabels oi
  have hn : 1 ≤ ni.length := List.length_pos_iff.mpr hne
  simp only [text, labels, parse?, hsplit, List.length_append, h6]
  rw [ite_eq_left (by omega)]
  have e1 : ni.length + 6 - 6 = ni.length := by omega
  rw [e1, List.drop_left' rfl, List.take_left' rfl, Shape.joinDots_labels, Shape.parse?_text]
  rfl

/-- The text form of a well-formed HA-APN is an Internet domain name. -/
theorem isFqdn (a : HaApn) (h : a.WellFormed) : IsFqdn a.text := by
  obtain ⟨hne, hl, hlen⟩ := h
  obtain ⟨l0, rest, hni⟩ := List.exists_cons_of_ne_nil hne
  have hlabels : a.labels = l0 :: (rest ++ oiShape.labels a.oi) := by
    simp [labels, hni]
  refine ⟨a.labels, by simp [labels, Shape.labels, plmnLabels], rfl, ?_, ?_⟩
  · intro l hl'
    rcases List.mem_append.mp hl' with h | h
    · exact (hl l h).1
    · exact Shape.labels_dns oiShape (by decide) a.oi l h
  · have h1 := joinDots_length_succ l0 (rest ++ oiShape.labels a.oi)
    have h2 : (encodeLabels a.labels).length ≤ 100 := hlen
    rw [hlabels] at h2
    simp only [text]
    rw [hlabels]
    omega

end HaApn

/-- Does `pat` occur as a contiguous block in `l`? -/
def isInfixB (pat l : List Char) : Bool :=
  (List.range (l.length + 1)).any fun i => pat.isPrefixOf (l.drop i)

/-- Clause 21.2.2: besides clause 9.1.1, the HA-APN Network Identifier shall not contain
`ha-apn.` or `w-apn.` and shall not end in `.3gppnetwork.org` (domain names are compared
without case). -/
@[req "REQ-23003-21.2.2-001"]
def NiAllowed (ni : List (List Char)) : Prop :=
  isInfixB "ha-apn.".toList ((joinDots ni).map Char.toLower) = false ∧
  isInfixB "w-apn.".toList ((joinDots ni).map Char.toLower) = false ∧
  ".3gppnetwork.org".toList.isSuffixOf ((joinDots ni).map Char.toLower) = false

/-- An Operator Identifier is never an allowed Network Identifier: it ends in
`.3gppnetwork.org`. -/
theorem oi_not_niAllowed (p : PlmnId) : ¬ NiAllowed (oiShape.labels p) := by
  intro h
  have h3 := h.2.2
  rw [Shape.joinDots_labels] at h3
  have : ".3gppnetwork.org".toList.isSuffixOf (oiShape.text p) = true := by
    rw [List.isSuffixOf_iff_suffix]
    have hp : oiShape.postText = ".pub".toList ++ ".3gppnetwork.org".toList := by decide
    exact ⟨oiShape.preText ++ p.labels ++ ".pub".toList, by
      simp only [Shape.text, hp, List.append_assoc]⟩
  rw [List.isSuffixOf_iff_suffix] at this
  have hl := this.map Char.toLower
  have hf : ".3gppnetwork.org".toList.map Char.toLower = ".3gppnetwork.org".toList := by decide
  rw [hf, ← List.isSuffixOf_iff_suffix] at hl
  rw [hl] at h3
  cases h3

/-- A reserved service label table: label and the service it stands for. -/
abbrev ReservedLabels := List (List Char × String)

/-- Labels as they are compared: the case of HA-APN labels is not significant (clause 21.2.1). -/
def foldCase (ni : List (List Char)) : List (List Char) := ni.map (List.map Char.toLower)

/-- Clause 21.2.2: a Network Identifier of three or more labels starting with a Reserved
Service Label, or a Reserved Service Label alone, indicates a HA by the nature of the
requested service. -/
@[req "REQ-23003-21.2.2-005"]
def IndicatesHaByService (reserved : ReservedLabels) (ni : List (List Char)) : Prop :=
  (3 ≤ ni.length ∧ ∃ r ∈ reserved, (foldCase ni).head? = some (r.1.map Char.toLower)) ∨
  (∃ r ∈ reserved, foldCase ni = [r.1.map Char.toLower])

/-- How a HA-APN Network Identifier gives access to a service associated with a HA
(clause 21.2.2): either it corresponds to the FQDN of a HA which interprets it locally as a
request for a specific service, or it indicates the HA by a Reserved Service Label. -/
@[req "REQ-23003-21.2.2-002" "REQ-23003-21.2.2-003" "REQ-23003-21.2.2-004"]
inductive ServiceAccess (haFqdns : List (List (List Char))) (reserved : ReservedLabels) :
    List (List Char) → Prop where
  | byHaFqdn (ni) (h : foldCase ni ∈ haFqdns.map foldCase) : ServiceAccess haFqdns reserved ni
  | byReservedLabel (ni) (h : IndicatesHaByService reserved ni) : ServiceAccess haFqdns reserved ni

/-- Reserved Service Labels and the services they stand for are agreed between operators
who have roaming agreements: the tables of two operators with a roaming agreement give the
same answer for every label, both the labels reserved and the services they stand for. -/
@[req "REQ-23003-21.2.2-006"]
def ReservedLabelsAgreed {Op : Type} (roaming : Op → Op → Prop) (table : Op → ReservedLabels) :
    Prop :=
  ∀ a b, roaming a b → ∀ label : List Char, (table a).lookup label = (table b).lookup label

/-- Clause 21.2.1: other stage 3 specifications may define another encoding of the HA-APN
(W-APN) which takes precedence over the octet encoding of this clause. -/
@[req "REQ-23003-21.2.1-004"]
def encoding (override : Option (HaApn → List Nat)) (a : HaApn) : List Nat :=
  match override with
  | some f => f a
  | none => a.octets

theorem encoding_override (f : HaApn → List Nat) (a : HaApn) : encoding (some f) a = f a := rfl

theorem encoding_default (a : HaApn) : encoding none a = a.octets := rfl

/-- The octet form decodes back to the labels. -/
theorem HaApn.decode_octets (a : HaApn) : decodeApn? a.octets = some a.labels :=
  decodeApn?_encodeLabels a.labels

end Dsmip

/-! ## Clause 22: ANDSF -/

namespace Andsf

/-- `andsf.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
def shape : Shape := ⟨["andsf"], ["pub", "3gppnetwork", "org"]⟩

/-- Which ANDSF is contacted: the visited one (from the Visited PLMN Identity, clause 12.1)
or the home one (from the IMSI, clause 2.2). -/
inductive Target where
  | visited (vplmn : PlmnId)
  | home (imsi : Imsi)

/-- The PLMN the ANDSF-SN is derived from. -/
@[req "REQ-23003-22.2.2-004" "REQ-23003-22.2.2-005"]
def Target.plmn : Target → PlmnId
  | .visited v => v
  | .home i => i.plmn

/-- The ANDSF Server Name. -/
def serverName (t : Target) : List Char := shape.text t.plmn

/-- `andsf.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`, with MNC and MCC coded on 3 digits. -/
@[req "REQ-23003-22.2.2-006" "REQ-23003-22.2.2-007" "REQ-23003-22.2.2-008"]
theorem serverName_digits (t : Target) :
    serverName t = "andsf.mnc".toList ++ t.plmn.mnc.toChars3 ++ ".mcc".toList ++
        t.plmn.mcc.toChars ++ ".pub.3gppnetwork.org".toList ∧
      t.plmn.mnc.toChars3.length = 3 ∧ t.plmn.mcc.toChars.length = 3 := by
  refine ⟨?_, ?_, rfl⟩
  · simp [serverName, shape, Shape.text, Shape.preText, Shape.postText, dotAfter, dotBefore,
      PlmnId.labels]
  · cases t.plmn.mnc <;> rfl

/-- A two digit MNC gets one `0` on the left in the ANDSF-SN. -/
@[req "REQ-23003-22.2.2-009"]
theorem serverName_zero (mcc : Mcc) (d1 d2 : Digit) :
    serverName (.visited ⟨mcc, .two d1 d2⟩) =
      "andsf.mnc".toList ++ ['0', d1.toChar, d2.toChar] ++ ".mcc".toList ++ mcc.toChars ++
        ".pub.3gppnetwork.org".toList :=
  (serverName_digits (.visited ⟨mcc, .two d1 d2⟩)).1

@[req "REQ-23003-22.2.2-001"]
theorem last3 (p : PlmnId) :
    (shape.labels p).drop 3 = ["pub".toList, "3gppnetwork".toList, "org".toList] := rfl

@[req "REQ-23003-22.2.2-002"]
theorem identifiesPlmn {p q : PlmnId} (hn : p.mcc = q.mcc → ¬ Mnc.Overlaps p.mnc q.mnc)
    (h1 : (shape.labels p)[1]? = (shape.labels q)[1]?)
    (h2 : (shape.labels p)[2]? = (shape.labels q)[2]?) : p = q :=
  Shape.identifies_plmn shape hn h1 h2

@[req "REQ-23003-22.2.2-003"]
theorem firstLabel (p : PlmnId) : (shape.labels p)[0]? = some "andsf".toList := rfl

theorem sixLabels (p : PlmnId) : (shape.labels p).length = 6 := by
  rw [Shape.labels_length]; rfl

/-- Coding of MNC and MCC in the ANDSF-SN. -/
theorem coding (p : PlmnId) : ThreeDigitCoding p := threeDigitCoding p

theorem serverName_visited (v : PlmnId) : serverName (.visited v) = shape.text v := rfl

theorem serverName_home (i : Imsi) :
    deriveFromImsi shape i.plmn.mnc.length i.digits = some (serverName (.home i)) :=
  deriveFromImsi_eq shape i

/-- Example of clause 22.2.2: MCC 345 and MNC 12. -/
example : String.ofList (serverName (.visited ⟨⟨3, 4, 5⟩, .two 1 2⟩)) =
    "andsf.mnc012.mcc345.pub.3gppnetwork.org" := by decide

end Andsf

/-! ## Clause 23: OAM system -/

namespace Oam

/-- `oam.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def realmShape : Shape := ⟨["oam"], ["3gppnetwork", "org"]⟩

/-- The OAM System Realm/Domain of a PLMN. -/
def realm (p : PlmnId) : List Char := realmShape.text p

/-- `oam.mnc<MNC>.mcc<MCC>.3gppnetwork.org`, with the MNC and MCC of the PLMN on 3 digits. -/
@[req "REQ-23003-23.2-004"]
theorem realm_form (p : PlmnId) :
    realm p = "oam.mnc".toList ++ p.mnc.toChars3 ++ ".mcc".toList ++ p.mcc.toChars ++
        ".3gppnetwork.org".toList ∧
      p.mnc.toChars3.length = 3 ∧ p.mcc.toChars.length = 3 := by
  refine ⟨?_, ?_, rfl⟩
  · simp [realm, realmShape, Shape.text, Shape.preText, Shape.postText, dotAfter, dotBefore,
      PlmnId.labels]
  · cases p.mnc <;> rfl

/-- A two digit MNC gets a zero at the beginning in the OAM System Realm. -/
@[req "REQ-23003-23.2-005"]
theorem realm_zero (mcc : Mcc) (d1 d2 : Digit) :
    realm ⟨mcc, .two d1 d2⟩ = "oam.mnc".toList ++ ['0', d1.toChar, d2.toChar] ++
      ".mcc".toList ++ mcc.toChars ++ ".3gppnetwork.org".toList :=
  (realm_form ⟨mcc, .two d1 d2⟩).1

/-- Derivation from an IMSI (steps 1 to 3 of clause 23.2). -/
theorem realm_of_imsi (i : Imsi) :
    deriveFromImsi realmShape i.plmn.mnc.length i.digits = some (realm i.plmn) :=
  deriveFromImsi_eq realmShape i

/-- The three steps written out: MCC and MNC of the IMSI (a two digit MNC gets a zero),
the domain `mnc<MNC>.mcc<MCC>.3gppnetwork.org`, then the label `oam.` at the beginning. -/
@[req "REQ-23003-23.2-006" "REQ-23003-23.2-007" "REQ-23003-23.2-008" "REQ-23003-23.2-009"]
theorem realm_steps (i : Imsi) :
    deriveFromImsi realmShape i.plmn.mnc.length i.digits = some ("oam.mnc".toList ++
      i.plmn.mnc.toChars3 ++ ".mcc".toList ++ i.plmn.mcc.toChars ++
      ".3gppnetwork.org".toList) := by
  rw [deriveFromImsi_eq]
  simp [realmShape, Shape.text, Shape.preText, Shape.postText, dotAfter, dotBefore,
    PlmnId.labels]

/-- The realm is an Internet domain name. -/
@[req "REQ-23003-23.2-001"]
theorem realm_isFqdn (p : PlmnId) : IsFqdn (realm p) :=
  Shape.isFqdn realmShape (by decide) p

/-- The OAM System Realm is made of labels of letters, digits and hyphens, each
beginning and ending with a letter or a digit. -/
@[req "REQ-23003-23.2-002" "REQ-23003-23.2-003"]
theorem realm_labels (p : PlmnId) :
    joinDots (realmShape.labels p) = realm p ∧
      ∀ l ∈ realmShape.labels p, (∀ c ∈ l, c.isAlphanum = true ∨ c = '-') ∧
        ∃ a z, l.head? = some a ∧ l.getLast? = some z ∧
          a.isAlphanum = true ∧ z.isAlphanum = true := by
  refine ⟨Shape.joinDots_labels realmShape p, fun l hl => ?_⟩
  have h := Shape.labels_dns realmShape (by decide) p l hl
  unfold isDnsLabel at h
  split at h
  · rename_i a z ha hz
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h
    exact ⟨h.1.1.2, a, z, ha, hz, h.1.2, h.2⟩
  · simp at h

/-- Both fields are three digits long; a two digit MNC gets a zero at the beginning. -/
theorem realm_coding (p : PlmnId) : ThreeDigitCoding p := threeDigitCoding p

theorem parse?_realm (p : PlmnId) :
    realmShape.parse? (decide (p.mnc.length = 2)) (realm p) = some p :=
  Shape.parse?_text _ p

/-- Example of clause 23.2: IMSI 234150999999999. -/
example : (parseDigits "234150999999999".toList).bind (deriveFromImsi realmShape 2) =
    some "oam.mnc015.mcc234.3gppnetwork.org".toList := by decide

/-- NOTE of clause 23.2: when a Relay Node cannot tell whether the MNC has two or three
digits, how it determines the length is implementation dependent: a parameter. -/
def mncLengthChoice (usimLength : Option Nat) (implementationChoice : Nat) : Nat :=
  usimLength.getD implementationChoice

/-- The EUTRAN OAM sub-domain. -/
def eutranShape : Shape := ⟨["eutran", "oam"], ["3gppnetwork", "org"]⟩

/-- The EUTRAN OAM sub-domain: label `eutran` added in front of the realm. -/
@[req "REQ-23003-23.3.2.2-001"]
theorem eutran_text (p : PlmnId) : eutranShape.text p = "eutran.".toList ++ realm p := by
  simp [eutranShape, realm, realmShape, Shape.text, Shape.preText, Shape.postText, dotAfter,
    dotBefore]

/-- Example of the EUTRAN OAM sub-domain. -/
example : String.ofList (eutranShape.text ⟨⟨2, 3, 4⟩, .two 1 5⟩) =
    "eutran.oam.mnc015.mcc234.3gppnetwork.org" := by decide

/-- The vendor-specific relay node OAM system FQDN
`tac-lb<TAC-low-byte>.tac-hb<TAC-high-byte>.imei-tac<IMEI-TAC>.eutran-rn.oam.mnc<MNC>.mcc<MCC>.3gppnetwork.org`.
The IMEI-TAC has eight decimal digits; the TAC is a 16 bit integer and each byte is coded as
two hexadecimal digits, with a `0` inserted at the left when there is only one. -/
structure RelayFqdn where
  tac : Fin 65536
  imeiTac : DigitString 8 8
  plmn : PlmnId

namespace RelayFqdn

def shape : Shape := ⟨["eutran-rn", "oam"], ["3gppnetwork", "org"]⟩

@[req "REQ-23003-23.3.2.2-004"]
def text (r : RelayFqdn) : List Char :=
  "tac-lb".toList ++ (hexFixed 2 (r.tac.val % 256) ++ (".tac-hb".toList ++
    (hexFixed 2 (r.tac.val / 256) ++ (".imei-tac".toList ++
      (r.imeiTac.toChars ++ ('.' :: shape.text r.plmn))))))

/-- `tac-lb<lb>.tac-hb<hb>.imei-tac<IMEI-TAC>.eutran-rn.oam.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-23.3.2.2-002" "REQ-23003-23.3.2.2-003"]
theorem text_form (r : RelayFqdn) :
    text r = "tac-lb".toList ++ hexFixed 2 (r.tac.val % 256) ++ ".tac-hb".toList ++
      hexFixed 2 (r.tac.val / 256) ++ ".imei-tac".toList ++ r.imeiTac.toChars ++
      ".eutran-rn.oam.mnc".toList ++ r.plmn.mnc.toChars3 ++ ".mcc".toList ++
      r.plmn.mcc.toChars ++ ".3gppnetwork.org".toList := by
  simp [text, shape, Shape.text, Shape.preText, Shape.postText, dotAfter, dotBefore,
    PlmnId.labels]

def parse? (isTwo : Bool) (cs : List Char) : Option RelayFqdn := do
  let r1 ← stripPrefix? "tac-lb".toList cs
  let (f1, r2) ← readN 2 r1
  let lb ← parseHexFixed 2 f1
  let r3 ← stripPrefix? ".tac-hb".toList r2
  let (f2, r4) ← readN 2 r3
  let hb ← parseHexFixed 2 f2
  let r5 ← stripPrefix? ".imei-tac".toList r4
  let (f3, r6) ← readN 8 r5
  let t ← DigitString.parse? 8 8 f3
  let r7 ← stripPrefix? ".".toList r6
  let p ← shape.parse? isTwo r7
  if h : lb < 256 ∧ hb < 256 then some ⟨⟨hb * 256 + lb, by omega⟩, t, p⟩ else none

theorem parse?_text (r : RelayFqdn) :
    parse? (decide (r.plmn.mnc.length = 2)) r.text = some r := by
  obtain ⟨⟨tac, htac⟩, t, p⟩ := r
  have e1 : (hexFixed 2 (tac % 256)).length = 2 := hexFixed_length _ _
  have e2 : (hexFixed 2 (tac / 256)).length = 2 := hexFixed_length _ _
  have e3 : t.toChars.length = 8 := by
    have := t.property
    simp [DigitString.toChars, digitsToChars_length]; omega
  have p1 := parseHexFixed_hexFixed 2 (tac % 256) (by omega)
  have p2 := parseHexFixed_hexFixed 2 (tac / 256) (by omega)
  simp only [parse?, text]
  rw [stripPrefix?_append]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readN_append _ _ _ e1]
  simp only [Option.bind_some, p1]
  rw [stripPrefix?_append]
  simp only [Option.bind_some]
  rw [readN_append _ _ _ e2]
  simp only [Option.bind_some, p2]
  rw [stripPrefix?_append]
  simp only [Option.bind_some]
  rw [readN_append _ _ _ e3]
  simp only [Option.bind_some, DigitString.parse?_toChars]
  rw [show ('.' :: shape.text p) = ".".toList ++ shape.text p from rfl, stripPrefix?_append]
  simp only [Option.bind_some, Shape.parse?_text]
  rw [dite_eq_left (by omega)]
  congr 3
  omega

end RelayFqdn

/-- Example: IMEI-TAC 35290611, TAC 0x1A2B, MCC 234 MNC 15. -/
example : String.ofList (RelayFqdn.text
    ⟨⟨0x1A2B, by decide⟩, ⟨[3, 5, 2, 9, 0, 6, 1, 1], by decide⟩, ⟨⟨2, 3, 4⟩, .two 1 5⟩⟩) =
    "tac-lb2b.tac-hb1a.imei-tac35290611.eutran-rn.oam.mnc015.mcc234.3gppnetwork.org" := by
  decide

end Oam


/-! ## Clause 23.3.2.3: Multi Vendor Plug and Connect (MvPnC) -/

namespace Mvpnc

/-- The `<system>` label of an MvPnC FQDN. -/
inductive System where
  /-- Certification Authority server (CA/RA), clause 23.3.2.3.2. -/
  | cara
  /-- Security Gateway, clause 23.3.2.3.3. -/
  | segw
  /-- Element Manager, clause 23.3.2.3.4. -/
  | em
  deriving DecidableEq, Repr

/-- The label of a system. -/
def System.label : System → List Char
  | .cara => "cara".toList
  | .segw => "segw".toList
  | .em => "em".toList

/-- Reads a system label. -/
def System.ofLabel? (l : List Char) : Option System :=
  if l = "cara".toList then some .cara
  else if l = "segw".toList then some .segw
  else if l = "em".toList then some .em
  else none

theorem System.ofLabel?_label (s : System) : System.ofLabel? s.label = some s := by
  cases s <;> decide

/-- An MvPnC FQDN `[vendor<ViD>.]<system>.oam.mnc<MNC>.mcc<MCC>.3gppnetwork.org`: the
`<vendor ID>.<system>.<OAM realm>` pattern. The `<vendor ID>` label is optional; the format of
the ViD is vendor specific (a parameter: `vendor<ViD>` must be a DNS label). -/
structure Fqdn where
  vendor : Option (List Char)
  system : System
  plmn : PlmnId

namespace Fqdn

/-- The vendor label `vendor<ViD>` is a DNS label. -/
def WellFormed (f : Fqdn) : Prop :=
  match f.vendor with
  | some v => isDnsLabel ("vendor".toList ++ v) = true
  | none => True

/-- Printer. -/
@[req "REQ-23003-23.3.2.3.1-002" "REQ-23003-23.3.2.3.1-003"]
def text (f : Fqdn) : List Char :=
  (match f.vendor with | some v => "vendor".toList ++ v ++ ['.'] | none => []) ++
    f.system.label ++ '.' :: Oam.realm f.plmn

/-- The CA/RA server: the label `cara` in front of the OAM realm. -/
@[req "REQ-23003-23.3.2.3.2-001"]
theorem text_cara (p : PlmnId) : text ⟨none, .cara, p⟩ = "cara.".toList ++ Oam.realm p := rfl

/-- The Security Gateway: the label `segw` in front of the OAM realm. -/
@[req "REQ-23003-23.3.2.3.3-001"]
theorem text_segw (p : PlmnId) : text ⟨none, .segw, p⟩ = "segw.".toList ++ Oam.realm p := rfl

/-- The Element Manager: the label `em` in front of the OAM realm. -/
@[req "REQ-23003-23.3.2.3.4-001"]
theorem text_em (p : PlmnId) : text ⟨none, .em, p⟩ = "em.".toList ++ Oam.realm p := rfl

/-- Parser. -/
def parse? (isTwo : Bool) (cs : List Char) : Option Fqdn := do
  let (l, r) ← breakAt '.' cs
  match System.ofLabel? l with
  | some s => (Oam.realmShape.parse? isTwo r).map fun p => ⟨none, s, p⟩
  | none =>
    let v ← stripPrefix? "vendor".toList l
    let (l2, r2) ← breakAt '.' r
    let s ← System.ofLabel? l2
    let p ← Oam.realmShape.parse? isTwo r2
    pure ⟨some v, s, p⟩

theorem system_label_dotfree (s : System) : ∀ c ∈ s.label, c ≠ '.' := by
  cases s <;> decide

theorem vendor_not_system (v : List Char) :
    System.ofLabel? ("vendor".toList ++ v) = none := by
  unfold System.ofLabel?
  simp

theorem parse?_text (f : Fqdn) (hf : f.WellFormed) :
    parse? (decide (f.plmn.mnc.length = 2)) f.text = some f := by
  obtain ⟨vendor, s, p⟩ := f
  cases vendor with
  | none =>
    simp only [text, parse?, List.nil_append]
    rw [breakAt_append _ _ _ (system_label_dotfree s)]
    simp only [Option.bind_eq_bind, Option.bind_some, System.ofLabel?_label]
    simp [Oam.realm, Shape.parse?_text]
  | some v =>
    have hv : ∀ c ∈ "vendor".toList ++ v, c ≠ '.' := by
      intro c hc hdot
      subst hdot
      have h : isDnsLabel ("vendor".toList ++ v) = true := hf
      unfold isDnsLabel at h
      split at h
      · simp only [Bool.and_eq_true, List.all_eq_true] at h
        exact absurd (h.1.1.2 _ hc) (by decide)
      · simp at h
    simp only [text, parse?]
    have e : ("vendor".toList ++ v ++ ['.'] ++ s.label ++ '.' :: Oam.realm p) =
        ("vendor".toList ++ v) ++ '.' :: (s.label ++ '.' :: Oam.realm p) := by simp
    rw [e, breakAt_append _ _ _ hv]
    simp only [Option.bind_eq_bind, Option.bind_some, vendor_not_system]
    rw [stripPrefix?_append, breakAt_append _ _ _ (system_label_dotfree s)]
    simp only [Option.bind_some, System.ofLabel?_label]
    simp [Oam.realm, Shape.parse?_text]

/-- An MvPnC FQDN is a fully qualified domain name (RFC 1035, RFC 1123). -/
@[req "REQ-23003-23.3.2.3.1-001"]
theorem isFqdn (f : Fqdn) (hf : f.WellFormed) : IsFqdn f.text := by
  obtain ⟨vendor, sys, p⟩ := f
  have hs : isDnsLabel sys.label = true := by cases sys <;> decide
  have hr := Shape.labels_dns Oam.realmShape (by decide) p
  have hlen : (Oam.realm p).length ≤ 40 := by
    simp [Oam.realm, Shape.text, Shape.preText, Shape.postText, Oam.realmShape, dotAfter,
      dotBefore, FiveGLean.TS23003.Fqdn.labels_length]
  have hsys : sys.label.length ≤ 4 := by cases sys <;> decide
  have e : joinDots (sys.label :: Oam.realmShape.labels p) = sys.label ++ '.' :: Oam.realm p := by
    rw [Oam.realm, ← Shape.joinDots_labels]; rfl
  cases vendor with
  | none =>
    refine ⟨sys.label :: Oam.realmShape.labels p, by simp, by rw [e]; rfl, ?_, ?_⟩
    · intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · exact hs
      · exact hr l hl
    · simp only [text, List.nil_append, List.length_append, List.length_cons]; omega
  | some v =>
    have hv : isDnsLabel ("vendor".toList ++ v) = true := hf
    have hvlen : ("vendor".toList ++ v).length ≤ 63 := by
      have h := hv
      unfold isDnsLabel at h
      split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1
      · simp at h
    refine ⟨("vendor".toList ++ v) :: sys.label :: Oam.realmShape.labels p, by simp, ?_, ?_, ?_⟩
    · have : joinDots (("vendor".toList ++ v) :: sys.label :: Oam.realmShape.labels p) =
          ("vendor".toList ++ v) ++ '.' :: joinDots (sys.label :: Oam.realmShape.labels p) := rfl
      rw [this, e]; simp [text]
    · intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · exact hv
      rcases List.mem_cons.1 hl with rfl | hl
      · exact hs
      · exact hr l hl
    · have : (text ⟨some v, sys, p⟩).length =
          ("vendor".toList ++ v).length + 1 + sys.label.length + 1 + (Oam.realm p).length := by
        simp [text]; omega
      rw [this]; omega

/-- The CA/RA FQDN example of clause 23.3.2.3.2 (MCC 123, MNC 45, ViD abcd). -/
example : String.ofList (text ⟨none, .cara, ⟨⟨1, 2, 3⟩, .two 4 5⟩⟩) =
    "cara.oam.mnc045.mcc123.3gppnetwork.org" := by decide

example : String.ofList (text ⟨some "abcd".toList, .cara, ⟨⟨1, 2, 3⟩, .two 4 5⟩⟩) =
    "vendorabcd.cara.oam.mnc045.mcc123.3gppnetwork.org" := by decide

example : String.ofList (text ⟨none, .segw, ⟨⟨1, 2, 3⟩, .two 4 5⟩⟩) =
    "segw.oam.mnc045.mcc123.3gppnetwork.org" := by decide

example : String.ofList (text ⟨some "abcd".toList, .segw, ⟨⟨1, 2, 3⟩, .two 4 5⟩⟩) =
    "vendorabcd.segw.oam.mnc045.mcc123.3gppnetwork.org" := by decide

example : String.ofList (text ⟨none, .em, ⟨⟨1, 2, 3⟩, .two 4 5⟩⟩) =
    "em.oam.mnc045.mcc123.3gppnetwork.org" := by decide

example : String.ofList (text ⟨some "abcd".toList, .em, ⟨⟨1, 2, 3⟩, .two 4 5⟩⟩) =
    "vendorabcd.em.oam.mnc045.mcc123.3gppnetwork.org" := by decide

end Fqdn

end Mvpnc

/-! ## Clause 24: ProSe -/

namespace Prose

/-! ### Bit strings -/

/-- A bit. -/
abbrev Bit := Fin 2

/-- The `w` least significant bits of `n`, most significant first. -/
def bitsOf (w n : Nat) : List Bit := toFixed 2 w n

/-- The value of a big-endian bit string. -/
def bitsVal (bs : List Bit) : Nat := ofDigitsBE 2 bs

@[simp] theorem bitsOf_length (w n : Nat) : (bitsOf w n).length = w := toFixed_length 2 w n

theorem bitsVal_bitsOf (w n : Nat) : bitsVal (bitsOf w n) = n % 2 ^ w := ofDigitsBE_toFixed 2 w n

theorem bitsOf_bitsVal (bs : List Bit) : bitsOf bs.length (bitsVal bs) = bs := toFixed_ofDigitsBE 2 bs

theorem bitsVal_lt (bs : List Bit) : bitsVal bs < 2 ^ bs.length := ofDigitsBE_lt 2 bs

/-- Reads `k` bits as a number. -/
def takeBits (k : Nat) (bs : List Bit) : Option (Nat × List Bit) :=
  if k ≤ bs.length then some (bitsVal (bs.take k), bs.drop k) else none

theorem takeBits_bitsOf (k x : Nat) (rest : List Bit) (hx : x < 2 ^ k) :
    takeBits k (bitsOf k x ++ rest) = some (x, rest) := by
  have hl : (bitsOf k x).length = k := bitsOf_length k x
  simp only [takeBits]
  rw [ite_eq_left (by simp [hl])]
  rw [List.take_left' hl, List.drop_left' hl, bitsVal_bitsOf, Nat.mod_eq_of_lt hx]

theorem takeBits_lt {k : Nat} {bs : List Bit} {v : Nat} {r : List Bit}
    (h : takeBits k bs = some (v, r)) : v < 2 ^ k := by
  unfold takeBits at h
  split at h
  · rename_i hk
    cases h
    have := bitsVal_lt (bs.take k)
    simpa [List.length_take, Nat.min_eq_left hk] using this
  · cases h

theorem takeBits_sound {k : Nat} {bs : List Bit} {v : Nat} {r : List Bit}
    (h : takeBits k bs = some (v, r)) : bitsOf k v ++ r = bs := by
  unfold takeBits at h
  split at h
  · rename_i hk
    cases h
    have e : bitsOf k (bitsVal (bs.take k)) = bs.take k := by
      have := bitsOf_bitsVal (bs.take k)
      simpa [List.length_take, Nat.min_eq_left hk] using this
    rw [e]; exact List.take_append_drop k bs
  · cases h

/-- A flag as one bit. -/
def flagBit (b : Bool) : Nat := if b then 1 else 0

/-! ### Fixed-width bit-string identifiers -/

/-- A bit-string identifier of `n` bits. -/
abbrev BitField (n : Nat) := Fin (2 ^ n)

namespace BitField

/-- The `n` bits of the field. -/
def toBits {n : Nat} (x : BitField n) : List Bit := bitsOf n x.val

/-- Reads exactly `n` bits. -/
def ofBits? (n : Nat) (bs : List Bit) : Option (BitField n) :=
  if bs.length = n then
    if h : bitsVal bs < 2 ^ n then some ⟨bitsVal bs, h⟩ else none
  else none

theorem toBits_length {n : Nat} (x : BitField n) : x.toBits.length = n := bitsOf_length _ _

theorem ofBits?_toBits {n : Nat} (x : BitField n) : ofBits? n x.toBits = some x := by
  simp only [ofBits?, toBits, bitsOf_length, bitsVal_bitsOf, ite_true]
  rw [dite_eq_left (by rw [Nat.mod_eq_of_lt x.isLt]; exact x.isLt)]
  congr 1; exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem toBits_of_ofBits? {n : Nat} {bs : List Bit} {x : BitField n}
    (h : ofBits? n bs = some x) : x.toBits = bs := by
  unfold ofBits? at h
  split at h
  · rename_i hl
    split at h
    · rename_i hv
      cases h
      simp only [toBits]
      subst hl
      exact bitsOf_bitsVal bs
    · cases h
  · cases h

theorem toBits_injective {n : Nat} : Function.Injective (toBits (n := n)) := by
  intro x y h
  have := ofBits?_toBits x
  rw [h, ofBits?_toBits] at this
  exact (Option.some.inj this).symm

end BitField

/-- EPC ProSe User ID: 32 bits allocated by the ProSe Function (clause 24.4.2). -/
abbrev EpcProseUserId := BitField 32

/-- ProSe Restricted Code: a single 64-bit identifier whose content is not specified
(clause 24.6). -/
abbrev RestrictedCode := BitField 64

/-- ProSe Restricted Code Prefix: same size and format as the ProSe Restricted Code
(clause 24.7). -/
@[req "REQ-23003-24.7-001"]
abbrev RestrictedCodePrefix := RestrictedCode

/-- ProSe Query Code and ProSe Response Code: same format as the Restricted Code
(clauses 24.9, 24.10). -/
abbrev QueryCode := RestrictedCode
abbrev ResponseCode := RestrictedCode

/-- ProSe Restricted Code Suffix: a bit string of 8 to 120 bits, in multiples of 8
(clause 24.8). -/
structure RestrictedCodeSuffix where
  bits : List Bit
  deriving DecidableEq

def RestrictedCodeSuffix.Valid (s : RestrictedCodeSuffix) : Prop :=
  s.bits.length % 8 = 0 ∧ 8 ≤ s.bits.length ∧ s.bits.length ≤ 120

/-- ProSe Discovery UE ID: 64 bits, PLMN ID of the ProSe Function followed by a temporary
identifier (clause 24.11; the internal layout is in a figure that is not available). -/
abbrev DiscoveryUeId := BitField 64

/-- ProSe UE ID: 24 bits (clause 24.12). -/
abbrev ProseUeId := BitField 24

/-- ProSe Relay UE ID: 24 bits (clause 24.13). -/
abbrev ProseRelayUeId := BitField 24

/-- User Info ID: 48 bits (clause 24.14). -/
abbrev UserInfoId := BitField 48

/-- Relay Service Code: 24 bits (clause 24.15). -/
abbrev RelayServiceCode := BitField 24

/-- Discovery Group ID: 24 bits (clause 24.16). -/
abbrev DiscoveryGroupId := BitField 24

theorem sizes (a : EpcProseUserId) (b : RestrictedCode) (c : DiscoveryUeId) (d : ProseUeId)
    (e : ProseRelayUeId) (f : UserInfoId) (g : RelayServiceCode) (h : DiscoveryGroupId) :
    a.toBits.length = 32 ∧ b.toBits.length = 64 ∧ c.toBits.length = 64 ∧
      d.toBits.length = 24 ∧ e.toBits.length = 24 ∧ f.toBits.length = 48 ∧
      g.toBits.length = 24 ∧ h.toBits.length = 24 :=
  ⟨a.toBits_length, b.toBits_length, c.toBits_length, d.toBits_length, e.toBits_length,
    f.toBits_length, g.toBits_length, h.toBits_length⟩

/-- Clause 24.17: the Service ID is the string `3GPP ProSe Service Category`. -/
@[req "REQ-23003-24.17-001"]
def serviceId : String := "3GPP ProSe Service Category"

/-! ### ProSe Application Code (clause 24.3) -/

/-- The PLMN ID part of a ProSe Application Code: Scope (2 bits), N bit, E bit, optional MCC
and MNC (10 bits each, the binary representation of their decimal value), optional NID
(11 hexadecimal digits, 44 bits). The E bit is the presence of the MCC and MNC, the N bit the
presence of the NID. -/
structure PlmnPart where
  scope : Fin 4
  ids : Option (Fin 1024 × Fin 1024)
  nid : Option (Fin (2 ^ 44))
  deriving DecidableEq

namespace PlmnPart

/-- The N bit: the NID part is included, which requires E = 1. -/
def N (x : PlmnPart) : Bool := x.nid.isSome

/-- The E bit: MCC and MNC are included. -/
def E (x : PlmnPart) : Bool := x.ids.isSome

/-- The NID part is only present together with MCC and MNC. -/
def Valid (x : PlmnPart) : Prop := (x.N = true → x.E = true) ∧ x.scope.val ≠ 1

/-- The bits of the optional MCC and MNC. -/
def idsBitsOf : Option (Fin 1024 × Fin 1024) → List Bit
  | some (a, b) => bitsOf 10 a.val ++ bitsOf 10 b.val
  | none => []

/-- The bits of the optional NID. -/
def nidBitsOf : Option (Fin (2 ^ 44)) → List Bit
  | some v => bitsOf 44 v.val
  | none => []

/-- The MCC and MNC bits. -/
def idBits (x : PlmnPart) : List Bit := idsBitsOf x.ids

/-- The NID bits. -/
def nidBits (x : PlmnPart) : List Bit := nidBitsOf x.nid

/-- The bit string of the PLMN ID part: Scope, N, E, MCC, MNC, NID. -/
def bits (x : PlmnPart) : List Bit :=
  bitsOf 2 x.scope.val ++ (bitsOf 1 (flagBit x.N) ++ (bitsOf 1 (flagBit x.E) ++
    (x.idBits ++ x.nidBits)))

/-- Length in bits: 4, plus 20 for the MCC and MNC, plus 44 for the NID. -/
def length (x : PlmnPart) : Nat :=
  4 + (if x.E then 20 else 0) + (if x.N then 44 else 0)

theorem bits_length (x : PlmnPart) : x.bits.length = x.length := by
  obtain ⟨sc, ids, nid⟩ := x
  cases ids <;> cases nid <;> simp [bits, length, idBits, nidBits, idsBitsOf, nidBitsOf, N, E] <;> omega

/-- Reads the MCC and MNC when the E bit is set. -/
def readIds? (e : Bool) (bs : List Bit) : Option (Option (Fin 1024 × Fin 1024) × List Bit) :=
  if e then do
    let (a, r1) ← takeBits 10 bs
    let (b, r2) ← takeBits 10 r1
    if h : a < 1024 ∧ b < 1024 then some (some (⟨a, h.1⟩, ⟨b, h.2⟩), r2) else none
  else some (none, bs)

/-- Reads the NID when the N bit is set. -/
def readNid? (n : Bool) (bs : List Bit) : Option (Option (Fin (2 ^ 44)) × List Bit) :=
  if n then do
    let (v, r) ← takeBits 44 bs
    if h : v < 2 ^ 44 then some (some ⟨v, h⟩, r) else none
  else some (none, bs)

/-- Reads the PLMN ID part at the head of a bit string, returning the rest. -/
def read? (bs : List Bit) : Option (PlmnPart × List Bit) := do
  let (sc, r1) ← takeBits 2 bs
  let (n, r2) ← takeBits 1 r1
  let (e, r3) ← takeBits 1 r2
  let (ids, r4) ← readIds? (e == 1) r3
  let (nid, r5) ← readNid? (n == 1) r4
  if h : sc < 4 ∧ (n == 1 → e == 1) = true then
    some (⟨⟨sc, h.1⟩, ids, nid⟩, r5)
  else none

theorem readIds?_sound {e : Bool} {bs : List Bit} {ids : Option (Fin 1024 × Fin 1024)}
    {r : List Bit} (h : readIds? e bs = some (ids, r)) : idsBitsOf ids ++ r = bs ∧ ids.isSome = e := by
  cases e with
  | false => simp [readIds?] at h; obtain ⟨rfl, rfl⟩ := h; simp [idsBitsOf]
  | true =>
    simp only [readIds?, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨a, r1, h1, b, r2, h2, h3⟩ := h
    split at h3
    · rename_i hab
      simp only [Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      refine ⟨?_, rfl⟩
      simp only [idsBitsOf, List.append_assoc]
      rw [takeBits_sound h2, takeBits_sound h1]
    · cases h3

theorem readNid?_sound {n : Bool} {bs : List Bit} {nid : Option (Fin (2 ^ 44))}
    {r : List Bit} (h : readNid? n bs = some (nid, r)) : nidBitsOf nid ++ r = bs ∧ nid.isSome = n := by
  cases n with
  | false => simp [readNid?] at h; obtain ⟨rfl, rfl⟩ := h; simp [nidBitsOf]
  | true =>
    simp only [readNid?, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨v, r1, h1, h3⟩ := h
    split at h3
    · rename_i hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨by simpa [nidBitsOf] using takeBits_sound h1, rfl⟩
    · cases h3

theorem read?_sound {bs : List Bit} {x : PlmnPart} {r : List Bit}
    (h : read? bs = some (x, r)) : x.bits ++ r = bs := by
  simp only [read?, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨sc, r1, h1, n, r2, h2, e, r3, h3, ids, r4, h4, nid, r5, h5, h6⟩ := h
  split at h6
  · rename_i hh
    simp only [Option.some.injEq, Prod.mk.injEq] at h6
    obtain ⟨rfl, rfl⟩ := h6
    obtain ⟨i1, i2⟩ := readIds?_sound h4
    obtain ⟨n1, n2⟩ := readNid?_sound h5
    have hn := takeBits_lt h2
    have he := takeBits_lt h3
    have hnn : flagBit (nid.isSome) = n := by
      rw [n2]; simp only [flagBit]; split <;> rename_i hb <;> simp at hb <;> omega
    have hee : flagBit (ids.isSome) = e := by
      rw [i2]; simp only [flagBit]; split <;> rename_i hb <;> simp at hb <;> omega
    simp only [bits, N, E, idBits, nidBits, hnn, hee]
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, n1, i1,
      takeBits_sound h3, takeBits_sound h2, takeBits_sound h1]
  · cases h6

theorem read?_bits (x : PlmnPart) (hx : x.Valid) (rest : List Bit) :
    read? (x.bits ++ rest) = some (x, rest) := by
  obtain ⟨⟨sc, hsc⟩, ids, nid⟩ := x
  have hv := hx.1
  have hsc2 : sc < 2 ^ 2 := by omega
  rcases ids with _ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ <;> rcases nid with _ | ⟨v, hv'⟩
  · simp [read?, bits, idBits, nidBits, idsBitsOf, nidBitsOf, N, E, flagBit, readIds?, readNid?,
      takeBits_bitsOf 2 sc _ hsc2, takeBits_bitsOf, hsc]
  · simp [N, E] at hv
  · simp [read?, bits, idBits, nidBits, idsBitsOf, nidBitsOf, N, E, flagBit, readIds?, readNid?,
      takeBits_bitsOf 2 sc _ hsc2, takeBits_bitsOf, hsc, ha, hb]
  · simp [read?, bits, idBits, nidBits, idsBitsOf, nidBitsOf, N, E, flagBit, readIds?, readNid?,
      takeBits_bitsOf 2 sc _ hsc2, takeBits_bitsOf, hsc, ha, hb, hv']

end PlmnPart

end Prose

namespace Prose

open Fqdn

/-- Scope of a ProSe Application ID, as coded in the Scope field (clause 24.3.2):
`00` global, `01` reserved, `10` country-specific, `11` PLMN-specific. -/
inductive ScopeKind where
  | global
  | countrySpecific
  | plmnSpecific
  deriving DecidableEq, Repr

/-- The 2-bit code of a scope. -/
def ScopeKind.code : ScopeKind → Fin 4
  | .global => 0
  | .countrySpecific => 2
  | .plmnSpecific => 3

/-- Decodes the Scope field; `01` is reserved. -/
def ScopeKind.ofCode? (c : Fin 4) : Option ScopeKind :=
  if c.val = 0 then some .global
  else if c.val = 2 then some .countrySpecific
  else if c.val = 3 then some .plmnSpecific
  else none

theorem ScopeKind.ofCode?_code (k : ScopeKind) : ScopeKind.ofCode? k.code = some k := by
  cases k <;> decide

/-- Binary value of the digits of an MCC (decimal value, clause 24.3.2). -/
def mccValue (m : Mcc) : Nat := ofDigitsBE 10 m.digits

/-- Decimal value of an MNC. -/
def mncValue (m : Mnc) : Nat := ofDigitsBE 10 m.digits

theorem mccValue_lt (m : Mcc) : mccValue m < 1000 := by
  have := ofDigitsBE_lt 10 m.digits
  simpa [mccValue, Mcc.digits] using this

theorem mncValue_lt (m : Mnc) : mncValue m < 1000 := by
  have := ofDigitsBE_lt 10 m.digits
  cases m <;> simp [Mnc.digits, mncValue] at this ⊢ <;> omega

/-- The PLMN ID part of a ProSe Application Code for the PLMN of the ProSe Function, with MCC
and MNC included (E = 1) as required in this release, 10 bits each. -/
def PlmnPart.ofPlmn (scope : Fin 4) (p : PlmnId) (nid : Option (Fin (2 ^ 44))) : PlmnPart :=
  ⟨scope, some (⟨mccValue p.mcc, by have := mccValue_lt p.mcc; omega⟩,
    ⟨mncValue p.mnc, by have := mncValue_lt p.mnc; omega⟩), nid⟩

/-- The MCC and MNC fields hold the decimal values, as 10 bit binary numbers. -/
@[req "REQ-23003-24.3.2-001"]
theorem PlmnPart.ofPlmn_idBits (scope : Fin 4) (p : PlmnId) (nid : Option (Fin (2 ^ 44))) :
    (PlmnPart.ofPlmn scope p nid).idBits =
      bitsOf 10 (mccValue p.mcc) ++ bitsOf 10 (mncValue p.mnc) ∧
    (PlmnPart.ofPlmn scope p nid).idBits.length = 20 := by
  simp [PlmnPart.ofPlmn, PlmnPart.idBits, PlmnPart.idsBitsOf]

theorem PlmnPart.ofPlmn_valid (scope : Fin 4) (p : PlmnId) (nid : Option (Fin (2 ^ 44)))
    (h : scope.val ≠ 1) : (PlmnPart.ofPlmn scope p nid).Valid := by
  refine ⟨?_, h⟩
  simp [PlmnPart.ofPlmn, PlmnPart.N, PlmnPart.E]

/-- Length of the temporary identity: 180 bits when E = 0, 160 bits when E = 1 and N = 0,
116 bits when E = 1 and N = 1. -/
def tempLength (e n : Bool) : Nat := if e then (if n then 116 else 160) else 180

/-- A ProSe Application Code: PLMN ID part and a temporary identity allocated by the ProSe
Function; its internal structure is not specified in 3GPP (except for an optional metadata
index). -/
structure AppCode where
  plmn : PlmnPart
  temp : List Bit
  deriving DecidableEq

namespace AppCode

/-- The bit string of the code. -/
def toBits (c : AppCode) : List Bit := c.plmn.bits ++ c.temp

/-- A valid code: a valid PLMN ID part and a temporary identity of the length of
clause 24.3.3. -/
def Valid (c : AppCode) : Prop :=
  c.plmn.Valid ∧ c.temp.length = tempLength c.plmn.E c.plmn.N

/-- Reads a ProSe Application Code of exactly 184 bits. -/
def ofBits? (bs : List Bit) : Option AppCode :=
  if bs.length = 184 then
    match PlmnPart.read? bs with
    | some (p, r) => if r.length = tempLength p.E p.N then some ⟨p, r⟩ else none
    | none => none
  else none

/-- The code has a fixed length of 184 bits. -/
@[req "REQ-23003-24.3.1-002"]
theorem toBits_length (c : AppCode) (h : c.Valid) : c.toBits.length = 184 := by
  obtain ⟨⟨sc, ids, nid⟩, temp⟩ := c
  obtain ⟨⟨hv, _⟩, hl⟩ := h
  simp only [PlmnPart.N, PlmnPart.E, tempLength] at hv hl
  have := PlmnPart.bits_length ⟨sc, ids, nid⟩
  simp only [toBits, List.length_append, this, PlmnPart.length, PlmnPart.N, PlmnPart.E]
  cases ids <;> cases nid <;> simp_all

theorem ofBits?_toBits (c : AppCode) (h : c.Valid) : ofBits? c.toBits = some c := by
  have h184 := toBits_length c h
  obtain ⟨hv, hl⟩ := h
  have h184' : (c.plmn.bits ++ c.temp).length = 184 := h184
  unfold ofBits?
  rw [ite_eq_left h184]
  simp only [toBits]
  rw [PlmnPart.read?_bits c.plmn hv]
  simp [hl]

theorem toBits_of_ofBits? {bs : List Bit} {c : AppCode} (h : ofBits? bs = some c) :
    c.toBits = bs := by
  unfold ofBits? at h
  split at h
  · split at h
    · rename_i p r hr
      split at h
      · cases h
        exact PlmnPart.read?_sound hr
      · cases h
    · cases h
  · cases h

/-- This release: the MCC and MNC of the ProSe Function that assigned the code are always
included, so the E bit is always 1. -/
@[req "REQ-23003-24.3.2-003"]
def ThisRelease (c : AppCode) : Prop := c.plmn.E = true

/-- In this release the MCC and the MNC are always included in the PLMN ID. -/
@[req "REQ-23003-24.3.2-002"]
theorem ThisRelease.mcc_mnc_included (c : AppCode) :
    c.ThisRelease ↔ ∃ mccMnc, c.plmn.ids = some mccMnc :=
  Option.isSome_iff_exists

/-- The temporary identity contains a metadata index: `len` bits at position `pos` holding the
value `v`. Position and length are operator specific (parameters). -/
def MetadataIndexIs (c : AppCode) (pos len v : Nat) : Prop :=
  pos + len ≤ c.temp.length ∧ bitsVal ((c.temp.drop pos).take len) = v

/-- When dynamic metadata is used, the temporary identity contains an index reflecting the
current metadata version. -/
@[req "REQ-23003-24.3.3-001"]
def ReflectsMetadataVersion (dynamicMetadata : Bool) (pos len version : Nat) (c : AppCode) :
    Prop :=
  dynamicMetadata = true → c.MetadataIndexIs pos len version

end AppCode

/-- The ProSe Application Code Prefix (clause 24.3A): same composition as the code, but the
temporary identity part has a variable length, a multiple of 8 between 8 and 152 bits. -/
structure CodePrefix where
  plmn : PlmnPart
  temp : List Bit

/-- The ProSe Application Code Suffix (clause 24.3B): a multiple of 8 bits, 8 to 152. -/
structure CodeSuffix where
  bits : List Bit

namespace CodePrefix

def length (p : CodePrefix) : Nat := p.plmn.length + p.temp.length

@[req "REQ-23003-24.3A-001"]
def Valid (p : CodePrefix) : Prop :=
  p.plmn.Valid ∧ p.temp.length % 8 = 0 ∧ 8 ≤ p.temp.length ∧ p.temp.length ≤ 152

end CodePrefix

@[req "REQ-23003-24.3B-001"]
def CodeSuffix.Valid (s : CodeSuffix) : Prop :=
  s.bits.length % 8 = 0 ∧ 8 ≤ s.bits.length ∧ s.bits.length ≤ 152

/-- The sum of the lengths of Prefix and Suffix is 184 bits. -/
@[req "REQ-23003-24.3A-002" "REQ-23003-24.3B-002"]
def PrefixSuffixCompatible (p : CodePrefix) (s : CodeSuffix) : Prop :=
  p.length + s.bits.length = 184

/-- The bit string obtained by appending a Suffix to a Prefix. -/
def combine (p : CodePrefix) (s : CodeSuffix) : List Bit := p.plmn.bits ++ p.temp ++ s.bits

theorem combine_length (p : CodePrefix) (s : CodeSuffix) (h : PrefixSuffixCompatible p s) :
    (combine p s).length = 184 := by
  simp only [combine, List.length_append, p.plmn.bits_length]
  simp only [PrefixSuffixCompatible, CodePrefix.length] at h
  omega

end Prose

namespace Prose

open Fqdn

/-! ### ProSe Application ID (clause 24.2) -/

/-- A MNC coded with exactly three digits (a two digit MNC gets a `0` at the left side). -/
structure Mnc3 where
  d1 : Digit
  d2 : Digit
  d3 : Digit
  deriving DecidableEq, Repr

/-- The three digit coding of an MNC. -/
def Mnc3.ofMnc : Mnc → Mnc3
  | .two a b => ⟨0, a, b⟩
  | .three a b c => ⟨a, b, c⟩

def Mnc3.toChars (m : Mnc3) : List Char := digitsToChars [m.d1, m.d2, m.d3]

/-- Two MNCs have the same three digit coding iff their padded forms agree. -/
theorem Mnc3.ofMnc_eq_iff (m n : Mnc) : Mnc3.ofMnc m = Mnc3.ofMnc n ↔ m.padded = n.padded := by
  cases m <;> cases n <;> simp [Mnc3.ofMnc, Mnc.padded]

/-- The PLMN ID or SNPN ID part of a ProSe Application ID, with the wild carded forms of
clause 24.2.4. -/
inductive Operator where
  /-- `mcc<MCC>.mnc<MNC>`: the PLMN of the ProSe Function (clause 24.2.3). -/
  | plmn (mcc : Mcc) (mnc : Mnc3)
  /-- `mcc<MCC>.mnc*`: country-specific scope. -/
  | country (mcc : Mcc)
  /-- `mcc*.mnc*`: global scope. -/
  | global
  /-- `mcc<MCC>.mnc<MNC>.nid<NID>`: the SNPN of the ProSe Function (clause 24.2.6). -/
  | snpn (mcc : Mcc) (mnc : Mnc3) (nid : Nid)
  deriving DecidableEq

/-- The PLMN ID part for a PLMN. -/
def Operator.ofPlmn (p : PlmnId) : Operator := .plmn p.mcc (Mnc3.ofMnc p.mnc)

/-- The SNPN ID part for an SNPN. -/
def Operator.ofSnpn (s : SnpnId) : Operator := .snpn s.plmn.mcc (Mnc3.ofMnc s.plmn.mnc) s.nid

/-- The scope kind of the Scope field of an Application Code for this operator part. -/
def Operator.scopeKind : Operator → ScopeKind
  | .plmn .. => .plmnSpecific
  | .snpn .. => .plmnSpecific
  | .country _ => .countrySpecific
  | .global => .global

/-- The NID printed as 11 upper-case hexadecimal digits (clause 24.2.6). -/
def nidUpper (n : Nid) : List Char := hexFixedUpper 1 n.mode.val ++ hexFixedUpper 10 n.value.val

theorem nidUpper_length (n : Nid) : (nidUpper n).length = 11 := by simp [nidUpper]

theorem nidUpper_lower (n : Nid) : (nidUpper n).map Char.toLower = n.toChars := by
  have h : ∀ d : HexDigit, (HexDigit.toChar d).toUpper.toLower = HexDigit.toChar d := by decide
  have key : ∀ ds : List HexDigit, (hexToCharsUpper ds).map Char.toLower = hexToChars ds := by
    intro ds
    simp only [hexToCharsUpper, hexToChars, List.map_map]
    exact List.map_congr_left fun d _ => h d
  simp only [nidUpper, Nid.toChars, hexFixedUpper, hexFixed, List.map_append, key]

theorem nidUpper_ne_dot (n : Nid) : ∀ c ∈ nidUpper n, c ≠ '.' := by
  have h : ∀ d : HexDigit, (HexDigit.toChar d).toUpper ≠ '.' := by decide
  have key : ∀ ds : List HexDigit, ∀ c ∈ hexToCharsUpper ds, c ≠ '.' := by
    intro ds c hc
    simp only [hexToCharsUpper, hexToChars, List.mem_map] at hc
    obtain ⟨d', ⟨d, _, rfl⟩, rfl⟩ := hc
    exact h d
  intro c hc
  simp only [nidUpper, hexFixedUpper, List.mem_append] at hc
  rcases hc with hc | hc <;> exact key _ c hc

/-- Reads 11 hexadecimal digits of either case. -/
def parseNid? (cs : List Char) : Option Nid := Nid.parse? (cs.map Char.toLower)

theorem parseNid?_nidUpper (n : Nid) : parseNid? (nidUpper n) = some n := by
  simp [parseNid?, nidUpper_lower, Nid.parse?_toChars]

/-- The labels of the operator part. -/
@[req "REQ-23003-24.2.3-002" "REQ-23003-24.2.4-001" "REQ-23003-24.2.4-002"]
def Operator.labels : Operator → List (List Char)
  | .plmn mcc mnc => ["mcc".toList ++ mcc.toChars, "mnc".toList ++ mnc.toChars]
  | .country mcc => ["mcc".toList ++ mcc.toChars, "mnc*".toList]
  | .global => ["mcc*".toList, "mnc*".toList]
  | .snpn mcc mnc nid =>
    ["mcc".toList ++ mcc.toChars, "mnc".toList ++ mnc.toChars, "nid".toList ++ nidUpper nid]

/-- In the PLMN ID part the MCC and the MNC are represented by 3 digits. -/
@[req "REQ-23003-24.2.3-003"]
theorem Operator.plmn_digits (mcc : Mcc) (mnc : Mnc3) :
    (Operator.plmn mcc mnc).labels =
        ["mcc".toList ++ mcc.toChars, "mnc".toList ++ mnc.toChars] ∧
      mcc.toChars.length = 3 ∧ mnc.toChars.length = 3 := ⟨rfl, rfl, rfl⟩

/-- Reads an `mcc` label: `none` is the wild card. -/
def parseMccLabel? (l : List Char) : Option (Option Mcc) := do
  let r ← stripPrefix? "mcc".toList l
  if r = ['*'] then some none else (Mcc.parse? r).map some

/-- Reads an `mnc` label: `none` is the wild card. -/
def parseMncLabel? (l : List Char) : Option (Option Mnc3) := do
  let r ← stripPrefix? "mnc".toList l
  if r = ['*'] then some none
  else match parseDigits r with
    | some [a, b, c] => some (some ⟨a, b, c⟩)
    | _ => none

/-- Reads a `nid` label. -/
def parseNidLabel? (l : List Char) : Option Nid := do
  let r ← stripPrefix? "nid".toList l
  parseNid? r

/-- Reads the operator part at the head of a label list. -/
def Operator.parse? : List (List Char) → Option (Operator × List (List Char))
  | l0 :: l1 :: rest =>
    match parseMccLabel? l0, parseMncLabel? l1 with
    | some (some mcc), some (some mnc) =>
      match rest with
      | l2 :: rest' =>
        match parseNidLabel? l2 with
        | some nid => some (.snpn mcc mnc nid, rest')
        | none => some (.plmn mcc mnc, rest)
      | [] => some (.plmn mcc mnc, rest)
    | some (some mcc), some none => some (.country mcc, rest)
    | some none, some none => some (.global, rest)
    | _, _ => none
  | _ => none

theorem parseMccLabel?_mcc (m : Mcc) : parseMccLabel? ("mcc".toList ++ m.toChars) = some (some m) := by
  unfold parseMccLabel?
  rw [stripPrefix?_append]
  have : m.toChars ≠ ['*'] := by
    obtain ⟨a, b, c⟩ := m
    simp [Mcc.toChars, Mcc.digits, digitsToChars]
  simp [this, Mcc.parse?_toChars]

theorem parseMncLabel?_mnc (m : Mnc3) : parseMncLabel? ("mnc".toList ++ m.toChars) = some (some m) := by
  obtain ⟨a, b, c⟩ := m
  unfold parseMncLabel?
  have e : ("mnc".toList ++ Mnc3.toChars ⟨a, b, c⟩) = "mnc".toList ++ digitsToChars [a, b, c] := rfl
  rw [e, stripPrefix?_append]
  have : digitsToChars [a, b, c] ≠ ['*'] := by simp [digitsToChars]
  simp [this, parseDigits_digitsToChars]

theorem parseNidLabel?_nid (n : Nid) : parseNidLabel? ("nid".toList ++ nidUpper n) = some n := by
  unfold parseNidLabel?
  rw [stripPrefix?_append]
  exact parseNid?_nidUpper n

theorem Operator.parse?_labels (o : Operator) (rest : List (List Char)) :
    Operator.parse? (o.labels ++ "ProSeApp".toList :: rest) = some (o, "ProSeApp".toList :: rest) := by
  have hnid : parseNidLabel? "ProSeApp".toList = none := by decide
  have h1 : parseMccLabel? "mcc*".toList = some none := by decide
  have h2 : parseMncLabel? "mnc*".toList = some none := by decide
  cases o with
  | plmn mcc mnc =>
    show Operator.parse? (("mcc".toList ++ mcc.toChars) :: ("mnc".toList ++ mnc.toChars) ::
      "ProSeApp".toList :: rest) = _
    simp only [Operator.parse?]
    rw [parseMccLabel?_mcc, parseMncLabel?_mnc, hnid]
  | country mcc =>
    show Operator.parse? (("mcc".toList ++ mcc.toChars) :: "mnc*".toList ::
      "ProSeApp".toList :: rest) = _
    simp only [Operator.parse?]
    rw [parseMccLabel?_mcc, show parseMncLabel? "mnc*".toList = some none by decide]
  | global =>
    show Operator.parse? ("mcc*".toList :: "mnc*".toList :: "ProSeApp".toList :: rest) = _
    simp only [Operator.parse?]
    rw [h1, h2]
  | snpn mcc mnc nid =>
    show Operator.parse? (("mcc".toList ++ mcc.toChars) :: ("mnc".toList ++ mnc.toChars) ::
      ("nid".toList ++ nidUpper nid) :: "ProSeApp".toList :: rest) = _
    simp only [Operator.parse?]
    rw [parseMccLabel?_mcc, parseMncLabel?_mnc, parseNidLabel?_nid]

/-- A ProSe Application ID Name: the first label is `ProSeApp` and the other labels (at least
none more) are free; a label may be the wild card `*`. The hierarchical content is outside
the scope of 3GPP. -/
structure AppIdName where
  /-- The labels after `ProSeApp`. -/
  rest : List (List Char)

namespace AppIdName

/-- All labels: `ProSeApp` first, so there is at least one label (clause 24.2.2). -/
@[req "REQ-23003-24.2.2-002" "REQ-23003-24.2.2-003"]
def labels (n : AppIdName) : List (List Char) := "ProSeApp".toList :: n.rest

/-- The labels are separated by dots. -/
@[req "REQ-23003-24.2.2-001"]
def text (n : AppIdName) : List Char := joinDots n.labels

/-- Wild card label. -/
def wildcard : List Char := ['*']

/-- Dot-free labels. -/
def WellFormed (n : AppIdName) : Prop := ∀ l ∈ n.rest, ∀ c ∈ l, c ≠ '.'

theorem labels_ne_nil (n : AppIdName) : n.labels ≠ [] := by simp [labels]

end AppIdName

/-- A ProSe Application ID: the PLMN ID (or SNPN ID) part, a dot, and the Application ID Name
(clause 24.2.1). -/
structure AppId where
  operator : Operator
  name : AppIdName

namespace AppId

/-- All labels. -/
def labels (a : AppId) : List (List Char) := a.operator.labels ++ a.name.labels

/-- The PLMN ID (or SNPN ID) is placed before the Name and separated from it by a dot. -/
@[req "REQ-23003-24.2.1-001" "REQ-23003-24.2.1-002"]
def text (a : AppId) : List Char := joinDots a.labels

/-- Reads a ProSe Application ID. -/
def parse? (cs : List Char) : Option AppId :=
  match Operator.parse? (splitDots cs) with
  | some (op, l :: rest) => if l = "ProSeApp".toList then some ⟨op, ⟨rest⟩⟩ else none
  | _ => none

theorem operator_labels_dotfree (o : Operator) : ∀ l ∈ o.labels, ∀ c ∈ l, c ≠ '.' := by
  intro l hl c hc
  cases o with
  | plmn mcc mnc =>
    simp only [Operator.labels, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp only [List.mem_append] at hc <;>
      rcases hc with hc | hc
    · revert c; decide
    · exact digitsToChars_ne_dot _ c hc
    · revert c; decide
    · exact digitsToChars_ne_dot _ c hc
  | country mcc =>
    simp only [Operator.labels, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simp only [List.mem_append] at hc
      rcases hc with hc | hc
      · revert c; decide
      · exact digitsToChars_ne_dot _ c hc
    · revert c; decide
  | global =>
    simp only [Operator.labels, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> (revert c; decide)
  | snpn mcc mnc nid =>
    simp only [Operator.labels, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp only [List.mem_append] at hc <;> rcases hc with hc | hc
    · revert c; decide
    · exact digitsToChars_ne_dot _ c hc
    · revert c; decide
    · exact digitsToChars_ne_dot _ c hc
    · revert c; decide
    · exact nidUpper_ne_dot nid c hc

theorem parse?_text (a : AppId) (h : a.name.WellFormed) : parse? a.text = some a := by
  obtain ⟨o, ⟨rest⟩⟩ := a
  have hdot : ∀ l ∈ o.labels ++ "ProSeApp".toList :: rest, ∀ c ∈ l, c ≠ '.' := by
    intro l hl
    rcases List.mem_append.mp hl with h1 | h1
    · exact operator_labels_dotfree o l h1
    · rcases List.mem_cons.mp h1 with rfl | h1
      · decide
      · exact h l h1
  have hs : splitDots (text ⟨o, ⟨rest⟩⟩) = o.labels ++ "ProSeApp".toList :: rest := by
    unfold text labels AppIdName.labels
    apply splitDots_joinDots
    · intro h; simp at h
    · exact hdot
  unfold parse?
  rw [hs, Operator.parse?_labels]
  show (if "ProSeApp".toList = "ProSeApp".toList then _ else none) = _
  rw [ite_eq_left rfl]

end AppId

/-- Clause 24.2.3: the PLMN ID `mcc<MCC>.mnc<MNC>` has three digits for each of MCC and MNC;
it identifies the PLMN uniquely, two and three digit MNCs included, provided the MNCs of one MCC
do not overlap (clause 2.2). -/
@[req "REQ-23003-24.2.3-001"]
theorem plmnId_unique {p q : PlmnId} (hn : p.mcc = q.mcc → ¬ Mnc.Overlaps p.mnc q.mnc)
    (h : Operator.ofPlmn p = Operator.ofPlmn q) : p = q := by
  refine PlmnId.eq_of_widen_eq hn ?_
  obtain ⟨m1, n1⟩ := p
  obtain ⟨m2, n2⟩ := q
  simp only [Operator.ofPlmn, Operator.plmn.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have := (Mnc3.ofMnc_eq_iff n1 n2).mp h2
  cases n1 <;> cases n2 <;> simp_all [PlmnId.widen, Mnc.widen, Mnc.padded]

/-- Clause 24.2.3 and 24.2.6: the labels of a PLMN ID part and of an SNPN ID part. -/
@[req "REQ-23003-24.2.6-002" "REQ-23003-24.2.6-004"]
theorem snpnId_labels (s : SnpnId) :
    (Operator.ofSnpn s).labels =
      ["mcc".toList ++ s.plmn.mcc.toChars, "mnc".toList ++ (Mnc3.ofMnc s.plmn.mnc).toChars,
        "nid".toList ++ nidUpper s.nid] ∧ (nidUpper s.nid).length = 11 :=
  ⟨rfl, nidUpper_length _⟩

/-- In the SNPN ID part the MCC and the MNC are represented by 3 digits. -/
@[req "REQ-23003-24.2.6-003"]
theorem snpnId_digits (s : SnpnId) :
    (Operator.ofSnpn s).labels.take 2 =
        ["mcc".toList ++ s.plmn.mcc.toChars,
          "mnc".toList ++ (Mnc3.ofMnc s.plmn.mnc).toChars] ∧
      s.plmn.mcc.toChars.length = 3 ∧ (Mnc3.ofMnc s.plmn.mnc).toChars.length = 3 :=
  ⟨rfl, rfl, rfl⟩

/-- The SNPN ID identifies the SNPN uniquely, when the MNCs of one MCC do not overlap
(clause 2.2). -/
@[req "REQ-23003-24.2.6-001"]
theorem snpnId_unique {a b : SnpnId}
    (hov : a.plmn.mcc = b.plmn.mcc → ¬ Mnc.Overlaps a.plmn.mnc b.plmn.mnc)
    (h : Operator.ofSnpn a = Operator.ofSnpn b) : a = b := by
  obtain ⟨⟨m1, n1⟩, i1⟩ := a
  obtain ⟨⟨m2, n2⟩, i2⟩ := b
  simp only [Operator.ofSnpn, Operator.snpn.injEq] at h
  obtain ⟨rfl, h2, rfl⟩ := h
  have := (Mnc3.ofMnc_eq_iff n1 n2).mp h2
  have hn : n1 = n2 := by
    have ho := hov rfl
    cases n1 <;> cases n2 <;> simp_all [Mnc.padded, Mnc.Overlaps]
  rw [hn]

/-- Clause 24.2.4: country-specific and global scope. -/
def Operator.forScope (mcc : Option Mcc) : Operator :=
  match mcc with
  | some m => .country m
  | none => .global

/-- Example of clause 24.2.3: PLMN ID for MCC 345 and MNC 12. -/
example : String.ofList (AppId.text ⟨Operator.ofPlmn ⟨⟨3, 4, 5⟩, .two 1 2⟩,
    ⟨["Food".toList, "Restaurants".toList, "Italian".toList]⟩⟩) =
    "mcc345.mnc012.ProSeApp.Food.Restaurants.Italian" := by decide

example : String.ofList (AppId.text ⟨Operator.ofPlmn ⟨⟨3, 0, 0⟩, .three 1 6 5⟩,
    ⟨["Shops".toList, "Sports".toList, "Surfing".toList]⟩⟩) =
    "mcc300.mnc165.ProSeApp.Shops.Sports.Surfing" := by decide

/-- Example 3: a wild carded label. -/
example : String.ofList (AppId.text ⟨Operator.ofPlmn ⟨⟨3, 0, 0⟩, .three 1 6 5⟩,
    ⟨["*".toList, "Sports".toList, "Surfing".toList]⟩⟩) =
    "mcc300.mnc165.ProSeApp.*.Sports.Surfing" := by decide

/-- Example 4: country-specific scope for MCC 208. -/
example : String.ofList (AppId.text ⟨Operator.forScope (some ⟨2, 0, 8⟩),
    ⟨["Shops".toList, "Food".toList, "Wine".toList]⟩⟩) =
    "mcc208.mnc*.ProSeApp.Shops.Food.Wine" := by decide

/-- Example 5: global scope. -/
example : String.ofList (AppId.text ⟨Operator.forScope none,
    ⟨["Food".toList, "Restaurants".toList, "Coffee".toList]⟩⟩) =
    "mcc*.mnc*.ProSeApp.Food.Restaurants.Coffee" := by decide

/-- Example of clause 24.2.6: MCC 345, MNC 12 and NID 456789ABCDE. The NID is mode `4`, value
`56789ABCDE`. -/
example : String.ofList ((Operator.ofSnpn ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩,
    ⟨4, ⟨0x56789ABCDE, by decide⟩⟩⟩).labels.head!) = "mcc345" := by decide

@[req "REQ-23003-24.2.6-005"]
theorem snpnId_example : String.ofList (joinDots (Operator.ofSnpn ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩,
    ⟨4, ⟨0x56789ABCDE, by decide⟩⟩⟩).labels) = "mcc345.mnc012.nid456789ABCDE" := by decide

example : (AppId.parse? "mcc345.mnc012.ProSeApp.Food.Restaurants.Italian".toList).map AppId.text =
    some "mcc345.mnc012.ProSeApp.Food.Restaurants.Italian".toList := by decide

end Prose

namespace Prose

/-- The Home PLMN ProSe Function address
`prose-function.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org` (clause 24.5). -/
def functionShape : Shape := ⟨["prose-function"], ["pub", "3gppnetwork", "org"]⟩

/-- A Home PLMN ProSe Function address, whether pre-configured, provisioned or derived, is a
domain name of six labels of letters, digits and hyphens. -/
@[req "REQ-23003-24.5-001" "REQ-23003-24.5-002"]
def IsFunctionAddress (a : List Char) : Prop :=
  ∃ ls : List (List Char), ls.length = 6 ∧ joinDots ls = a ∧ (∀ l ∈ ls, isDnsLabel l = true) ∧
    a.length ≤ 255

/-- The derived address is a valid domain name. -/
theorem functionAddress_isFqdn (p : PlmnId) : IsFqdn (functionShape.text p) :=
  Shape.isFqdn functionShape (by decide) p

theorem functionAddress_sixLabels (p : PlmnId) : (functionShape.labels p).length = 6 := by
  rw [Shape.labels_length]; rfl

/-- The UE derives the address from the IMSI unless it is pre-configured or provisioned by the
network. -/
@[req "REQ-23003-24.5-003"]
def functionAddress (configured : Option (List Char)) (mncLen : Nat) (imsi : List Digit) :
    Option (List Char) :=
  match configured with
  | some a => some a
  | none => deriveFromImsi functionShape mncLen imsi

theorem functionAddress_derived (i : Imsi) :
    functionAddress none i.plmn.mnc.length i.digits = some (functionShape.text i.plmn) :=
  deriveFromImsi_eq functionShape i

/-- Step 1: the first 5 digits of the IMSI are the MCC and a 2 digit MNC, the first 6 are the
MCC and a 3 digit MNC; a zero is added at the beginning of a 2 digit MNC. -/
@[req "REQ-23003-24.5-004"]
theorem splitImsi_first_digits (a b c d e f : Digit) (rest : List Digit) :
    splitImsi 2 (a :: b :: c :: d :: e :: rest) = some ⟨⟨⟨a, b, c⟩, .two d e⟩, rest⟩ ∧
    splitImsi 3 (a :: b :: c :: d :: e :: f :: rest) =
      some ⟨⟨⟨a, b, c⟩, .three d e f⟩, rest⟩ ∧
    (Mnc.two d e).toChars3 = ['0', d.toChar, e.toChar] := ⟨rfl, rfl, rfl⟩

/-- Steps 2 and 3: the domain `mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org` with the label
`prose-function.` added at the beginning. -/
@[req "REQ-23003-24.5-005" "REQ-23003-24.5-006"]
theorem functionAddress_form (i : Imsi) :
    functionAddress none i.plmn.mnc.length i.digits =
      some ("prose-function.".toList ++ (i.plmn.labels ++ ".pub.3gppnetwork.org".toList)) := by
  rw [functionAddress_derived]
  simp [functionShape, Shape.text, Shape.preText, Shape.postText, dotAfter, dotBefore]

theorem functionAddress_configured (a : List Char) (n : Nat) (ds : List Digit) :
    functionAddress (some a) n ds = some a := rfl

/-- Example of clause 24.5. -/
example : (parseDigits "234150999999999".toList).bind (deriveFromImsi functionShape 2) =
    some "prose-function.mnc015.mcc234.pub.3gppnetwork.org".toList := by decide

end Prose

/-! ## Clause 26: Mission Critical Services -/

namespace Mcs

/-- The Domain Name for MC Services confidentiality protection. -/
@[req "REQ-23003-26.2-001"]
def encryptedDomain : String := "mc1-encrypted.3gppnetwork.org"

/-- A SIP URI whose host part is the confidentiality domain: the user part contains a
confidentiality protected MC Services identity (constructed according to TS 24.379,
TS 24.282 or TS 24.281). -/
def protectedUri (user : List Char) : List Char :=
  "sip:".toList ++ user ++ '@' :: encryptedDomain.toList

/-- Does the URI indicate a confidentiality protected identity? Returns the user part. -/
def parseProtectedUri? (cs : List Char) : Option (List Char) := do
  let r ← stripPrefix? "sip:".toList cs
  let (u, h) ← breakAt '@' r
  if h = encryptedDomain.toList then some u else none

theorem parseProtectedUri?_protectedUri (u : List Char) (h : ∀ c ∈ u, c ≠ '@') :
    parseProtectedUri? (protectedUri u) = some u := by
  unfold parseProtectedUri? protectedUri
  rw [List.append_assoc, stripPrefix?_append]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [breakAt_append _ _ _ h]
  simp

end Mcs

/-! ## Clause 27: V2X -/

namespace V2x

/-- The V2X Control Function FQDN `v2xcontrolfunction.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def shape : Shape := ⟨["v2xcontrolfunction", "epc"], ["3gppnetwork", "org"]⟩

/-- The V2X Control Function FQDN of a PLMN, MNC and MCC coded on three digits. -/
def fqdn (p : PlmnId) : List Char := shape.text p

/-- `v2xcontrolfunction.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-27.2.2-005"]
theorem fqdn_form (p : PlmnId) :
    fqdn p = "v2xcontrolfunction.epc.mnc".toList ++ p.mnc.toChars3 ++ ".mcc".toList ++
      p.mcc.toChars ++ ".3gppnetwork.org".toList := by
  simp [fqdn, shape, Shape.text, Shape.preText, Shape.postText, dotAfter, dotBefore,
    PlmnId.labels]

/-- The MNC and the MCC of the FQDN are coded on 3 digits. -/
@[req "REQ-23003-27.2.2-006" "REQ-23003-27.2.2-007" "REQ-23003-27.2.2-008"]
theorem fqdn_digits (p : PlmnId) :
    fqdn p = "v2xcontrolfunction.epc.mnc".toList ++ p.mnc.toChars3 ++ ".mcc".toList ++
        p.mcc.toChars ++ ".3gppnetwork.org".toList ∧
      p.mnc.toChars3.length = 3 ∧ p.mcc.toChars.length = 3 := by
  refine ⟨fqdn_form p, ?_, rfl⟩
  cases p.mnc <;> rfl

/-- A two digit MNC gets one `0` on the left in the V2X Control Function FQDN. -/
@[req "REQ-23003-27.2.2-009"]
theorem fqdn_zero (mcc : Mcc) (d1 d2 : Digit) :
    fqdn ⟨mcc, .two d1 d2⟩ = "v2xcontrolfunction.epc.mnc".toList ++
      ['0', d1.toChar, d2.toChar] ++ ".mcc".toList ++ mcc.toChars ++
        ".3gppnetwork.org".toList :=
  fqdn_form ⟨mcc, .two d1 d2⟩

/-- The FQDN is composed of six labels. -/
theorem sixLabels (p : PlmnId) : (shape.labels p).length = 6 := by
  rw [Shape.labels_length]; rfl

/-- The first two labels are `v2xcontrolfunction.epc`. -/
@[req "REQ-23003-27.2.2-004"]
theorem firstTwo (p : PlmnId) :
    (shape.labels p).take 2 = ["v2xcontrolfunction".toList, "epc".toList] := rfl

/-- The last two labels are `3gppnetwork.org`. -/
@[req "REQ-23003-27.2.2-002"]
theorem lastTwo (p : PlmnId) :
    (shape.labels p).drop 4 = ["3gppnetwork".toList, "org".toList] := rfl

/-- The third and fourth labels together identify the PLMN, which is where the V2X Control
Function is located. -/
@[req "REQ-23003-27.2.2-001" "REQ-23003-27.2.2-003"]
theorem identifiesPlmn {p q : PlmnId} (hn : p.mcc = q.mcc → ¬ Mnc.Overlaps p.mnc q.mnc)
    (h1 : (shape.labels p)[2]? = (shape.labels q)[2]?)
    (h2 : (shape.labels p)[3]? = (shape.labels q)[3]?) : p = q :=
  Shape.identifies_plmn shape hn h1 h2

/-- Coding of MNC and MCC in the FQDN. -/
theorem coding (p : PlmnId) : ThreeDigitCoding p := threeDigitCoding p

/-- Clause 27.2.1: the UE uses the provisioned or pre-configured address, otherwise it
constructs the FQDN of clause 27.2.2. -/
def controlFunctionFqdn (provisioned preconfigured : Option (List Char)) (p : PlmnId) :
    List Char :=
  match provisioned with
  | some a => a
  | none => match preconfigured with
    | some a => a
    | none => shape.text p

theorem parse?_shape (p : PlmnId) :
    shape.parse? (decide (p.mnc.length = 2)) (shape.text p) = some p :=
  Shape.parse?_text _ p

/-- Example of clause 27.2.2: MCC 345 and MNC 12. -/
example : String.ofList (shape.text ⟨⟨3, 4, 5⟩, .two 1 2⟩) =
    "v2xcontrolfunction.epc.mnc012.mcc345.3gppnetwork.org" := by decide

end V2x

end FiveGLean.TS23003.Misc20to27
