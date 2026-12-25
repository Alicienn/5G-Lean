/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic

/-!
# TS 23.003 clauses 2.2, 2.3, 12.1, 12.7 and 28.2: PLMN and SNPN identities

* MCC (three decimal digits) and MNC (two or three decimal digits), clause 2.2.
* The MNC overlap rules of clause 2.2 for a geographic MCC with a mixture of
  two and three digit MNCs, and the theorem that they make the three-digit
  zero-padded MNC (used in every FQDN of the 5GC) unambiguous.
* PLMN-Id = MCC || MNC, clause 12.1.
* NID (11 hexadecimal digits: assignment mode and NID value), clause 12.7,
  and SNPN identity = PLMN-Id + NID.
* The Home Network Domain of the 5GC for a PLMN and for an SNPN, clause 28.2,
  with a parse/print round trip.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003

open FiveGLean.Spec

/-! ## MCC and MNC -/

/-- Mobile Country Code: three decimal digits. -/
structure Mcc where
  d1 : Digit
  d2 : Digit
  d3 : Digit
  deriving DecidableEq, Repr

/-- Mobile Network Code: two or three decimal digits. The length is part of
the value: `12` and `012` are different MNCs. -/
inductive Mnc where
  | two (d1 d2 : Digit)
  | three (d1 d2 d3 : Digit)
  deriving DecidableEq, Repr

namespace Mcc

/-- The three digits of the MCC. -/
def digits (m : Mcc) : List Digit := [m.d1, m.d2, m.d3]

/-- The MCC printed as three digits. -/
def toChars (m : Mcc) : List Char := digitsToChars m.digits

/-- Reads exactly three digits. -/
def parse? (cs : List Char) : Option Mcc :=
  match parseDigits cs with
  | some [a, b, c] => some ⟨a, b, c⟩
  | _ => none

theorem parse?_toChars (m : Mcc) : parse? m.toChars = some m := by
  simp [parse?, toChars, digits, parseDigits_digitsToChars]

theorem toChars_of_parse? {cs : List Char} {m : Mcc} (h : parse? cs = some m) :
    m.toChars = cs := by
  unfold parse? at h
  split at h
  · rename_i a b c hp
    cases h
    exact digitsToChars_of_parseDigits hp
  · cases h

/-- The MCC as a number `0..999`. -/
def value (m : Mcc) : Nat := ofDigitsBE 10 m.digits

end Mcc

namespace Mnc

/-- The significant digits of the MNC (two or three). -/
def digits : Mnc → List Digit
  | two a b => [a, b]
  | three a b c => [a, b, c]

/-- Number of digits of the MNC. -/
def length (m : Mnc) : Nat := m.digits.length

/-- The MNC printed with its own length (two or three digits). -/
def toChars (m : Mnc) : List Char := digitsToChars m.digits

/-- The MNC as three digits: a two digit MNC gets one `0` inserted at the left
side (clause 28.2 and every 5GC FQDN). -/
@[req "REQ-23003-28.2-002"]
def padded : Mnc → List Digit
  | two a b => [0, a, b]
  | three a b c => [a, b, c]

/-- The padded MNC printed as three digits. -/
def toChars3 (m : Mnc) : List Char := digitsToChars m.padded

/-- Reads two or three digits as an MNC. -/
def parse? (cs : List Char) : Option Mnc :=
  match parseDigits cs with
  | some [a, b] => some (two a b)
  | some [a, b, c] => some (three a b c)
  | _ => none

theorem parse?_toChars (m : Mnc) : parse? m.toChars = some m := by
  cases m <;> simp [parse?, toChars, digits, parseDigits_digitsToChars]

theorem toChars_of_parse? {cs : List Char} {m : Mnc} (h : parse? cs = some m) :
    m.toChars = cs := by
  unfold parse? at h
  split at h
  · rename_i a b hp; cases h; exact digitsToChars_of_parseDigits hp
  · rename_i a b c hp; cases h; exact digitsToChars_of_parseDigits hp
  · cases h

/-- Reads the three-digit padded form. The length of the MNC is not recoverable
from the padded form alone, so the reader is told whether the MNC has two
digits (for instance from the configuration of the MCC, clause 2.2 NOTE 1). -/
def parse3? (isTwoDigit : Bool) (cs : List Char) : Option Mnc :=
  match parseDigits cs with
  | some [a, b, c] => if isTwoDigit then (if a = 0 then some (two b c) else none)
                      else some (three a b c)
  | _ => none

theorem length_padded (m : Mnc) : m.padded.length = 3 := by cases m <;> rfl

theorem parse3?_toChars3 (m : Mnc) :
    parse3? (decide (m.length = 2)) m.toChars3 = some m := by
  cases m <;> simp [parse3?, toChars3, padded, length, digits, parseDigits_digitsToChars]

/-- Padding alone is not injective: MNC `12` and MNC `012` have the same
three-digit form. This is why clause 2.2 forbids such overlaps. -/
theorem padded_not_injective : ¬ Function.Injective padded := by
  intro h
  have := @h (two 1 2) (three 0 1 2) rfl
  cases this

/-- Two MNCs overlap in the sense of clause 2.2: a three digit MNC that starts
with the two digits of a two digit MNC (e.g. 12 and 123), or a three digit MNC
that is a two digit MNC with a leading `0` (e.g. 012 and 12). -/
def Overlaps : Mnc → Mnc → Prop
  | two a b, three c d e => (a = c ∧ b = d) ∨ (c = 0 ∧ d = a ∧ e = b)
  | three c d e, two a b => (a = c ∧ b = d) ∨ (c = 0 ∧ d = a ∧ e = b)
  | _, _ => False

/-- The three digit MNC with the same coding: `0` inserted at the left side of a two digit one. -/
def widen : Mnc → Mnc
  | two a b => three 0 a b
  | three a b c => three a b c

theorem toChars3_widen (m : Mnc) : m.widen.toChars3 = m.toChars3 := by cases m <;> rfl

theorem eq_of_widen_eq {m n : Mnc} (h : m.widen = n.widen) (hn : ¬ Overlaps m n) : m = n := by
  cases m <;> cases n <;> simp_all [widen, Overlaps]

theorem widen_eq_of_toChars3_eq {m n : Mnc} (h : m.toChars3 = n.toChars3) : m.widen = n.widen := by
  have hp : m.padded = n.padded := digitsToChars_injective h
  cases m <;> cases n <;> simp_all [widen, padded]

end Mnc

/-- An assignment of MNCs within one geographic MCC area, possibly mixing two
and three digit MNCs. -/
structure MncAllocation where
  mcc : Mcc
  mncs : List Mnc

/-- Clause 2.2: if a mixture of two and three digit MNCs is applied,
overlapped MNCs shall not be used. -/
@[req "REQ-23003-2.2-001" "REQ-23003-2.2-002" "REQ-23003-2.2-003"]
def MncAllocation.NoOverlap (a : MncAllocation) : Prop :=
  ∀ m ∈ a.mncs, ∀ n ∈ a.mncs, ¬ Mnc.Overlaps m n

/-- Literal reading of the second exclusion of clause 2.2: a three digit MNC
`0xy` must not coexist with the two digit MNC `xy`. -/
theorem Mnc.overlaps_leading_zero (x y : Digit) :
    Mnc.Overlaps (Mnc.two x y) (Mnc.three 0 x y) := by
  simp [Mnc.Overlaps]

/-- In an allocation without overlaps, the three digit padded MNC determines
the MNC: the zero-padded FQDN labels of the 5GC are unambiguous. -/
theorem MncAllocation.padded_injOn (a : MncAllocation) (h : a.NoOverlap)
    {m n : Mnc} (hm : m ∈ a.mncs) (hn : n ∈ a.mncs) (he : m.padded = n.padded) : m = n := by
  have hmn := h m hm n hn
  cases m <;> cases n <;> simp_all [Mnc.padded, Mnc.Overlaps]

/-- Clause 2.3: IMSI digits are decimal and the MCC/MNC are disjoint from
the MSIN. A PLMN in a country should not reuse the MNC of another PLMN
(recommendation, modelled as a predicate over an operator registry: country, MNC,
PLMN; the country is not the MCC, a country may have several). -/
@[req "REQ-23003-2.3-003"]
def UniqueMncPerCountry {C : Type} (registry : List (C × Mnc × Nat)) : Prop :=
  ∀ e ∈ registry, ∀ f ∈ registry, e.1 = f.1 → e.2.1 = f.2.1 → e.2.2 = f.2.2

/-! ## PLMN identity -/

/-- PLMN-Id = MCC || MNC (clause 12.1). -/
structure PlmnId where
  mcc : Mcc
  mnc : Mnc
  deriving DecidableEq, Repr

namespace PlmnId

/-- The PLMN-Id with its MNC coded on three digits. -/
def widen (p : PlmnId) : PlmnId := ⟨p.mcc, p.mnc.widen⟩

/-- PLMN-Ids with the same three digit coding are equal when the MNCs of one MCC do not
overlap (clause 2.2). -/
theorem eq_of_widen_eq {p q : PlmnId} (hn : p.mcc = q.mcc → ¬ Mnc.Overlaps p.mnc q.mnc)
    (h : p.widen = q.widen) : p = q := by
  obtain ⟨c, m⟩ := p
  obtain ⟨d, n⟩ := q
  simp only [widen, PlmnId.mk.injEq] at h
  obtain ⟨rfl, hm⟩ := h
  rw [Mnc.eq_of_widen_eq hm (hn rfl)]

/-- MCC and MNC keep the field sizes of the earlier 3GPP systems: three digits for the
MCC, two or three for the MNC. -/
@[req "REQ-23003-2.10.1-008"]
theorem fieldSizes (p : PlmnId) :
    p.mcc.digits.length = 3 ∧ (p.mnc.digits.length = 2 ∨ p.mnc.digits.length = 3) := by
  obtain ⟨⟨a, b, c⟩, mnc⟩ := p
  cases mnc <;> simp [Mcc.digits, Mnc.digits]

/-- The PLMN-Id as its digit string MCC || MNC (5 or 6 digits). -/
def digits (p : PlmnId) : List Digit := p.mcc.digits ++ p.mnc.digits

/-- `mnc<MNC>.mcc<MCC>` with the MNC padded to three digits: the common suffix
of every 3gppnetwork.org name of TS 23.003. -/
def labels (p : PlmnId) : List Char :=
  "mnc".toList ++ p.mnc.toChars3 ++ ".mcc".toList ++ p.mcc.toChars

/-- Reads `mnc<3 digits>.mcc<3 digits>`, given whether the MNC has 2 digits. -/
def parseLabels? (isTwoDigit : Bool) (cs : List Char) : Option PlmnId := do
  let r ← stripPrefix? "mnc".toList cs
  let mnc ← Mnc.parse3? isTwoDigit (r.take 3)
  let r ← stripPrefix? ".mcc".toList (r.drop 3)
  let mcc ← Mcc.parse? r
  pure ⟨mcc, mnc⟩

theorem parseLabels?_labels (p : PlmnId) :
    parseLabels? (decide (p.mnc.length = 2)) p.labels = some p := by
  obtain ⟨mcc, mnc⟩ := p
  have h3 : (Mnc.toChars3 mnc).length = 3 := by
    simp [Mnc.toChars3, digitsToChars_length, Mnc.length_padded]
  simp only [parseLabels?, labels, List.append_assoc, stripPrefix?_append, Option.bind_eq_bind,
    Option.bind_some]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
    List.nil_append, Mnc.parse3?_toChars3]
  rw [stripPrefix?_append]
  simp [Mcc.parse?_toChars]

end PlmnId

/-! ## SNPN: Network Identifier (clause 12.7) -/

/-- NID assignment mode (one hexadecimal digit). Values 0, 1 and 2 are
defined; the others are spare. -/
inductive NidAssignmentMode where
  /-- Coordinated assignment, option 1: the NID is globally unique. -/
  | coordinatedGlobal
  /-- Self-assignment. -/
  | selfAssigned
  /-- Coordinated assignment, option 2: NID + PLMN-Id is globally unique. -/
  | coordinatedWithPlmn
  /-- Spare value `3..15`. -/
  | spare (v : Fin 16) (isSpare : 3 ≤ v.val)
  deriving DecidableEq

/-- The 4-bit code of an assignment mode: self-assignment is encoded by the value 1. -/
@[req "REQ-23003-12.7.3-002"]
def NidAssignmentMode.code : NidAssignmentMode → Fin 16
  | coordinatedGlobal => 0
  | selfAssigned => 1
  | coordinatedWithPlmn => 2
  | spare v _ => v

/-- Decodes an assignment mode. -/
def NidAssignmentMode.ofCode (v : Fin 16) : NidAssignmentMode :=
  if _h0 : v.val = 0 then coordinatedGlobal
  else if _h1 : v.val = 1 then selfAssigned
  else if _h2 : v.val = 2 then coordinatedWithPlmn
  else spare v (by omega)

theorem NidAssignmentMode.ofCode_code (m : NidAssignmentMode) : ofCode m.code = m := by
  cases m with
  | spare v h =>
    show ofCode v = spare v h
    unfold ofCode
    rw [dite_eq_right (show ¬ v.val = 0 by omega), dite_eq_right (show ¬ v.val = 1 by omega),
      dite_eq_right (show ¬ v.val = 2 by omega)]
  | _ => rfl

/-- Network Identifier: 11 hexadecimal digits, one for the assignment mode and
ten (40 bits) for the NID value. -/
@[req "REQ-23003-12.7.1-001"]
structure Nid where
  mode : Fin 16
  value : Fin (2 ^ 40)
  deriving DecidableEq, Repr

namespace Nid

/-- The assignment mode of the NID. -/
def assignmentMode (n : Nid) : NidAssignmentMode := NidAssignmentMode.ofCode n.mode

/-- The NID as 11 lower-case hexadecimal digits. -/
def toChars (n : Nid) : List Char := hexFixed 1 n.mode.val ++ hexFixed 10 n.value.val

/-- Reads 11 hexadecimal digits. -/
def parse? (cs : List Char) : Option Nid := do
  let m ← parseHexFixed 1 (cs.take 1)
  let v ← parseHexFixed 10 (cs.drop 1)
  if h : m < 16 ∧ v < 2 ^ 40 then some ⟨⟨m, h.1⟩, ⟨v, h.2⟩⟩ else none

theorem parse?_toChars (n : Nid) : parse? n.toChars = some n := by
  obtain ⟨⟨m, hm⟩, ⟨v, hv⟩⟩ := n
  have h40 : (2 : Nat) ^ 40 = 16 ^ 10 := rfl
  have hv' : v < 16 ^ 10 := h40 ▸ hv
  simp [parse?, toChars, parseHexFixed_hexFixed 1 m (by simpa using hm),
    parseHexFixed_hexFixed 10 v hv', hm]
  exact hv

/-- For assignment mode 0, the NID value is a NID PEN (IANA private enterprise
number, 8 hexadecimal digits = 32 bits) followed by a NID code (2 hexadecimal
digits = 8 bits) (clause 12.7.2). -/
def pen (n : Nid) : Nat := n.value.val / 2 ^ 8

/-- The NID code of an assignment mode 0 NID. -/
def code (n : Nid) : Nat := n.value.val % 2 ^ 8

/-- Builds an assignment mode 0 NID from a PEN and a NID code. -/
def ofPen (pen : Fin (2 ^ 32)) (code : Fin (2 ^ 8)) : Nid :=
  ⟨0, ⟨pen.val * 2 ^ 8 + code.val, by omega⟩⟩

theorem pen_ofPen (p : Fin (2 ^ 32)) (c : Fin (2 ^ 8)) : (ofPen p c).pen = p.val := by
  simp only [pen, ofPen]; omega

theorem code_ofPen (p : Fin (2 ^ 32)) (c : Fin (2 ^ 8)) : (ofPen p c).code = c.val := by
  simp only [code, ofPen]; omega

end Nid

/-- The self-assignment model should not be used when the UE accesses the SNPN
with credentials from a Credentials Holder via an AAA server. -/
@[req "REQ-23003-12.7.1-002"]
def NidRecommended (usesCredentialsHolderViaAaa : Bool) (n : Nid) : Prop :=
  usesCredentialsHolderViaAaa = true → n.assignmentMode ≠ .selfAssigned

/-- SNPN identity: PLMN-Id and NID (clause 12.7). The Group ID for Network
Selection (GIN) has the same structure (clause 12.7.3): MCC, MNC and a 44-bit NID. -/
@[req "REQ-23003-12.7.3-001"]
structure SnpnId where
  plmn : PlmnId
  nid : Nid
  deriving DecidableEq, Repr

/-- Group ID for Network Selection: MCC, MNC and a 44-bit NID. -/
abbrev Gin := SnpnId

/-! ## Home Network Domain (clause 28.2) -/

/-- `5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.2-001"]
def homeNetworkDomain (p : PlmnId) : List Char :=
  "5gc.".toList ++ p.labels ++ ".3gppnetwork.org".toList

/-- `5gc.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def snpnHomeNetworkDomain (s : SnpnId) : List Char :=
  "5gc.nid".toList ++ s.nid.toChars ++ ".".toList ++ s.plmn.labels ++ ".3gppnetwork.org".toList

/-- In the SNPN Home Network Domain the MNC and MCC are encoded on 3 digits, a 2 digit MNC
getting a `0` at the left side, and the NID as 11 hexadecimal digits. -/
@[req "REQ-23003-28.2-004"]
theorem snpnHomeNetworkDomain_encoding (x : SnpnId) (mcc : Mcc) (d e : Digit) (nid : Nid) :
    x.plmn.mnc.toChars3.length = 3 ∧ x.plmn.mcc.toChars.length = 3 ∧
    snpnHomeNetworkDomain ⟨⟨mcc, .two d e⟩, nid⟩ = "5gc.nid".toList ++
      (hexFixed 1 nid.mode.val ++ hexFixed 10 nid.value.val) ++ ".mnc".toList ++
      ['0', d.toChar, e.toChar] ++ ".mcc".toList ++ mcc.toChars ++ ".3gppnetwork.org".toList ∧
    (hexFixed 1 nid.mode.val ++ hexFixed 10 nid.value.val).length = 11 := by
  refine ⟨?_, ?_, ?_, by simp⟩
  · cases x.plmn.mnc <;> rfl
  · rfl
  · simp [snpnHomeNetworkDomain, PlmnId.labels, Nid.toChars, Mnc.toChars3, Mnc.padded,
      digitsToChars, show Digit.toChar 0 = '0' from rfl]

/-- The Home Network Domain of an SNPN used by an NF: the one pre-configured in
the NF if there is one, otherwise the structured one. A pre-configured value has to be
a domain name in the RFC 1035 / RFC 1123 format. -/
@[req "REQ-23003-28.2-003"]
def snpnHomeNetworkDomainFor (preconfigured : Option {d : List Char // isDomainName d = true})
    (s : SnpnId) : List Char :=
  (preconfigured.map Subtype.val).getD (snpnHomeNetworkDomain s)

/-- The example of clause 28.2: MCC 345, MNC 12. -/
example : String.ofList (homeNetworkDomain ⟨⟨3, 4, 5⟩, .two 1 2⟩) =
    "5gc.mnc012.mcc345.3gppnetwork.org" := by decide

/-- The SNPN example of clause 28.2: NID 000007ed9d5 (mode 0, PEN 00007ed9,
NID code d5). -/
example : String.ofList (snpnHomeNetworkDomain
    ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, Nid.ofPen ⟨32473, by decide⟩ ⟨0xd5, by decide⟩⟩) =
    "5gc.nid000007ed9d5.mnc012.mcc345.3gppnetwork.org" := by decide

/-- The examples are valid RFC 1035 / RFC 1123 domain names. -/
example : isDomainName (homeNetworkDomain ⟨⟨3, 4, 5⟩, .two 1 2⟩) := by decide

/-- Different PLMNs with MNCs of the same length have different home network
domains. -/
theorem homeNetworkDomain_injective {p q : PlmnId} (hl : p.mnc.length = q.mnc.length)
    (h : homeNetworkDomain p = homeNetworkDomain q) : p = q := by
  have hp := PlmnId.parseLabels?_labels p
  have hq := PlmnId.parseLabels?_labels q
  simp only [homeNetworkDomain, List.append_assoc, List.append_cancel_left_eq] at h
  have hlab : p.labels = q.labels := by
    have hlen : p.labels.length = q.labels.length := by
      simp [PlmnId.labels, Mnc.toChars3, Mcc.toChars, digitsToChars_length, Mnc.length_padded,
        Mcc.digits]
    exact List.append_inj_left h hlen
  rw [hlab, hl] at hp
  exact Option.some.inj (hp.symm.trans hq)

end FiveGLean.TS23003
