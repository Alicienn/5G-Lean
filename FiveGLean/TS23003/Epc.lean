/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn
import FiveGLean.TS23003.EpcFqdn
import FiveGLean.TS23003.EpcNai
import FiveGLean.TS23003.FqdnCodec

/-!
# TS 23.003 clause 19 (Evolved Packet Core): identifiers other than FQDNs and NAIs

The FQDN formats of clause 19.2 and 19.4.2 are in `FiveGLean.TS23003.EpcFqdn` and the NAI
formats of clause 19.3 in `FiveGLean.TS23003.EpcNai`; both are re-exported by this module.

Clauses covered here: 19.4.3 (service parameter names of the S-NAPTR procedures), 19.5
(Access Network Identity), 19.6 (ECGI, ECI, global eNodeB-ID), 19.7.2 (External Identifier),
19.7.3 (External Group Identifier), 19.8 (TWAN Operator Name), 19.9 (IMSI-Group Identifier),
19.10 (Presence Reporting Area Identifier), 19.11 (DCN-ID). Clause 19.6A (NCGI) is
formalized elsewhere.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Epc

open FiveGLean.Spec

/-! ## 19.6 E-UTRAN Cell Global Identification -/

/-- E-UTRAN Cell Identity: fixed length of 28 bits, coded on seven hexadecimal digits. -/
abbrev Eci := Fin (2 ^ 28)

/-- The ECI coded in full hexadecimal representation (7 digits). -/
@[req "REQ-23003-19.6-002"]
def Eci.toChars (e : Eci) : List Char := hexFixed 7 e.val

theorem Eci.toChars_length (e : Eci) : e.toChars.length = 7 := by simp [Eci.toChars]

/-- The ECI of a macro eNodeB cell: 20 bits of eNodeB-ID followed by 8 bits of cell identity
(TS 36.300); the exact coding is the responsibility of each operator. -/
def Eci.ofMacro (enb : Fin (2 ^ 20)) (cell : Fin (2 ^ 8)) : Eci :=
  ⟨enb.val * 2 ^ 8 + cell.val, by omega⟩

/-- The eNodeB-ID part (20 bits) of an ECI. -/
def Eci.macroEnb (e : Eci) : Fin (2 ^ 20) := ⟨e.val / 2 ^ 8, by have := e.isLt; omega⟩

/-- The cell identity part (8 bits) of an ECI. -/
def Eci.cellId (e : Eci) : Fin (2 ^ 8) := ⟨e.val % 2 ^ 8, by omega⟩

theorem Eci.ofMacro_macroEnb_cellId (e : Eci) : Eci.ofMacro e.macroEnb e.cellId = e := by
  apply Fin.ext; simp only [Eci.ofMacro, Eci.macroEnb, Eci.cellId]; omega

theorem Eci.macroEnb_ofMacro (a : Fin (2 ^ 20)) (c : Fin (2 ^ 8)) :
    (Eci.ofMacro a c).macroEnb = a := by
  apply Fin.ext; simp only [Eci.ofMacro, Eci.macroEnb]; omega

theorem Eci.cellId_ofMacro (a : Fin (2 ^ 20)) (c : Fin (2 ^ 8)) :
    (Eci.ofMacro a c).cellId = c := by
  apply Fin.ext; simp only [Eci.ofMacro, Eci.cellId]; omega

/-- The E-UTRAN Cell Global Identification: PLMN-Id concatenated with the ECI. -/
structure Ecgi where
  plmn : PlmnId
  eci : Eci
  deriving DecidableEq

namespace Ecgi

/-- The ECGI as the digits of the PLMN-Id (5 or 6) followed by the ECI (7 hexadecimal digits). -/
def toChars (e : Ecgi) : List Char := digitsToChars e.plmn.digits ++ e.eci.toChars

/-- Reads an ECGI; the flag tells whether the MNC has two digits. -/
def parse? (two : Bool) (cs : List Char) : Option Ecgi :=
  let k := if two then 5 else 6
  match parseDigits (cs.take k), parseHexFixed 7 (cs.drop k) with
  | some ds, some v =>
    match imsiPlmn? ds two with
    | some p => if h : v < 2 ^ 28 then some ⟨p, ⟨v, h⟩⟩ else none
    | none => none
  | _, _ => none

end Ecgi

theorem imsiPlmn?_plmnDigits (p : PlmnId) :
    imsiPlmn? p.digits (decide (p.mnc.length = 2)) = some p := by
  obtain ⟨⟨a, b, c⟩, mnc⟩ := p
  cases mnc <;> simp [imsiPlmn?, PlmnId.digits, Mcc.digits, Mnc.digits, Mnc.length]

theorem Ecgi.parse?_toChars (e : Ecgi) :
    Ecgi.parse? (decide (e.plmn.mnc.length = 2)) e.toChars = some e := by
  obtain ⟨p, eci⟩ := e
  have hlen : (digitsToChars p.digits).length = (if decide (p.mnc.length = 2) then 5 else 6) := by
    obtain ⟨⟨a, b, c⟩, mnc⟩ := p
    cases mnc <;> simp [digitsToChars_length, PlmnId.digits, Mcc.digits, Mnc.digits, Mnc.length]
  have hh := parseHexFixed_hexFixed 7 eci.val (by simp)
  unfold Ecgi.parse? Ecgi.toChars Eci.toChars
  simp only []
  rw [List.take_left' hlen, List.drop_left' hlen, parseDigits_digitsToChars, hh]
  simp only [imsiPlmn?_plmnDigits]
  simp [eci.isLt]

/-- The ECI is part of the identity: two ECGIs with the same PLMN-Id and the same ECI are
equal, so an ECGI allocation is globally unique when the (PLMN-Id, ECI) pairs are. -/
theorem Ecgi.ext_iff' (a b : Ecgi) : a = b ↔ a.plmn = b.plmn ∧ a.eci = b.eci := by
  cases a; cases b; simp

/-- An allocation of cells is globally unique when no two cells share an ECGI. -/
def EcgiGloballyUnique (cells : List Ecgi) : Prop := cells.Nodup

/-- The ECGI is composed of the PLMN Identifier and the ECI, and it is globally
unique: no two cells of the allocation have both in common. -/
@[req "REQ-23003-19.6-001"]
theorem ecgiGloballyUnique_iff (cells : List Ecgi) :
    EcgiGloballyUnique cells ↔
      cells.Pairwise (fun a b => ¬(a.plmn = b.plmn ∧ a.eci = b.eci)) := by
  have e : ∀ a b : Ecgi, a ≠ b ↔ ¬(a.plmn = b.plmn ∧ a.eci = b.eci) := by
    intro a b
    obtain ⟨p, c⟩ := a
    obtain ⟨q, d⟩ := b
    simp
  unfold EcgiGloballyUnique List.Nodup
  exact ⟨List.Pairwise.imp (fun h => (e _ _).1 h), List.Pairwise.imp (fun h => (e _ _).2 h)⟩

/-- The Global eNodeB-ID: MCC, MNC and eNodeB-ID. Its MCC and MNC are those of the ECGI of the
cells of the eNodeB. -/
structure GlobalEnbId where
  plmn : PlmnId
  enb : EnbId
  deriving DecidableEq

/-- The Global eNodeB-ID of the eNodeB that serves a macro cell. -/
def Ecgi.globalEnb (e : Ecgi) : GlobalEnbId :=
  ⟨e.plmn, ⟨e.eci.macroEnb.val, by have := e.eci.macroEnb.isLt; omega⟩⟩

theorem Ecgi.globalEnb_plmn (e : Ecgi) : e.globalEnb.plmn = e.plmn := rfl

/-- The Global eNodeB-ID FQDN of the eNodeB of a cell. -/
def GlobalEnbId.fqdn (g : GlobalEnbId) : List Char := enbFqdn.toChars ⟨g.plmn, g.enb⟩

/-- Example: ECGI of PLMN 345/12 with ECI 0x0ABCD01 (eNodeB-ID 0x0ABCD, cell 0x01). -/
example : String.ofList (Ecgi.toChars ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, ⟨0x0ABCD01, by decide⟩⟩) =
    "345120abcd01" := by decide

example : String.ofList (Ecgi.globalEnb ⟨⟨⟨3, 4, 5⟩, .two 1 2⟩, ⟨0x0ABCD01, by decide⟩⟩).fqdn =
    "enbabcd.enb.epc.mnc012.mcc345.3gppnetwork.org" := by decide

#guard (Ecgi.parse? true "345120abcd01".toList).map (·.eci.val) = some 0x0ABCD01

/-! ## 19.5 Access Network Identity -/

/-- The encoding of the Access Network Identity is specified within 3GPP, while the
definition of the identity of each non-3GPP access network is the responsibility of the
corresponding standardisation organisation (`A` is the type of those definitions). -/
structure AccessNetworkIdentityEncoding (A : Type) where
  /-- The 3GPP encoding as octets. -/
  encode : A → List (Fin 256)
  /-- Distinct identities have distinct encodings. -/
  injective : Function.Injective encode

/-! ## 19.7.2 and 19.7.3 External Identifier and External Group Identifier -/

/-- `local@domain`, with a Local Identifier and a Domain Identifier (TS 23.682). The Domain
Identifier is an Internet domain name made of valid DNS labels. -/
structure LocalAtDomain where
  localId : List Char
  domainLabels : List Label
  localNoAt : ∀ c ∈ localId, c ≠ '@'
  domainNe : domainLabels ≠ []
  domainValid : VL domainLabels

namespace LocalAtDomain

/-- The identifier as characters. -/
def toChars (x : LocalAtDomain) : List Char := x.localId ++ '@' :: joinSep '.' x.domainLabels

/-- The identifier as an NAI. -/
def toNai (x : LocalAtDomain) : Nai := ⟨x.localId, joinSep '.' x.domainLabels⟩

theorem toNai_wf (x : LocalAtDomain) : x.toNai.Wf :=
  ⟨x.localNoAt, fun c hc => (noAt_of_VL x.domainValid c hc).1⟩

/-- Reads `local@domain`. -/
def parse? (cs : List Char) : Option LocalAtDomain :=
  match Nai.parse? cs with
  | some n =>
    if h : (∀ c ∈ n.user, c ≠ '@') ∧ splitSep '.' n.realm ≠ [] ∧ VL (splitSep '.' n.realm) then
      some ⟨n.user, splitSep '.' n.realm, h.1, h.2.1, h.2.2⟩
    else none
  | none => none

theorem parse?_toChars (x : LocalAtDomain) : parse? x.toChars = some x := by
  obtain ⟨l, d, h1, h2, h3⟩ := x
  have hdf : ∀ x ∈ d, ∀ c ∈ x, c ≠ '.' := fun x hx => isDnsLabel_dotFree (h3 x hx)
  have hsp := splitSep_joinSep '.' d h2 hdf
  have hp := Nai.parse?_toChars (Nai.mk l (joinSep '.' d)) (toNai_wf ⟨l, d, h1, h2, h3⟩)
  have hc : toChars ⟨l, d, h1, h2, h3⟩ = (Nai.mk l (joinSep '.' d)).toChars := rfl
  rw [hc]
  unfold parse?
  rw [hp]
  simp only [hsp]
  simp [h2, h3]
  exact h1

end LocalAtDomain

/-- The External Identifier `username@realm`: the username part contains a Local Identifier
and the realm part a Domain Identifier (TS 23.682). -/
structure ExternalIdentifier where
  id : LocalAtDomain

/-- The External Group Identifier `groupname@realm`. -/
structure ExternalGroupIdentifier where
  id : LocalAtDomain

/-- The realm part of an External Identifier, after the `@`, contains a Domain
Identifier: a non empty Internet domain name. -/
@[req "REQ-23003-19.7.2-004"]
theorem externalIdentifier_realm (x : ExternalIdentifier) :
    x.id.toChars = x.id.localId ++ '@' :: joinSep '.' x.id.domainLabels ∧
      x.id.domainLabels ≠ [] ∧ VL x.id.domainLabels :=
  ⟨rfl, x.id.domainNe, x.id.domainValid⟩

/-- The realm part of an External Group Identifier, after the `@`, contains a
Domain Identifier: a non empty Internet domain name. -/
@[req "REQ-23003-19.7.3-003"]
theorem externalGroupIdentifier_realm (x : ExternalGroupIdentifier) :
    x.id.toChars = x.id.localId ++ '@' :: joinSep '.' x.id.domainLabels ∧
      x.id.domainLabels ≠ [] ∧ VL x.id.domainLabels :=
  ⟨rfl, x.id.domainNe, x.id.domainValid⟩

/-- The External Identifier has the form `username@realm` of clause 2.1 of IETF RFC 4282,
so its username part, the Local Identifier, is not empty. -/
@[req "REQ-23003-19.7.2-002" "REQ-23003-19.7.2-003"]
def ExternalIdentifier.Conforms (x : ExternalIdentifier) : Prop :=
  FiveGLean.TS23003.Wlan.IsNaiForm x.id.toChars

/-- The External Group Identifier has the form `groupname@realm` of clause 2.1 of IETF
RFC 4282, so its groupname part, the Local Identifier, is not empty. -/
@[req "REQ-23003-19.7.3-001" "REQ-23003-19.7.3-002"]
def ExternalGroupIdentifier.Conforms (x : ExternalGroupIdentifier) : Prop :=
  FiveGLean.TS23003.Wlan.IsNaiForm x.id.toChars

/-- A subscription associated to an IMSI may have one or several External Identifiers. -/
@[req "REQ-23003-19.7.2-001"]
structure ExternalIdSubscription where
  imsi : List Digit
  externalIds : List ExternalIdentifier

/-- The Domain Identifier shall be a duly registered Internet domain name (clause 4 of IETF
RFC 4282); registration is an external fact given by the predicate `registered`. -/
@[req "REQ-23003-19.7.2-005" "REQ-23003-19.7.3-004"]
def DomainRegistered (registered : List Label → Prop) (x : LocalAtDomain) : Prop :=
  registered x.domainLabels

/-- An External Identifier is valid when its Domain Identifier is registered. -/
def ExternalIdentifier.Valid (registered : List Label → Prop) (e : ExternalIdentifier) : Prop :=
  DomainRegistered registered e.id

/-- Example: `user1@example.com`. -/
example : String.ofList (LocalAtDomain.toChars
    ⟨"user1".toList, ["example".toList, "com".toList], by decide, by decide, by decide⟩) =
    "user1@example.com" := by decide

/-! ## 19.8 TWAN Operator Name -/

/-- The TWAN Operator Name is a realm in the form of an Internet domain name: labels of
letters, digits and hyphens, beginning and ending with a letter or a digit. -/
def TwanOperatorName : Type := {ls : List Label // ls ≠ [] ∧ VL ls}

/-- Each label of a TWAN Operator Name consists of letters, digits and hyphens, and
begins and ends with a letter or a digit. -/
@[req "REQ-23003-19.8-002" "REQ-23003-19.8-003"]
theorem TwanOperatorName.labels (t : TwanOperatorName) : ∀ l ∈ t.val,
    (∀ c ∈ l, c.isAlphanum = true ∨ c = '-') ∧
      ∃ a z, l.head? = some a ∧ l.getLast? = some z ∧
        a.isAlphanum = true ∧ z.isAlphanum = true :=
  VL.labels t.property.2

instance : DecidableEq TwanOperatorName := inferInstanceAs (DecidableEq (Subtype _))

namespace TwanOperatorName

def toChars (t : TwanOperatorName) : List Char := joinSep '.' t.val

/-- The name is encoded as a realm in the form of an Internet domain name: besides the label
rules, the whole name is at most 255 octets long (IETF RFC 1035). -/
@[req "REQ-23003-19.8-001"]
def IsInternetDomainName (t : TwanOperatorName) : Prop :=
  FiveGLean.TS23003.Fqdn.IsFqdn t.toChars

def parse? (cs : List Char) : Option TwanOperatorName :=
  if h : splitSep '.' cs ≠ [] ∧ VL (splitSep '.' cs) then some ⟨splitSep '.' cs, h⟩ else none

theorem parse?_toChars (t : TwanOperatorName) : parse? t.toChars = some t := by
  obtain ⟨ls, h1, h2⟩ := t
  have hdf : ∀ x ∈ ls, ∀ c ∈ x, c ≠ '.' := fun x hx => isDnsLabel_dotFree (h2 x hx)
  have hsp := splitSep_joinSep '.' ls h1 hdf
  unfold parse? toChars
  simp only [hsp]
  simp [h1, h2]

end TwanOperatorName

example : (TwanOperatorName.parse? "operator.com".toList).isSome = true := by decide

/-! ## 19.9 IMSI-Group Identifier -/

/-- The IMSI-Group Identifier: a Group Service Identifier (4 octets), the MCC and MNC of the
home PLMN, and a Local Group Id of up to 10 octets assigned by the network operator. -/
@[req "REQ-23003-19.9-001" "REQ-23003-19.9-002"]
structure ImsiGroupId where
  service : Fin (2 ^ 32)
  plmn : PlmnId
  localGroup : { l : List (Fin 256) // l.length ≤ 10 }
  deriving DecidableEq

namespace ImsiGroupId

/-- Octets printed as two hexadecimal digits each. -/
def octetsToChars (l : List (Fin 256)) : List Char := l.flatMap (fun b => hexFixed 2 b.val)

/-- Reads `k` octets from pairs of hexadecimal digits. -/
def parseOctets : Nat → List Char → Option (List (Fin 256))
  | 0, [] => some []
  | 0, _ :: _ => none
  | k + 1, cs =>
    match parseHexFixed 2 (cs.take 2), parseOctets k (cs.drop 2) with
    | some n, some rest => if h : n < 256 then some (⟨n, h⟩ :: rest) else none
    | _, _ => none

theorem octetsToChars_length (l : List (Fin 256)) : (octetsToChars l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [octetsToChars, hexFixed_length] at ih ⊢; omega

theorem parseOctets_octetsToChars (l : List (Fin 256)) :
    parseOctets l.length (octetsToChars l) = some l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have h := parseHexFixed_hexFixed 2 b.val (by simp)
    have e : octetsToChars (b :: l) = hexFixed 2 b.val ++ octetsToChars l := by
      simp [octetsToChars]
    have hl : (hexFixed 2 b.val).length = 2 := hexFixed_length _ _
    simp only [List.length_cons, parseOctets, e, List.take_left' hl, List.drop_left' hl, h, ih]
    simp [b.isLt]

/-- The Local Group Id printed as hexadecimal octets. -/
def toChars (g : ImsiGroupId) : List Char :=
  hexFixed 8 g.service.val ++ digitsToChars g.plmn.digits ++ octetsToChars g.localGroup.val

/-- Reads an IMSI-Group Identifier; the flag tells whether the MNC has two digits. -/
def parse? (two : Bool) (cs : List Char) : Option ImsiGroupId :=
  let k := if two then 5 else 6
  let r := cs.drop 8
  match parseHexFixed 8 (cs.take 8), imsiPlmn? ((parseDigits (r.take k)).getD []) two,
      parseOctets ((r.drop k).length / 2) (r.drop k) with
  | some v, some p, some l =>
    if h : v < 2 ^ 32 ∧ l.length ≤ 10 then some ⟨⟨v, h.1⟩, p, ⟨l, h.2⟩⟩ else none
  | _, _, _ => none

theorem parse?_toChars (g : ImsiGroupId) :
    parse? (decide (g.plmn.mnc.length = 2)) g.toChars = some g := by
  obtain ⟨v, p, l, hl⟩ := g
  have hlen : (digitsToChars p.digits).length = (if decide (p.mnc.length = 2) then 5 else 6) := by
    obtain ⟨⟨a, b, c⟩, mnc⟩ := p
    cases mnc <;> simp [digitsToChars_length, PlmnId.digits, Mcc.digits, Mnc.digits, Mnc.length]
  have hv := parseHexFixed_hexFixed 8 v.val (by simp)
  have h8 : (hexFixed 8 v.val).length = 8 := hexFixed_length _ _
  have ho := parseOctets_octetsToChars l
  have hol := octetsToChars_length l
  unfold parse? toChars
  simp only [List.append_assoc]
  rw [List.take_left' h8, List.drop_left' h8, List.take_left' hlen, List.drop_left' hlen,
    hv, parseDigits_digitsToChars]
  have : (octetsToChars l).length / 2 = l.length := by omega
  rw [this, ho]
  simp only [Option.getD_some, imsiPlmn?_plmnDigits]
  simp [v.isLt, hl]

/-- Two IMSI-Group Identifiers with the same Group Service Identifier and with MCC/MNC values
that point to the same PLMN have different Local Group Ids. The values point to the same PLMN
when they agree on the MCC and on the MNC padded to three digits (as in FQDNs). -/
@[req "REQ-23003-19.9-003"]
def LocalGroupIdsDistinct (ids : List ImsiGroupId) : Prop :=
  ∀ a ∈ ids, ∀ b ∈ ids, a ≠ b → a.service = b.service → a.plmn.mcc = b.plmn.mcc →
    a.plmn.mnc.toChars3 = b.plmn.mnc.toChars3 → a.localGroup ≠ b.localGroup

/-- Under that rule, distinct identifiers of the same service and PLMN are distinguished by
the Local Group Id alone. -/
theorem localGroup_determines (ids : List ImsiGroupId) (h : LocalGroupIdsDistinct ids)
    {a b : ImsiGroupId} (ha : a ∈ ids) (hb : b ∈ ids) (hs : a.service = b.service)
    (hp : a.plmn = b.plmn) (hl : a.localGroup = b.localGroup) : a = b := by
  by_cases hne : a = b
  · exact hne
  · exact absurd hl (h a ha b hb hne hs (by rw [hp]) (by rw [hp]))

end ImsiGroupId

/-! ## 19.10 Presence Reporting Area Identifier -/

/-- The kind of a Presence Reporting Area. -/
inductive PraKind where
  /-- Defined in the subscriber profile. -/
  | ueDedicated
  /-- Pre-configured in the MME/S4-SGSN. -/
  | cnPredefined
  deriving DecidableEq

/-- The PRA ID: an integer on 3 octets whose most significant bit is 0 for a UE-dedicated PRA
and 1 for a Core Network predefined PRA. -/
abbrev PraId := Fin (2 ^ 24)

/-- The kind designated by the most significant bit. -/
@[req "REQ-23003-19.10-004"]
def PraId.kind (p : PraId) : PraKind := if p.val < 2 ^ 23 then .ueDedicated else .cnPredefined

/-- Builds a PRA ID of a kind from its 23-bit value. -/
def PraId.make (k : PraKind) (v : Fin (2 ^ 23)) : PraId :=
  ⟨(if k = .cnPredefined then 2 ^ 23 else 0) + v.val, by split <;> omega⟩

theorem PraId.kind_make (k : PraKind) (v : Fin (2 ^ 23)) : (PraId.make k v).kind = k := by
  cases k <;> simp [PraId.make, PraId.kind] <;> omega

/-- The three octets of the PRA ID, most significant first. -/
@[req "REQ-23003-19.10-003"]
def PraId.toOctets (p : PraId) : List (Fin 256) :=
  [⟨p.val / 65536, by have := p.isLt; omega⟩, ⟨p.val / 256 % 256, by omega⟩, ⟨p.val % 256, by omega⟩]

/-- Reads three octets. -/
def PraId.ofOctets? : List (Fin 256) → Option PraId
  | [a, b, c] => some ⟨a.val * 65536 + b.val * 256 + c.val, by omega⟩
  | _ => none

theorem PraId.ofOctets?_toOctets (p : PraId) : PraId.ofOctets? p.toOctets = some p := by
  simp only [PraId.toOctets, PraId.ofOctets?]
  exact congrArg some (Fin.ext (by simp only []; omega))

/-- The most significant bit of the first octet is the kind bit. -/
theorem PraId.kind_iff (p : PraId) :
    p.kind = .cnPredefined ↔ 128 ≤ (p.toOctets.head?.map (·.val)).getD 0 := by
  have := p.isLt
  unfold PraId.kind
  split <;> simp [PraId.toOctets] <;> omega

/-- PRA IDs of Core Network predefined PRAs shall not be used for UE-dedicated PRAs. -/
@[req "REQ-23003-19.10-001"]
def PredefinedNotReused (cnPredefined ueDedicated : List PraId) : Prop :=
  ∀ p ∈ ueDedicated, p ∉ cnPredefined

/-- An allocation that follows the most significant bit rule never reuses a predefined ID. -/
theorem predefinedNotReused_of_kinds (cn ue : List PraId) (hcn : ∀ p ∈ cn, p.kind = .cnPredefined)
    (hue : ∀ p ∈ ue, p.kind = .ueDedicated) : PredefinedNotReused cn ue := by
  intro p hp hc
  have h1 := hue p hp
  have h2 := hcn p hc
  rw [h1] at h2
  cases h2

/-- The UE-dedicated PRAs of every UE (the types `U` of UEs and `Area` of Presence Reporting
Areas are abstract): the area that a PRA ID identifies is given per UE. -/
def UePraAssignment (U Area : Type) := U → PraId → Option Area

/-- The same PRA ID may be used for different UEs to identify different UE-dedicated PRAs. -/
@[req "REQ-23003-19.10-002"]
theorem uePraAssignment_overlap_allowed {U Area : Type} [DecidableEq U] {u₁ u₂ : U}
    {a₁ a₂ : Area} (hu : u₁ ≠ u₂) (ha : a₁ ≠ a₂) :
    ∃ (f : UePraAssignment U Area) (p : PraId), p.kind = .ueDedicated ∧ f u₁ p = some a₁ ∧
      f u₂ p = some a₂ ∧ f u₁ p ≠ f u₂ p := by
  refine ⟨fun u _ => if u = u₁ then some a₁ else some a₂, PraId.make .ueDedicated ⟨5, by decide⟩,
    PraId.kind_make _ _, by simp, by simp [Ne.symm hu], by simp [Ne.symm hu, ha]⟩

/-! ## 19.11 DCN-ID -/

/-- The allowed values of DCN-ID are in the range 0 to 65535. -/
@[req "REQ-23003-19.11-001"]
def DcnIdValid (n : Nat) : Prop := n ≤ 65535

/-- A DCN-ID. -/
abbrev DcnId := Fin 65536

theorem DcnId.valid_val (d : DcnId) : DcnIdValid d.val := by
  have := d.isLt; unfold DcnIdValid; omega

/-- Builds a DCN-ID from a number in range. -/
def DcnId.ofNat? (n : Nat) : Option DcnId := if h : n ≤ 65535 then some ⟨n, by omega⟩ else none

theorem DcnId.ofNat?_isSome_iff (n : Nat) : (DcnId.ofNat? n).isSome ↔ DcnIdValid n := by
  unfold DcnId.ofNat? DcnIdValid; split <;> simp_all

/-! ## 19.4.3 Service parameter names of the S-NAPTR procedures -/

/-- The 3GPP node types of Table 19.4.3.1 (`app-service` names). -/
inductive ServiceNode where
  | pgw | sgw | ggsn | sgsn | mme | msc | upf | amf | ucmf
  deriving DecidableEq

/-- The `app-service` name of a node type. -/
def ServiceNode.appService : ServiceNode → String
  | .pgw => "x-3gpp-pgw"
  | .sgw => "x-3gpp-sgw"
  | .ggsn => "x-3gpp-ggsn"
  | .sgsn => "x-3gpp-sgsn"
  | .mme => "x-3gpp-mme"
  | .msc => "x-3gpp-msc"
  | .upf => "x-3gpp-upf"
  | .amf => "x-3gpp-amf"
  | .ucmf => "x-3gpp-ucmf"

/-- The `app-protocol` names (interface types) of a node type. -/
def ServiceNode.appProtocols : ServiceNode → List String
  | .pgw => ["x-s5-gtp", "x-s5-pmip", "x-s8-gtp", "x-s8-pmip", "x-s2a-pmip", "x-s2a-mipv4",
      "x-s2a-gtp", "x-s2b-pmip", "x-s2b-gtp", "x-s2c-dsmip", "x-gn", "x-gp"]
  | .sgw => ["x-s5-gtp", "x-s5-pmip", "x-s8-gtp", "x-s8-pmip", "x-s11", "x-s12", "x-s4",
      "x-s1-u", "x-s2a-pmip", "x-s2b-pmip"]
  | .ggsn => ["x-gn", "x-gp"]
  | .sgsn => ["x-gn", "x-gp", "x-s4", "x-s3", "x-s16", "x-sv", "x-nqprime"]
  | .mme => ["x-s10", "x-s11", "x-s3", "x-s6a", "x-s1-mme", "x-gn", "x-gp", "x-sv", "x-nq"]
  | .msc => ["x-sv"]
  | .upf => ["x-sxa", "x-sxb", "x-sxc", "x-n4", "x-n4mb"]
  | .amf => ["x-n2", "x-n26"]
  | .ucmf => ["x-urcmp", "x-n55"]

/-- Which suffix: `+ue-` (UE usage types) or `+nc-` (network capabilities). -/
inductive ParamKind where
  | ue
  | nc
  deriving DecidableEq

/-- The prefix of the suffix body. -/
def ParamKind.pre : ParamKind → List Char
  | .ue => "ue-".toList
  | .nc => "nc-".toList

/-- A suffix `+ue-<ue usage type>` or `+nc-<network capability>` of an `app-protocol` name;
several values are separated by the symbol `.` (for instance `+ue-1.3.4.20` or
`+nc-nr.smf`). At least one value, no value contains `.` or `+`. -/
structure ServiceParam where
  kind : ParamKind
  values : List (List Char)
  ne : values ≠ []
  ok : ∀ v ∈ values, v ≠ [] ∧ ∀ c ∈ v, c ≠ '.' ∧ c ≠ '+'

namespace ServiceParam

/-- The suffix body (without the `+`). -/
@[req "REQ-23003-19.4.3-001" "REQ-23003-19.4.3-003"]
def body (p : ServiceParam) : List Char := p.kind.pre ++ joinSep '.' p.values

/-- Reads a suffix body. -/
def parseBody (cs : List Char) : Option ServiceParam :=
  let mk (k : ParamKind) (r : List Char) : Option ServiceParam :=
    let vs := splitSep '.' r
    if h : vs ≠ [] ∧ ∀ v ∈ vs, v ≠ [] ∧ ∀ c ∈ v, c ≠ '.' ∧ c ≠ '+' then some ⟨k, vs, h.1, h.2⟩
    else none
  match stripPrefix? ParamKind.ue.pre cs with
  | some r => mk .ue r
  | none =>
    match stripPrefix? ParamKind.nc.pre cs with
    | some r => mk .nc r
    | none => none

theorem parseBody_body (p : ServiceParam) : parseBody p.body = some p := by
  obtain ⟨k, vs, hne, hok⟩ := p
  have hsp := splitSep_joinSep '.' vs hne (fun v hv c hc => (hok v hv).2 c hc |>.1)
  have hc : vs ≠ [] ∧ ∀ v ∈ vs, v ≠ [] ∧ ∀ c ∈ v, c ≠ '.' ∧ c ≠ '+' := ⟨hne, hok⟩
  cases k
  · simp only [parseBody, body, stripPrefix?_append, hsp]
    split <;> first | rfl | (rename_i hh; exact absurd hc hh)
  · have h : stripPrefix? ParamKind.ue.pre (ParamKind.nc.pre ++ joinSep '.' vs) = none := by
      simp [stripPrefix?, ParamKind.pre, List.isPrefixOf]
    simp only [parseBody, body, h, stripPrefix?_append, hsp]
    split <;> first | rfl | (rename_i hh; exact absurd hc hh)

end ServiceParam

/-- An `app-protocol` name with suffixes: the base name followed by the `+ue-` suffix, the
`+nc-` suffix or both, in either order (clause 19.4.3, `x-s5-gtp+nc-<cap>+ue-<type>` or
`x-s5-gtp+ue-<type>+nc-<cap>`). -/
def appProtocolName (base : List Char) (params : List ServiceParam) : List Char :=
  joinSep '+' (base :: params.map ServiceParam.body)

/-- `+nc-<network capability>` is appended to the `app-protocol` name, with one or
more capabilities. -/
@[req "REQ-23003-19.4.3-002"]
theorem appProtocolName_nc (base : List Char) (nc : ServiceParam) (h : nc.kind = .nc) :
    appProtocolName base [nc] = base ++ "+nc-".toList ++ joinSep '.' nc.values ∧
      nc.values ≠ [] := by
  refine ⟨?_, nc.ne⟩
  simp [appProtocolName, joinSep, ServiceParam.body, h, ParamKind.pre]

/-- For a Dedicated Core Network both `+nc-<network capability>` and
`+ue-<ue usage type>` are appended, with one or more UE usage types. -/
@[req "REQ-23003-19.4.3-004"]
theorem appProtocolName_nc_ue (base : List Char) (nc ue : ServiceParam)
    (hn : nc.kind = .nc) (hu : ue.kind = .ue) :
    appProtocolName base [nc, ue] =
        base ++ "+nc-".toList ++ joinSep '.' nc.values ++ "+ue-".toList ++
          joinSep '.' ue.values ∧
      ue.values ≠ [] := by
  refine ⟨?_, ue.ne⟩
  simp [appProtocolName, joinSep, ServiceParam.body, hn, hu, ParamKind.pre]

/-- Reads an `app-protocol` name with suffixes. -/
def parseAppProtocol (cs : List Char) : Option (List Char × List ServiceParam) :=
  match splitSep '+' cs with
  | base :: parts => (parts.mapM ServiceParam.parseBody).map (fun ps => (base, ps))
  | [] => none

theorem parseAppProtocol_appProtocolName (base : List Char) (params : List ServiceParam)
    (hb : ∀ c ∈ base, c ≠ '+') :
    parseAppProtocol (appProtocolName base params) = some (base, params) := by
  have hmap : ∀ ps : List ServiceParam,
      (ps.map ServiceParam.body).mapM ServiceParam.parseBody = some ps := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.mapM_cons, ServiceParam.parseBody_body, ih]
      rfl
  have hfree : ∀ l ∈ base :: params.map ServiceParam.body, ∀ c ∈ l, c ≠ '+' := by
    intro l hl c hc
    simp only [List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨p, _, rfl⟩
    · exact hb c hc
    · simp only [ServiceParam.body, List.mem_append] at hc
      rcases hc with hc | hc
      · cases hk : p.kind <;> simp [hk, ParamKind.pre] at hc <;> rcases hc with rfl | rfl | rfl <;> decide
      · rcases mem_joinSep hc with rfl | ⟨v, hv, hcv⟩
        · decide
        · exact (p.ok v hv).2 c hcv |>.2
  have hsp := splitSep_joinSep '+' (base :: params.map ServiceParam.body) (by simp) hfree
  simp [parseAppProtocol, appProtocolName, hsp, hmap]

/-- Example: `x-s5-gtp+ue-1.3.4.20`. -/
example : String.ofList (appProtocolName "x-s5-gtp".toList
    [⟨.ue, ["1".toList, "3".toList, "4".toList, "20".toList], by decide, by decide⟩]) =
    "x-s5-gtp+ue-1.3.4.20" := by decide

/-- Example: `x-s5-gtp+nc-nr.smf`. -/
example : String.ofList (appProtocolName "x-s5-gtp".toList
    [⟨.nc, ["nr".toList, "smf".toList], by decide, by decide⟩]) =
    "x-s5-gtp+nc-nr.smf" := by decide

/-- Example with both suffixes. -/
example : String.ofList (appProtocolName "x-s5-gtp".toList
    [⟨.nc, ["nr".toList], by decide, by decide⟩, ⟨.ue, ["3".toList], by decide, by decide⟩]) =
    "x-s5-gtp+nc-nr+ue-3" := by decide

example : ServiceNode.pgw.appService = "x-3gpp-pgw" := rfl

end FiveGLean.TS23003.Epc
