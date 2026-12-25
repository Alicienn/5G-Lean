/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn

/-!
# TS 23.003 clauses 5, 7, 8, 9, 10 and 11: network entity identities, group calls, SSNs, APN/DNN, CTS, LSA

* Clause 5: entity numbers, GSN Address (2 bit type, 6 bit length, address), HLR ids, HSS-ID.
* Clause 7: Group ID, Group Call Area ID, Voice Group/Broadcast Call Reference.
* Clause 8: SCCP subsystem number ranges.
* Clause 9 and 9A: APN Network Identifier, APN Operator Identifier, replacement
  Operator Identifier, wild card APN, DNN (and the SNPN DNN Operator Identifier).
* Clause 10: CTS identities (CTSMSI, FPBI, IFPEI, IFPSI).
* Clause 11: Localised Service Area identity.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Apn

open FiveGLean.Spec

/-! ## Clause 5: MSCs, GSNs, location registers and CSSs -/

/-- The entity kinds of clause 5.1 that carry an "entity number". -/
inductive EntityKind where
  | hlr | vlr | msc | sgsn | ggsn | css
  /-- MME supporting "SMS in MME" (international PSTN/ISDN number for SM routing). -/
  | mmeMtSms
  deriving DecidableEq, Repr

/-- Entity number of clause 5.1: an international E.164 number (at most 15
digits) and/or a Signalling Point Code. -/
structure EntityNumber where
  kind : EntityKind
  e164 : Option (DigitString 1 15)
  spc : Option Nat

/-- An entity number is valid when it has an E.164 number and/or an SPC; an
MME for MT SMS is identified by an international number. -/
def EntityNumber.Valid (e : EntityNumber) : Prop :=
  (e.e164.isSome ∨ e.spc.isSome) ∧ (e.kind = .mmeMtSms → e.e164.isSome)

/-- GSN Address (figure 9): 2 bit Address Type, 6 bit Address Length, Address. -/
@[req "REQ-23003-5.1-001"]
structure GsnAddress where
  ty : Fin 4
  len : Fin 64
  addr : List (Fin 256)
  hlen : addr.length = len.val

namespace GsnAddress

/-- Address Type 0 and Address Length 4: IPv4. Address Type 1 and Address
Length 16: IPv6. -/
def Valid (g : GsnAddress) : Prop :=
  (g.ty.val = 0 ∧ g.len.val = 4) ∨ (g.ty.val = 1 ∧ g.len.val = 16)

/-- An IPv4 GSN Address. -/
def ipv4 (a b c d : Fin 256) : GsnAddress := ⟨0, 4, [a, b, c, d], rfl⟩

/-- An IPv6 GSN Address from its 16 octets. -/
def ipv6 (o : List (Fin 256)) (h : o.length = 16) : GsnAddress := ⟨1, 16, o, h⟩

theorem ipv4_valid (a b c d : Fin 256) : (ipv4 a b c d).Valid := Or.inl ⟨rfl, rfl⟩

theorem ipv6_valid (o : List (Fin 256)) (h : o.length = 16) : (ipv6 o h).Valid :=
  Or.inr ⟨rfl, rfl⟩

/-- The header octet: 2 bits of type then 6 bits of length. -/
def header (g : GsnAddress) : Fin 256 :=
  ⟨g.ty.val * 64 + g.len.val, by have := g.ty.isLt; have := g.len.isLt; omega⟩

/-- Octet string of the GSN Address: header octet followed by the address. -/
def toOctets (g : GsnAddress) : List (Fin 256) := g.header :: g.addr

/-- Reads a GSN Address. -/
def parse? : List (Fin 256) → Option GsnAddress
  | [] => none
  | h :: rest =>
    if hl : rest.length = h.val % 64 then
      some ⟨⟨h.val / 64, by omega⟩, ⟨h.val % 64, by omega⟩, rest, hl⟩
    else none

theorem parse?_toOctets (g : GsnAddress) : parse? g.toOctets = some g := by
  obtain ⟨⟨t, ht⟩, ⟨l, hl⟩, a, h⟩ := g
  simp only [toOctets, header, parse?]
  have h1 : (t * 64 + l) % 64 = l := by omega
  have h2 : (t * 64 + l) / 64 = t := by omega
  simp only at h
  have h3 : a.length = (t * 64 + l) % 64 := by omega
  simp only [h3, ↓reduceDIte]
  congr 2
  · exact Fin.ext h2
  · exact Fin.ext h1

theorem toOctets_length (g : GsnAddress) : g.toOctets.length = 1 + g.len.val := by
  simp [toOctets, g.hlen]; omega

/-- A valid IPv4 GSN Address has 5 octets, an IPv6 one 17. -/
theorem toOctets_length_valid {g : GsnAddress} (h : g.Valid) :
    g.toOctets.length = 5 ∨ g.toOctets.length = 17 := by
  rw [toOctets_length]; rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

end GsnAddress

/-- HLR id (clause 5.2): the leading digits of the IMSI, that is the MCC, the
MNC and at least one leading digit of the MSIN. The length of the MNC is a
parameter. -/
@[req "REQ-23003-5.2-001"]
def IsHlrId (mncLen : Nat) (imsi hlr : List Digit) : Prop :=
  hlr <+: imsi ∧ 3 + mncLen < hlr.length

/-- HSS-ID (clause 5.3): MCC, MNC and an index of one to several digits. -/
structure HssId where
  mcc : Mcc
  mnc : Mnc
  index : List Digit
  deriving DecidableEq, Repr

namespace HssId

/-- The digits of the HSS-ID. -/
def digits (h : HssId) : List Digit := h.mcc.digits ++ h.mnc.digits ++ h.index

/-- Clause 5.3: decimal digits only (by construction), an index of one or more
digits, and at most 15 digits in total. -/
@[req "REQ-23003-5.3-002" "REQ-23003-5.3-003"]
def Valid (h : HssId) : Prop := h.index ≠ [] ∧ h.digits.length ≤ 15

/-- The HSS-ID shall not be identical to the complete IMSI of a UE: it differs
from every IMSI of the given population. -/
@[req "REQ-23003-5.3-004"]
def NotAnImsi (h : HssId) (imsis : List (List Digit)) : Prop := h.digits ∉ imsis

/-- The composition is compatible with the IMSI: the leading digits are the
PLMN-Id. -/
theorem plmn_prefix (h : HssId) : (h.mcc.digits ++ h.mnc.digits) <+: h.digits := by
  simp [digits]

/-- Printed form. -/
def toChars (h : HssId) : List Char := digitsToChars h.digits

/-- Reads the digits as an HSS-ID, given whether the MNC has two digits. -/
def ofDigits? (isTwo : Bool) : List Digit → Option HssId
  | m1 :: m2 :: m3 :: rest =>
    if isTwo then
      match rest with
      | a :: b :: idx => if idx ≠ [] ∧ idx.length + 5 ≤ 15 then some ⟨⟨m1, m2, m3⟩, .two a b, idx⟩
                         else none
      | _ => none
    else
      match rest with
      | a :: b :: c :: idx => if idx ≠ [] ∧ idx.length + 6 ≤ 15 then
                                some ⟨⟨m1, m2, m3⟩, .three a b c, idx⟩ else none
      | _ => none
  | _ => none

/-- Parser of the printed form. -/
def parse? (isTwo : Bool) (cs : List Char) : Option HssId :=
  (parseDigits cs).bind (ofDigits? isTwo)

theorem parse?_toChars (h : HssId) (hv : h.Valid) :
    parse? (decide (h.mnc.length = 2)) h.toChars = some h := by
  obtain ⟨⟨m1, m2, m3⟩, mnc, idx⟩ := h
  obtain ⟨hne, hlen⟩ := hv
  cases mnc with
  | two a b =>
    simp only [digits, Mcc.digits, Mnc.digits] at hlen
    simp [parse?, toChars, digits, Mcc.digits, Mnc.digits, parseDigits_digitsToChars,
      ofDigits?, Mnc.length] at *
    exact ⟨hne, by omega⟩
  | three a b c =>
    simp only [digits, Mcc.digits, Mnc.digits] at hlen
    simp [parse?, toChars, digits, Mcc.digits, Mnc.digits, parseDigits_digitsToChars,
      ofDigits?, Mnc.length] at *
    exact ⟨hne, by omega⟩

end HssId

/-! ## Clause 7: voice group call and voice broadcast call entities -/

/-- Operator specific composition of the Voice Group Call Reference / Voice
Broadcast Call Reference (clause 7.3, figure 12 is not available in the text):
the widths in bits of the Group ID and of the Group Call Area ID. They set the
maximum values of both identifiers (clauses 7.1 and 7.2). -/
structure CallRefComposition where
  groupIdBits : Nat
  areaBits : Nat

/-- Group ID of a VGCS or VBS group: a number whose maximum value depends on
the composition. The format is identical for VBS and VGCS (clause 7.1). -/
abbrev GroupId (c : CallRefComposition) := Fin (2 ^ c.groupIdBits)

/-- Group Call Area ID: the format is identical for VGCS and VBS (clause 7.2). -/
abbrev GroupCallAreaId (c : CallRefComposition) := Fin (2 ^ c.areaBits)

/-- Voice Group Call Reference or Voice Broadcast Call Reference: Group ID and
Group Call Area ID. -/
structure CallReference (c : CallRefComposition) where
  gid : GroupId c
  area : GroupCallAreaId c
  deriving DecidableEq

namespace CallReference

variable {c : CallRefComposition}

/-- The reference as one number: Group ID followed by Group Call Area ID. -/
def toNat (r : CallReference c) : Nat := r.gid.val * 2 ^ c.areaBits + r.area.val

theorem toNat_lt (r : CallReference c) : r.toNat < 2 ^ (c.groupIdBits + c.areaBits) := by
  have h1 := r.gid.isLt
  have h2 := r.area.isLt
  unfold toNat
  rw [Nat.pow_add]
  calc r.gid.val * 2 ^ c.areaBits + r.area.val
      < r.gid.val * 2 ^ c.areaBits + 2 ^ c.areaBits := by omega
    _ = (r.gid.val + 1) * 2 ^ c.areaBits := by rw [Nat.succ_mul]
    _ ≤ 2 ^ c.groupIdBits * 2 ^ c.areaBits := Nat.mul_le_mul_right _ h1

/-- Splits a number into a reference. -/
def ofNat (c : CallRefComposition) (n : Nat) (h : n < 2 ^ (c.groupIdBits + c.areaBits)) :
    CallReference c :=
  ⟨⟨n / 2 ^ c.areaBits, by
      rw [Nat.pow_add] at h
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)⟩,
   ⟨n % 2 ^ c.areaBits, Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩

theorem ofNat_toNat (r : CallReference c) : ofNat c r.toNat r.toNat_lt = r := by
  have hp : 0 < 2 ^ c.areaBits := Nat.two_pow_pos _
  have h2 := r.area.isLt
  obtain ⟨⟨g, hg⟩, ⟨a, ha⟩⟩ := r
  simp only [ofNat, toNat]
  have e1 : (g * 2 ^ c.areaBits + a) / 2 ^ c.areaBits = g := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ha, Nat.zero_add]
  have e2 : (g * 2 ^ c.areaBits + a) % 2 ^ c.areaBits = a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  simp only [e1, e2]

theorem toNat_ofNat (n : Nat) (h : n < 2 ^ (c.groupIdBits + c.areaBits)) :
    (ofNat c n h).toNat = n := by
  simp only [toNat, ofNat]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod n _

/-- Each call is uniquely identified by its reference: distinct references
have distinct numbers. -/
theorem toNat_injective : Function.Injective (toNat : CallReference c → Nat) := by
  intro r s h
  have key : ∀ n m (hn : n < 2 ^ (c.groupIdBits + c.areaBits))
      (hm : m < 2 ^ (c.groupIdBits + c.areaBits)), n = m → ofNat c n hn = ofNat c m hm := by
    intro n m hn hm e; subst e; rfl
  rw [← ofNat_toNat r, ← ofNat_toNat s]
  exact key _ _ _ _ h

end CallReference

/-- A set of calls of one network is well formed when every call has its own
reference (clause 7.3: each call is uniquely identified by its reference). -/
def CallReference.UniquelyIdentified {c : CallRefComposition} (calls : List (CallReference c)) :
    Prop := calls.Nodup

/-- Group ID allocation of one PLMN: the Group IDs of VGCS are unique, the
Group IDs of VBS are unique; no uniqueness is required between the two sets,
which may intersect or even be identical at the option of the operator
(clause 7.1). -/
structure GroupIdAllocation (c : CallRefComposition) where
  vgcs : List (GroupId c)
  vbs : List (GroupId c)
  vgcsUnique : vgcs.Nodup
  vbsUnique : vbs.Nodup

/-- Clause 7.1: any two sets of Group IDs, each without duplicates, form an
allocation: the sets may be intersecting or even identical. -/
@[req "REQ-23003-7.1-001"]
theorem GroupIdAllocation.any_sets_allowed {c : CallRefComposition}
    (vgcs vbs : List (GroupId c)) (h : vgcs.Nodup) (h' : vbs.Nodup) :
    ∃ a : GroupIdAllocation c, a.vgcs = vgcs ∧ a.vbs = vbs := ⟨⟨vgcs, vbs, h, h'⟩, rfl, rfl⟩

/-- Roaming configuration (clause 7.1): certain Group IDs are supra-PLMN
Group IDs, coordinated between the network operators, known in the networks
and in the SIM. `supra` is the coordinated set; each network and the SIM store
the Group IDs they know. -/
structure RoamingGroupConfig (c : CallRefComposition) where
  supra : List (GroupId c)
  networks : List (List (GroupId c))
  sim : List (GroupId c)

/-- VGCS or VBS is provided for roaming: there is a set of supra-PLMN Group
IDs, coordinated (identical in all the participating networks), and known in
the networks and in the SIM. -/
@[req "REQ-23003-7.1-003"]
def RoamingGroupConfig.Provided {c : CallRefComposition} (r : RoamingGroupConfig c) : Prop :=
  r.supra ≠ [] ∧ (∀ n ∈ r.networks, ∀ g ∈ r.supra, g ∈ n) ∧ (∀ g ∈ r.supra, g ∈ r.sim)

/-! ## Clause 8: SCCP subsystem numbers -/

/-- A subsystem number (one octet). -/
abbrev Ssn := Fin 256

/-- Globally standardized range 1..31 or the part of the national range
129..150 reserved for GSM/UMTS use between PLMNs. -/
def Ssn.betweenPlmns (n : Ssn) : Bool :=
  (1 ≤ n.val && n.val ≤ 31) || (129 ≤ n.val && n.val ≤ 150)

/-- The part of the national range not reserved for GSM/UMTS use between
PLMNs: 32..128 and 151..254. -/
def Ssn.withinPlmn (n : Ssn) : Bool :=
  (32 ≤ n.val && n.val ≤ 128) || (151 ≤ n.val && n.val ≤ 254)

/-- Clause 8: the subsystem number may be used between PLMNs only if taken from
the inter-PLMN ranges, and within a PLMN only from the other national ranges. -/
@[req "REQ-23003-8-001"]
def Ssn.AllowedUse (n : Ssn) (betweenPlmns : Bool) : Bool :=
  if betweenPlmns then n.betweenPlmns else n.withinPlmn

set_option maxRecDepth 10000 in
/-- The inter-PLMN and intra-PLMN ranges are disjoint. -/
theorem Ssn.ranges_disjoint : ∀ n : Ssn, ¬ (n.betweenPlmns = true ∧ n.withinPlmn = true) := by
  decide

example : (1 : Ssn).betweenPlmns = true := by decide
example : (150 : Ssn).betweenPlmns = true := by decide
example : (151 : Ssn).withinPlmn = true := by decide
example : (128 : Ssn).AllowedUse false = true := by decide

/-! ## Clause 9: Access Point Name (and DNN) -/

/-- A label of an APN. -/
abbrev Label := List Char

/-- An APN, or a part of it, as a sequence of labels. -/
abbrev Labels := List Label

/-- Splits dotted text into labels (the inverse of `joinDots` on labels that
contain no dot). -/
def splitDots : List Char → Labels
  | [] => [[]]
  | c :: cs =>
    match splitDots cs with
    | h :: t => if c = '.' then [] :: h :: t else (c :: h) :: t
    | [] => [[c]]

theorem splitDots_ne_nil : ∀ cs : List Char, splitDots cs ≠ [] := by
  intro cs
  induction cs with
  | nil => simp [splitDots]
  | cons c cs ih =>
    simp only [splitDots]
    split
    · split <;> simp
    · simp

theorem splitDots_noDot (l : List Char) (h : '.' ∉ l) : splitDots l = [l] := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    have hc : c ≠ '.' := fun e => h (e ▸ List.mem_cons_self)
    have hcs : '.' ∉ cs := fun e => h (List.mem_cons_of_mem _ e)
    simp only [splitDots, ih hcs, hc, ↓reduceIte]

theorem splitDots_append (l rest : List Char) (h : '.' ∉ l) :
    splitDots (l ++ '.' :: rest) = l :: splitDots rest := by
  induction l with
  | nil =>
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (splitDots_ne_nil rest)
    simp [splitDots, hx]
  | cons c cs ih =>
    have hc : c ≠ '.' := fun e => h (e ▸ List.mem_cons_self)
    have hcs : '.' ∉ cs := fun e => h (List.mem_cons_of_mem _ e)
    simp only [List.cons_append, splitDots, ih hcs, hc, ↓reduceIte]

theorem joinDots_cons_cons (l l2 : Label) (t : Labels) :
    joinDots (l :: l2 :: t) = l ++ '.' :: joinDots (l2 :: t) := rfl

theorem splitDots_joinDots : ∀ ls : Labels, ls ≠ [] → (∀ l ∈ ls, '.' ∉ l) →
    splitDots (joinDots ls) = ls
  | [], h, _ => absurd rfl h
  | [l], _, hd => by simpa [joinDots] using splitDots_noDot l (hd l (by simp))
  | l :: l2 :: t, _, hd => by
    rw [joinDots_cons_cons, splitDots_append _ _ (hd l (by simp)),
      splitDots_joinDots (l2 :: t) (by simp) (fun x hx => hd x (List.mem_cons_of_mem _ hx))]

theorem isDnsLabel_noDot (l : List Char) (h : isDnsLabel l = true) : '.' ∉ l := by
  unfold isDnsLabel at h
  split at h
  · simp at h
    intro hm
    have := h.1.1.2 '.' hm
    simp at this
  · simp at h

/-- RFC 1035 character rule (clause 9.1): letters, digits and hyphen only. -/
theorem label_chars (l : Label) (h : isDnsLabel l = true) :
    ∀ c ∈ l, c.isAlphanum = true ∨ c = '-' := by
  unfold isDnsLabel at h
  split at h
  · simp at h
    intro c hc
    simpa using h.1.1.2 c hc
  · simp at h

/-- RFC 1123 rule (clause 9.1): a label begins and ends with a letter or digit. -/
theorem label_ends (l : Label) (h : isDnsLabel l = true) :
    (∃ a, l.head? = some a ∧ a.isAlphanum = true) ∧
    (∃ z, l.getLast? = some z ∧ z.isAlphanum = true) := by
  unfold isDnsLabel at h
  split at h
  · rename_i a z ha hz
    simp at h
    exact ⟨⟨a, ha, h.1.2⟩, ⟨z, hz, h.2⟩⟩
  · simp at h

theorem isDnsLabel_intro (l : List Char) (hne : l ≠ []) (hlen : l.length ≤ 63)
    (hall : ∀ c ∈ l, c.isAlphanum = true) : isDnsLabel l = true := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hz : (a :: t).getLast? = some ((a :: t).getLast hne) := List.getLast?_eq_some_getLast hne
  have h1 := hall a (by simp)
  have h2 := hall _ (List.getLast_mem hne)
  unfold isDnsLabel
  rw [hz]
  simp only [List.head?_cons]
  simp [h1, h2]
  exact ⟨by simp at hlen; omega, fun c hc => by simp [hall c (List.mem_cons_of_mem _ hc)]⟩

/-- The structure of the APN follows the name syntax of RFC 2181, 1035 and
1123: one or more labels, each a valid DNS label. -/
@[req "REQ-23003-9.1-002" "REQ-23003-9.1-003"]
def wellFormed (ls : Labels) : Bool := !ls.isEmpty && ls.all isDnsLabel

/-- Text form: labels separated by dots (for presentation). -/
def toText (ls : Labels) : List Char := joinDots ls

/-- Reads the dotted text form. -/
def parseText? (cs : List Char) : Option Labels :=
  let ls := splitDots cs
  if wellFormed ls then some ls else none

theorem parseText?_toText (ls : Labels) (h : wellFormed ls = true) :
    parseText? (toText ls) = some ls := by
  have hne : ls ≠ [] := by
    intro e; subst e; simp [wellFormed] at h
  have hd : ∀ l ∈ ls, '.' ∉ l := by
    intro l hl
    simp only [wellFormed, Bool.and_eq_true, List.all_eq_true] at h
    exact isDnsLabel_noDot l (h.2 l hl)
  simp [parseText?, toText, splitDots_joinDots ls hne hd, h]

/-- The case of alphabetic characters is not significant. -/
def lower (l : Label) : Label := l.map Char.toLower

/-- Equality of APNs modulo case. -/
def Equiv (a b : Labels) : Prop := a.map lower = b.map lower

/-- Encoding as a sequence of octets: each label is a one octet length field
followed by the label as 8 bit ASCII characters. No terminating zero length
byte is added. -/
def encode : Labels → List Nat
  | [] => []
  | l :: ls => l.length :: (l.map Char.toNat ++ encode ls)

/-- Decoding with a fuel bound (the length of the input suffices). -/
def decodeAux : Nat → List Nat → Option Labels
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => some []
  | f + 1, n :: rest =>
    if n ≤ rest.length then
      (decodeAux f (rest.drop n)).map (fun t => (rest.take n).map Char.ofNat :: t)
    else none

/-- Decodes a sequence of length-prefixed labels. -/
def decode? (bs : List Nat) : Option Labels := decodeAux bs.length bs

theorem decodeAux_encode : ∀ (ls : Labels) (fuel : Nat), (encode ls).length ≤ fuel →
    decodeAux fuel (encode ls) = some ls
  | [], fuel, _ => by cases fuel <;> rfl
  | l :: ls, fuel, h => by
    cases fuel with
    | zero => simp [encode] at h
    | succ f =>
      have hl : (l.map Char.toNat ++ encode ls).length = l.length + (encode ls).length := by simp
      have hrest : (encode ls).length ≤ f := by simp [encode] at h; omega
      simp only [encode, decodeAux, hl]
      have hle : l.length ≤ l.length + (encode ls).length := by omega
      simp only [hle, ↓reduceIte]
      have hm : (l.map Char.toNat).length = l.length := by simp
      have e1 : (l.map Char.toNat ++ encode ls).drop l.length = encode ls := by
        rw [← hm]; exact List.drop_left' rfl
      have e2 : (l.map Char.toNat ++ encode ls).take l.length = l.map Char.toNat := by
        rw [← hm]; exact List.take_left' rfl
      rw [e1, e2, decodeAux_encode ls f hrest]
      simp [Function.comp_def]

theorem decode?_encode (ls : Labels) : decode? (encode ls) = some ls :=
  decodeAux_encode ls _ (Nat.le_refl _)

/-- Encoded length (without terminating zero byte) is the text length plus one. -/
theorem encode_length : ∀ ls : Labels, ls ≠ [] → (encode ls).length = (toText ls).length + 1
  | [], h => absurd rfl h
  | [l], _ => by simp [encode, toText, joinDots]
  | l :: l2 :: t, _ => by
    have ih := encode_length (l2 :: t) (by simp)
    simp only [encode, toText, joinDots_cons_cons, List.length_cons, List.length_append,
      List.length_map] at ih ⊢
    omega

/-! ### APN Network Identifier (clause 9.1.1) -/

/-- The strings an APN Network Identifier shall not start with. -/
def forbiddenPrefixes : List (List Char) := ["rac", "lac", "sgsn", "rnc"].map String.toList

/-- Does the Network Identifier start with `rac`, `lac`, `sgsn` or `rnc`
(compared without case)? -/
def startsForbidden (ni : Labels) : Bool :=
  let s := (toText ni).map Char.toLower
  forbiddenPrefixes.any (fun p => p.isPrefixOf s)

/-- Is the last label `gprs` (without case)? -/
def endsInGprs (ni : Labels) : Bool :=
  match ni.getLast? with
  | some l => lower l == "gprs".toList
  | none => false

/-- The APN Network Identifier contains at least one label and has, after
encoding, a maximum length of 63 octets. -/
@[req "REQ-23003-9.1.1-001"]
def NiLength (ni : Labels) : Prop := ni ≠ [] ∧ (encode ni).length ≤ 63

/-- It shall not start with "rac", "lac", "sgsn" or "rnc", and shall not end
in ".gprs". -/
@[req "REQ-23003-9.1.1-002"]
def NiForbiddenStrings (ni : Labels) : Prop := startsForbidden ni = false ∧ endsInGprs ni = false

/-- It shall not take the value "*" (the wild card). The specification text
also lists an empty value; both are excluded. -/
@[req "REQ-23003-9.1.1-003"]
def NiNotReserved (ni : Labels) : Prop := toText ni ≠ ['*'] ∧ toText ni ≠ []

/-- A valid APN Network Identifier. -/
def NiValid (ni : Labels) : Prop :=
  wellFormed ni = true ∧ NiLength ni ∧ NiForbiddenStrings ni ∧ NiNotReserved ni

/-- Clause 9.1.1: a Network Identifier of more than one label corresponds to an
Internet domain name; `registered` is the Internet domain name registry. -/
@[req "REQ-23003-9.1.1-004"]
def NiIsInternetDomain (registered : Labels → Prop) (ni : Labels) : Prop :=
  1 < ni.length → registered ni

/-- A Network Identifier of more than one label should only be allocated by a
PLMN belonging to the organisation that officially reserved that name. -/
@[req "REQ-23003-9.1.1-005"]
def NiAllocatedByOwner (reservedBy : Labels → Option Nat) (plmnOrg : Nat) (ni : Labels) : Prop :=
  1 < ni.length → reservedBy ni = some plmnOrg

/-- Access to a service associated with a GGSN/PGW (clause 9.1.1): either the
APN is the FQDN of a GGSN/PGW that interprets it locally as a service request,
or it consists of 3 or more labels starting with a Reserved Service Label, or
of a Reserved Service Label alone. -/
@[req "REQ-23003-9.1.1-006" "REQ-23003-9.1.1-008" "REQ-23003-9.1.1-009" "REQ-23003-19.4.1-001"]
def ServiceAccess (ggsnFqdns : List Labels) (reserved : List Label) (ni : Labels) : Prop :=
  ni ∈ ggsnFqdns ∨ (3 ≤ ni.length ∧ ∃ r ∈ reserved, ni.head? = some r) ∨ (∃ r ∈ reserved, ni = [r])

/-- Reserved Service Labels and the services they stand for are agreed
between operators with GPRS/EPS roaming agreements: two such operators have the
same entries in their tables, in whatever order. -/
@[req "REQ-23003-9.1.1-010"]
def ReservedLabelsAgreed {S : Type} (haveRoamingAgreement : Bool) (a b : List (Label × S)) :
    Prop :=
  haveRoamingAgreement = true → ∀ e, e ∈ a ↔ e ∈ b

/-! ### APN Operator Identifier (clause 9.1.2) -/

/-- The label `mnc<MNC>` with the MNC padded to three digits. -/
def mncLabel (p : PlmnId) : Label := "mnc".toList ++ p.mnc.toChars3

/-- The label `mcc<MCC>`. -/
def mccLabel (p : PlmnId) : Label := "mcc".toList ++ p.mcc.toChars

/-- The label `gprs`. -/
def gprsLabel : Label := "gprs".toList

/-- The default APN Operator Identifier `mnc<MNC>.mcc<MCC>.gprs` derived from
the IMSI: three labels, the last one being `gprs`. -/
@[req "REQ-23003-9.1.2-001" "REQ-23003-9.1.2-005" "REQ-23003-9.1.2-006" "REQ-23003-9.1.2-007"]
def defaultOi (p : PlmnId) : Labels := [mncLabel p, mccLabel p, gprsLabel]

theorem lower_gprs : lower gprsLabel = gprsLabel := by decide

theorem lower_digits (ds : List Digit) : lower (digitsToChars ds) = digitsToChars ds := by
  have : ∀ d : Digit, d.toChar.toLower = d.toChar := by decide
  simp [lower, digitsToChars, List.map_map, Function.comp_def, this]

theorem lower_mncLabel (p : PlmnId) : lower (mncLabel p) = mncLabel p := by
  simp only [lower, mncLabel, Mnc.toChars3, List.map_append]
  have := lower_digits p.mnc.padded
  simp only [lower] at this
  rw [this]
  congr 1

theorem lower_mccLabel (p : PlmnId) : lower (mccLabel p) = mccLabel p := by
  simp only [lower, mccLabel, Mcc.toChars, List.map_append]
  have := lower_digits p.mcc.digits
  simp only [lower] at this
  rw [this]
  congr 1

/-- Reads an Operator Identifier (case-insensitive), given whether the MNC has
two significant digits. -/
def parseOi? (isTwo : Bool) (ls : Labels) : Option PlmnId :=
  match ls.map lower with
  | [a, b, g] => if g = gprsLabel then PlmnId.parseLabels? isTwo (a ++ '.' :: b) else none
  | _ => none

theorem defaultOi_labels (p : PlmnId) : mncLabel p ++ '.' :: mccLabel p = p.labels := by
  simp [mncLabel, mccLabel, PlmnId.labels]

theorem parseOi?_defaultOi (p : PlmnId) :
    parseOi? (decide (p.mnc.length = 2)) (defaultOi p) = some p := by
  simp only [parseOi?, defaultOi, List.map_cons, List.map_nil, lower_gprs, lower_mncLabel,
    lower_mccLabel, defaultOi_labels, ↓reduceIte]
  exact PlmnId.parseLabels?_labels p

/-- The first and second labels together uniquely identify the PLMN, two and three
digit MNCs included, provided the MNCs of one MCC do not overlap (clause 2.2). -/
@[req "REQ-23003-9.1.2-002"]
theorem defaultOi_injective {p q : PlmnId} (hn : p.mcc = q.mcc → ¬ Mnc.Overlaps p.mnc q.mnc)
    (h : defaultOi p = defaultOi q) : p = q := by
  simp only [defaultOi, mncLabel, mccLabel, List.cons.injEq, and_true] at h
  have hmnc : p.mnc.padded = q.mnc.padded :=
    digitsToChars_injective (List.append_cancel_left h.1)
  have hmcc : p.mcc.digits = q.mcc.digits :=
    digitsToChars_injective (List.append_cancel_left h.2)
  obtain ⟨⟨a, b, c⟩, pm⟩ := p
  obtain ⟨⟨a', b', c'⟩, qm⟩ := q
  simp only [Mcc.digits, List.cons.injEq, and_true] at hmcc
  obtain ⟨rfl, rfl, rfl⟩ := hmcc
  have hn := hn rfl
  cases pm <;> cases qm <;> simp_all [Mnc.padded, Mnc.Overlaps]

/-- Within an allocation without overlapping MNCs (clause 2.2), distinct
PLMNs of the same MCC have distinct Operator Identifiers, whatever the length
of the MNC. -/
theorem defaultOi_injOn_allocation (a : MncAllocation) (h : a.NoOverlap) {m n : Mnc}
    (hm : m ∈ a.mncs) (hn : n ∈ a.mncs)
    (he : defaultOi ⟨a.mcc, m⟩ = defaultOi ⟨a.mcc, n⟩) : m = n := by
  simp only [defaultOi, mncLabel, List.cons.injEq, and_true] at he
  have := List.append_cancel_left he.1
  exact a.padded_injOn h hm hn (digitsToChars_injective this)

/-- Three digit coding of the MNC and of the MCC in the Operator Identifier;
a two digit MNC gets a leading `0`. -/
theorem defaultOi_coding (p : PlmnId) :
    (mncLabel p).length = 6 ∧ (mccLabel p).length = 6 ∧ (defaultOi p).length = 3 := by
  simp [mncLabel, mccLabel, Mnc.toChars3, Mcc.toChars, digitsToChars_length, Mnc.length_padded,
    Mcc.digits, defaultOi]

/-- Example of clause 9.1.2: MCC 345 and MNC 12 give `mnc012.mcc345.gprs`. -/
example : String.ofList (toText (defaultOi ⟨⟨3, 4, 5⟩, .two 1 2⟩)) = "mnc012.mcc345.gprs" := by
  decide

/-- An APN Operator Identifier replacement: the default Operator Identifier
preceded by one or more labels (clause 9.1.2). Which labels precede is up to
the operators. -/
@[req "REQ-23003-9.1.2-008" "REQ-23003-9.1.2-009"]
def replacementOi (pre : Labels) (p : PlmnId) : Labels := pre ++ defaultOi p

/-- Reads an Operator Identifier replacement: the three trailing labels are the
default Operator Identifier; the leading ones are returned. -/
def parseReplacementOi? (isTwo : Bool) (ls : Labels) : Option (Labels × PlmnId) :=
  if 3 ≤ ls.length then
    (parseOi? isTwo (ls.drop (ls.length - 3))).map (fun p => (ls.take (ls.length - 3), p))
  else none

theorem parseReplacementOi?_replacementOi (pre : Labels) (p : PlmnId) :
    parseReplacementOi? (decide (p.mnc.length = 2)) (replacementOi pre p) = some (pre, p) := by
  simp only [parseReplacementOi?, replacementOi, List.length_append]
  have h3 : (defaultOi p).length = 3 := (defaultOi_coding p).2.2
  have h3le : 3 ≤ pre.length + 3 := by omega
  rw [h3]
  simp only [h3le, ↓reduceIte]
  rw [show pre.length + 3 - 3 = pre.length by omega,
    List.drop_left' rfl, List.take_left' rfl, parseOi?_defaultOi]
  rfl

example : String.ofList (toText (replacementOi [String.toList "province1"] ⟨⟨3, 4, 5⟩, .two 1 2⟩)) =
    "province1.mnc012.mcc345.gprs" := by decide

example : String.ofList (toText (replacementOi ["ggsn-cluster-A".toList, "provinceB".toList]
    ⟨⟨3, 4, 5⟩, .two 1 2⟩)) = "ggsn-cluster-A.provinceB.mnc012.mcc345.gprs" := by decide

/-- Operator Identifier used for DNS resolution: when the GGSN/PGW of the VPLMN
is selected, the Operator Identifier is built from the serving network PLMN-Id
and the replacement field is ignored; otherwise the replacement (if any) or
the default Operator Identifier of the HPLMN is used. -/
@[req "REQ-23003-9.1.2-004"]
def selectOi (vplmnSelected : Bool) (serving home : PlmnId) (replacement : Option Labels) :
    Labels :=
  if vplmnSelected then defaultOi serving
  else match replacement with
    | some r => r
    | none => defaultOi home

theorem selectOi_ignores_replacement (serving home : PlmnId) (r : Option Labels) :
    selectOi true serving home r = defaultOi serving := rfl

/-- A DNS translation table maps APN Operator Identifiers (domain names) to
the address of a GGSN/PGW. -/
def DnsTable (Addr : Type) := Labels → Option Addr

/-- The PLMN translates its default Operator Identifier. It may provide
translations of other, more human-readable Operator Identifiers in addition. -/
def ProvidesDefaultOi {Addr : Type} (t : DnsTable Addr) (p : PlmnId) : Prop :=
  (t (defaultOi p)).isSome

/-- Adding human readable aliases keeps the default translation. -/
theorem providesDefaultOi_with_alias {Addr : Type} (t : DnsTable Addr) (p : PlmnId)
    (h : ProvidesDefaultOi t p) (alias_ : Labels) (a : Addr) (hne : alias_ ≠ defaultOi p) :
    ProvidesDefaultOi (fun n => if n = alias_ then some a else t n) p := by
  unfold ProvidesDefaultOi at *
  simp [Ne.symm hne, h]

/-- The APN built from an APN-OI replacement is only used for DNS translation;
the APN sent over GTP interfaces does not contain the replacement (it follows
the rules of TS 23.060 and TS 23.401). -/
def gtpApn (ni : Labels) (oi : Option PlmnId) (_replacement : Option Labels) : Labels :=
  ni ++ (oi.map defaultOi).getD []

theorem gtpApn_independent_of_replacement (ni : Labels) (oi : Option PlmnId)
    (r r' : Option Labels) : gtpApn ni oi r = gtpApn ni oi r' := rfl

/-! ### Complete APN -/

/-- An APN: mandatory Network Identifier and optional Operator Identifier. -/
structure Apn where
  ni : Labels
  oi : Option PlmnId

namespace Apn

/-- The labels of the APN: Network Identifier then Operator Identifier. -/
def labels (a : Apn) : Labels := a.ni ++ (a.oi.map defaultOi).getD []

/-- Valid APN: valid Network Identifier and, with the Operator Identifier, at
most 100 octets after encoding. The labels follow the DNS name syntax. -/
@[req "REQ-23003-9.1-001"]
def Valid (a : Apn) : Prop := NiValid a.ni ∧ (a.oi.isSome → (encode a.labels).length ≤ 100)

/-- Splits a label sequence into Network Identifier and Operator Identifier.
Since a Network Identifier never ends in `gprs`, a final `gprs` label marks the
Operator Identifier. -/
def parse? (isTwo : Bool) (ls : Labels) : Option Apn :=
  if 4 ≤ ls.length ∧ (ls.getLast?.map lower) = some gprsLabel then
    (parseOi? isTwo (ls.drop (ls.length - 3))).map (fun p => ⟨ls.take (ls.length - 3), some p⟩)
  else some ⟨ls, none⟩

theorem labels_length (a : Apn) (p : PlmnId) (h : a.oi = some p) :
    a.labels.length = a.ni.length + 3 := by
  simp [labels, h, defaultOi]

theorem parse?_labels (a : Apn) (hv : NiValid a.ni) :
    parse? (decide (a.oi.any (fun p => p.mnc.length = 2))) a.labels = some a := by
  obtain ⟨ni, oi⟩ := a
  have hne : ni ≠ [] := hv.2.1.1
  cases oi with
  | none =>
    have hg : endsInGprs ni = false := hv.2.2.1.2
    simp only [parse?, labels, Option.map_none, Option.getD_none, List.append_nil]
    have hc : ¬ (4 ≤ ni.length ∧ (ni.getLast?.map lower) = some gprsLabel) := by
      rintro ⟨_, h⟩
      simp only [endsInGprs] at hg
      cases hl : ni.getLast? with
      | none => simp [hl] at h
      | some l =>
        simp only [hl, Option.map_some, Option.some.injEq] at h
        simp [hl, h] at hg
        exact hg rfl
    simp only [hc, ↓reduceIte]
  | some p =>
    have h3 : ni.length ≥ 1 := List.length_pos_iff.mpr hne
    simp only [labels, Option.map_some, Option.getD_some, parse?]
    have hlen : (ni ++ defaultOi p).length = ni.length + 3 := by
      simp [defaultOi]
    have hlast : (ni ++ defaultOi p).getLast? = some gprsLabel := by
      simp [defaultOi]
    have hc : 4 ≤ (ni ++ defaultOi p).length ∧
        ((ni ++ defaultOi p).getLast?.map lower) = some gprsLabel :=
      ⟨by omega, by rw [hlast]; simp [lower_gprs]⟩
    simp only [hc, and_self, ↓reduceIte]
    rw [hlen, show ni.length + 3 - 3 = ni.length by omega,
      List.drop_left' rfl, List.take_left' rfl]
    simp [parseOi?_defaultOi]

end Apn

theorem alnum_digitsToChars (ds : List Digit) : ∀ c ∈ digitsToChars ds, c.isAlphanum = true := by
  have hd : ∀ d : Digit, d.toChar.isAlphanum = true := by decide
  intro c hc
  simp only [digitsToChars, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  exact hd d

theorem alnum_hexToChars (ds : List HexDigit) : ∀ c ∈ hexToChars ds, c.isAlphanum = true := by
  have hd : ∀ d : HexDigit, d.toChar.isAlphanum = true := by decide
  intro c hc
  simp only [hexToChars, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  exact hd d

theorem isDnsLabel_mncLabel (p : PlmnId) : isDnsLabel (mncLabel p) = true := by
  have h3 : ∀ c ∈ "mnc".toList, c.isAlphanum = true := by decide
  apply isDnsLabel_intro
  · simp [mncLabel]
  · simp [mncLabel, Mnc.toChars3, digitsToChars_length, Mnc.length_padded]
  · intro c hc
    simp only [mncLabel, List.mem_append] at hc
    rcases hc with hc | hc
    · exact h3 c hc
    · exact alnum_digitsToChars _ c hc

theorem isDnsLabel_mccLabel (p : PlmnId) : isDnsLabel (mccLabel p) = true := by
  have h3' : ∀ c ∈ "mcc".toList, c.isAlphanum = true := by decide
  apply isDnsLabel_intro
  · simp [mccLabel]
  · simp [mccLabel, Mcc.toChars, digitsToChars_length, Mcc.digits]
  · intro c hc
    simp only [mccLabel, List.mem_append] at hc
    rcases hc with hc | hc
    · exact h3' c hc
    · exact alnum_digitsToChars _ c hc

theorem isDnsLabel_gprs : isDnsLabel gprsLabel = true := by decide

theorem defaultOi_wellFormed (p : PlmnId) : wellFormed (defaultOi p) = true := by
  simp [wellFormed, defaultOi, isDnsLabel_mncLabel, isDnsLabel_mccLabel, isDnsLabel_gprs]

/-- Name of an APN given by labels (default Operator Identifier appended). -/
theorem Apn.wellFormed_of_valid (a : Apn) (hv : NiValid a.ni) : wellFormed a.labels = true := by
  obtain ⟨ni, oi⟩ := a
  have hn := hv.1
  cases oi with
  | none => simpa [Apn.labels] using hn
  | some p =>
    have ho := defaultOi_wellFormed p
    simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, ne_eq] at hn ho ⊢
    refine ⟨?_, fun l hl => ?_⟩
    · simp [Apn.labels]
      intro h; exact absurd h hn.1
    · simp only [Apn.labels, Option.map_some, Option.getD_some, List.mem_append] at hl
      rcases hl with hl | hl
      · exact hn.2 l hl
      · exact ho.2 l hl

/-- The full dotted APN text parses back to the APN. -/
theorem Apn.parseText_roundtrip (a : Apn) (hv : NiValid a.ni) :
    (parseText? (toText a.labels)).bind
      (Apn.parse? (decide (a.oi.any (fun p => p.mnc.length = 2)))) = some a := by
  rw [parseText?_toText _ (Apn.wellFormed_of_valid a hv)]
  exact Apn.parse?_labels a hv

example : NiValid ["internet".toList] := by
  unfold NiValid NiLength NiForbiddenStrings NiNotReserved
  decide

example : NiValid ["ims".toList] := by
  unfold NiValid NiLength NiForbiddenStrings NiNotReserved
  decide

/-- `gprs` as last label, a `rac` prefix and the wild card are rejected. -/
example : ¬ NiValid ["internet".toList, "gprs".toList] := by
  unfold NiValid NiLength NiForbiddenStrings NiNotReserved
  decide

example : ¬ NiValid ["racnet".toList] := by
  unfold NiValid NiLength NiForbiddenStrings NiNotReserved
  decide

example : ¬ NiValid ["*".toList] := by
  unfold NiValid NiLength NiForbiddenStrings NiNotReserved
  decide

/-- A Network Identifier longer than 63 octets is rejected. -/
example : ¬ NiLength ["aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".toList] := by
  unfold NiLength
  decide

/-- Full APN of the example: `internet.mnc012.mcc345.gprs`. -/
example : String.ofList (toText (Apn.labels ⟨["internet".toList], some ⟨⟨3, 4, 5⟩, .two 1 2⟩⟩)) =
    "internet.mnc012.mcc345.gprs" := by decide

example : (encode ["ab".toList, "c".toList]) = [2, 97, 98, 1, 99] := by decide

/-! ### Wild card APN (clause 9.2) -/

/-- The APN field of a subscription: a wild card or a Network Identifier. -/
inductive ApnField where
  | wildcard
  | network (ni : Labels)

namespace ApnField

/-- The wild card is written `*`. -/
def toText : ApnField → List Char
  | wildcard => ['*']
  | network ni => Apn.toText ni

def parse? (cs : List Char) : Option ApnField :=
  if cs = ['*'] then some wildcard else (parseText? cs).map network

theorem parse?_toText (f : ApnField) (h : match f with | wildcard => True | network ni => NiValid ni) :
    parse? f.toText = some f := by
  cases f with
  | wildcard => simp [toText, parse?]
  | network ni =>
    have hn : joinDots ni ≠ ['*'] := h.2.2.2.1
    have := parseText?_toText ni h.1
    unfold Apn.toText at this
    simp [toText, parse?, Apn.toText, hn, this]

end ApnField

/-- The APN field in the HLR may contain a wild card APN if the HPLMN operator
allows the subscriber to access any network of a given PDP Type. -/
@[req "REQ-23003-9.2-001"]
def WildcardAllowed (operatorAllowsAnyNetwork : Bool) (f : ApnField) : Prop :=
  f = .wildcard → operatorAllowsAnyNetwork = true

/-- When the SGSN receives the wild card APN it may choose either the Network
Identifier received from the Mobile Station or a default Network Identifier
for addressing the GGSN; otherwise it uses the subscribed Network Identifier. -/
@[req "REQ-23003-9.2-002"]
def SgsnApnChoice (received : ApnField) (fromMs : Labels) (default : Labels) (chosen : Labels) :
    Prop :=
  match received with
  | .wildcard => chosen = fromMs ∨ chosen = default
  | .network ni => chosen = ni

/-! ### Different stage 3 encodings -/

/-- Stage 3 protocol specifications may specify different encodings of the APN
taking precedence over the definitions of clause 9.1. -/
@[req "REQ-23003-9.1-004"]
def effectiveEncoding (stage3Override : Option (Labels → List Nat)) : Labels → List Nat :=
  stage3Override.getD encode

theorem effectiveEncoding_override (e : Labels → List Nat) : effectiveEncoding (some e) = e := rfl

/-! ### Clause 9A: DNN -/

/-- The Data Network Name is equivalent to an APN: same structure. -/
abbrev Dnn := Labels

/-- The DNN is a reference to a data network and may be used to select a SMF
or UPF: a selection table indexed by the DNN. -/
def selectByDnn {NF : Type} (table : Dnn → Option NF) (d : Dnn) : Option NF := table d

/-- In SNPNs the DNN Operator Identifier is `nid<NID>.mnc<MNC>.mcc<MCC>.gprs`. -/
@[req "REQ-23003-9-003"]
def snpnDnnOi (nid : Nid) (p : PlmnId) : Labels := ("nid".toList ++ nid.toChars) :: defaultOi p

/-- The requirements for the APN of clause 9 apply to the DNN: a DNN is a valid
APN (Network Identifier, optionally followed by the Operator Identifier, at most
100 octets after encoding), or in an SNPN a valid Network Identifier followed by
the SNPN Operator Identifier within the same 100 octets. -/
@[req "REQ-23003-9-002"]
def DnnValid (d : Dnn) : Prop :=
  (∃ a : Apn, a.Valid ∧ a.labels = d) ∨
    (∃ ni nid p, NiValid ni ∧ d = ni ++ snpnDnnOi nid p ∧ (encode d).length ≤ 100)

/-- A valid Network Identifier alone is a valid DNN. -/
theorem dnnValid_of_niValid {d : Dnn} (h : NiValid d) : DnnValid d :=
  .inl ⟨⟨d, none⟩, ⟨h, fun h' => by simp at h'⟩, by simp [Apn.labels]⟩

/-- Reads an SNPN DNN Operator Identifier. -/
def parseSnpnDnnOi? (isTwo : Bool) (ls : Labels) : Option (Nid × PlmnId) :=
  match ls with
  | [n, a, b, g] => do
    let r ← stripPrefix? "nid".toList (lower n)
    let nid ← Nid.parse? r
    let p ← parseOi? isTwo [a, b, g]
    pure (nid, p)
  | _ => none

theorem lower_nid (nid : Nid) : lower ("nid".toList ++ nid.toChars) = "nid".toList ++ nid.toChars := by
  have : ∀ d : HexDigit, d.toChar.toLower = d.toChar := by decide
  have h2 : lower (hexToChars []) = [] := rfl
  have hh : ∀ ds : List HexDigit, lower (hexToChars ds) = hexToChars ds := by
    intro ds
    simp [lower, hexToChars, List.map_map, Function.comp_def, this]
  simp only [lower, List.map_append, Nid.toChars, hexFixed]
  have e1 := hh (toFixed 16 1 nid.mode.val)
  have e2 := hh (toFixed 16 10 nid.value.val)
  simp only [lower] at e1 e2
  rw [e1, e2]
  have : "nid".toList.map Char.toLower = "nid".toList := by decide
  rw [this]

theorem parseSnpnDnnOi?_snpnDnnOi (nid : Nid) (p : PlmnId) :
    parseSnpnDnnOi? (decide (p.mnc.length = 2)) (snpnDnnOi nid p) = some (nid, p) := by
  simp only [snpnDnnOi, defaultOi, parseSnpnDnnOi?, lower_nid, stripPrefix?_append]
  have := parseOi?_defaultOi p
  simp only [defaultOi] at this
  simp [this, Nid.parse?_toChars]

example : String.ofList (toText (snpnDnnOi (Nid.ofPen ⟨32473, by decide⟩ ⟨0xd5, by decide⟩)
    ⟨⟨3, 4, 5⟩, .two 1 2⟩)) = "nid000007ed9d5.mnc012.mcc345.gprs" := by decide

/-! ## Clause 10: CTS identities -/

/-- Packing a high part and a low part below `2 ^ k`. -/
theorem pack_div (hi lo k : Nat) (h : lo < 2 ^ k) : (hi * 2 ^ k + lo) / 2 ^ k = hi := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt h, Nat.zero_add]

theorem pack_mod (hi lo k : Nat) (h : lo < 2 ^ k) : (hi * 2 ^ k + lo) % 2 ^ k = lo := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

/-! ### CTSMSI (clause 10.2) -/

/-- CTS Mobile Subscriber Identity (figure 13): 2 bit type and 20 bit
significant part, 22 bits in total. -/
structure Ctsmsi where
  ty : Fin 4
  sig : Fin (2 ^ 20)
  deriving DecidableEq, Repr

namespace Ctsmsi

/-- Type 00: Default Individual CTSMSI. -/
def defaultIndividualType : Fin 4 := 0
/-- Type 01: Reserved. -/
def reservedType : Fin 4 := 1
/-- Type 10: Assigned Individual CTSMSI. -/
def assignedIndividualType : Fin 4 := 2
/-- Type 11: Assigned Connectionless Group CTSMSI. -/
def assignedGroupType : Fin 4 := 3

/-- The 22 bits of the CTSMSI as a number. -/
def toNat (m : Ctsmsi) : Fin (2 ^ 22) :=
  ⟨m.ty.val * 2 ^ 20 + m.sig.val, by have := m.ty.isLt; have := m.sig.isLt; omega⟩

/-- Splits 22 bits into type and significant part. -/
def ofNat (n : Fin (2 ^ 22)) : Ctsmsi :=
  ⟨⟨n.val / 2 ^ 20, by have := n.isLt; omega⟩, ⟨n.val % 2 ^ 20, Nat.mod_lt _ (by omega)⟩⟩

theorem ofNat_toNat (m : Ctsmsi) : ofNat m.toNat = m := by
  obtain ⟨⟨t, ht⟩, ⟨s, hs⟩⟩ := m
  simp only [ofNat, toNat]
  have e1 := pack_div t s 20 hs
  have e2 := pack_mod t s 20 hs
  simp only [e1, e2]

theorem toNat_ofNat (n : Fin (2 ^ 22)) : (ofNat n).toNat = n := by
  apply Fin.ext
  simp only [toNat, ofNat]
  omega

theorem toNat_injective : Function.Injective toNat := by
  intro a b h
  rw [← ofNat_toNat a, ← ofNat_toNat b, h]

/-- The 22 bits padded with 2 leading zeroes give a 6 digit hexadecimal value
(clause 10.2.4). -/
def toChars (m : Ctsmsi) : List Char := hexFixed 6 m.toNat.val

/-- Reads six hexadecimal digits; the two leading padding bits must be zero. -/
def parse? (cs : List Char) : Option Ctsmsi :=
  match parseHexFixed 6 cs with
  | some n => if h : n < 2 ^ 22 then some (ofNat ⟨n, h⟩) else none
  | none => none

theorem parse?_toChars (m : Ctsmsi) : parse? m.toChars = some m := by
  have h22 : m.toNat.val < 16 ^ 6 := by have := m.toNat.isLt; omega
  simp only [parse?, toChars, parseHexFixed_hexFixed 6 _ h22]
  simp [m.toNat.isLt, ofNat_toNat]

/-- Clause 10.2.4 example: binary 11 1001 0010 0000 1011 1100 is hexadecimal
`39 20 BC`. -/
theorem example_value :
    (⟨3, ⟨0x920BC, by decide⟩⟩ : Ctsmsi).toNat.val = 0x3920BC := by decide

example : String.ofList (toChars ⟨3, ⟨0x920BC, by decide⟩⟩) = "3920bc" := by decide

/-- Allocation range of the significant part of an assigned CTSMSI: `00001`
to `FFFFE`. -/
@[req "REQ-23003-10.2.3-001"]
def SigInAssignedRange (m : Ctsmsi) : Prop := 1 ≤ m.sig.val ∧ m.sig.val ≤ 0xFFFFE

/-- The CTS-FP shall not allocate a significant part of `00000` or `FFFFF` and
shall not allocate an Assigned CTSMSI with the Reserved (or default) type. -/
@[req "REQ-23003-10.2.3-002"]
def AssignmentAllowed (m : Ctsmsi) : Prop :=
  (m.ty = assignedIndividualType ∨ m.ty = assignedGroupType) ∧ SigInAssignedRange m

instance (m : Ctsmsi) : Decidable (AssignmentAllowed m) := by
  unfold AssignmentAllowed SigInAssignedRange; infer_instance

/-- `FFFFF` of the Assigned Connectionless Group CTSMSI is the Connectionless
Broadcast Identifier in all CTS-MSs. -/
@[req "REQ-23003-10.2.3-004"]
def IsConnectionlessBroadcastId (m : Ctsmsi) : Prop :=
  m.ty = assignedGroupType ∧ m.sig.val = 0xFFFFF

/-- Reception of an assignment by a CTS-MS: assignments the CTS-FP was not
allowed to make are ignored, the CTSMSI is kept. -/
@[req "REQ-23003-10.2.3-003"]
def receiveAssignment (current assigned : Ctsmsi) : Ctsmsi :=
  if AssignmentAllowed assigned then assigned else current

theorem receiveAssignment_ignored (current assigned : Ctsmsi) (h : ¬ AssignmentAllowed assigned) :
    receiveAssignment current assigned = current := by
  simp [receiveAssignment, h]

/-- The Connectionless Broadcast Identifier is never an allowed assignment. -/
theorem broadcastId_not_assignable (m : Ctsmsi) (h : IsConnectionlessBroadcastId m) :
    ¬ AssignmentAllowed m := by
  rintro ⟨_, _, h2⟩
  have := h.2
  omega

/-- The Default Individual CTSMSI carries the least significant portion of the
IMSI (here: the IMSI number modulo `2 ^ 20`; the specification does not give the
exact extraction). -/
def defaultOfImsi (imsi : List Digit) : Ctsmsi :=
  ⟨0, ⟨ofDigitsBE 10 imsi % 2 ^ 20, Nat.mod_lt _ (by omega)⟩⟩

end Ctsmsi

/-! ### FPBI (clause 10.3) -/

/-- Fixed Part Beacon Identity (figure 14): 19 bits, a 2 bit type and a 17 bit
significant part. -/
structure Fpbi where
  val : Fin (2 ^ 19)
  deriving DecidableEq, Repr

namespace Fpbi

/-- The FPBI Type (2 most significant bits). -/
def ty (f : Fpbi) : Nat := f.val.val / 2 ^ 17

/-- The significant part (17 least significant bits). -/
def sig (f : Fpbi) : Nat := f.val.val % 2 ^ 17

/-- The 3-bit training sequence code: the three least significant bits. -/
def tsc (f : Fpbi) : Nat := f.val.val % 8

/-- FPBI classes: A residential and single-cell systems, B multi-cell PABXs. -/
inductive Class where
  | A | B
  deriving DecidableEq, Repr

/-- Type 00 is class A, type 01 is class B; all other values are reserved and
CTS-MSs treat them as class A. -/
@[req "REQ-23003-10.3.2.1-001"]
def cls (f : Fpbi) : Class := if f.ty = 1 then .B else .A

theorem reserved_treated_as_A (f : Fpbi) (h : f.ty = 2 ∨ f.ty = 3) : f.cls = .A := by
  have : f.ty ≠ 1 := by omega
  simp [cls, this]

/-- A class A FPBI: type 00 and the 17 bit Fixed Part Number. The FPN holds the
least significant bits of the serial number of the IFPEI. -/
def classA (fpn : Fin (2 ^ 17)) : Fpbi :=
  ⟨⟨fpn.val, by have := fpn.isLt; omega⟩⟩

/-- The FPBI Length Indicator of a class A FPBI is 19. -/
def classAFli : Nat := 19

theorem classA_cls (fpn : Fin (2 ^ 17)) : (classA fpn).cls = .A := by
  have : (classA fpn).ty = 0 := by
    have := fpn.isLt
    simp only [ty, classA]; omega
  simp [cls, this]

/-- Layout of a class B FPBI chosen by the manufacturer or system installer:
the lengths of CNN, FPN and RPN sum to the 17 bits of the significant part. -/
structure ClassBLayout where
  cnnLen : Nat
  fpnLen : Nat
  rpnLen : Nat
  total : cnnLen + fpnLen + rpnLen = 17

/-- A class B FPBI built from CNN, FPN and RPN. -/
def classB (L : ClassBLayout) (cnn fpn rpn : Nat) : Nat :=
  2 ^ 17 + (cnn * 2 ^ L.fpnLen + fpn) * 2 ^ L.rpnLen + rpn

/-- The FPBI Length Indicator of a class B FPBI is `2 + CNN Length`. -/
@[req "REQ-23003-10.3.2.3-001"]
def classBFli (L : ClassBLayout) : Nat := 2 + L.cnnLen

theorem classB_lt (L : ClassBLayout) (cnn fpn rpn : Nat) (hc : cnn < 2 ^ L.cnnLen)
    (hf : fpn < 2 ^ L.fpnLen) (hr : rpn < 2 ^ L.rpnLen) : classB L cnn fpn rpn < 2 ^ 19 := by
  have e : 2 ^ 17 = 2 ^ L.cnnLen * 2 ^ L.fpnLen * 2 ^ L.rpnLen := by
    rw [← Nat.pow_add, ← Nat.pow_add, L.total]
  have h1 : (cnn + 1) * 2 ^ L.fpnLen ≤ 2 ^ L.cnnLen * 2 ^ L.fpnLen :=
    Nat.mul_le_mul_right _ hc
  have h2 : (cnn * 2 ^ L.fpnLen + fpn + 1) * 2 ^ L.rpnLen ≤ 2 ^ L.cnnLen * 2 ^ L.fpnLen * 2 ^ L.rpnLen :=
    Nat.mul_le_mul_right _ (by rw [Nat.succ_mul] at h1; omega)
  rw [Nat.succ_mul] at h2
  unfold classB
  have : (2 : Nat) ^ 19 = 2 ^ 17 * 4 := by decide
  omega

/-- The type of a class B FPBI is 01. -/
theorem classB_ty (L : ClassBLayout) (cnn fpn rpn : Nat) (hc : cnn < 2 ^ L.cnnLen)
    (hf : fpn < 2 ^ L.fpnLen) (hr : rpn < 2 ^ L.rpnLen) :
    classB L cnn fpn rpn / 2 ^ 17 = 1 := by
  have e : 2 ^ 17 = 2 ^ L.cnnLen * 2 ^ L.fpnLen * 2 ^ L.rpnLen := by
    rw [← Nat.pow_add, ← Nat.pow_add, L.total]
  have h1 : (cnn + 1) * 2 ^ L.fpnLen ≤ 2 ^ L.cnnLen * 2 ^ L.fpnLen :=
    Nat.mul_le_mul_right _ hc
  have h2 : (cnn * 2 ^ L.fpnLen + fpn + 1) * 2 ^ L.rpnLen ≤ 2 ^ L.cnnLen * 2 ^ L.fpnLen * 2 ^ L.rpnLen :=
    Nat.mul_le_mul_right _ (by rw [Nat.succ_mul] at h1; omega)
  rw [Nat.succ_mul] at h2
  unfold classB
  omega

/-- Decoding of the fields of a class B FPBI. -/
def classBFields (L : ClassBLayout) (v : Nat) : Nat × Nat × Nat :=
  let s := v % 2 ^ 17
  (s / 2 ^ L.rpnLen / 2 ^ L.fpnLen, (s / 2 ^ L.rpnLen) % 2 ^ L.fpnLen, s % 2 ^ L.rpnLen)

theorem classBFields_classB (L : ClassBLayout) (cnn fpn rpn : Nat) (hc : cnn < 2 ^ L.cnnLen)
    (hf : fpn < 2 ^ L.fpnLen) (hr : rpn < 2 ^ L.rpnLen) :
    classBFields L (classB L cnn fpn rpn) = (cnn, fpn, rpn) := by
  have e : 2 ^ 17 = 2 ^ L.cnnLen * 2 ^ L.fpnLen * 2 ^ L.rpnLen := by
    rw [← Nat.pow_add, ← Nat.pow_add, L.total]
  have hs : (classB L cnn fpn rpn) % 2 ^ 17 = (cnn * 2 ^ L.fpnLen + fpn) * 2 ^ L.rpnLen + rpn := by
    have h1 : (cnn + 1) * 2 ^ L.fpnLen ≤ 2 ^ L.cnnLen * 2 ^ L.fpnLen :=
      Nat.mul_le_mul_right _ hc
    have h2 : (cnn * 2 ^ L.fpnLen + fpn + 1) * 2 ^ L.rpnLen ≤
        2 ^ L.cnnLen * 2 ^ L.fpnLen * 2 ^ L.rpnLen :=
      Nat.mul_le_mul_right _ (by rw [Nat.succ_mul] at h1; omega)
    rw [Nat.succ_mul] at h2
    unfold classB
    have : 2 ^ 17 + (cnn * 2 ^ L.fpnLen + fpn) * 2 ^ L.rpnLen + rpn =
        ((cnn * 2 ^ L.fpnLen + fpn) * 2 ^ L.rpnLen + rpn) + 1 * 2 ^ 17 := by omega
    rw [this, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)
  have e1 := pack_div (cnn * 2 ^ L.fpnLen + fpn) rpn L.rpnLen hr
  have e2 := pack_mod (cnn * 2 ^ L.fpnLen + fpn) rpn L.rpnLen hr
  have e3 := pack_div cnn fpn L.fpnLen hf
  have e4 := pack_mod cnn fpn L.fpnLen hf
  simp only [classBFields, hs, e1, e2, e3, e4]

end Fpbi

/-- CTS-MS Access Rights Key (clause 10.1): the FPBI and the FPBI Length
Indicator giving the relevant leading part of the FPBI used to control access. -/
structure AccessRightsKey where
  fpbi : Fpbi
  fli : Fin 20

/-- The Access Rights Key of a class A FPBI: its FPBI Length Indicator is set to 19. -/
@[req "REQ-23003-10.3.2.2-001"]
def classAKey (fpn : Fin (2 ^ 17)) : AccessRightsKey := ⟨Fpbi.classA fpn, 19⟩

/-- A broadcast FPBI is identified by a key when the leading `fli` bits agree. -/
def AccessRightsKey.Identifies (k : AccessRightsKey) (broadcast : Fpbi) : Prop :=
  broadcast.val.val / 2 ^ (19 - k.fli.val) = k.fpbi.val.val / 2 ^ (19 - k.fli.val)

/-- A CTS-MS may access a CTS-FP whose broadcast FPBI is identified by any of
its Access Rights Keys. -/
def MayAccess (keys : List AccessRightsKey) (broadcast : Fpbi) : Prop :=
  ∃ k ∈ keys, k.Identifies broadcast

/-- With a length indicator of 19 the whole FPBI is compared. -/
theorem identifies_full (k : AccessRightsKey) (b : Fpbi) (h : k.fli.val = 19) :
    k.Identifies b ↔ b = k.fpbi := by
  unfold AccessRightsKey.Identifies
  rw [h]
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one]
  constructor
  · intro e; exact congrArg Fpbi.mk (Fin.ext e)
  · intro e; rw [e]

/-- An enrolled CTS-MS stores the FPBI to which its assigned CTSMSI is related
(clause 10.3.1). -/
structure CtsMsEnrolment where
  assigned : Ctsmsi
  fpbi : Fpbi

/-- Enrolment of a CTS-MS: it stores the FPBI to which its assigned CTSMSI is related. -/
@[req "REQ-23003-10.3.1-001"]
def CtsMsEnrolment.enrol (relatedFpbi : Ctsmsi → Fpbi) (assigned : Ctsmsi) : CtsMsEnrolment :=
  ⟨assigned, relatedFpbi assigned⟩

/-- State of a CTS-FP: its FPBI is allocated during the initialisation
procedure. -/
inductive CtsFpState where
  | uninitialised
  | initialised (fpbi : Fpbi)

/-- The FPBI of a fixed part, defined once it is initialised. -/
def CtsFpState.fpbi? : CtsFpState → Option Fpbi
  | .uninitialised => none
  | .initialised f => some f

/-- The initialisation procedure allocates the FPBI. -/
@[req "REQ-23003-10.3.3-001"]
def CtsFpState.initialise (_ : CtsFpState) (f : Fpbi) : CtsFpState := .initialised f

/-- An enrolment is still valid for a fixed part if the stored FPBI is the
fixed part's FPBI. -/
def CtsMsEnrolment.ValidFor (e : CtsMsEnrolment) (fp : CtsFpState) : Prop := fp.fpbi? = some e.fpbi

/-- Any change of the FPBI of a fixed part is a re-initialisation: each
enrolled CTS-MS needs to be enrolled again. -/
@[req "REQ-23003-10.3.3-002"]
theorem reinitialisation_invalidates_enrolments (fp : CtsFpState) (old new : Fpbi)
    (h : fp.fpbi? = some old) (hne : new ≠ old) (e : CtsMsEnrolment) (he : e.ValidFor fp) :
    ¬ e.ValidFor (fp.initialise new) := by
  unfold CtsMsEnrolment.ValidFor at *
  rw [h] at he
  have : e.fpbi = old := (Option.some.inj he).symm
  intro h2
  simp [CtsFpState.initialise, CtsFpState.fpbi?] at h2
  exact hne (h2.trans this)

/-- FPBI are not required to be unique, but registration attempts should be
limited towards fixed parts sharing the FPBI of another fixed part: at most
`limit` attempts when several fixed parts in reach have this FPBI. -/
@[req "REQ-23003-10.3.3-003"]
def RegistrationAttemptsLimited (limit : Nat) (fpsWithSameFpbi attempts : Nat) : Prop :=
  2 ≤ fpsWithSameFpbi → attempts ≤ limit

/-! ### IFPEI (clause 10.4) -/

/-- International Fixed Part Equipment Identity (figure 17): TAC (6 digits),
FAC (2), SNR (6), SVN (2); 16 decimal digits. -/
@[req "REQ-23003-10.4.2-001" "REQ-23003-10.4.2-002" "REQ-23003-10.4.2-003"
  "REQ-23003-10.4.2-004" "REQ-23003-10.4.2-005" "REQ-23003-10.4.2-006"
  "REQ-23003-10.4.2-007" "REQ-23003-10.4.2-008" "REQ-23003-10.4.2-009"]
structure Ifpei where
  tac : Fin (10 ^ 6)
  fac : Fin (10 ^ 2)
  snr : Fin (10 ^ 6)
  svn : Fin (10 ^ 2)
  deriving DecidableEq, Repr

namespace Ifpei

/-- The IFPEI as 16 decimal digits. -/
def toChars (i : Ifpei) : List Char :=
  decFixed 6 i.tac.val ++ decFixed 2 i.fac.val ++ decFixed 6 i.snr.val ++ decFixed 2 i.svn.val

/-- Reads 16 decimal digits. -/
def parse? (cs : List Char) : Option Ifpei := do
  let tac ← parseDecFixed 6 (cs.take 6)
  let r1 := cs.drop 6
  let fac ← parseDecFixed 2 (r1.take 2)
  let r2 := r1.drop 2
  let snr ← parseDecFixed 6 (r2.take 6)
  let svn ← parseDecFixed 2 (r2.drop 6)
  if h : tac < 10 ^ 6 ∧ fac < 10 ^ 2 ∧ snr < 10 ^ 6 ∧ svn < 10 ^ 2 then
    some ⟨⟨tac, h.1⟩, ⟨fac, h.2.1⟩, ⟨snr, h.2.2.1⟩, ⟨svn, h.2.2.2⟩⟩
  else none

theorem toChars_length (i : Ifpei) : i.toChars.length = 16 := by
  simp [toChars]

theorem parse?_toChars (i : Ifpei) : parse? i.toChars = some i := by
  obtain ⟨⟨t, ht⟩, ⟨f, hf⟩, ⟨s, hs⟩, ⟨v, hv⟩⟩ := i
  simp [toChars, parse?, List.append_assoc, List.take_left', List.drop_left',
    parseDecFixed_decFixed 6 t ht, parseDecFixed_decFixed 2 f hf,
    parseDecFixed_decFixed 6 s hs, parseDecFixed_decFixed 2 v hv, ht, hf, hs, hv]

/-- Only the SVN part of the IFPEI can be modified: TAC, FAC and SNR are
physically protected against unauthorised change. -/
@[req "REQ-23003-10.4.2-010"]
def UpdateAllowed (old new : Ifpei) : Prop :=
  new.tac = old.tac ∧ new.fac = old.fac ∧ new.snr = old.snr

theorem UpdateAllowed.of_svn (i : Ifpei) (v : Fin (10 ^ 2)) :
    UpdateAllowed i { i with svn := v } := ⟨rfl, rfl, rfl⟩

/-- SVN value 99 is reserved for future use: it is never allocated. -/
def SvnAllocatable (svn : Fin (10 ^ 2)) : Prop := svn.val ≠ 99

/-- Manufacturers allocate unique serial numbers in sequential order: the
allocated serial numbers are `start, start+1, ...`. -/
@[req "REQ-23003-10.4.3-001"]
def SequentialSnrs (start : Nat) (allocated : List Nat) : Prop :=
  allocated = List.range' start allocated.length

theorem SequentialSnrs.nodup {start : Nat} {l : List Nat} (h : SequentialSnrs start l) :
    l.Nodup := by
  unfold SequentialSnrs at h
  rw [h]
  exact List.nodup_range'

example : (Ifpei.mk ⟨123456, by decide⟩ ⟨78, by decide⟩ ⟨901234, by decide⟩ ⟨56, by decide⟩).toChars
    = "1234567890123456".toList := by decide

end Ifpei

/-! ### IFPSI (clause 10.5) -/

/-- International Fixed Part Subscription Identity (figure 18): MCC (3 digits),
CTS Operator Number (3 digits) and Fixed Part Identification Number, at most
15 digits in total, so the FPIN has 1 to 9 digits. -/
@[req "REQ-23003-10.5.2-001" "REQ-23003-10.5.2-002" "REQ-23003-10.5.2-004" "REQ-23003-10.5.2-005"
  "REQ-23003-10.5.2-006"]
structure Ifpsi where
  mcc : Mcc
  con : DigitString 3 3
  fpin : DigitString 1 9
  deriving DecidableEq

namespace Ifpsi

/-- The National Fixed Part Subscriber Identity: CON followed by FPIN. -/
def nfpsi (i : Ifpsi) : List Digit := i.con.val ++ i.fpin.val

/-- The IFPSI as decimal digits. -/
def toChars (i : Ifpsi) : List Char := i.mcc.toChars ++ i.con.toChars ++ i.fpin.toChars

/-- Reads an IFPSI. -/
def parse? (cs : List Char) : Option Ifpsi := do
  let mcc ← Mcc.parse? (cs.take 3)
  let r1 := cs.drop 3
  let con ← DigitString.parse? 3 3 (r1.take 3)
  let fpin ← DigitString.parse? 1 9 (r1.drop 3)
  pure ⟨mcc, con, fpin⟩

theorem parse?_toChars (i : Ifpsi) : parse? i.toChars = some i := by
  obtain ⟨mcc, con, fpin⟩ := i
  have h1 : mcc.toChars.length = 3 := by simp [Mcc.toChars, digitsToChars_length, Mcc.digits]
  have h2 : con.toChars.length = 3 := by
    have c1 := con.property.1
    have c2 := con.property.2
    simp only [DigitString.toChars, digitsToChars_length]
    omega
  simp [toChars, parse?, List.append_assoc, h1, List.take_left', List.drop_left', h2,
    Mcc.parse?_toChars, DigitString.parse?_toChars]

/-- At most 15 digits. -/
theorem toChars_length_le (i : Ifpsi) : i.toChars.length ≤ 15 := by
  have c1 := i.fpin.property.2
  have c2 := i.con.property.2
  simp only [toChars, Mcc.toChars, DigitString.toChars, digitsToChars_length, Mcc.digits,
    List.length_append, List.length_cons, List.length_nil]
  omega

/-- The IFPSI consists of decimal characters only. -/
@[req "REQ-23003-10.5.3-001"]
theorem toChars_decimal (i : Ifpsi) : ∀ c ∈ i.toChars, ∃ d : Digit, d.toChar = c := by
  intro c hc
  simp only [toChars, Mcc.toChars, DigitString.toChars, List.mem_append, digitsToChars,
    List.mem_map] at hc
  rcases hc with (⟨d, _, h⟩ | ⟨d, _, h⟩) | ⟨d, _, h⟩ <;> exact ⟨d, h⟩

/-- The allocation of the CTS Operator Number is the responsibility of the
national numbering plan administrator: the CON of an IFPSI must be one of the
numbers the national plan of its MCC assigned. -/
def NationallyAllocated (plan : Mcc → List (DigitString 3 3)) (i : Ifpsi) : Prop :=
  i.con ∈ plan i.mcc

/-- What a national numbering plan administrator of CTS decides: the CTS Operator
Numbers it allocates and the structure of the National Fixed Part Subscriber Identity. -/
structure NationalNfpsiPlan where
  conPlan : List (DigitString 3 3)
  nfpsiStructure : List Digit → Prop

/-- An IFPSI is nationally administered when both its CON and the structure of its NFPSI
are those of the national plan of its MCC. -/
@[req "REQ-23003-10.5.3-002"]
def NationallyAdministered (plan : Mcc → NationalNfpsiPlan) (i : Ifpsi) : Prop :=
  i.con ∈ (plan i.mcc).conPlan ∧ (plan i.mcc).nfpsiStructure i.nfpsi

/-- CTS Operators allocate unique Fixed Part Identification Numbers: no two
subscribers share an identification. -/
@[req "REQ-23003-10.5.3-003"]
def UniqueFpin (subscribers : List Ifpsi) : Prop := subscribers.Nodup

/-- A CTS operator allocating FPIN values sequentially never repeats one. -/
theorem uniqueFpin_of_distinct_fpins (subs : List Ifpsi) (h : (subs.map (·.fpin)).Nodup) :
    UniqueFpin subs := by
  unfold UniqueFpin
  have h' : List.Pairwise (fun a b => a.fpin ≠ b.fpin) subs := List.pairwise_map.mp h
  exact h'.imp (fun {a b} hne (e : a = b) => hne (by rw [e]))

/-- The MCC identifies the country, for instance 208 for France. -/
example : (Ifpsi.mk ⟨2, 0, 8⟩ ⟨[1, 2, 3], by decide⟩ ⟨[4, 5, 6, 7], by decide⟩).toChars =
    "2081234567".toList := by decide

end Ifpsi

/-! ## Clause 11: Localised Service Area -/

/-- LSA ID: 24 bits, numbered 0 to 23 with bit 0 the LSB. Bit 0 tells whether
the LSA is a PLMN significant number (0) or a universal LSA (1); the other 23
bits are the LSA code. -/
structure LsaId where
  val : Fin (2 ^ 24)
  deriving DecidableEq, Repr

namespace LsaId

/-- The two kinds of LSA. -/
inductive Kind where
  | plmnSignificant
  | universal
  deriving DecidableEq, Repr

/-- Bit 0 selects the kind. -/
def kind (l : LsaId) : Kind := if l.val.val % 2 = 0 then .plmnSignificant else .universal

/-- Bits 1 to 23: the code. -/
def code (l : LsaId) : Nat := l.val.val / 2

/-- Builds an LSA ID from kind and 23-bit code. -/
@[req "REQ-23003-11-004"]
def mk' (k : Kind) (code : Fin (2 ^ 23)) : LsaId :=
  ⟨⟨code.val * 2 + (match k with | .plmnSignificant => 0 | .universal => 1),
    by have := code.isLt; cases k <;> simp <;> omega⟩⟩

theorem kind_mk' (k : Kind) (c : Fin (2 ^ 23)) : (mk' k c).kind = k := by
  cases k <;> simp [kind, mk'] <;> omega

theorem code_mk' (k : Kind) (c : Fin (2 ^ 23)) : (mk' k c).code = c.val := by
  cases k <;> simp [code, mk'] <;> omega

theorem mk'_kind_code (l : LsaId) : mk' l.kind ⟨l.code, by have := l.val.isLt; simp [code]; omega⟩ = l := by
  obtain ⟨⟨v, hv⟩⟩ := l
  simp only [kind, code, mk']
  by_cases h : v % 2 = 0
  · simp [h]; omega
  · simp [h]; omega

/-- The LSA ID as 6 hexadecimal digits. -/
def toChars (l : LsaId) : List Char := hexFixed 6 l.val.val

/-- Reads 6 hexadecimal digits. -/
def parse? (cs : List Char) : Option LsaId :=
  match parseHexFixed 6 cs with
  | some n => if h : n < 2 ^ 24 then some ⟨⟨n, h⟩⟩ else none
  | none => none

theorem parse?_toChars (l : LsaId) : parse? l.toChars = some l := by
  have h : l.val.val < 16 ^ 6 := by have := l.val.isLt; omega
  simp only [parse?, toChars, parseHexFixed_hexFixed 6 _ h]
  simp [l.val.isLt]

end LsaId

/-- Cells may be grouped into localised service areas and no restriction is
placed on which cells may be grouped into a given LSA: whatever set of cells is
chosen, some assignment makes it exactly the cells of the LSA. -/
@[req "REQ-23003-11-001" "REQ-23003-11-002"]
theorem lsa_unrestricted {Cell : Type} (S : Cell → Prop) [DecidablePred S] (l : LsaId) :
    ∃ member : Cell → LsaId → Prop, ∀ x, member x l ↔ S x :=
  ⟨fun x id => id = l ∧ S x, fun x => by simp⟩

/-- The LSA ID is known both in the networks and in the SIM. -/
@[req "REQ-23003-11-003"]
def LsaKnown (networkLsas simLsas : List LsaId) (l : LsaId) : Prop :=
  l ∈ networkLsas ∧ l ∈ simLsas

/-! ## Executable checks -/

#guard String.ofList (toText (defaultOi ⟨⟨3, 4, 5⟩, .two 1 2⟩)) == "mnc012.mcc345.gprs"
#guard (Apn.parse? true (splitDots "internet.mnc012.mcc345.gprs".toList)).map
  (fun a => a.oi.map (·.mcc.toChars)) == some (some "345".toList)
#guard (parseText? "bad_label.example".toList).isNone
#guard (decode? (encode [String.toList "ab", String.toList "c"])) == some [String.toList "ab", String.toList "c"]
#guard (Ctsmsi.parse? "3920bc".toList).map (·.toNat.val) == some 0x3920BC
#guard (Ifpei.parse? "1234567890123456".toList).isSome
#guard (Ifpei.parse? "123456789012345".toList).isNone
#guard (HssId.parse? true "2081012345".toList).isSome
#guard (GsnAddress.parse? (GsnAddress.ipv4 10 0 0 1).toOctets).isSome

end FiveGLean.TS23003.Apn
