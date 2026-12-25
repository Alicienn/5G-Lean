/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn

/-!
# TS 23.003 clause 4: location, cell and closed subscriber group identities

* 4.1 Location Area Identification (LAI = MCC || MNC || LAC), with the
  reserved LAC values `0000` and `FFFE`.
* 4.2 Routing Area Identification (RAI = LAI || RAC).
* 4.3 Cell Identity, Cell Global Identification (CGI = LAI || CI), BSIC (6 and
  9 bit) with the NCC/BCC consistency and the NCC planning recommendations.
* 4.4 Regional Subscription Zone Identity (RSZI = CC || NDC || ZC).
* 4.5 Location number.
* 4.7 CSG-ID (27 bits), 4.8 HNB Name, 4.9 CSG Type, 4.10 HNB unique identity
  (EUI-48 or EUI-64) and its FQDN, 4.11 HRNN.
* The Service Area Identification (SAI = LAI || SAC) is included for use by
  other modules, although its clause is outside clause 4.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Location

open FiveGLean.Spec

/-! ## Text helpers: PLMN prefix and fixed-width hexadecimal fields -/

/-- The PLMN-Id printed as MCC digits followed by MNC digits (5 or 6). -/
def plmnChars (p : PlmnId) : List Char := p.mcc.toChars ++ p.mnc.toChars

/-- Reads the PLMN-Id at the start of a text; the caller says whether the MNC
has two digits. Returns the unread rest. -/
def parsePlmnPrefix? (isTwoDigit : Bool) (cs : List Char) : Option (PlmnId × List Char) := do
  let mcc ← Mcc.parse? (cs.take 3)
  let n := if isTwoDigit then 2 else 3
  let mnc ← Mnc.parse? ((cs.drop 3).take n)
  if mnc.length = n then some (⟨mcc, mnc⟩, (cs.drop 3).drop n) else none

theorem plmnChars_length (p : PlmnId) : (plmnChars p).length = 3 + p.mnc.length := by
  cases p with | mk mcc mnc =>
  cases mnc <;> simp [plmnChars, Mcc.toChars, Mnc.toChars, Mcc.digits, Mnc.digits,
    digitsToChars_length, Mnc.length]

theorem parsePlmnPrefix?_plmnChars (p : PlmnId) (rest : List Char) :
    parsePlmnPrefix? (decide (p.mnc.length = 2)) (plmnChars p ++ rest) = some (p, rest) := by
  obtain ⟨mcc, mnc⟩ := p
  have h3 : mcc.toChars.length = 3 := by simp [Mcc.toChars, Mcc.digits, digitsToChars_length]
  cases mnc with
  | two a b =>
    have h2 : (Mnc.two a b).toChars.length = 2 := by
      simp [Mnc.toChars, Mnc.digits, digitsToChars_length]
    simp only [parsePlmnPrefix?, plmnChars, List.append_assoc, Mnc.length, Mnc.digits]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, Mcc.parse?_toChars]
    simp [h2, Mnc.parse?_toChars]
  | three a b c =>
    have h2 : (Mnc.three a b c).toChars.length = 3 := by
      simp [Mnc.toChars, Mnc.digits, digitsToChars_length]
    simp only [parsePlmnPrefix?, plmnChars, List.append_assoc, Mnc.length, Mnc.digits]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, Mcc.parse?_toChars]
    simp [h2, Mnc.parse?_toChars]

/-- Reads a `w`-digit hexadecimal field below the bound `b` and returns the
unread rest. -/
def parseHexField (w b : Nat) (cs : List Char) : Option (Fin b × List Char) :=
  match parseHexFixed w (cs.take w) with
  | some v => if h : v < b then some (⟨v, h⟩, cs.drop w) else none
  | none => none

theorem parseHexField_hexFixed (w b : Nat) (hb : b ≤ 16 ^ w) (x : Fin b) (rest : List Char) :
    parseHexField w b (hexFixed w x.val ++ rest) = some (x, rest) := by
  have hlen : (hexFixed w x.val).length = w := hexFixed_length w x.val
  have hx : x.val < 16 ^ w := Nat.lt_of_lt_of_le x.isLt hb
  rw [parseHexField, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    parseHexFixed_hexFixed w x.val hx, List.drop_append_of_le_length (by omega),
    List.drop_of_length_le (by omega), List.nil_append]
  simp

/-! ## Clause 4.1: Location Area Identification -/

/-- Location Area Code: a fixed length code of 2 octets. -/
abbrev Lac := Fin (2 ^ 16)

/-- The reserved LAC values `0000` and `FFFE`, used when no valid LAI exists
in the MS (clause 4.1). -/
def Lac.Reserved (l : Lac) : Prop := l.val = 0x0000 ∨ l.val = 0xFFFE

instance (l : Lac) : Decidable l.Reserved := by unfold Lac.Reserved; infer_instance

/-- LAI = MCC || MNC || LAC (figure 3). -/
@[req "REQ-23003-4.1-001"]
structure Lai where
  plmn : PlmnId
  lac : Lac
  deriving DecidableEq, Repr

namespace Lai

/-- A valid LAI uses a non-reserved LAC. Invalid LAIs exist in the MS in
special cases (clause 4.1, TS 24.008). -/
def Valid (l : Lai) : Prop := ¬ l.lac.Reserved

instance (l : Lai) : Decidable l.Valid := by unfold Valid; infer_instance

/-- MCC, MNC and LAC as printed digits (MCC and MNC) and four hexadecimal
digits (LAC). -/
def toChars (l : Lai) : List Char := plmnChars l.plmn ++ hexFixed 4 l.lac.val

/-- Reads an LAI at the start of a text and returns the unread rest. -/
def parsePrefix? (isTwoDigit : Bool) (cs : List Char) : Option (Lai × List Char) := do
  let (p, r) ← parsePlmnPrefix? isTwoDigit cs
  let (lac, r) ← parseHexField 4 (2 ^ 16) r
  pure (⟨p, lac⟩, r)

theorem parsePrefix?_toChars (l : Lai) (rest : List Char) :
    parsePrefix? (decide (l.plmn.mnc.length = 2)) (l.toChars ++ rest) = some (l, rest) := by
  obtain ⟨p, lac⟩ := l
  simp only [parsePrefix?, toChars, List.append_assoc]
  rw [parsePlmnPrefix?_plmnChars]
  simp [parseHexField_hexFixed 4 (2 ^ 16) (by decide)]

/-- Reads a whole text as an LAI. -/
def parse? (isTwoDigit : Bool) (cs : List Char) : Option Lai :=
  match parsePrefix? isTwoDigit cs with
  | some (l, []) => some l
  | _ => none

theorem parse?_toChars (l : Lai) : parse? (decide (l.plmn.mnc.length = 2)) l.toChars = some l := by
  have := parsePrefix?_toChars l []
  rw [List.append_nil] at this
  simp [parse?, this]

end Lai

/-! ## Clause 4.2: Routing Area Identification -/

/-- Routeing Area Code: a fixed length code of 1 octet. -/
abbrev Rac := Fin (2 ^ 8)

/-- RAI = LAI || RAC (figure 4). -/
@[req "REQ-23003-4.2-001"]
structure Rai where
  lai : Lai
  rac : Rac
  deriving DecidableEq, Repr

namespace Rai

/-- A valid RAI contains a valid LAI. -/
def Valid (r : Rai) : Prop := r.lai.Valid

/-- RAI = MCC || MNC || LAC || RAC as text. -/
def toChars (r : Rai) : List Char := r.lai.toChars ++ hexFixed 2 r.rac.val

/-- Reads a whole text as an RAI. -/
def parse? (isTwoDigit : Bool) (cs : List Char) : Option Rai :=
  match Lai.parsePrefix? isTwoDigit cs with
  | some (l, r) =>
    match parseHexField 2 (2 ^ 8) r with
    | some (rac, []) => some ⟨l, rac⟩
    | _ => none
  | none => none

theorem parse?_toChars (r : Rai) : parse? (decide (r.lai.plmn.mnc.length = 2)) r.toChars = some r := by
  obtain ⟨l, rac⟩ := r
  simp only [parse?, toChars]
  rw [Lai.parsePrefix?_toChars]
  dsimp only
  have := parseHexField_hexFixed 2 (2 ^ 8) (by decide) rac []
  rw [List.append_nil] at this
  rw [this]

/-- The LAC and the RAC as one 24-bit number. -/
def lacRac (r : Rai) : Nat := r.lai.lac.val * 2 ^ 8 + r.rac.val

theorem lacRac_lt (r : Rai) : r.lacRac < 2 ^ 24 := by
  have := r.lai.lac.isLt; have := r.rac.isLt; unfold lacRac; omega

theorem lacRac_injective {r s : Rai} (hp : r.lai.plmn = s.lai.plmn) (h : r.lacRac = s.lacRac) :
    r = s := by
  obtain ⟨⟨p, ⟨l, hl⟩⟩, ⟨c, hc⟩⟩ := r
  obtain ⟨⟨q, ⟨m, hm⟩⟩, ⟨d, hd⟩⟩ := s
  simp only [lacRac] at h hp
  subst hp
  have : l = m := by omega
  have : c = d := by omega
  subst_vars; rfl

end Rai

/-! ## Clause 4.3: Cell identity, CGI and BSIC -/

/-- Cell Identity: a fixed length code of 2 octets. -/
abbrev Ci := Fin (2 ^ 16)

/-- Cell Global Identification = LAI || CI (figure 5). -/
structure Cgi where
  lai : Lai
  ci : Ci
  deriving DecidableEq, Repr

namespace Cgi

/-- CGI as text. -/
def toChars (c : Cgi) : List Char := c.lai.toChars ++ hexFixed 4 c.ci.val

/-- Reads a whole text as a CGI. -/
def parse? (isTwoDigit : Bool) (cs : List Char) : Option Cgi :=
  match Lai.parsePrefix? isTwoDigit cs with
  | some (l, r) =>
    match parseHexField 4 (2 ^ 16) r with
    | some (ci, []) => some ⟨l, ci⟩
    | _ => none
  | none => none

theorem parse?_toChars (c : Cgi) : parse? (decide (c.lai.plmn.mnc.length = 2)) c.toChars = some c := by
  obtain ⟨l, ci⟩ := c
  simp only [parse?, toChars]
  rw [Lai.parsePrefix?_toChars]
  dsimp only
  have := parseHexField_hexFixed 4 (2 ^ 16) (by decide) ci []
  rw [List.append_nil] at this
  rw [this]

end Cgi

/-- Clause 4.3.1: the Cell Identity shall be unique within a location area.
`cgi` gives the Cell Global Identification of each cell of a network: two cells
of the same location area have different CIs. -/
@[req "REQ-23003-4.3.1-001"]
def CiUniqueWithinLai {κ : Type} (cells : List κ) (cgi : κ → Cgi) : Prop :=
  ∀ c ∈ cells, ∀ d ∈ cells, (cgi c).lai = (cgi d).lai → (cgi c).ci = (cgi d).ci → c = d

/-- Under that rule, a cell is determined by its CGI. -/
theorem CiUniqueWithinLai.cgi_injective {κ : Type} {cells : List κ} {cgi : κ → Cgi}
    (h : CiUniqueWithinLai cells cgi) {c d : κ} (hc : c ∈ cells) (hd : d ∈ cells)
    (he : cgi c = cgi d) : c = d := h c hc d hd (by rw [he]) (by rw [he])

/-- The 6 bit BSIC: Network Colour Code (3 bits) and Base station Colour
Code (3 bits), figure 6. -/
structure Bsic6 where
  ncc : Fin 8
  bcc : Fin 8
  deriving DecidableEq, Repr

/-- The 9 bit BSIC (EC-GSM-IoT, PEO), figure 6a. The figure is not available;
the NCC and BCC are the same 3 bit fields as in the 6 bit BSIC (they must be
identical, clause 4.3.2) and the 3 further bits are kept in `ext`. -/
structure Bsic9 where
  ncc : Fin 8
  bcc : Fin 8
  ext : Fin 8
  deriving DecidableEq, Repr

/-- The 6 bit BSIC as a number `0..63` (NCC in the three upper bits). -/
def Bsic6.toNat (b : Bsic6) : Nat := b.ncc.val * 8 + b.bcc.val

/-- Reads a 6 bit BSIC. -/
def Bsic6.ofNat (n : Fin 64) : Bsic6 := ⟨⟨n.val / 8, by omega⟩, ⟨n.val % 8, by omega⟩⟩

theorem Bsic6.ofNat_toNat (b : Bsic6) :
    Bsic6.ofNat ⟨b.toNat, by have := b.ncc.isLt; have := b.bcc.isLt; unfold toNat; omega⟩ = b := by
  obtain ⟨⟨n, hn⟩, ⟨c, hc⟩⟩ := b
  simp only [Bsic6.ofNat, Bsic6.toNat]
  congr 2 <;> omega

/-- The 9 bit BSIC as a number `0..511`. -/
def Bsic9.toNat (b : Bsic9) : Nat := (b.ncc.val * 8 + b.bcc.val) * 8 + b.ext.val

theorem Bsic9.toNat_lt (b : Bsic9) : b.toNat < 512 := by
  have := b.ncc.isLt; have := b.bcc.isLt; have := b.ext.isLt; unfold toNat; omega

theorem Bsic9.toNat_injective : Function.Injective Bsic9.toNat := by
  intro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ h
  simp only [Bsic9.toNat] at h
  have : a = a' := by omega
  have : b = b' := by omega
  have : c = c' := by omega
  subst_vars; rfl

/-- A 6 bit BSIC and a 9 bit BSIC agree on the NCC and BCC parts. -/
def Bsic9.Consistent (b9 : Bsic9) (b6 : Bsic6) : Prop := b9.ncc = b6.ncc ∧ b9.bcc = b6.bcc

/-- Clause 4.3.2: a GERAN network supporting the 9 bit BSIC also supports the
6 bit BSIC and, when it supports both, the NCC and BCC parts are identical.
`cell6` and `cell9` give the BSIC a cell broadcasts, if any. -/
@[req "REQ-23003-4.3.2-005"]
def BsicSupportOk {α : Type} (cells : List α) (cell6 : α → Option Bsic6)
    (cell9 : α → Option Bsic9) : Prop :=
  ∀ c ∈ cells, (cell9 c).isSome → (cell6 c).isSome ∧
    ∀ b6 b9, cell6 c = some b6 → cell9 c = some b9 → b9.Consistent b6

/-- The 6 bit BSIC derived from a 9 bit one is consistent with it. -/
def Bsic9.toBsic6 (b : Bsic9) : Bsic6 := ⟨b.ncc, b.bcc⟩

theorem Bsic9.consistent_toBsic6 (b : Bsic9) : b.Consistent b.toBsic6 := ⟨rfl, rfl⟩

/-- Clause 4.3.2: the NCC should not be reused in adjacent PLMNs that may use
the same BCCH carrier frequencies in neighbouring areas. `adjacent` is the list
of adjacent PLMN pairs, `mayShareBcch` tells which pairs may use the same BCCH
carrier frequencies there. -/
@[req "REQ-23003-4.3.2-001"]
def NccDistinctInAdjacentPlmns (nccOf : PlmnId → Fin 8) (adjacent : List (PlmnId × PlmnId))
    (mayShareBcch : PlmnId → PlmnId → Prop) : Prop :=
  ∀ pq ∈ adjacent, mayShareBcch pq.1 pq.2 → nccOf pq.1 ≠ nccOf pq.2

/-- Clause 4.3.2, GERAN network sharing: the NCC of a shared cell differs from
the NCC used by the neighbouring non-shared cells of the sharing PLMNs, and
these PLMNs use different NCCs in non-shared cells next to the shared cell.
`sharing` lists the sharing PLMNs, `nccShared` the NCC of the shared cell,
`nccNeighbour p` the NCC used by PLMN `p` in non-shared neighbouring cells. -/
@[req "REQ-23003-4.3.2-002" "REQ-23003-4.3.2-003" "REQ-23003-4.3.2-004"]
def SharedCellNccPolicy (sharing : List PlmnId) (nccShared : Fin 8)
    (nccNeighbour : PlmnId → Fin 8) : Prop :=
  (∀ p ∈ sharing, nccShared ≠ nccNeighbour p) ∧
  (∀ p ∈ sharing, ∀ q ∈ sharing, p ≠ q → nccNeighbour p ≠ nccNeighbour q)

/-! ## Clause 4.4: Regional Subscription Zone Identity -/

/-- RSZI = CC || NDC || ZC (figure 7). CC (1 to 3 digits) and NDC are the
digits of an E.164 VLR or SGSN number; the filler of the trailing part is not
modelled (see the ambiguity notes). ZC is two octets. -/
structure Rszi where
  cc : DigitString 1 3
  ndc : DigitString 1 12
  zc : Fin (2 ^ 16)
  deriving DecidableEq, Repr

namespace Rszi

/-- The CC and NDC digits of the RSZI. -/
def prefixDigits (r : Rszi) : List Digit := r.cc.val ++ r.ndc.val

/-- Selection of the RSZI at location updating: CC and NDC are compared with
the leading digits of the VLR or SGSN number. -/
def MatchesVlrNumber (r : Rszi) (vlrNumber : List Digit) : Prop := r.prefixDigits <+: vlrNumber

/-- Text of the RSZI: CC, NDC digits then ZC as four hexadecimal digits. -/
def toChars (r : Rszi) : List Char := r.cc.toChars ++ r.ndc.toChars ++ hexFixed 4 r.zc.val

theorem toChars_length (r : Rszi) :
    r.toChars.length = r.cc.val.length + r.ndc.val.length + 4 := by
  simp [toChars, DigitString.toChars, digitsToChars_length]
  omega

end Rszi

/-- A decision, per location area, whether it is allowed (`some true`) or not
allowed (`some false`) in a regional subscription zone. -/
abbrev ZoneDecision := Lai → Option Bool

/-- Clause 4.4: when a VLR or SGSN receives, during updating by the HLR, a zone
code related to itself (`related`), it can decide for all its MSC or SGSN areas
(`areas`) and all its location areas (`lais`) whether they are allowed or not
allowed. -/
@[req "REQ-23003-4.4-001"]
def ZoneCodeDecidesAll {Area : Type} (related : Bool) (areas : List Area) (lais : List Lai)
    (areaDecision : Area → Option Bool) (decision : ZoneDecision) : Prop :=
  related = true → (∀ a ∈ areas, (areaDecision a).isSome = true) ∧
    ∀ l ∈ lais, (decision l).isSome = true

/-- A total decision procedure satisfies the requirement. -/
theorem zoneCodeDecidesAll_of_total {Area : Type} (related : Bool) (areas : List Area)
    (lais : List Lai) (g : Area → Bool) (f : Lai → Bool) :
    ZoneCodeDecidesAll related areas lais (fun a => some (g a)) (fun l => some (f l)) := by
  intro _; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## Clause 4.5: Location number -/

/-- A location number in E.164 format: country code, national destination code
and the locally significant part. The total length is at most 15 digits. -/
structure LocationNumber where
  cc : DigitString 1 3
  ndc : DigitString 1 12
  lsp : List Digit
  total : cc.val.length + ndc.val.length + lsp.length ≤ 15

namespace LocationNumber

/-- All digits of the location number. -/
def digits (n : LocationNumber) : List Digit := n.cc.val ++ n.ndc.val ++ n.lsp

/-- Clause 4.5: the LSP should include the NDC of the national fixed network
numbering plan for the geographic area of the location. `fixedNdc` gives the
fixed-network NDC of a location. -/
@[req "REQ-23003-4.5-001"]
def LspIncludesFixedNdc (fixedNdc : LocationNumber → List Digit) (n : LocationNumber) : Prop :=
  fixedNdc n <:+: n.lsp

/-- Clause 4.5: the set of location numbers of a PLMN is chosen so that a
location number can be distinguished from the MSISDN of a subscriber of the
PLMN (modelled as digit strings). -/
@[req "REQ-23003-4.5-002"]
def DistinguishableFromMsisdn (locationNumbers : List LocationNumber)
    (msisdns : List (List Digit)) : Prop :=
  ∀ n ∈ locationNumbers, ∀ m ∈ msisdns, n.digits ≠ m

theorem DistinguishableFromMsisdn.symm_ne {ls : List LocationNumber} {ms : List (List Digit)}
    (h : DistinguishableFromMsisdn ls ms) {n : LocationNumber} {m : List Digit}
    (hn : n ∈ ls) (hm : m ∈ ms) : m ≠ n.digits := fun e => h n hn m hm e.symm

end LocationNumber

/-! ## SAI (used by other modules) -/

/-- Service Area Identification = LAI || SAC (SAC: 2 octets). -/
structure Sai where
  lai : Lai
  sac : Fin (2 ^ 16)
  deriving DecidableEq, Repr

/-! ## Clause 4.7: CSG-ID -/

/-- A Closed Subscriber Group identity is a fixed length 27 bit value. -/
@[req "REQ-23003-4.7-001"]
abbrev CsgId := Fin (2 ^ 27)

/-- A CSG-ID printed as seven hexadecimal digits (28 bits), the most
significant bit being zero. -/
def CsgId.toChars (c : CsgId) : List Char := hexFixed 7 c.val

theorem CsgId.toChars_length (c : CsgId) : c.toChars.length = 7 := hexFixed_length _ _

/-! ## Clauses 4.8, 4.9, 4.11: broadcast and UE-resident names -/

/-- The length of the UTF-8 encoding of a string, in bytes. -/
def utf8Bytes (s : String) : Nat := s.utf8ByteSize

/-- HNB Name: free text, UTF-8, at most 48 bytes. A Lean `String` is always
valid Unicode, so the UTF-8 coding requirement is carried by the type. -/
@[req "REQ-23003-4.8-001" "REQ-23003-4.8-003"]
def HnbName := { s : String // utf8Bytes s ≤ 48 }

/-- HRNN: broadcast human readable network name, UTF-8, at most 48 bytes. -/
@[req "REQ-23003-4.11-001" "REQ-23003-4.11-003"]
def Hrnn := { s : String // utf8Bytes s ≤ 48 }

/-- Builds an HNB Name when the length bound holds. -/
def HnbName.mk? (s : String) : Option HnbName :=
  if h : utf8Bytes s ≤ 48 then some ⟨s, h⟩ else none

/-- Builds an HRNN when the length bound holds. -/
def Hrnn.mk? (s : String) : Option Hrnn :=
  if h : utf8Bytes s ≤ 48 then some ⟨s, h⟩ else none

/-- The octets that are broadcast: the HNB Name coded in UTF-8, with a variable
number of octets per character. -/
@[req "REQ-23003-4.8-002"]
def HnbName.bytes (n : HnbName) : ByteArray := n.val.toUTF8

theorem HnbName.bytes_size (n : HnbName) : n.bytes.size ≤ 48 := by
  have h := n.property
  have : n.bytes.size = n.val.utf8ByteSize := rfl
  unfold utf8Bytes at h
  omega

/-- The octets that are broadcast: the HRNN coded in UTF-8, with a variable number
of octets per character. -/
@[req "REQ-23003-4.11-002"]
def Hrnn.bytes (n : Hrnn) : ByteArray := n.val.toUTF8

example : (HnbName.mk? "Home of Alice").isSome = true := by decide
example : (HnbName.mk? (String.ofList (List.replicate 49 'a'))).isSome = false := by decide
example : (Hrnn.mk? "Operator \u00e9").isSome = true := by decide

/-- Where a CSG Type can be stored. -/
inductive Node where
  | ue
  | network
  deriving DecidableEq, Repr

/-- CSG Type: the type of a CSG identity in a human readable form, possibly
without a text component. When there is a text component it is UTF-8 coded and
at most 12 characters long. -/
@[req "REQ-23003-4.9-004"]
def CsgType := { t : Option String // ∀ s, t = some s → s.length ≤ 12 }

/-- The coded text component: UTF-8, with a variable number of octets per character. -/
@[req "REQ-23003-4.9-003"]
def CsgType.textOctets (t : CsgType) : Option ByteArray := t.val.map String.toUTF8

/-- Builds a CSG Type with text. -/
def CsgType.ofText? (s : String) : Option CsgType :=
  if h : s.length ≤ 12 then some ⟨some s, by intro x hx; cases hx; exact h⟩ else none

/-- A CSG Type resides in the UE only: no other node holds it. -/
@[req "REQ-23003-4.9-002"]
def ResidesInUeOnly (holds : Node → Prop) : Prop := ∀ n, holds n → n = Node.ue

theorem residesInUeOnly_ue : ResidesInUeOnly (fun n => n = Node.ue) := fun _ h => h

example : (CsgType.ofText? "Operator").isSome = true := by decide
example : (CsgType.ofText? "Thirteen char!").isSome = false := by decide

/-! ## Clause 4.10: HNB unique identity -/

/-- HNB unique identity: an EUI-48 or an EUI-64. -/
@[req "REQ-23003-4.10-001"]
inductive HnbUniqueId where
  | eui48 (v : Fin (2 ^ 48))
  | eui64 (v : Fin (2 ^ 64))
  deriving DecidableEq, Repr

namespace HnbUniqueId

/-- Number of hexadecimal digits of the first label: 12 or 16. -/
def width : HnbUniqueId → Nat
  | eui48 _ => 12
  | eui64 _ => 16

/-- The identity as a number. -/
def value : HnbUniqueId → Nat
  | eui48 v => v.val
  | eui64 v => v.val

/-- The first label: the EUI as 12 or 16 hexadecimal digits including leading
zeros. -/
def label (i : HnbUniqueId) : List Char := hexFixed i.width i.value

theorem label_length (i : HnbUniqueId) : i.label.length = i.width := hexFixed_length _ _

/-- The FQDN `<EUI-48/64>.<REALM>` for use in HNB certificates. -/
@[req "REQ-23003-4.10-002" "REQ-23003-4.10-003" "REQ-23003-4.10-004"]
def fqdn (i : HnbUniqueId) (realm : List Char) : List Char := i.label ++ '.' :: realm

/-- The realm is a domain name (it may consist of 3 labels, for instance
`hnb.femtocellvendor.com`). -/
def RealmOk (realm : List Char) : Prop := isDomainName realm = true

/-- Reads `<EUI>.<REALM>`: the first label has 12 or 16 hexadecimal digits. -/
def parseFqdn? (cs : List Char) : Option (HnbUniqueId × List Char) :=
  let lbl := cs.takeWhile (· != '.')
  let rest := cs.drop lbl.length
  match rest with
  | '.' :: realm =>
    if lbl.length = 12 then
      match parseHexFixed 12 lbl with
      | some v => if h : v < 2 ^ 48 then some (eui48 ⟨v, h⟩, realm) else none
      | none => none
    else if lbl.length = 16 then
      match parseHexFixed 16 lbl with
      | some v => if h : v < 2 ^ 64 then some (eui64 ⟨v, h⟩, realm) else none
      | none => none
    else none
  | _ => none

theorem label_ne_dot (i : HnbUniqueId) : ∀ c ∈ i.label, (c != '.') = true := by
  have key : ∀ d : HexDigit, (d.toChar != '.') = true := by decide
  intro c hc
  simp only [label, hexFixed, hexToChars, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  exact key d

theorem parseFqdn?_fqdn (i : HnbUniqueId) (realm : List Char) :
    parseFqdn? (i.fqdn realm) = some (i, realm) := by
  have hl := label_ne_dot i
  have htw : (i.label ++ '.' :: realm).takeWhile (· != '.') = i.label := by
    rw [List.takeWhile_append_of_pos hl]
    simp
  cases i with
  | eui48 v =>
    have hlen : (eui48 v).label.length = 12 := label_length _
    have hv : v.val < 16 ^ 12 := by have := v.isLt; simp at this ⊢
    simp only [parseFqdn?, fqdn, htw, hlen, List.drop_left' hlen]
    simp only [label, width, value] at *
    simp [parseHexFixed_hexFixed 12 _ hv]
  | eui64 v =>
    have hlen : (eui64 v).label.length = 16 := label_length _
    have hv : v.val < 16 ^ 16 := by have := v.isLt; simp at this ⊢
    simp only [parseFqdn?, fqdn, htw, hlen, List.drop_left' hlen]
    simp only [label, width, value] at *
    simp [parseHexFixed_hexFixed 16 _ hv]

/-- Distinct identities give distinct FQDNs for a common realm. -/
theorem fqdn_injective (realm : List Char) : Function.Injective (fun i => fqdn i realm) := by
  intro a b h
  have ha := parseFqdn?_fqdn a realm
  have hb := parseFqdn?_fqdn b realm
  simp only at h
  rw [h] at ha
  have := ha.symm.trans hb
  exact (Prod.mk.inj (Option.some.inj this)).1

end HnbUniqueId

example : String.ofList (HnbUniqueId.fqdn (.eui48 ⟨0x0123456789AB, by decide⟩)
    "hnb.femtocellvendor.com".toList) = "0123456789ab.hnb.femtocellvendor.com" := by decide

example : HnbUniqueId.RealmOk "hnb.femtocellvendor.com".toList := by
  unfold HnbUniqueId.RealmOk; decide

end FiveGLean.TS23003.Location
