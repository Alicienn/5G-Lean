/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS31102.Subscription

/-!
# TS 31.102: network names, operator PLMN lists, CSG lists and ePDG selection

PLMN lists with the wildcard digit 'D' and LAC/TAC ranges (EF_OPL, EF_OPL5G), the network
name and icon files, the CSG lists of HeNB, and the ePDG selection files.
-/

namespace FiveGLean.TS31102

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Wildcard PLMN digits and location ranges (clauses 4.2.59, 4.4.11.9) -/

/-- The digits of a PLMN pattern: `none` is the BCD value 'D', a wild digit. -/
abbrev PatternDigit := Option (Fin 10)

/-- A PLMN pattern as its MCC and MNC digits (two or three MNC digits). -/
structure PlmnPattern where
  digits : List PatternDigit

/-- A wild digit matches any digit in the same position. -/
@[req "REQ-31102-4.2.59-005" "REQ-31102-4.4.11.9-005"]
def PlmnPattern.matchesPlmn (p : PlmnPattern) (plmn : List (Fin 10)) : Bool :=
  p.digits.length == plmn.length &&
    (p.digits.zip plmn).all fun x => x.1.all (· == x.2)

theorem all_wild_matches (n : Nat) (plmn : List (Fin 10)) (h : plmn.length = n) :
    PlmnPattern.matchesPlmn ⟨List.replicate n none⟩ plmn = true := by
  subst h
  induction plmn with
  | nil => rfl
  | cons a r ih =>
    unfold PlmnPattern.matchesPlmn at ih ⊢
    simp only [List.length_replicate, List.length_cons, List.replicate_succ, List.zip_cons_cons,
      List.all_cons] at ih ⊢
    simpa using ih

/-- An entry of EF_OPL or EF_OPL5G: PLMN pattern, start and end of the location code range and the
PNN record identifier. -/
structure OplEntry where
  plmn : PlmnPattern
  first : Nat
  last : Nat
  record : Nat

/-- The location matches the entry: PLMN pattern and code inside the range. -/
def OplEntry.covers (e : OplEntry) (plmn : List (Fin 10)) (code : Nat) : Bool :=
  e.plmn.matchesPlmn plmn && (e.first ≤ code && code ≤ e.last)

/-- A single location code is stored with identical start and end values. -/
@[req "REQ-31102-4.2.59-007" "REQ-31102-4.4.11.9-007"]
def singleCode (plmn : PlmnPattern) (code record : Nat) : OplEntry := ⟨plmn, code, code, record⟩

theorem singleCode_covers (p : PlmnPattern) (c r : Nat) (plmn : List (Fin 10)) (c' : Nat) :
    (singleCode p c r).covers plmn c' = (p.matchesPlmn plmn && decide (c = c')) := by
  have h : (decide (c ≤ c') && decide (c' ≤ c)) = decide (c = c') := by
    by_cases e : c = c'
    · subst e; simp
    · by_cases l : c ≤ c'
      · have : ¬c' ≤ c := by omega
        simp [e, l, this]
      · simp [e, l]
  exact congrArg (p.matchesPlmn plmn && ·) h

/-- A range is stored with its start in the first field and its end in the second. -/
@[req "REQ-31102-4.2.59-008" "REQ-31102-4.4.11.9-008"]
def rangeEntry (plmn : PlmnPattern) (lo hi record : Nat) : OplEntry := ⟨plmn, lo, hi, record⟩

/-- The entire LAC/TAC range of EF_OPL is '0000' to 'FFFE'. -/
@[req "REQ-31102-4.2.59-006"]
def anyLac (plmn : PlmnPattern) (record : Nat) : OplEntry := ⟨plmn, 0x0000, 0xFFFE, record⟩

/-- The entire TAC range of EF_OPL5G is '000000' to 'FFFFFE'. -/
@[req "REQ-31102-4.4.11.9-006"]
def anyTac (plmn : PlmnPattern) (record : Nat) : OplEntry := ⟨plmn, 0x000000, 0xFFFFFE, record⟩

theorem anyLac_covers (p : PlmnPattern) (r c : Nat) (plmn : List (Fin 10))
    (h : p.matchesPlmn plmn = true) (hc : c ≤ 0xFFFE) : (anyLac p r).covers plmn c = true := by
  simp [anyLac, OplEntry.covers, h, hc]

theorem anyTac_covers (p : PlmnPattern) (r c : Nat) (plmn : List (Fin 10))
    (h : p.matchesPlmn plmn = true) (hc : c ≤ 0xFFFFFE) : (anyTac p r).covers plmn c = true := by
  simp [anyTac, OplEntry.covers, h, hc]

/-- Where the name of a registered network comes from. -/
inductive NameSource where
  /-- The record of EF_PNN (and EF_PNNI) with this number, from 1. -/
  | pnnRecord (n : Nat)
  /-- Another source: the value '00' of the record identifier. -/
  | other
  deriving DecidableEq, Repr

/-- The entries are prioritised: the first one covering the location gives the name. '00' means
another source; a value '01' to 'FE' is the record number of EF_PNN (and of EF_PNNI). -/
@[req "REQ-31102-4.2.59-009" "REQ-31102-4.2.59-010" "REQ-31102-4.4.11.9-009"
  "REQ-31102-4.4.11.9-010"]
def nameSource (entries : List OplEntry) (plmn : List (Fin 10)) (code : Nat) : NameSource :=
  match entries.find? fun e => e.covers plmn code with
  | some e => if e.record = 0 then .other else .pnnRecord e.record
  | none => .other

theorem nameSource_priority (e : OplEntry) (r : List OplEntry) (plmn : List (Fin 10)) (c : Nat)
    (h : e.covers plmn c = true) (hr : e.record ≠ 0) :
    nameSource (e :: r) plmn c = .pnnRecord e.record := by
  simp [nameSource, h, hr]

/-- The ME uses the record of EF_PNN named by EF_OPL or EF_OPL5G in place of its own list and of
the names received from the network. -/
@[req "REQ-31102-4.2.59-002" "REQ-31102-4.4.11.9-002"]
def displayedName {N : Type} (pnn : List N) (source : NameSource) (stored received : Option N) :
    Option N :=
  match source with
  | .pnnRecord n => pnn[n - 1]? <|> received <|> stored
  | .other => received <|> stored

theorem displayedName_pnn {N : Type} (pnn : List N) (n : Nat) (x : N) (s r : Option N)
    (h : pnn[n - 1]? = some x) : displayedName pnn (.pnnRecord n) s r = some x := by
  simp [displayedName, h]

/-- The network name may also be given as an icon of EF_PNNI, and the ME displays text, icon or
both as the icon qualifier allows. -/
@[req "REQ-31102-4.2.59-003" "REQ-31102-4.2.59-004" "REQ-31102-4.4.11.9-003"
  "REQ-31102-4.4.11.9-004"]
def nameDisplays (icon : Option IconKind) : List NameDisplay := spnDisplays icon

/-! ## Network name (clause 4.2.58) -/

/-- The data objects of an EF_PNN record. -/
structure PnnRecord where
  full : Bytes
  short : Option Bytes
  additional : Option Bytes

/-- The full name IEI is '43' and the short name IEI '45', as in the MM information message; the
additional information tag is '80'. The length of an optional name is only present with it
(the data object coding); unused bytes are 'FF'. -/
@[req "REQ-31102-4.2.58-004" "REQ-31102-4.2.58-005" "REQ-31102-4.2.58-006"
  "REQ-31102-4.2.58-007"]
def pnnTlvs (r : PnnRecord) : List Tlv :=
  ⟨0x43, r.full⟩ :: (r.short.toList.map (⟨0x45, ·⟩) ++ r.additional.toList.map (⟨0x80, ·⟩))

@[req "REQ-31102-4.2.58-008"]
def encodePnn (size : Nat) (r : PnnRecord) : Bytes := tlvFile size (pnnTlvs r)

def PnnRecord.Wf (r : PnnRecord) : Prop := ∀ t ∈ pnnTlvs r, t.Wf

theorem decodeTlvs_encodePnn (size : Nat) (r : PnnRecord) (h : r.Wf) :
    decodeTlvs (encodePnn size r) = some (pnnTlvs r) := decodeTlvs_tlvFile _ _ h

/-- The names of EF_PNN replace the ME's own and the received ones for the registered PLMN. -/
@[req "REQ-31102-4.2.58-002"]
def pnnName (fromUsim fromNetwork fromMemory : Option Bytes) : Option Bytes :=
  fromUsim <|> fromNetwork <|> fromMemory

theorem pnnName_usim_first (u : Bytes) (n m : Option Bytes) : pnnName (some u) n m = some u := rfl

/-- The additional information is displayed during manual network selection. -/
@[req "REQ-31102-4.2.58-003"]
def manualSelectionLabel (r : PnnRecord) : Bytes × Option Bytes := (r.full, r.additional)

/-! ## Icons (clauses 4.2.88, 4.2.89, 4.4.6.3) -/

/-- An icon link: a URI (tag '80', UTF-8) or a record of EF_IMG (tag '81', binary). -/
inductive IconLink where
  | uri (utf8 : Bytes)
  | record (n : UInt8)

structure Icon where
  qualifier : IconKind
  link : IconLink

/-- Qualifier '01': the icon replaces the name; '02': it is shown together with the name. -/
def qualifierByte : IconKind → UInt8
  | .selfExplanatory => 0x01
  | .notSelfExplanatory => 0x02

@[req "REQ-31102-4.2.88-004" "REQ-31102-4.2.88-005" "REQ-31102-4.2.88-009"
  "REQ-31102-4.2.88-010"]
def iconTlv (i : Icon) : Tlv :=
  match i.link with
  | .uri u => ⟨0x80, qualifierByte i.qualifier :: u⟩
  | .record n => ⟨0x81, [qualifierByte i.qualifier, n]⟩

/-- A file holds one or several links: the ME chooses a link type it supports. -/
@[req "REQ-31102-4.2.88-002" "REQ-31102-4.2.88-003" "REQ-31102-4.2.89-002"]
def chooseIcon (supportsUri : Bool) (icons : List Icon) : Option Icon :=
  icons.find? fun i =>
    match i.link with
    | .uri _ => supportsUri
    | .record _ => true

/-- The icon qualifier tells the ME how to use the icon: a not self-explanatory one is only
shown with the name. -/
@[req "REQ-31102-4.2.88-006" "REQ-31102-4.2.88-007" "REQ-31102-4.4.6.3-003"
  "REQ-31102-4.4.6.3-004"]
def iconDisplays (i : Icon) : List NameDisplay := spnDisplays (some i.qualifier)

theorem iconDisplays_needs_text (i : Icon) (h : i.qualifier = .notSelfExplanatory) :
    NameDisplay.graphical ∉ iconDisplays i := by
  simp [iconDisplays, h, spnDisplays]

/-- A record link points to an image instance of the UICC (EF_IMG). -/
@[req "REQ-31102-4.2.88-008" "REQ-31102-4.4.6.3-005"]
def resolveLink {Img : Type} (efImg : List Img) : IconLink → Option Img
  | .record n => efImg[n.toNat - 1]?
  | .uri _ => none

theorem iconTlv_uri_tag (q : IconKind) (u : Bytes) : (iconTlv ⟨q, .uri u⟩).tag = 0x80 := rfl

theorem iconTlv_record_tag (q : IconKind) (n : UInt8) : (iconTlv ⟨q, .record n⟩).tag = 0x81 := rfl

/-! ## CSG lists (clauses 4.4.6.2 to 4.4.6.5) -/

/-- A CSG information: identity (27 bits), type and HNB name record numbers. -/
structure CsgInfo where
  csgId : Fin (2 ^ 27)
  typeRecord : UInt8
  nameRecord : UInt8

/-- One CSG list: the PLMN and its CSG information entries. -/
structure CsgList where
  plmn : Plmn
  entries : List CsgInfo
  display : Option Bool
  nonEmpty : entries ≠ []

/-- A CSG ID is coded as TS 23.003 defines, left aligned in four bytes with the unused rightmost
bits of the last byte set to 1. -/
@[req "REQ-31102-4.4.6.2-007" "REQ-31102-4.4.6.2-008" "REQ-31102-4.4.6.5-009"
  "REQ-31102-4.4.6.5-010"]
def encodeCsgId (id : Fin (2 ^ 27)) : Bytes := beEncode 4 (id.val * 32 + 31)

def decodeCsgId (b : Bytes) : Fin (2 ^ 27) :=
  ⟨beDecode b / 32 % 2 ^ 27, Nat.mod_lt _ (by decide)⟩

theorem decodeCsgId_encode (id : Fin (2 ^ 27)) : decodeCsgId (encodeCsgId id) = id := by
  have h : id.val * 32 + 31 < 256 ^ 4 := by
    have := id.isLt
    omega
  apply Fin.ext
  simp only [decodeCsgId, encodeCsgId, beDecode_beEncode_of_lt h]
  have := id.isLt
  omega

theorem encodeCsgId_unused_bits (id : Fin (2 ^ 27)) : beDecode (encodeCsgId id) % 32 = 31 := by
  have h : id.val * 32 + 31 < 256 ^ 4 := by have := id.isLt; omega
  rw [encodeCsgId, beDecode_beEncode_of_lt h]
  omega

/-- Each CSG information may link to the HNB name and CSG type records; '01' to 'FE' are record
numbers in EF_CSGT and EF_HNBN. -/
@[req "REQ-31102-4.4.6.2-005" "REQ-31102-4.4.6.2-006" "REQ-31102-4.4.6.5-007"
  "REQ-31102-4.4.6.5-008"]
def recordNumber (b : UInt8) : Option Nat :=
  if 1 ≤ b.toNat ∧ b.toNat ≤ 0xFE then some b.toNat else none

@[req "REQ-31102-4.4.6.2-002" "REQ-31102-4.4.6.5-002"]
def linkedNames {N : Type} (csgt hnbn : List N) (c : CsgInfo) : Option N × Option N :=
  ((recordNumber c.typeRecord).bind fun n => csgt[n - 1]?,
   (recordNumber c.nameRecord).bind fun n => hnbn[n - 1]?)

theorem linkedNames_none_type {N : Type} (t h : List N) (c : CsgInfo) (e : c.typeRecord = 0) :
    (linkedNames t h c).1 = none := by
  simp [linkedNames, recordNumber, e]

/-- One CSG list TLV ('A0') holds one PLMN TLV ('80') and at least one CSG information TLV ('81'),
all CSG IDs of it belonging to that PLMN; a record may hold several lists. -/
@[req "REQ-31102-4.4.6.2-003" "REQ-31102-4.4.6.2-004" "REQ-31102-4.4.6.5-004"
  "REQ-31102-4.4.6.5-005"]
def csgListTlv (l : CsgList) : Tlv :=
  let info : List Tlv :=
    ⟨0x80, l.plmn.encode⟩ ::
      (l.entries.map fun c => ⟨0x81, encodeCsgId c.csgId ++ [c.typeRecord, c.nameRecord]⟩)
  ⟨0xA0, encodeTlvs info⟩

theorem csgListTlv_tag (l : CsgList) : (csgListTlv l).tag = 0xA0 := rfl

/-- The CSG Display Indicator TLV is only used when service n°92 is available. -/
@[req "REQ-31102-4.4.6.5-006"]
def displayIndicator (ust : ServiceTable) (l : CsgList) : Option Bool :=
  if avail ust 92 then l.display else none

/-- Without an indicator, the ME shows the CSGs according to bit 2 of byte 3 of EF_AD. -/
@[req "REQ-31102-4.4.6.5-003" "REQ-31102-4.4.6.5-011"]
def operatorOnlyFor (ust : ServiceTable) (ad : AdminData) (l : Option CsgList) : Bool :=
  match l.bind (displayIndicator ust) with
  | some b => b
  | none => csgOperatorOnly ust ad

theorem operatorOnlyFor_default (ust : ServiceTable) (ad : AdminData) :
    operatorOnlyFor ust ad none = csgOperatorOnly ust ad := rfl

/-- The CSG type is given in text or graphic form. -/
@[req "REQ-31102-4.4.6.3-002" "REQ-31102-4.4.6.6-002"]
inductive CsgTypeRecord where
  | text (t : AlphaText)
  | icon (i : Icon)

/-- The icon link of a CSG type: URI (tag '80') in UTF-8 or record of EF_IMG (tag '81') in
binary. -/
@[req "REQ-31102-4.4.6.3-006" "REQ-31102-4.4.6.3-007"]
def csgTypeTlv (i : Icon) : Tlv := iconTlv i

/-- Unused bytes of the CSG and home NodeB name files are 'FF'. -/
@[req "REQ-31102-4.4.6.2-009" "REQ-31102-4.4.6.3-008" "REQ-31102-4.4.6.4-002"
  "REQ-31102-4.4.6.5-012"]
def csgFile (size : Nat) (content : Bytes) : Bytes := padFF size content

/-! ## ePDG identifier and selection (clauses 4.2.103, 4.2.104) -/

/-- The type of an ePDG address: '00' FQDN in UTF-8, '01' IPv4, '02' IPv6. -/
inductive EpdgAddress where
  | fqdn (utf8 : Bytes)
  | ipv4 (a : Bytes)
  | ipv6 (a : Bytes)

def EpdgAddress.typeByte : EpdgAddress → UInt8
  | .fqdn _ => 0x00
  | .ipv4 _ => 0x01
  | .ipv6 _ => 0x02

def EpdgAddress.bytes : EpdgAddress → Bytes
  | .fqdn a => a
  | .ipv4 a => a
  | .ipv6 a => a

/-- The home ePDG identifier data object has tag '80': address type then address, an FQDN being
encoded in UTF-8. -/
@[req "REQ-31102-4.2.103-002" "REQ-31102-4.2.103-003" "REQ-31102-4.2.103-004"
  "REQ-31102-4.2.103-005"]
def epdgIdTlv (a : EpdgAddress) : Tlv := ⟨0x80, a.typeByte :: a.bytes⟩

theorem epdgIdTlv_fqdn (u : Bytes) : epdgIdTlv (.fqdn u) = ⟨0x80, 0x00 :: u⟩ := rfl

/-- One PLMN of the ePDG selection information: pattern, priority and FQDN format. -/
structure EpdgPlmn where
  plmn : PlmnPattern
  priority : Fin 65536
  locationBasedFqdn : Bool

/-- 'DDDDDD' means any PLMN; a single 'D' digit is wild in its position. The list may include
the HPLMN. -/
@[req "REQ-31102-4.2.104-002" "REQ-31102-4.2.104-004"]
def EpdgPlmn.covers (e : EpdgPlmn) (plmn : List (Fin 10)) : Bool :=
  e.plmn.digits.all Option.isNone || e.plmn.matchesPlmn plmn

/-- The format byte: '00' operator identifier FQDN, '01' location based FQDN. -/
@[req "REQ-31102-4.2.104-003" "REQ-31102-4.2.104-005" "REQ-31102-4.2.104-006"
  "REQ-31102-4.2.104-007"]
def formatByte (e : EpdgPlmn) : UInt8 := if e.locationBasedFqdn then 0x01 else 0x00

theorem formatByte_operator (e : EpdgPlmn) (h : e.locationBasedFqdn = false) : formatByte e = 0 := by
  simp [formatByte, h]

/-! ## Disaster roaming information (clause 4.4.11.17) -/

/-- Unused bytes, unused PLMN entries included, are 'FF'. -/
@[req "REQ-31102-4.4.11.17-002" "REQ-31102-4.4.11.17-003"]
def disasterFile (size : Nat) (content : Bytes) : Bytes := padFF size content

/-! ## Pre-configured CAG information (clause 4.4.11.14) -/

/-- A CAG-ID range: every CAG-ID from the first to the second is allowed, both included. -/
@[req "REQ-31102-4.4.11.14-002"]
def cagAllowed (first last cag : Nat) : Bool := first ≤ cag && cag ≤ last

theorem cagAllowed_endpoints (a b : Nat) (h : a ≤ b) :
    cagAllowed a b a = true ∧ cagAllowed a b b = true := by
  simp [cagAllowed, h]

end FiveGLean.TS31102
