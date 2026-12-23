/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS31102.Services

/-!
# TS 31.102 clause 4.2: administrative data, network selection and subscription files

Administrative data and the length of the MNC, PLMN selectors, equivalent PLMN files, cell
broadcast, groups, call forwarding and message waiting profiles, access to the EF_ARR, keys of
depersonalisation and co-operative networks.
-/

namespace FiveGLean.TS31102

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Administrative data (clause 4.2.18) -/

/-- EF_AD: operation mode, two bytes of additional information, length of the MNC. -/
structure AdminData where
  mode : UInt8
  info2 : UInt8
  info3 : UInt8
  mncLength : UInt8
  deriving DecidableEq, Repr

/-- Gives the ME the indications about its features and the length of the MNC in the IMSI. -/
@[req "REQ-31102-4.2.18-001"]
def encodeAd (a : AdminData) : Bytes := [a.mode, a.info2, a.info3, a.mncLength]

def decodeAd : Bytes → Option AdminData
  | [m, i2, i3, n] => some ⟨m, i2, i3, n⟩
  | _ => none

theorem decodeAd_encode (a : AdminData) : decodeAd (encodeAd a) = some a := rfl

/-- Bit b2 of byte 3: which CSGs are displayed in manual selection. -/
def csgBit (a : AdminData) : Bool := bit a.info3 2

/-- The CSG display control bit is ignored when service n°92 is not available. -/
@[req "REQ-31102-4.2.18-002" "REQ-31102-4.2.18-003"]
def csgOperatorOnly (ust : ServiceTable) (a : AdminData) : Bool := avail ust 92 && csgBit a

theorem csgOperatorOnly_ignored (ust : ServiceTable) (a : AdminData) (h : avail ust 92 = false) :
    csgOperatorOnly ust a = false := by
  simp [csgOperatorOnly, h]

/-- With b2 set, for a PLMN that is not in EF_OCSGL or has no display indicator, only the CSGs of
the operator CSG list are displayed; otherwise all available CSGs can be displayed. -/
@[req "REQ-31102-4.2.18-004"]
def displayedCsgs {C : Type} [DecidableEq C] (operatorOnly : Bool) (operatorList found : List C) :
    List C :=
  if operatorOnly then found.filter operatorList.contains else found

theorem displayedCsgs_restricted {C : Type} [DecidableEq C] (ol found : List C) (c : C)
    (h : c ∈ displayedCsgs true ol found) : c ∈ ol := by
  simp [displayedCsgs, List.mem_filter] at h
  exact h.2

/-- The MNC length byte: two or three digits of the IMSI form the MNC when service n°130 is not
available, and the value is 0 when it is available. -/
@[req "REQ-31102-4.2.18-005"]
def MncLengthOk (ust : ServiceTable) (a : AdminData) : Prop :=
  if avail ust 130 then a.mncLength = 0 else a.mncLength = 2 ∨ a.mncLength = 3

/-- Extracts the MNC digits of the IMSI according to EF_AD. -/
def mncOfImsi (ust : ServiceTable) (a : AdminData) (imsi : List (Fin 10)) :
    Option (List (Fin 10)) :=
  if avail ust 130 then none else some ((imsi.drop 3).take a.mncLength.toNat)

theorem mncOfImsi_length (ust : ServiceTable) (a : AdminData) (imsi m : List (Fin 10))
    (hOk : MncLengthOk ust a) (hlen : 6 ≤ imsi.length) (h : mncOfImsi ust a imsi = some m) :
    m.length = 2 ∨ m.length = 3 := by
  unfold mncOfImsi at h
  unfold MncLengthOk at hOk
  cases hs : avail ust 130 with
  | true => rw [hs] at h; simp at h
  | false =>
    rw [hs] at h hOk
    simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h hOk
    subst h
    rcases hOk with hOk | hOk <;>
      (simp only [List.length_take, List.length_drop, hOk]; simp; omega)

/-! ## PLMN selectors with access technology (clauses 4.2.5, 4.2.53, 4.2.54) -/

/-- One entry: a PLMN and two bytes of access technology bits. -/
structure PlmnAct where
  plmn : Option Plmn
  act1 : UInt8
  act2 : UInt8
  deriving DecidableEq, Repr

def encodePlmnAct (e : PlmnAct) : Bytes := encodePlmnEntry e.plmn ++ [e.act1, e.act2]

def decodePlmnAct : Bytes → Option PlmnAct
  | [a, b, c, x, y] => (decodePlmnEntry [a, b, c]).map fun p => ⟨p, x, y⟩
  | _ => none

theorem decodePlmnAct_encode (e : PlmnAct) : decodePlmnAct (encodePlmnAct e) = some e := by
  have h3 := encodePlmnEntry_length e.plmn
  have hd := decodePlmnEntry_encode e.plmn
  match he : encodePlmnEntry e.plmn, h3 with
  | [x, y, z], _ =>
    rw [he] at hd
    simp [encodePlmnAct, decodePlmnAct, he, hd]

/-- NG-RAN is bit b4 of the first byte of the access technology identifier. -/
def PlmnAct.ngRan (e : PlmnAct) : Bool := bit e.act1 4

/-- EF_HPLMNwAcT holds the HPLMN code or codes with their access technology. -/
@[req "REQ-31102-4.2.54-002"]
def hplmnEntries (file : List PlmnAct) : List (Plmn × UInt8 × UInt8) :=
  file.filterMap fun e => e.plmn.map fun p => (p, e.act1, e.act2)

/-- No priority is defined for the preferred access technology: the order is chosen by the
implementation, the file only optimises the search. -/
@[req "REQ-31102-4.2.54-003"]
def searchOrder (choose : List (Plmn × UInt8 × UInt8) → List (Plmn × UInt8 × UInt8))
    (file : List PlmnAct) : List (Plmn × UInt8 × UInt8) :=
  choose (hplmnEntries file)

/-! ## Equivalent HPLMN and last registered PLMN (clauses 4.2.84, 4.2.86) -/

/-- EF_EHPLMN may list the HPLMN derived from the IMSI among the equivalent home PLMNs. -/
@[req "REQ-31102-4.2.84-002"]
def ehplmnWith (hplmn : Plmn) (add : Bool) (others : List Plmn) : List Plmn :=
  if add then hplmn :: others else others

theorem ehplmnWith_contains (h : Plmn) (l : List Plmn) : h ∈ ehplmnWith h true l := by
  simp [ehplmnWith]

/-- Unused EHPLMN entries are 'FF FF FF'. -/
@[req "REQ-31102-4.2.84-003"]
def encodeEhplmn (entries : Nat) (l : List Plmn) : Bytes :=
  encodeFplmn (l.map some ++ List.replicate (entries - l.length) none)

theorem encodeEhplmn_length (n : Nat) (l : List Plmn) (h : l.length ≤ n) :
    (encodeEhplmn n l).length = 3 * n := by
  simp [encodeEhplmn, encodeFplmn_length]; omega

/-- The Last RPLMN Selection Indication: '00' the last RPLMN, '01' the HPLMN or the last
RPLMN. -/
inductive LastRplmnChoice where
  | rplmn
  | hplmnOrRplmn
  deriving DecidableEq, Repr

@[req "REQ-31102-4.2.86-002" "REQ-31102-4.2.86-003"]
def lastRplmnCandidates (hplmn rplmn : Plmn) (indication : UInt8) : Option (List Plmn) :=
  if indication = 0 then some [rplmn]
  else if indication = 1 then some [hplmn, rplmn]
  else none

theorem lastRplmn_00 (h r : Plmn) : lastRplmnCandidates h r 0 = some [r] := rfl

/-! ## Cell broadcast, emergency and lists of fixed entries -/

/-- Unused bytes of the fixed records and lists of the files of this module are 'FF'. -/
@[req "REQ-31102-4.2.80-003" "REQ-31102-4.2.81-003" "REQ-31102-4.2.83-002"
  "REQ-31102-4.2.87-004"]
def keyFileRecord (size : Nat) (content : Bytes) : Bytes := padFF size content

/-- Unused bytes of the MMS notification and issuer parameters files are 'FF'. -/
@[req "REQ-31102-4.2.67-002" "REQ-31102-4.2.67-003" "REQ-31102-4.2.69-006"]
def mmsRecord (size : Nat) (content : Bytes) : Bytes := padFF size content

/-- Unused bytes of the EPS location and NAS security context files are 'FF'. -/
@[req "REQ-31102-4.2.91-002" "REQ-31102-4.2.92-004"]
def epsFile (size : Nat) (content : Bytes) : Bytes := padFF size content

/-- Unused bytes of the NAS configuration, IARI, IMEI allowed list and ePDG files are 'FF'. -/
@[req "REQ-31102-4.2.94-011" "REQ-31102-4.2.95-003" "REQ-31102-4.2.100-005"
  "REQ-31102-4.2.103-006"]
def configFile (size : Nat) (content : Bytes) : Bytes := padFF size content

/-- Unused bytes of the connectivity and signal threshold files are 'FF'. -/
@[req "REQ-31102-4.2.90-013" "REQ-31102-4.2.115-007"]
def connectivityFile (size : Nat) (content : Bytes) : Bytes := padFF size content

/-- The IMS Application Reference Identifier is coded as TS 24.229 says: the coding is supplied
by that specification. -/
@[req "REQ-31102-4.2.95-002" "REQ-31102-4.2.110-002"]
def imsIdentifierRecord {I : Type} (code : I → Bytes) (size : Nat) (ids : List I) : Bytes :=
  padFF size (ids.flatMap code)

/-! ## Groups, profiles and notifications (clauses 4.2.60 to 4.2.66) -/

/-- Message waiting indication group types (TS 23.040). -/
inductive MwiGroup where
  | voicemail | fax | email | other | videomail
  deriving DecidableEq, Repr

/-- Each dialling number of EF_MBDN is associated with a group type through EF_MBI: one record
per subscriber profile, giving the EF_MBDN record of each group type. -/
@[req "REQ-31102-4.2.60-003" "REQ-31102-4.2.62-002" "REQ-31102-4.2.62-003"]
def mailboxRecord (mbi : List (MwiGroup → Option Nat)) (profile : Nat) (g : MwiGroup) :
    Option Nat :=
  match mbi[profile]? with
  | some r => r g
  | none => none

/-- EF_MBDN entries may carry an alpha tag per mailbox. -/
@[req "REQ-31102-4.2.60-002"]
structure MailboxNumber where
  alpha : Option AlphaText
  number : List (Fin 10)

/-- EF_MWIS holds one record per subscriber profile (MSP). -/
@[req "REQ-31102-4.2.63-002"]
def waitingStatus (mwis : List UInt8) (profile : Nat) : Option UInt8 := mwis[profile]?

/-- EF_CFIS holds one record per subscriber profile, whose identity is between 1 and 4. -/
@[req "REQ-31102-4.2.64-002" "REQ-31102-4.2.64-003"]
structure CfisRecord where
  profile : Nat
  profileRange : 1 ≤ profile ∧ profile ≤ 4
  indicator : UInt8

/-- EF_SPDI: the PLMNs in which the service provider name is displayed; unused entries are
'FF FF FF'. -/
@[req "REQ-31102-4.2.66-002" "REQ-31102-4.2.66-003"]
def spdiShows (list : List (Option Plmn)) (registered : Plmn) : Bool := list.contains (some registered)

theorem spdiShows_unused (l : List (Option Plmn)) (p : Plmn) (h : some p ∉ l) :
    spdiShows l p = false := by
  simp [spdiShows, h]

/-! ## Depersonalisation and co-operative networks (clauses 4.2.49, 4.2.50) -/

/-- An empty control key is coded 'FFFFFFFF'. -/
@[req "REQ-31102-4.2.49-002"]
def encodeControlKey : Option (Fin (2 ^ 32)) → Bytes
  | some k => beEncode 4 k.val
  | none => [0xFF, 0xFF, 0xFF, 0xFF]

/-- Empty fields of EF_CNL are 'FF'. -/
@[req "REQ-31102-4.2.50-002"]
def cnlEntry (size : Nat) (field : Option Bytes) : Bytes := padFF size (field.getD [])

theorem cnlEntry_empty (n : Nat) : cnlEntry n none = List.replicate n 0xFF := by
  simp [cnlEntry, padFF]

/-! ## Access rule reference (clauses 4.2.55, 4.5.5) -/

/-- When the card cannot read EF_ARR, access to a file whose rules are referenced there is not
granted. -/
@[req "REQ-31102-4.2.55-001" "REQ-31102-4.5.5-001"]
def accessGranted {R : Type} (arr : Option (List R)) (rule : Nat) (satisfied : R → Bool) : Bool :=
  match arr with
  | some rules => (rules[rule]?.map satisfied).getD false
  | none => false

theorem no_arr_no_access {R : Type} (rule : Nat) (s : R → Bool) :
    accessGranted none rule s = false := rfl

/-! ## Order of priority of records (clause 4.2.87) -/

/-- The first record of EF_NAFKCA has the highest priority and the last the lowest. -/
@[req "REQ-31102-4.2.87-002" "REQ-31102-4.2.87-003"]
def firstAccepted {α : Type} (records : List α) (usable : α → Bool) : Option α :=
  records.find? usable

theorem firstAccepted_priority {α : Type} (a : α) (r : List α) (u : α → Bool) (h : u a = true) :
    firstAccepted (a :: r) u = some a := by
  simp [firstAccepted, h]

/-! ## Time and space: miscellaneous files -/

/-- The content of EF_eAKA may be updated over the air. -/
@[req "REQ-31102-4.2.114-001"]
def otaUpdate (_current next : UInt8) : UInt8 := next

/-- Child directories may be present under the USIM ADF and under DF_TELECOM. -/
@[req "REQ-31102-4.3-001" "REQ-31102-4.6.0-001"]
def childDirectories (optionalDfs : List String) (selected : String → Bool) : List String :=
  optionalDfs.filter selected

end FiveGLean.TS31102
