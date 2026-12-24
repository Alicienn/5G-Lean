/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29571.Generic

/-!
# TS 29.571 clause 5.4 (first half): subscription and identity data types

Computable formalization of TS 29.571 (Release 19) clauses:

* **Clause 5.4.2 (Table 5.4.2-1):** simple data types, nullable (`*Rm`)
  variants, hexadecimal/numeric/pattern validity predicates, MSB-first hex
  encode/decode helpers, `NfSetId`/`NfServiceSetId` formatting and
  case-insensitive equivalence, `Gli` base64 length bound, `Gci` RFC 7542
  username check, `OffloadIdentifier` parsing and version ordering, and
  `OverloadControlInfo` header-value alias.
* **Clause 5.4.3 (5.4.3.1–5.4.3.46; 5.4.3.31, 5.4.3.35, 5.4.3.36 Void):**
  enumerations with `DecidableEq`, `Repr`, `toString`, `ofString?`, round-trip
  theorems, nullable (`*Rm`) aliases, and computable semantic predicates for
  `UpIntegrity`, `UpConfidentiality`, `DnaiChangeType`, `NotificationFlag`,
  `BufferedNotificationsAction`, `SubscriptionAction`, and
  `TerminationIndication`.
* **Clause 5.4.4 (5.4.4.2–5.4.4.4, 5.4.4.6, 5.4.4.8–5.4.4.14, 5.4.4.17–5.4.4.18,
  5.4.4.27–5.4.4.29, 5.4.4.32–5.4.4.33, 5.4.4.35, 5.4.4.40):** structured data
  types with presence, cardinality, format, and contextual validity checks.
  Minimal helper structures for directly referenced types defined in adjacent
  clauses (`Ecgi`, `Guami`, `TnapId`, `TwapId`, `HfcNodeId`, `NtnTaiInfo`) are
  included locally so this module builds independently.

Reuses character, numeric, JSON, and generic simple-type helpers from
`FiveGLean.TS29571.Generic`. Waivers and abstractions are documented in
`FiveGLean/TS29571/WaiversSubscription.md`.

Status: formalized. Level target: N0/N1 (with computable N4-ready checks).
-/

namespace FiveGLean.TS29571

open FiveGLean.Spec

/-! ## Hexadecimal, digit, UUID, base64, and identifier helpers -/

/-- Uppercase hexadecimal character for a nibble value `0..15`. -/
def hexDigitUpper (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat ('0'.toNat + d)
  else Char.ofNat ('A'.toNat + (d - 10))

/-- Encodes a natural number as an MSB-first uppercase hexadecimal string of
exact width `nibbles`, left-padded with `'0'` nibbles. -/
def encodeHexFixed (nibbles : Nat) (val : Nat) : String :=
  let rec go : Nat → Nat → List Char → List Char
    | 0, _, acc => acc
    | k + 1, v, acc => go k (v / 16) (hexDigitUpper (v % 16) :: acc)
  String.ofList (go nibbles val [])

/-- Encodes a natural number as a minimal MSB-first uppercase hexadecimal string
(at least one character, returning `"0"` for `0`). -/
def encodeHexMin (val : Nat) : String :=
  if val == 0 then "0"
  else
    let rec go (fuel v : Nat) (acc : List Char) : List Char :=
      match fuel with
      | 0 => acc
      | f + 1 =>
        if v == 0 then acc
        else go f (v / 16) (hexDigitUpper (v % 16) :: acc)
    String.ofList (go (val + 1) val [])

/-- Decodes a non-empty MSB-first hexadecimal string into a natural number. -/
def decodeHex? (s : String) : Option Nat :=
  let cs := s.toList
  if cs.isEmpty then none
  else cs.foldl (fun acc c =>
    match acc, hexVal? c with
    | some n, some d => some (n * 16 + d)
    | _, _ => none) (some 0)

/-- Returns `true` iff `s` consists of exactly `n` ASCII hexadecimal digits. -/
def isHexDigitsLen (n : Nat) (s : String) : Bool :=
  let cs := s.toList
  cs.length == n && cs.all isHexChar

/-- Returns `true` iff `s` consists of `lo..hi` ASCII hexadecimal digits. -/
def isHexDigitsRange (lo hi : Nat) (s : String) : Bool :=
  let cs := s.toList
  lo ≤ cs.length && cs.length ≤ hi && cs.all isHexChar

/-- Returns `true` iff `s` is a non-empty string of ASCII hexadecimal digits. -/
def isHexDigitsNonEmpty (s : String) : Bool :=
  let cs := s.toList
  !cs.isEmpty && cs.all isHexChar

/-- Returns `true` iff `s` consists of exactly `n` ASCII decimal digits. -/
def isDigitsLen (n : Nat) (s : String) : Bool :=
  let cs := s.toList
  cs.length == n && cs.all isAsciiDigit

/-- Returns `true` iff `s` consists of `lo..hi` ASCII decimal digits. -/
def isDigitsRange (lo hi : Nat) (s : String) : Bool :=
  let cs := s.toList
  lo ≤ cs.length && cs.length ≤ hi && cs.all isAsciiDigit

/-- Checks whether a string matches the canonical lowercase/uppercase UUID
format (`8-4-4-4-12` hex digits), used for `NfInstanceId` in `NfServiceSetId`. -/
def isValidUuid (s : String) : Bool :=
  match splitOnChar '-' s.toList with
  | [g1, g2, g3, g4, g5] =>
    g1.length == 8 && g2.length == 4 && g3.length == 4 && g4.length == 4 && g5.length == 12 &&
      g1.all isHexChar && g2.all isHexChar && g3.all isHexChar &&
      g4.all isHexChar && g5.all isHexChar
  | _ => false

/-- Computes the decoded byte length of a valid base64 `Bytes` string. -/
def base64DecodedLen? (s : String) : Option Nat :=
  if !isValidBytes s then none
  else
    let cs := s.toList
    if cs.isEmpty then some 0
    else
      let pad :=
        if listEndsWith ['=', '='] cs then 2
        else if listEndsWith ['='] cs then 1
        else 0
      some ((cs.length / 4) * 3 - pad)

/-- Checks the `<Set ID>` pattern `^([A-Za-z0-9\-]*[A-Za-z0-9])$`. -/
def isValidSetIdToken (cs : List Char) : Bool :=
  match cs.reverse with
  | [] => false
  | last :: rest =>
    isAsciiAlnum last && rest.all (fun c => isAsciiAlnum c || c == '-')

/-- Checks whether a character is allowed in an RFC 7542 clause 2.2 username
label (RFC 5322 `atext` plus UTF-8 non-ASCII characters per RFC 7542). -/
def isNaiUsernameChar (c : Char) : Bool :=
  isAsciiAlnum c ||
  c.toNat ≥ 0x80 ||
  match c with
  | '!' | '#' | '$' | '%' | '&' | '\'' | '*' | '+' | '-' | '/'
  | '=' | '?' | '^' | '_' | '`' | '{' | '|' | '}' | '~' => true
  | _ => false

/-- Checks whether a string conforms to RFC 7542 clause 2.2 username syntax
(`dot-string = string *("." string)` with non-empty `string` labels). -/
def isValidNaiUsername (s : String) : Bool :=
  let cs := s.toList
  if cs.isEmpty then false
  else
    (splitOnChar '.' cs).all fun lbl =>
      !lbl.isEmpty && lbl.all isNaiUsernameChar

/-- Checks that `s` is a valid lowercase NF type label body (`[a-z0-9_-]+`,
non-empty), as defined in TS 29.510 Table 6.1.6.3.3-1 (lowercased). -/
def isValidNfTypeLabel (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all (fun c => isAsciiLower c || isAsciiDigit c || c == '_' || c == '-')

/-- Checks that `s` is a valid Service Name token (`[a-z0-9-]+`). -/
def isValidServiceNameToken (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all (fun c => isAsciiLower c || isAsciiDigit c || c == '-')

/-- Returns `true` iff `s` is a non-empty string of `0..9` or `A..F` hex chars
(used for `geographicalInformation` / `geodeticInformation`). -/
def isUpperHexString (s : String) : Bool :=
  let cs := s.toList
  !cs.isEmpty && cs.all (fun c => isAsciiDigit c || ('A' ≤ c && c ≤ 'F'))

/-! ## Clause 5.4.2: Simple Data Types (Table 5.4.2-1) -/

/-- Table 5.4.2-1: `ApplicationId` — string identifying an application. -/
abbrev ApplicationId := String

/-- Validity predicate for `ApplicationId`. -/
def isValidApplicationId (s : ApplicationId) : Bool := !s.isEmpty

/-- Table 5.4.2-1: `ApplicationIdRm` — nullable `ApplicationId`. -/
abbrev ApplicationIdRm := Option ApplicationId

/-- Validity predicate for `ApplicationIdRm`. -/
def isValidApplicationIdRm : ApplicationIdRm → Bool
  | none => true
  | some s => isValidApplicationId s

/-- Table 5.4.2-1: `PduSessionId` — unsigned integer in `0..255`. -/
abbrev PduSessionId := Int

/-- Validity predicate for `PduSessionId` (`0..255`). -/
def isValidPduSessionId (n : PduSessionId) : Bool :=
  0 ≤ n && n ≤ 255

/-- Returns `true` if `n` lies in the CN-reserved range `64..95` for UEs not
supporting N1 mode (Table 5.4.2-1, NOTE 1). -/
def PduSessionId.isCnReserved (n : PduSessionId) : Bool :=
  64 ≤ n && n ≤ 95

/-- Table 5.4.2-1: `Mcc` — 3-digit Mobile Country Code (`^[0-9]{3}$`). -/
abbrev Mcc := String

/-- Validity predicate for `Mcc` (`^[0-9]{3}$`). -/
def isValidMcc (s : Mcc) : Bool := isDigitsLen 3 s

/-- Table 5.4.2-1: `MccRm` — nullable `Mcc`. -/
abbrev MccRm := Option Mcc

/-- Validity predicate for `MccRm`. -/
def isValidMccRm : MccRm → Bool
  | none => true
  | some s => isValidMcc s

/-- Table 5.4.2-1: `Mnc` — 2- or 3-digit Mobile Network Code (`^[0-9]{2,3}$`). -/
abbrev Mnc := String

/-- Validity predicate for `Mnc` (`^[0-9]{2,3}$`). -/
def isValidMnc (s : Mnc) : Bool := isDigitsRange 2 3 s

/-- Table 5.4.2-1: `MncRm` — nullable `Mnc`. -/
abbrev MncRm := Option Mnc

/-- Validity predicate for `MncRm`. -/
def isValidMncRm : MncRm → Bool
  | none => true
  | some s => isValidMnc s

/-- Formats a valid 2- or 3-digit MNC as a 3-digit string, inserting one `'0'`
at the left side if there are only 2 significant digits. -/
@[req "REQ-29571-5.4.2-024" "REQ-29571-5.4.2-027"]
def formatMnc3? (mnc : Mnc) : Option String :=
  if isDigitsLen 2 mnc then some ("0" ++ mnc)
  else if isDigitsLen 3 mnc then some mnc
  else none

/-- Table 5.4.2-1: `Tac` — 2- or 3-octet Tracking Area Code in MSB-first hex. -/
abbrev Tac := String

/-- Validity predicate for `Tac`: 4 or 6 hexadecimal characters (`0-9`, `a-f`,
`A-F`), MSB first. -/
@[req "REQ-29571-5.4.2-001"]
def isValidTac (s : Tac) : Bool :=
  isHexDigitsLen 4 s || isHexDigitsLen 6 s

/-- Encodes a legacy 16-bit TAC as a 4-character MSB-first hex string. -/
@[req "REQ-29571-5.4.2-001" "REQ-29571-5.4.2-002" "REQ-29571-5.4.2-003"]
def encodeLegacyTac? (val : Nat) : Option Tac :=
  if val ≤ 0xFFFF then some (encodeHexFixed 4 val) else none

/-- Encodes an extended 24-bit TAC as a 6-character MSB-first hex string. -/
@[req "REQ-29571-5.4.2-001" "REQ-29571-5.4.2-002" "REQ-29571-5.4.2-004"]
def encodeExtendedTac? (val : Nat) : Option Tac :=
  if val ≤ 0xFFFFFF then some (encodeHexFixed 6 val) else none

/-- Table 5.4.2-1 example: legacy TAC `0x4305` encodes as `"4305"`. -/
@[req "REQ-29571-5.4.2-003"]
theorem encodeLegacyTac_example : encodeLegacyTac? 0x4305 = some "4305" := by decide

/-- Table 5.4.2-1 example: extended TAC `0x63F84B` encodes as `"63F84B"`. -/
@[req "REQ-29571-5.4.2-004"]
theorem encodeExtendedTac_example : encodeExtendedTac? 0x63F84B = some "63F84B" := by decide

/-- Table 5.4.2-1: `TacRm` — nullable `Tac`. -/
abbrev TacRm := Option Tac

/-- Validity predicate for `TacRm`. -/
def isValidTacRm : TacRm → Bool
  | none => true
  | some s => isValidTac s

/-- Table 5.4.2-1: `EutraCellId` — 28-bit E-UTRA Cell Id (`^[A-Fa-f0-9]{7}$`). -/
abbrev EutraCellId := String

/-- Validity predicate for `EutraCellId` (7 MSB-first hexadecimal characters). -/
@[req "REQ-29571-5.4.2-005"]
def isValidEutraCellId (s : EutraCellId) : Bool :=
  isHexDigitsLen 7 s

/-- Encodes a 28-bit E-UTRA Cell Id as a 7-character MSB-first hex string. -/
@[req "REQ-29571-5.4.2-005" "REQ-29571-5.4.2-006" "REQ-29571-5.4.2-007"]
def encodeEutraCellId? (val : Nat) : Option EutraCellId :=
  if val ≤ 0xFFFFFFF then some (encodeHexFixed 7 val) else none

/-- Table 5.4.2-1 example: E-UTRA Cell Id `0x5BD6007` encodes as `"5BD6007"`. -/
@[req "REQ-29571-5.4.2-007"]
theorem encodeEutraCellId_example : encodeEutraCellId? 0x5BD6007 = some "5BD6007" := by decide

/-- Table 5.4.2-1: `EutraCellIdRm` — nullable `EutraCellId`. -/
abbrev EutraCellIdRm := Option EutraCellId

/-- Validity predicate for `EutraCellIdRm`. -/
def isValidEutraCellIdRm : EutraCellIdRm → Bool
  | none => true
  | some s => isValidEutraCellId s

/-- Table 5.4.2-1: `NrCellId` — 36-bit NR Cell Id (`^[A-Fa-f0-9]{9}$`). -/
abbrev NrCellId := String

/-- Validity predicate for `NrCellId` (9 MSB-first hexadecimal characters). -/
@[req "REQ-29571-5.4.2-008"]
def isValidNrCellId (s : NrCellId) : Bool :=
  isHexDigitsLen 9 s

/-- Encodes a 36-bit NR Cell Id as a 9-character MSB-first hex string. -/
@[req "REQ-29571-5.4.2-008" "REQ-29571-5.4.2-009" "REQ-29571-5.4.2-010"]
def encodeNrCellId? (val : Nat) : Option NrCellId :=
  if val ≤ 0xFFFFFFFFF then some (encodeHexFixed 9 val) else none

/-- Table 5.4.2-1 example: NR Cell Id `0x225BD6007` encodes as `"225BD6007"`. -/
@[req "REQ-29571-5.4.2-010"]
theorem encodeNrCellId_example : encodeNrCellId? 0x225BD6007 = some "225BD6007" := by decide

/-- Table 5.4.2-1: `NrCellIdRm` — nullable `NrCellId`. -/
abbrev NrCellIdRm := Option NrCellId

/-- Validity predicate for `NrCellIdRm`. -/
def isValidNrCellIdRm : NrCellIdRm → Bool
  | none => true
  | some s => isValidNrCellId s

/-- Table 5.4.2-1: `Dnai` — Data Network Access Identifier. -/
abbrev Dnai := String

/-- Table 5.4.2-1: `DnaiRm` — nullable `Dnai`. -/
abbrev DnaiRm := Option Dnai

/-- Table 5.4.2-1: `5GMmCause` — 5GMM cause code (`Uinteger`). -/
abbrev FiveGMmCause := Uinteger

/-- Validity predicate for `FiveGMmCause`. -/
def isValidFiveGMmCause (n : FiveGMmCause) : Bool := isValidUinteger n

/-- Table 5.4.2-1: `AreaCode` — operator-specific area code string. -/
abbrev AreaCode := String

/-- Table 5.4.2-1: `AreaCodeRm` — nullable `AreaCode`. -/
abbrev AreaCodeRm := Option AreaCode

/-- Table 5.4.2-1: `AmfName` — FQDN of the AMF. -/
abbrev AmfName := Fqdn

/-- Validity predicate for `AmfName`. -/
def isValidAmfName (s : AmfName) : Bool := isValidFqdn s

/-- Table 5.4.2-1: `N3IwfId` — hexadecimal N3IWF identifier (`^[A-Fa-f0-9]+$`). -/
abbrev N3IwfId := String

/-- Validity predicate for `N3IwfId` (non-empty MSB-first hex string). -/
@[req "REQ-29571-5.4.2-011"]
def isValidN3IwfId (s : N3IwfId) : Bool :=
  isHexDigitsNonEmpty s

/-- Encodes an N3IWF identifier, a bit string of `bitLength` bits of value `val`, as an
MSB-first hexadecimal string: leading zero digits are kept. -/
@[req "REQ-29571-5.4.2-011" "REQ-29571-5.4.2-012" "REQ-29571-5.4.2-013"
  "REQ-29571-5.4.4.10-005"]
def encodeN3IwfId (bitLength val : Nat) : N3IwfId :=
  encodeHexFixed ((bitLength + 3) / 4) val

/-- Table 5.4.2-1 / 5.4.4.10-1 example: N3IWF Id `0x5BD6` encodes as `"5BD6"`. -/
@[req "REQ-29571-5.4.2-013" "REQ-29571-5.4.4.10-006"]
theorem encodeN3IwfId_example : encodeN3IwfId 16 0x5BD6 = "5BD6" := by decide

/-- Table 5.4.2-1: `WAgfId` — hexadecimal W-AGF identifier (`^[A-Fa-f0-9]+$`). -/
abbrev WAgfId := String

/-- Validity predicate for `WAgfId` (non-empty MSB-first hex string). -/
@[req "REQ-29571-5.4.2-014"]
def isValidWAgfId (s : WAgfId) : Bool :=
  isHexDigitsNonEmpty s

/-- Encodes a W-AGF identifier, a bit string of `bitLength` bits of value `val`, as an
MSB-first hexadecimal string: leading zero digits are kept. -/
@[req "REQ-29571-5.4.2-014" "REQ-29571-5.4.2-015" "REQ-29571-5.4.2-016"]
def encodeWAgfId (bitLength val : Nat) : WAgfId :=
  encodeHexFixed ((bitLength + 3) / 4) val

/-- Table 5.4.2-1 example: W-AGF Id `0x5BD6` encodes as `"5BD6"`. -/
@[req "REQ-29571-5.4.2-016"]
theorem encodeWAgfId_example : encodeWAgfId 16 0x5BD6 = "5BD6" := by decide

/-- Table 5.4.2-1: `TngfId` — hexadecimal TNGF identifier (`^[A-Fa-f0-9]+$`). -/
abbrev TngfId := String

/-- Validity predicate for `TngfId` (non-empty MSB-first hex string). -/
@[req "REQ-29571-5.4.2-017"]
def isValidTngfId (s : TngfId) : Bool :=
  isHexDigitsNonEmpty s

/-- Encodes a TNGF identifier, a bit string of `bitLength` bits of value `val`, as an
MSB-first hexadecimal string: leading zero digits are kept. -/
@[req "REQ-29571-5.4.2-017" "REQ-29571-5.4.2-018" "REQ-29571-5.4.2-019"]
def encodeTngfId (bitLength val : Nat) : TngfId :=
  encodeHexFixed ((bitLength + 3) / 4) val

/-- Table 5.4.2-1 example: TNGF Id `0x5BD6` encodes as `"5BD6"`. -/
@[req "REQ-29571-5.4.2-019"]
theorem encodeTngfId_example : encodeTngfId 16 0x5BD6 = "5BD6" := by decide

/-- Table 5.4.2-1: `NgeNbId` — ng-eNB identifier string. -/
abbrev NgeNbId := String

/-- Validity predicate for `NgeNbId`:
`^(MacroNGeNB-[A-Fa-f0-9]{5}|LMacroNGeNB-[A-Fa-f0-9]{6}|SMacroNGeNB-[A-Fa-f0-9]{5})$`,
with MSB-first hexadecimal digits (zero-padded to nibble boundary). -/
@[req "REQ-29571-5.4.2-020" "REQ-29571-5.4.2-021" "REQ-29571-5.4.2-022"]
def isValidNgeNbId (s : NgeNbId) : Bool :=
  let cs := s.toList
  match stripPrefix? "MacroNGeNB-".toList cs with
  | some rest => rest.length == 5 && rest.all isHexChar
  | none =>
    match stripPrefix? "LMacroNGeNB-".toList cs with
    | some rest => rest.length == 6 && rest.all isHexChar
    | none =>
      match stripPrefix? "SMacroNGeNB-".toList cs with
      | some rest => rest.length == 5 && rest.all isHexChar
      | none => false

/-- Kind of `NgeNbId` prefix. -/
inductive NgeNbIdKind where
  | macro
  | lMacro
  | sMacro
  deriving DecidableEq, Repr

/-- Encodes an ng-eNB ID with leading padding `'0'` nibbles to match the
required nibble width (5 for macro/short macro, 6 for long macro). -/
@[req "REQ-29571-5.4.2-020" "REQ-29571-5.4.2-021" "REQ-29571-5.4.2-022" "REQ-29571-5.4.2-023"]
def encodeNgeNbId? (kind : NgeNbIdKind) (val : Nat) : Option NgeNbId :=
  match kind with
  | .macro => if val ≤ 0xFFFFF then some ("MacroNGeNB-" ++ encodeHexFixed 5 val) else none
  | .lMacro => if val ≤ 0xFFFFFF then some ("LMacroNGeNB-" ++ encodeHexFixed 6 val) else none
  | .sMacro => if val ≤ 0xFFFFF then some ("SMacroNGeNB-" ++ encodeHexFixed 5 val) else none

/-- Table 5.4.2-1: `Nid` — 11-hex-digit SNPN Network Identifier (`^[A-Fa-f0-9]{11}$`). -/
abbrev Nid := String

/-- Validity predicate for `Nid` (`^[A-Fa-f0-9]{11}$`). -/
def isValidNid (s : Nid) : Bool := isHexDigitsLen 11 s

/-- Table 5.4.2-1: `NidRm` — nullable `Nid`. -/
abbrev NidRm := Option Nid

/-- Validity predicate for `NidRm`. -/
def isValidNidRm : NidRm → Bool
  | none => true
  | some s => isValidNid s

/-- Table 5.4.2-1: `NfSetId` — case-insensitive NF Set Identifier. -/
abbrev NfSetId := String

/-- Validity predicate for `NfSetId`:
`set<SetID>.<nftype>set.5gc.(nid<NID>.)?mnc<MNC>.mcc<MCC>` where `<MNC>` is
3 decimal digits (left-padded with `'0'` if 2 significant digits) and
`<SetID>` matches `^([A-Za-z0-9\-]*[A-Za-z0-9])$`. -/
@[req "REQ-29571-5.4.2-025"]
def isValidNfSetId (s : NfSetId) : Bool :=
  let low := asciiToLower s
  let checkTail (setPart nfPart : List Char) (nidPart? : Option (List Char))
      (mncPart mccPart : List Char) : Bool :=
    match stripPrefix? "set".toList setPart,
          stripSuffix? "set".toList nfPart,
          stripPrefix? "mnc".toList mncPart,
          stripPrefix? "mcc".toList mccPart with
    | some setId, some nfType, some mnc, some mcc =>
      let nidOk :=
        match nidPart? with
        | none => true
        | some np =>
          match stripPrefix? "nid".toList np with
          | some nid => nid.length == 11 && nid.all isHexChar
          | none => false
      isValidSetIdToken setId &&
      isValidNfTypeLabel nfType &&
      nidOk &&
      mnc.length == 3 && mnc.all isAsciiDigit &&
      mcc.length == 3 && mcc.all isAsciiDigit
    | _, _, _, _ => false
  match splitOnChar '.' low.toList with
  | [setPart, nfPart, g5, mncPart, mccPart] =>
    g5 == "5gc".toList && checkTail setPart nfPart none mncPart mccPart
  | [setPart, nfPart, g5, nidPart, mncPart, mccPart] =>
    g5 == "5gc".toList && checkTail setPart nfPart (some nidPart) mncPart mccPart
  | _ => false

/-- Case-insensitive equality for `NfSetId` per TS 23.003 clause 28.12. -/
@[req "REQ-29571-5.4.2-026"]
def NfSetId.equiv (a b : NfSetId) : Bool :=
  asciiToLower a == asciiToLower b

/-- Table 5.4.2-1: `NfServiceSetId` — case-insensitive NF Service Set Identifier. -/
abbrev NfServiceSetId := String

/-- Validity predicate for `NfServiceSetId`:
`set<SetID>.sn<ServiceName>.nfi<NfInstanceId>.5gc.(nid<NID>.)?mnc<MNC>.mcc<MCC>`
with 3-digit MNC and `<SetID>` matching `^([A-Za-z0-9\-]*[A-Za-z0-9])$`. -/
@[req "REQ-29571-5.4.2-028"]
def isValidNfServiceSetId (s : NfServiceSetId) : Bool :=
  let low := asciiToLower s
  let checkParts (setPart snPart nfiPart : List Char) (nidPart? : Option (List Char))
      (mncPart mccPart : List Char) : Bool :=
    match stripPrefix? "set".toList setPart,
          stripPrefix? "sn".toList snPart,
          stripPrefix? "nfi".toList nfiPart,
          stripPrefix? "mnc".toList mncPart,
          stripPrefix? "mcc".toList mccPart with
    | some setId, some sn, some nfi, some mnc, some mcc =>
      let nidOk :=
        match nidPart? with
        | none => true
        | some np =>
          match stripPrefix? "nid".toList np with
          | some nid => nid.length == 11 && nid.all isHexChar
          | none => false
      isValidSetIdToken setId &&
      isValidServiceNameToken sn &&
      isValidUuid (String.ofList nfi) &&
      nidOk &&
      mnc.length == 3 && mnc.all isAsciiDigit &&
      mcc.length == 3 && mcc.all isAsciiDigit
    | _, _, _, _, _ => false
  match splitOnChar '.' low.toList with
  | [setPart, snPart, nfiPart, g5, mncPart, mccPart] =>
    g5 == "5gc".toList && checkParts setPart snPart nfiPart none mncPart mccPart
  | [setPart, snPart, nfiPart, g5, nidPart, mncPart, mccPart] =>
    g5 == "5gc".toList && checkParts setPart snPart nfiPart (some nidPart) mncPart mccPart
  | _ => false

/-- Case-insensitive equality for `NfServiceSetId` per TS 23.003 clause 28.13. -/
@[req "REQ-29571-5.4.2-029"]
def NfServiceSetId.equiv (a b : NfServiceSetId) : Bool :=
  asciiToLower a == asciiToLower b

/-- Table 5.4.2-1: `PlmnAssiUeRadioCapId` — base64-encoded UE radio capability ID. -/
abbrev PlmnAssiUeRadioCapId := Bytes

/-- Validity predicate for `PlmnAssiUeRadioCapId`. -/
def isValidPlmnAssiUeRadioCapId (s : PlmnAssiUeRadioCapId) : Bool := isValidBytes s

/-- Table 5.4.2-1: `ManAssiUeRadioCapId` — base64-encoded UE radio capability ID. -/
abbrev ManAssiUeRadioCapId := Bytes

/-- Validity predicate for `ManAssiUeRadioCapId`. -/
def isValidManAssiUeRadioCapId (s : ManAssiUeRadioCapId) : Bool := isValidBytes s

/-- Table 5.4.2-1: `TypeAllocationCode` — 8-digit TAC of IMEI/IMEISV (`^[0-9]{8}$`). -/
abbrev TypeAllocationCode := String

/-- Validity predicate for `TypeAllocationCode` (`^[0-9]{8}$`). -/
def isValidTypeAllocationCode (s : TypeAllocationCode) : Bool := isDigitsLen 8 s

/-- Table 5.4.2-1: `HfcNId` — HFC node ID (up to 6 characters). -/
abbrev HfcNId := String

/-- Validity predicate for `HfcNId`: up to 6 characters. -/
@[req "REQ-29571-5.4.2-030"]
def isValidHfcNId (s : HfcNId) : Bool :=
  s.length ≤ 6

/-- Table 5.4.2-1: `HfcNIdRm` — nullable `HfcNId`. -/
abbrev HfcNIdRm := Option HfcNId

/-- Validity predicate for `HfcNIdRm`. -/
def isValidHfcNIdRm : HfcNIdRm → Bool
  | none => true
  | some s => isValidHfcNId s

/-- Table 5.4.2-1: `ENbId` — eNB identifier string. -/
abbrev ENbId := String

/-- Validity predicate for `ENbId`:
`^(MacroeNB-[A-Fa-f0-9]{5}|LMacroeNB-[A-Fa-f0-9]{6}|SMacroeNB-[A-Fa-f0-9]{5}|HomeeNB-[A-Fa-f0-9]{7})$`,
with MSB-first hexadecimal digits (zero-padded to nibble boundary). -/
@[req "REQ-29571-5.4.2-031" "REQ-29571-5.4.2-032" "REQ-29571-5.4.2-033"]
def isValidENbId (s : ENbId) : Bool :=
  let cs := s.toList
  match stripPrefix? "MacroeNB-".toList cs with
  | some rest => rest.length == 5 && rest.all isHexChar
  | none =>
    match stripPrefix? "LMacroeNB-".toList cs with
    | some rest => rest.length == 6 && rest.all isHexChar
    | none =>
      match stripPrefix? "SMacroeNB-".toList cs with
      | some rest => rest.length == 5 && rest.all isHexChar
      | none =>
        match stripPrefix? "HomeeNB-".toList cs with
        | some rest => rest.length == 7 && rest.all isHexChar
        | none => false

/-- Kind of `ENbId` prefix. -/
inductive ENbIdKind where
  | macro
  | lMacro
  | sMacro
  | home
  deriving DecidableEq, Repr

/-- Encodes an eNB ID with leading padding `'0'` nibbles to match the required
nibble width (5 for macro/short macro, 6 for long macro, 7 for home eNB). -/
@[req "REQ-29571-5.4.2-031" "REQ-29571-5.4.2-032" "REQ-29571-5.4.2-033" "REQ-29571-5.4.2-034"]
def encodeENbId? (kind : ENbIdKind) (val : Nat) : Option ENbId :=
  match kind with
  | .macro => if val ≤ 0xFFFFF then some ("MacroeNB-" ++ encodeHexFixed 5 val) else none
  | .lMacro => if val ≤ 0xFFFFFF then some ("LMacroeNB-" ++ encodeHexFixed 6 val) else none
  | .sMacro => if val ≤ 0xFFFFF then some ("SMacroeNB-" ++ encodeHexFixed 5 val) else none
  | .home => if val ≤ 0xFFFFFFF then some ("HomeeNB-" ++ encodeHexFixed 7 val) else none

/-- Table 5.4.2-1: `Gli` — base64-encoded Global Line Identifier (up to 150 bytes). -/
abbrev Gli := Bytes

/-- Validity predicate for `Gli`: valid base64 encoding representing at most
150 octets. -/
@[req "REQ-29571-5.4.2-035"]
def isValidGli (s : Gli) : Bool :=
  match base64DecodedLen? s with
  | some n => n ≤ 150
  | none => false

/-- Table 5.4.2-1: `Gci` — Global Cable Identifier in RFC 7542 NAI username syntax. -/
abbrev Gci := String

/-- Validity predicate for `Gci`: compliant with RFC 7542 clause 2.2 username
syntax. -/
@[req "REQ-29571-5.4.2-036"]
def isValidGci (s : Gci) : Bool :=
  isValidNaiUsername s

/-- Table 5.4.2-1: `NsSrg` — Network Slice Simultaneous Registration Group. -/
abbrev NsSrg := String

/-- Table 5.4.2-1: `NsSrgRm` — nullable `NsSrg`. -/
abbrev NsSrgRm := Option NsSrg

/-- Table 5.4.2-1: `RelayServiceCode` — integer in `0..16777215`. -/
abbrev RelayServiceCode := Int

/-- Validity predicate for `RelayServiceCode` (`0..16777215`). -/
def isValidRelayServiceCode (n : RelayServiceCode) : Bool :=
  0 ≤ n && n ≤ 16777215

/-- Table 5.4.2-1: `5GPrukId` — Control-Plane ProSe Remote User Key ID in NAI format. -/
abbrev FiveGPrukId := String

/-- Validity predicate for `FiveGPrukId`:
`^rid[0-9]{1,4}\.pid[0-9a-fA-F]+@prose-cp\.5gc\.mnc[0-9]{2,3}\.mcc[0-9]{3}\.3gppnetwork\.org$`. -/
def isValidFiveGPrukId (s : FiveGPrukId) : Bool :=
  match splitOnChar '@' s.toList with
  | [userPart, domainPart] =>
    let userOk :=
      match splitOnChar '.' userPart with
      | [ridPart, pidPart] =>
        match stripPrefix? "rid".toList ridPart, stripPrefix? "pid".toList pidPart with
        | some rid, some pid =>
          1 ≤ rid.length && rid.length ≤ 4 && rid.all isAsciiDigit &&
          !pid.isEmpty && pid.all isHexChar
        | _, _ => false
      | _ => false
    let domainOk :=
      match splitOnChar '.' domainPart with
      | [p1, p2, mncPart, mccPart, p5, p6] =>
        p1 == "prose-cp".toList && p2 == "5gc".toList &&
        p5 == "3gppnetwork".toList && p6 == "org".toList &&
        match stripPrefix? "mnc".toList mncPart, stripPrefix? "mcc".toList mccPart with
        | some mnc, some mcc =>
          2 ≤ mnc.length && mnc.length ≤ 3 && mnc.all isAsciiDigit &&
          mcc.length == 3 && mcc.all isAsciiDigit
        | _, _ => false
      | _ => false
    userOk && domainOk
  | _ => false

/-- Table 5.4.2-1: `NsagId` — Network Slice AS Group ID (`0..255`). -/
abbrev NsagId := Int

/-- Validity predicate for `NsagId` (`0..255`). -/
def isValidNsagId (n : NsagId) : Bool :=
  0 ≤ n && n ≤ 255

/-- Table 5.4.2-1: `NsagIdRm` — nullable `NsagId`. -/
abbrev NsagIdRm := Option NsagId

/-- Validity predicate for `NsagIdRm`. -/
def isValidNsagIdRm : NsagIdRm → Bool
  | none => true
  | some n => isValidNsagId n

/-- Table 5.4.2-1: `GeoSatelliteId` — unique identifier of a GEO satellite. -/
abbrev GeoSatelliteId := String

/-- Table 5.4.2-1: `OffloadIdentifier` — PLMN ID, 8-hex unique ID, and optional version. -/
abbrev OffloadIdentifier := String

/-- Parsed components of an `OffloadIdentifier`. -/
structure OffloadIdentifierParts where
  mcc : Mcc
  mnc : Mnc
  uniqueId : String
  version : Option Nat := none
  deriving DecidableEq, Repr

/-- Validates the PLMN ID prefix (`[0-9]{3}-[0-9]{2,3}`) of an `OffloadIdentifier`. -/
def isValidOffloadPlmnId (mcc : Mcc) (mnc : Mnc) : Bool :=
  isValidMcc mcc && isValidMnc mnc

/-- Validates the 8-hex-digit unique identifier part of an `OffloadIdentifier`. -/
@[req "REQ-29571-5.4.2-040"]
def isValidOffloadUniqueId (uid : String) : Bool :=
  isHexDigitsLen 8 uid

/-- Parses the version suffix `-v[0-9]{1,2}` (value `0..99`) of an `OffloadIdentifier`. -/
@[req "REQ-29571-5.4.2-041" "REQ-29571-5.4.2-042"]
def parseOffloadVersion? (verCs : List Char) : Option Nat :=
  match stripPrefix? ['-', 'v'] verCs with
  | some digits =>
    if 1 ≤ digits.length && digits.length ≤ 2 && digits.all isAsciiDigit then
      match parseDigits? digits with
      | some v => if v ≤ 99 then some v else none
      | none => none
    else none
  | none => none

/-- Parses an `OffloadIdentifier` matching
`^[0-9]{3}-[0-9]{2,3}-[A-Fa-f0-9]{8}(-v[0-9]{1,2})?$`. -/
def parseOffloadIdentifier? (s : OffloadIdentifier) : Option OffloadIdentifierParts :=
  match splitOnChar '-' s.toList with
  | [mccCs, mncCs, idCs] =>
    let mcc := String.ofList mccCs
    let mnc := String.ofList mncCs
    let uid := String.ofList idCs
    if isValidOffloadPlmnId mcc mnc && isValidOffloadUniqueId uid then
      some { mcc, mnc, uniqueId := uid, version := none }
    else none
  | [mccCs, mncCs, idCs, verCs] =>
    let mcc := String.ofList mccCs
    let mnc := String.ofList mncCs
    let uid := String.ofList idCs
    if isValidOffloadPlmnId mcc mnc && isValidOffloadUniqueId uid then
      match parseOffloadVersion? ('-' :: verCs) with
      | some v => some { mcc, mnc, uniqueId := uid, version := some v }
      | none => none
    else none
  | _ => none

/-- Validity predicate for `OffloadIdentifier`. -/
@[req "REQ-29571-5.4.2-039" "REQ-29571-5.4.2-040" "REQ-29571-5.4.2-041" "REQ-29571-5.4.2-042"]
def isValidOffloadIdentifier (s : OffloadIdentifier) : Bool :=
  (parseOffloadIdentifier? s).isSome

/-- An offload identifier for HR-SBO comprises the PLMN ID of the HPLMN that provides the VPLMN
offloading policy, and the unique identifier of the policy instance in that HPLMN. -/
@[req "REQ-29571-5.4.2-037"]
def isHrSboOffloadIdentifier (hplmnMcc : Mcc) (hplmnMnc : Mnc) (s : OffloadIdentifier) : Bool :=
  (parseOffloadIdentifier? s).any fun p =>
    p.mcc == hplmnMcc && p.mnc == hplmnMnc && isValidOffloadUniqueId p.uniqueId

/-- An offload identifier for I-SMF based local offloading management comprises the PLMN ID of
the PLMN that provides the policy information, and its unique identifier in that PLMN. -/
@[req "REQ-29571-5.4.2-038"]
def isLocalOffloadIdentifier (providingMcc : Mcc) (providingMnc : Mnc)
    (s : OffloadIdentifier) : Bool :=
  (parseOffloadIdentifier? s).any fun p =>
    p.mcc == providingMcc && p.mnc == providingMnc && isValidOffloadUniqueId p.uniqueId

/-- Returns `true` if `newer` overwrites `older` (same PLMN and unique ID,
strictly higher version number). -/
def OffloadIdentifier.overwrites (newer older : OffloadIdentifier) : Bool :=
  match parseOffloadIdentifier? newer, parseOffloadIdentifier? older with
  | some n, some o =>
    n.mcc == o.mcc && n.mnc == o.mnc &&
    asciiToLower n.uniqueId == asciiToLower o.uniqueId &&
    match n.version, o.version with
    | some nv, some ov => nv > ov
    | _, _ => false
  | _, _ => false

/-- Table 5.4.2-1: `OpConfiguredCapability` — UPF operator-configurable capability. -/
abbrev OpConfiguredCapability := String

/-- Table 5.4.2-1: `SatelliteId` — unique identifier of a satellite. -/
abbrev SatelliteId := String

/-- Table 5.4.2-1: `EnergySavingIndicator` — energy saving indicator (`Uinteger`). -/
abbrev EnergySavingIndicator := Uinteger

/-- Validity predicate for `EnergySavingIndicator`. -/
def isValidEnergySavingIndicator (n : EnergySavingIndicator) : Bool :=
  isValidUinteger n

/-- Table 5.4.2-1: `OverloadControlInfo` — value part of the
`"Overload Control Information"` header (defined in TS 29.500 clause 5.2.3.2.9;
see `WaiversSubscription.md` for `REQ-29571-5.4.2-043`). -/
abbrev OverloadControlInfo := String

/-- Lightweight structural sanity check for `OverloadControlInfo`: non-empty
string without a leading header name prefix. Full ABNF lives in TS 29.500. -/
def isValidOverloadControlInfoBasic (s : OverloadControlInfo) : Bool :=
  !s.isEmpty && !listStartsWith "Overload Control Information:".toList s.toList

/-! ## Clause 5.4.3: Enumerations -/

/-- Clause 5.4.3.1 (Table 5.4.3.1-1): `AccessType`. -/
inductive AccessType where
  | access3gpp
  | accessNon3gpp
  deriving DecidableEq, Repr

/-- Wire string representation of `AccessType`. -/
def AccessType.toString : AccessType → String
  | .access3gpp => "3GPP_ACCESS"
  | .accessNon3gpp => "NON_3GPP_ACCESS"

/-- Parses a wire string into `AccessType`. -/
def AccessType.ofString? : String → Option AccessType
  | "3GPP_ACCESS" => some .access3gpp
  | "NON_3GPP_ACCESS" => some .accessNon3gpp
  | _ => none

theorem AccessType.ofString?_toString (e : AccessType) :
    AccessType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.10: `AccessTypeRm` — nullable `AccessType`. -/
abbrev AccessTypeRm := Option AccessType

/-- Clause 5.4.3.2 (Table 5.4.3.2-1): `RatType`. -/
inductive RatType where
  | nr
  | eutra
  | wlan
  | virtual
  | nbiot
  | wireline
  | wirelineCable
  | wirelineBbf
  | lteM
  | nrU
  | eutraU
  | trustedN3ga
  | trustedWlan
  | utra
  | gera
  | nrLeo
  | nrMeo
  | nrGeo
  | nrOtherSat
  | nrRedcap
  | wbEUtranLeo
  | wbEUtranMeo
  | wbEUtranGeo
  | wbEUtranOtherSat
  | nbIotLeo
  | nbIotMeo
  | nbIotGeo
  | nbIotOtherSat
  | lteMLeo
  | lteMMeo
  | lteMGeo
  | lteMOtherSat
  | nrEredcap
  | hspaEvolution
  deriving DecidableEq, Repr

/-- Wire string representation of `RatType`. -/
def RatType.toString : RatType → String
  | .nr => "NR"
  | .eutra => "EUTRA"
  | .wlan => "WLAN"
  | .virtual => "VIRTUAL"
  | .nbiot => "NBIOT"
  | .wireline => "WIRELINE"
  | .wirelineCable => "WIRELINE_CABLE"
  | .wirelineBbf => "WIRELINE_BBF"
  | .lteM => "LTE-M"
  | .nrU => "NR_U"
  | .eutraU => "EUTRA_U"
  | .trustedN3ga => "TRUSTED_N3GA"
  | .trustedWlan => "TRUSTED_WLAN"
  | .utra => "UTRA"
  | .gera => "GERA"
  | .nrLeo => "NR_LEO"
  | .nrMeo => "NR_MEO"
  | .nrGeo => "NR_GEO"
  | .nrOtherSat => "NR_OTHER_SAT"
  | .nrRedcap => "NR_REDCAP"
  | .wbEUtranLeo => "WB_E_UTRAN_LEO"
  | .wbEUtranMeo => "WB_E_UTRAN_MEO"
  | .wbEUtranGeo => "WB_E_UTRAN_GEO"
  | .wbEUtranOtherSat => "WB_E_UTRAN_OTHERSAT"
  | .nbIotLeo => "NB_IOT_LEO"
  | .nbIotMeo => "NB_IOT_MEO"
  | .nbIotGeo => "NB_IOT_GEO"
  | .nbIotOtherSat => "NB_IOT_OTHERSAT"
  | .lteMLeo => "LTE_M_LEO"
  | .lteMMeo => "LTE_M_MEO"
  | .lteMGeo => "LTE_M_GEO"
  | .lteMOtherSat => "LTE_M_OTHERSAT"
  | .nrEredcap => "NR_EREDCAP"
  | .hspaEvolution => "HSPA_EVOLUTION"

/-- Parses a wire string into `RatType`. -/
def RatType.ofString? : String → Option RatType
  | "NR" => some .nr
  | "EUTRA" => some .eutra
  | "WLAN" => some .wlan
  | "VIRTUAL" => some .virtual
  | "NBIOT" => some .nbiot
  | "WIRELINE" => some .wireline
  | "WIRELINE_CABLE" => some .wirelineCable
  | "WIRELINE_BBF" => some .wirelineBbf
  | "LTE-M" => some .lteM
  | "NR_U" => some .nrU
  | "EUTRA_U" => some .eutraU
  | "TRUSTED_N3GA" => some .trustedN3ga
  | "TRUSTED_WLAN" => some .trustedWlan
  | "UTRA" => some .utra
  | "GERA" => some .gera
  | "NR_LEO" => some .nrLeo
  | "NR_MEO" => some .nrMeo
  | "NR_GEO" => some .nrGeo
  | "NR_OTHER_SAT" => some .nrOtherSat
  | "NR_REDCAP" => some .nrRedcap
  | "WB_E_UTRAN_LEO" => some .wbEUtranLeo
  | "WB_E_UTRAN_MEO" => some .wbEUtranMeo
  | "WB_E_UTRAN_GEO" => some .wbEUtranGeo
  | "WB_E_UTRAN_OTHERSAT" => some .wbEUtranOtherSat
  | "NB_IOT_LEO" => some .nbIotLeo
  | "NB_IOT_MEO" => some .nbIotMeo
  | "NB_IOT_GEO" => some .nbIotGeo
  | "NB_IOT_OTHERSAT" => some .nbIotOtherSat
  | "LTE_M_LEO" => some .lteMLeo
  | "LTE_M_MEO" => some .lteMMeo
  | "LTE_M_GEO" => some .lteMGeo
  | "LTE_M_OTHERSAT" => some .lteMOtherSat
  | "NR_EREDCAP" => some .nrEredcap
  | "HSPA_EVOLUTION" => some .hspaEvolution
  | _ => none

theorem RatType.ofString?_toString (e : RatType) :
    RatType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.11: `RatTypeRm` — nullable `RatType`. -/
abbrev RatTypeRm := Option RatType

/-- Clause 5.4.3.3 (Table 5.4.3.3-1): `PduSessionType`. -/
inductive PduSessionType where
  | ipv4
  | ipv6
  | ipv4v6
  | unstructured
  | ethernet
  deriving DecidableEq, Repr

/-- Wire string representation of `PduSessionType`. -/
@[req "REQ-29571-5.4.3.3-001"]
def PduSessionType.toString : PduSessionType → String
  | .ipv4 => "IPV4"
  | .ipv6 => "IPV6"
  | .ipv4v6 => "IPV4V6"
  | .unstructured => "UNSTRUCTURED"
  | .ethernet => "ETHERNET"

/-- Parses a wire string into `PduSessionType`. -/
@[req "REQ-29571-5.4.3.3-001"]
def PduSessionType.ofString? : String → Option PduSessionType
  | "IPV4" => some .ipv4
  | "IPV6" => some .ipv6
  | "IPV4V6" => some .ipv4v6
  | "UNSTRUCTURED" => some .unstructured
  | "ETHERNET" => some .ethernet
  | _ => none

theorem PduSessionType.ofString?_toString (e : PduSessionType) :
    PduSessionType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.12: `PduSessionTypeRm` — nullable `PduSessionType`. -/
abbrev PduSessionTypeRm := Option PduSessionType

/-- Clause 5.4.3.4 (Table 5.4.3.4-1): `UpIntegrity`. -/
inductive UpIntegrity where
  | required
  | preferred
  | notNeeded
  deriving DecidableEq, Repr

/-- Wire string representation of `UpIntegrity`. -/
@[req "REQ-29571-5.4.3.4-001"]
def UpIntegrity.toString : UpIntegrity → String
  | .required => "REQUIRED"
  | .preferred => "PREFERRED"
  | .notNeeded => "NOT_NEEDED"

/-- Parses a wire string into `UpIntegrity`. -/
@[req "REQ-29571-5.4.3.4-001"]
def UpIntegrity.ofString? : String → Option UpIntegrity
  | "REQUIRED" => some .required
  | "PREFERRED" => some .preferred
  | "NOT_NEEDED" => some .notNeeded
  | _ => none

theorem UpIntegrity.ofString?_toString (e : UpIntegrity) :
    UpIntegrity.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Whether UP integrity protection is mandatory (`REQUIRED`), recommended
(`PREFERRED`), or prohibited (`NOT_NEEDED`) on a PDU session. -/
@[req "REQ-29571-5.4.3.4-002" "REQ-29571-5.4.3.4-004"]
def UpIntegrity.allowsProtectionState (policy : UpIntegrity) (enabled : Bool) : Bool :=
  match policy with
  | .required => enabled
  | .preferred => true
  | .notNeeded => !enabled

/-- Whether `UpIntegrity` requires UP integrity protection for all traffic. -/
def UpIntegrity.isRequired : UpIntegrity → Bool
  | .required => true
  | _ => false

/-- Whether `UpIntegrity` recommends UP integrity protection for all traffic. -/
def UpIntegrity.isPreferred : UpIntegrity → Bool
  | .preferred => true
  | _ => false

/-- Whether `UpIntegrity` forbids UP integrity protection on the PDU session. -/
def UpIntegrity.isProhibited : UpIntegrity → Bool
  | .notNeeded => true
  | _ => false

/-- Clause 5.4.3.13: `UpIntegrityRm` — nullable `UpIntegrity`. -/
abbrev UpIntegrityRm := Option UpIntegrity

/-- Clause 5.4.3.5 (Table 5.4.3.5-1): `UpConfidentiality`. -/
inductive UpConfidentiality where
  | required
  | preferred
  | notNeeded
  deriving DecidableEq, Repr

/-- Wire string representation of `UpConfidentiality`. -/
@[req "REQ-29571-5.4.3.5-001"]
def UpConfidentiality.toString : UpConfidentiality → String
  | .required => "REQUIRED"
  | .preferred => "PREFERRED"
  | .notNeeded => "NOT_NEEDED"

/-- Parses a wire string into `UpConfidentiality`. -/
@[req "REQ-29571-5.4.3.5-001"]
def UpConfidentiality.ofString? : String → Option UpConfidentiality
  | "REQUIRED" => some .required
  | "PREFERRED" => some .preferred
  | "NOT_NEEDED" => some .notNeeded
  | _ => none

theorem UpConfidentiality.ofString?_toString (e : UpConfidentiality) :
    UpConfidentiality.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Whether UP confidentiality protection is mandatory (`REQUIRED`), recommended
(`PREFERRED`), or prohibited (`NOT_NEEDED`) on a PDU session. -/
@[req "REQ-29571-5.4.3.5-002" "REQ-29571-5.4.3.5-004"]
def UpConfidentiality.allowsProtectionState (policy : UpConfidentiality) (enabled : Bool) : Bool :=
  match policy with
  | .required => enabled
  | .preferred => true
  | .notNeeded => !enabled

/-- Whether `UpConfidentiality` requires UP confidentiality protection for all traffic. -/
def UpConfidentiality.isRequired : UpConfidentiality → Bool
  | .required => true
  | _ => false

/-- Whether `UpConfidentiality` recommends UP confidentiality protection for all traffic. -/
def UpConfidentiality.isPreferred : UpConfidentiality → Bool
  | .preferred => true
  | _ => false

/-- Whether `UpConfidentiality` forbids UP confidentiality protection on the PDU session. -/
def UpConfidentiality.isProhibited : UpConfidentiality → Bool
  | .notNeeded => true
  | _ => false

/-- Clause 5.4.3.14: `UpConfidentialityRm` — nullable `UpConfidentiality`. -/
abbrev UpConfidentialityRm := Option UpConfidentiality

/-- Clause 5.4.3.6 (Table 5.4.3.6-1): `SscMode`. -/
inductive SscMode where
  | sscMode1
  | sscMode2
  | sscMode3
  deriving DecidableEq, Repr

/-- Wire string representation of `SscMode`. -/
def SscMode.toString : SscMode → String
  | .sscMode1 => "SSC_MODE_1"
  | .sscMode2 => "SSC_MODE_2"
  | .sscMode3 => "SSC_MODE_3"

/-- Parses a wire string into `SscMode`. -/
def SscMode.ofString? : String → Option SscMode
  | "SSC_MODE_1" => some .sscMode1
  | "SSC_MODE_2" => some .sscMode2
  | "SSC_MODE_3" => some .sscMode3
  | _ => none

theorem SscMode.ofString?_toString (e : SscMode) :
    SscMode.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.15: `SscModeRm` — nullable `SscMode`. -/
abbrev SscModeRm := Option SscMode

/-- Clause 5.4.3.7 (Table 5.4.3.7-1): `DnaiChangeType`. -/
inductive DnaiChangeType where
  | early
  | earlyLate
  | late
  deriving DecidableEq, Repr

/-- Wire string representation of `DnaiChangeType`. -/
@[req "REQ-29571-5.4.3.7-003"]
def DnaiChangeType.toString : DnaiChangeType → String
  | .early => "EARLY"
  | .earlyLate => "EARLY_LATE"
  | .late => "LATE"

/-- Parses a wire string into `DnaiChangeType`. -/
@[req "REQ-29571-5.4.3.7-003"]
def DnaiChangeType.ofString? : String → Option DnaiChangeType
  | "EARLY" => some .early
  | "EARLY_LATE" => some .earlyLate
  | "LATE" => some .late
  | _ => none

theorem DnaiChangeType.ofString?_toString (e : DnaiChangeType) :
    DnaiChangeType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Whether a `DnaiChangeType` value is allowed in a subscription request. -/
def DnaiChangeType.validForSubscription : DnaiChangeType → Bool
  | .early | .late | .earlyLate => true

/-- Whether a `DnaiChangeType` value is allowed in an SMF notification
(`"EARLY_LATE"` is only permitted in subscriptions). -/
@[req "REQ-29571-5.4.3.7-002" "REQ-29571-5.4.3.7-004"]
def DnaiChangeType.validForNotification : DnaiChangeType → Bool
  | .early | .late => true
  | .earlyLate => false

/-- Clause 5.4.3.17: `DnaiChangeTypeRm` — nullable `DnaiChangeType`. -/
abbrev DnaiChangeTypeRm := Option DnaiChangeType

/-- Clause 5.4.3.8 (Table 5.4.3.8-1): `RestrictionType`. -/
inductive RestrictionType where
  | allowedAreas
  | notAllowedAreas
  deriving DecidableEq, Repr

/-- Wire string representation of `RestrictionType`. -/
def RestrictionType.toString : RestrictionType → String
  | .allowedAreas => "ALLOWED_AREAS"
  | .notAllowedAreas => "NOT_ALLOWED_AREAS"

/-- Parses a wire string into `RestrictionType`. -/
def RestrictionType.ofString? : String → Option RestrictionType
  | "ALLOWED_AREAS" => some .allowedAreas
  | "NOT_ALLOWED_AREAS" => some .notAllowedAreas
  | _ => none

theorem RestrictionType.ofString?_toString (e : RestrictionType) :
    RestrictionType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.18: `RestrictionTypeRm` — nullable `RestrictionType`. -/
abbrev RestrictionTypeRm := Option RestrictionType

/-- Clause 5.4.3.9 (Table 5.4.3.9-1): `CoreNetworkType`. -/
inductive CoreNetworkType where
  | cn5gc
  | epc
  deriving DecidableEq, Repr

/-- Wire string representation of `CoreNetworkType`. -/
def CoreNetworkType.toString : CoreNetworkType → String
  | .cn5gc => "5GC"
  | .epc => "EPC"

/-- Parses a wire string into `CoreNetworkType`. -/
def CoreNetworkType.ofString? : String → Option CoreNetworkType
  | "5GC" => some .cn5gc
  | "EPC" => some .epc
  | _ => none

theorem CoreNetworkType.ofString?_toString (e : CoreNetworkType) :
    CoreNetworkType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.19: `CoreNetworkTypeRm` — nullable `CoreNetworkType`. -/
abbrev CoreNetworkTypeRm := Option CoreNetworkType

/-- Clause 5.4.3.20 (Table 5.4.3.20-1): `PresenceState`. -/
inductive PresenceState where
  | inArea
  | outOfArea
  | unknown
  | inactive
  deriving DecidableEq, Repr

/-- Wire string representation of `PresenceState`. -/
def PresenceState.toString : PresenceState → String
  | .inArea => "IN_AREA"
  | .outOfArea => "OUT_OF_AREA"
  | .unknown => "UNKNOWN"
  | .inactive => "INACTIVE"

/-- Parses a wire string into `PresenceState`. -/
def PresenceState.ofString? : String → Option PresenceState
  | "IN_AREA" => some .inArea
  | "OUT_OF_AREA" => some .outOfArea
  | "UNKNOWN" => some .unknown
  | "INACTIVE" => some .inactive
  | _ => none

theorem PresenceState.ofString?_toString (e : PresenceState) :
    PresenceState.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.21 (Table 5.4.3.21-1): `StationaryIndication`. -/
inductive StationaryIndication where
  | stationary
  | mobile
  deriving DecidableEq, Repr

/-- Wire string representation of `StationaryIndication`. -/
def StationaryIndication.toString : StationaryIndication → String
  | .stationary => "STATIONARY"
  | .mobile => "MOBILE"

/-- Parses a wire string into `StationaryIndication`. -/
def StationaryIndication.ofString? : String → Option StationaryIndication
  | "STATIONARY" => some .stationary
  | "MOBILE" => some .mobile
  | _ => none

theorem StationaryIndication.ofString?_toString (e : StationaryIndication) :
    StationaryIndication.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.22: `StationaryIndicationRm` — nullable `StationaryIndication`. -/
abbrev StationaryIndicationRm := Option StationaryIndication

/-- Clause 5.4.3.23 (Table 5.4.3.23-1): `ScheduledCommunicationType`. -/
inductive ScheduledCommunicationType where
  | downlinkOnly
  | uplinkOnly
  | bidirectional
  deriving DecidableEq, Repr

/-- Wire string representation of `ScheduledCommunicationType`. -/
def ScheduledCommunicationType.toString : ScheduledCommunicationType → String
  | .downlinkOnly => "DOWNLINK_ONLY"
  | .uplinkOnly => "UPLINK_ONLY"
  | .bidirectional => "BIDIRECTIONAL"

/-- Parses a wire string into `ScheduledCommunicationType`. -/
def ScheduledCommunicationType.ofString? : String → Option ScheduledCommunicationType
  | "DOWNLINK_ONLY" => some .downlinkOnly
  | "UPLINK_ONLY" => some .uplinkOnly
  | "BIDIRECTIONAL" => some .bidirectional
  | _ => none

theorem ScheduledCommunicationType.ofString?_toString (e : ScheduledCommunicationType) :
    ScheduledCommunicationType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.24: `ScheduledCommunicationTypeRm`. -/
abbrev ScheduledCommunicationTypeRm := Option ScheduledCommunicationType

/-- Clause 5.4.3.25 (Table 5.4.3.25-1): `TrafficProfile`. -/
inductive TrafficProfile where
  | singleTransUl
  | singleTransDl
  | dualTransUlFirst
  | dualTransDlFirst
  | multiTrans
  deriving DecidableEq, Repr

/-- Wire string representation of `TrafficProfile`. -/
def TrafficProfile.toString : TrafficProfile → String
  | .singleTransUl => "SINGLE_TRANS_UL"
  | .singleTransDl => "SINGLE_TRANS_DL"
  | .dualTransUlFirst => "DUAL_TRANS_UL_FIRST"
  | .dualTransDlFirst => "DUAL_TRANS_DL_FIRST"
  | .multiTrans => "MULTI_TRANS"

/-- Parses a wire string into `TrafficProfile`. -/
def TrafficProfile.ofString? : String → Option TrafficProfile
  | "SINGLE_TRANS_UL" => some .singleTransUl
  | "SINGLE_TRANS_DL" => some .singleTransDl
  | "DUAL_TRANS_UL_FIRST" => some .dualTransUlFirst
  | "DUAL_TRANS_DL_FIRST" => some .dualTransDlFirst
  | "MULTI_TRANS" => some .multiTrans
  | _ => none

theorem TrafficProfile.ofString?_toString (e : TrafficProfile) :
    TrafficProfile.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.26: `TrafficProfileRm` — nullable `TrafficProfile`. -/
abbrev TrafficProfileRm := Option TrafficProfile

/-- Clause 5.4.3.27 (Table 5.4.3.27-1): `LcsServiceAuth`. -/
inductive LcsServiceAuth where
  | locationAllowedWithNotification
  | locationAllowedWithoutNotification
  | locationAllowedWithoutResponse
  | locationRestrictedWithoutResponse
  | notificationOnly
  | notificationAndVerificationOnly
  deriving DecidableEq, Repr

/-- Wire string representation of `LcsServiceAuth`. -/
def LcsServiceAuth.toString : LcsServiceAuth → String
  | .locationAllowedWithNotification => "LOCATION_ALLOWED_WITH_NOTIFICATION"
  | .locationAllowedWithoutNotification => "LOCATION_ALLOWED_WITHOUT_NOTIFICATION"
  | .locationAllowedWithoutResponse => "LOCATION_ALLOWED_WITHOUT_RESPONSE"
  | .locationRestrictedWithoutResponse => "LOCATION_RESTRICTED_WITHOUT_RESPONSE"
  | .notificationOnly => "NOTIFICATION_ONLY"
  | .notificationAndVerificationOnly => "NOTIFICATION_AND_VERIFICATION_ONLY"

/-- Parses a wire string into `LcsServiceAuth`. -/
def LcsServiceAuth.ofString? : String → Option LcsServiceAuth
  | "LOCATION_ALLOWED_WITH_NOTIFICATION" => some .locationAllowedWithNotification
  | "LOCATION_ALLOWED_WITHOUT_NOTIFICATION" => some .locationAllowedWithoutNotification
  | "LOCATION_ALLOWED_WITHOUT_RESPONSE" => some .locationAllowedWithoutResponse
  | "LOCATION_RESTRICTED_WITHOUT_RESPONSE" => some .locationRestrictedWithoutResponse
  | "NOTIFICATION_ONLY" => some .notificationOnly
  | "NOTIFICATION_AND_VERIFICATION_ONLY" => some .notificationAndVerificationOnly
  | _ => none

theorem LcsServiceAuth.ofString?_toString (e : LcsServiceAuth) :
    LcsServiceAuth.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.28 (Table 5.4.3.28-1): `UeAuth`. -/
inductive UeAuth where
  | authorized
  | notAuthorized
  deriving DecidableEq, Repr

/-- Wire string representation of `UeAuth`. -/
def UeAuth.toString : UeAuth → String
  | .authorized => "AUTHORIZED"
  | .notAuthorized => "NOT_AUTHORIZED"

/-- Parses a wire string into `UeAuth`. -/
def UeAuth.ofString? : String → Option UeAuth
  | "AUTHORIZED" => some .authorized
  | "NOT_AUTHORIZED" => some .notAuthorized
  | _ => none

theorem UeAuth.ofString?_toString (e : UeAuth) :
    UeAuth.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.29 (Table 5.4.3.29-1): `DlDataDeliveryStatus`. -/
inductive DlDataDeliveryStatus where
  | buffered
  | transmitted
  | discarded
  deriving DecidableEq, Repr

/-- Wire string representation of `DlDataDeliveryStatus`. -/
def DlDataDeliveryStatus.toString : DlDataDeliveryStatus → String
  | .buffered => "BUFFERED"
  | .transmitted => "TRANSMITTED"
  | .discarded => "DISCARDED"

/-- Parses a wire string into `DlDataDeliveryStatus`. -/
def DlDataDeliveryStatus.ofString? : String → Option DlDataDeliveryStatus
  | "BUFFERED" => some .buffered
  | "TRANSMITTED" => some .transmitted
  | "DISCARDED" => some .discarded
  | _ => none

theorem DlDataDeliveryStatus.ofString?_toString (e : DlDataDeliveryStatus) :
    DlDataDeliveryStatus.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.30: `DlDataDeliveryStatusRm`. -/
abbrev DlDataDeliveryStatusRm := Option DlDataDeliveryStatus

/-- Clause 5.4.3.32 (Table 5.4.3.32-1): `AuthStatus`. -/
inductive AuthStatus where
  | eapSuccess
  | eapFailure
  | pending
  deriving DecidableEq, Repr

/-- Wire string representation of `AuthStatus`. -/
def AuthStatus.toString : AuthStatus → String
  | .eapSuccess => "EAP_SUCCESS"
  | .eapFailure => "EAP_FAILURE"
  | .pending => "PENDING"

/-- Parses a wire string into `AuthStatus`. -/
def AuthStatus.ofString? : String → Option AuthStatus
  | "EAP_SUCCESS" => some .eapSuccess
  | "EAP_FAILURE" => some .eapFailure
  | "PENDING" => some .pending
  | _ => none

theorem AuthStatus.ofString?_toString (e : AuthStatus) :
    AuthStatus.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.33 (Table 5.4.3.33-1): `LineType`. -/
inductive LineType where
  | dsl
  | pon
  deriving DecidableEq, Repr

/-- Wire string representation of `LineType`. -/
def LineType.toString : LineType → String
  | .dsl => "DSL"
  | .pon => "PON"

/-- Parses a wire string into `LineType`. -/
def LineType.ofString? : String → Option LineType
  | "DSL" => some .dsl
  | "PON" => some .pon
  | _ => none

theorem LineType.ofString?_toString (e : LineType) :
    LineType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.34: `LineTypeRm` — nullable `LineType`. -/
abbrev LineTypeRm := Option LineType

/-- Clause 5.4.3.37 (Table 5.4.3.37-1): `NotificationFlag`. -/
inductive NotificationFlag where
  | activate
  | deactivate
  | retrieval
  deriving DecidableEq, Repr

/-- Wire string representation of `NotificationFlag`. -/
def NotificationFlag.toString : NotificationFlag → String
  | .activate => "ACTIVATE"
  | .deactivate => "DEACTIVATE"
  | .retrieval => "RETRIEVAL"

/-- Parses a wire string into `NotificationFlag`. -/
def NotificationFlag.ofString? : String → Option NotificationFlag
  | "ACTIVATE" => some .activate
  | "DEACTIVATE" => some .deactivate
  | "RETRIEVAL" => some .retrieval
  | _ => none

theorem NotificationFlag.ofString?_toString (e : NotificationFlag) :
    NotificationFlag.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Minimal subscription muting/buffer state used to model `NotificationFlag`,
`BufferedNotificationsAction`, and `SubscriptionAction`. -/
structure SubscriptionMuteState (α : Type) where
  active : Bool := true
  muted : Bool := false
  buffered : List α := []
  deriving DecidableEq, Repr

/-- Records an arriving event under `SubscriptionMuteState`: delivers it
immediately when unmuted, or buffers it while muting is active. -/
@[req "REQ-29571-5.4.3.37-001"]
def SubscriptionMuteState.onEvent {α : Type} (st : SubscriptionMuteState α) (ev : α) :
    SubscriptionMuteState α × List α :=
  if !st.active then (st, [])
  else if st.muted then ({ st with buffered := st.buffered ++ [ev] }, [])
  else (st, [ev])

/-- Applies a `NotificationFlag` transition: `RETRIEVAL` emits all buffered
events and re-activates muting. -/
@[req "REQ-29571-5.4.3.37-002" "REQ-29571-A.2-111"]
def NotificationFlag.apply {α : Type} (flag : NotificationFlag)
    (st : SubscriptionMuteState α) : SubscriptionMuteState α × List α :=
  match flag with
  | .activate => ({ st with muted := false, buffered := [] }, st.buffered)
  | .deactivate => ({ st with muted := true }, [])
  | .retrieval => ({ st with muted := true, buffered := [] }, st.buffered)

/-- Clause 5.4.3.38 (Table 5.4.3.38-1): `TransportProtocol`. -/
inductive TransportProtocol where
  | udp
  | tcp
  deriving DecidableEq, Repr

/-- Wire string representation of `TransportProtocol`. -/
def TransportProtocol.toString : TransportProtocol → String
  | .udp => "UDP"
  | .tcp => "TCP"

/-- Parses a wire string into `TransportProtocol`. -/
def TransportProtocol.ofString? : String → Option TransportProtocol
  | "UDP" => some .udp
  | "TCP" => some .tcp
  | _ => none

theorem TransportProtocol.ofString?_toString (e : TransportProtocol) :
    TransportProtocol.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.39 (Table 5.4.3.39-1): `SatelliteBackhaulCategory`. -/
inductive SatelliteBackhaulCategory where
  | geo
  | meo
  | leo
  | otherSat
  | dynamicGeo
  | dynamicMeo
  | dynamicLeo
  | dynamicOtherSat
  | nonSatellite
  deriving DecidableEq, Repr

/-- Wire string representation of `SatelliteBackhaulCategory`. -/
def SatelliteBackhaulCategory.toString : SatelliteBackhaulCategory → String
  | .geo => "GEO"
  | .meo => "MEO"
  | .leo => "LEO"
  | .otherSat => "OTHER_SAT"
  | .dynamicGeo => "DYNAMIC_GEO"
  | .dynamicMeo => "DYNAMIC_MEO"
  | .dynamicLeo => "DYNAMIC_LEO"
  | .dynamicOtherSat => "DYNAMIC_OTHER_SAT"
  | .nonSatellite => "NON_SATELLITE"

/-- Parses a wire string into `SatelliteBackhaulCategory`. -/
def SatelliteBackhaulCategory.ofString? : String → Option SatelliteBackhaulCategory
  | "GEO" => some .geo
  | "MEO" => some .meo
  | "LEO" => some .leo
  | "OTHER_SAT" => some .otherSat
  | "DYNAMIC_GEO" => some .dynamicGeo
  | "DYNAMIC_MEO" => some .dynamicMeo
  | "DYNAMIC_LEO" => some .dynamicLeo
  | "DYNAMIC_OTHER_SAT" => some .dynamicOtherSat
  | "NON_SATELLITE" => some .nonSatellite
  | _ => none

theorem SatelliteBackhaulCategory.ofString?_toString (e : SatelliteBackhaulCategory) :
    SatelliteBackhaulCategory.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.40: `SatelliteBackhaulCategoryRm`. -/
abbrev SatelliteBackhaulCategoryRm := Option SatelliteBackhaulCategory

/-- Clause 5.4.3.41 (Table 5.4.3.41-1): `BufferedNotificationsAction`. -/
inductive BufferedNotificationsAction where
  | sendAll
  | discardAll
  | dropOld
  deriving DecidableEq, Repr

/-- Wire string representation of `BufferedNotificationsAction`. -/
def BufferedNotificationsAction.toString : BufferedNotificationsAction → String
  | .sendAll => "SEND_ALL"
  | .discardAll => "DISCARD_ALL"
  | .dropOld => "DROP_OLD"

/-- Parses a wire string into `BufferedNotificationsAction`. -/
def BufferedNotificationsAction.ofString? : String → Option BufferedNotificationsAction
  | "SEND_ALL" => some .sendAll
  | "DISCARD_ALL" => some .discardAll
  | "DROP_OLD" => some .dropOld
  | _ => none

theorem BufferedNotificationsAction.ofString?_toString (e : BufferedNotificationsAction) :
    BufferedNotificationsAction.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Applies a `BufferedNotificationsAction` when buffering a new report
(optional) up to `capacity`: returns `(newBuffer, sentReports)`. -/
@[req "REQ-29571-5.4.3.41-001" "REQ-29571-5.4.3.41-002" "REQ-29571-5.4.3.41-003"]
def BufferedNotificationsAction.apply {α : Type} (action : BufferedNotificationsAction)
    (buffered : List α) (incoming : Option α) (capacity : Nat) : List α × List α :=
  let combined :=
    match incoming with
    | none => buffered
    | some ev => buffered ++ [ev]
  match action with
  | .sendAll => ([], combined)
  | .discardAll => ([], [])
  | .dropOld =>
    let excess := combined.length - capacity
    (combined.drop excess, [])

/-- Clause 5.4.3.42 (Table 5.4.3.42-1): `SubscriptionAction`. -/
inductive SubscriptionAction where
  | close
  | continueWithMuting
  | continueWithoutMuting
  deriving DecidableEq, Repr

/-- Wire string representation of `SubscriptionAction`. -/
def SubscriptionAction.toString : SubscriptionAction → String
  | .close => "CLOSE"
  | .continueWithMuting => "CONTINUE_WITH_MUTING"
  | .continueWithoutMuting => "CONTINUE_WITHOUT_MUTING"

/-- Parses a wire string into `SubscriptionAction`. -/
def SubscriptionAction.ofString? : String → Option SubscriptionAction
  | "CLOSE" => some .close
  | "CONTINUE_WITH_MUTING" => some .continueWithMuting
  | "CONTINUE_WITHOUT_MUTING" => some .continueWithoutMuting
  | _ => none

theorem SubscriptionAction.ofString?_toString (e : SubscriptionAction) :
    SubscriptionAction.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Applies a `SubscriptionAction` at the NF service producer: nothing changes unless an
exception occurs there; `CLOSE` terminates the subscription when the exception occurs while the
notification is muted. -/
@[req "REQ-29571-5.4.3.42-001" "REQ-29571-5.4.3.42-002" "REQ-29571-5.4.3.42-003"]
def SubscriptionAction.applyOnException {α : Type} (action : SubscriptionAction)
    (exceptionOccurred : Bool) (st : SubscriptionMuteState α) : SubscriptionMuteState α :=
  if !exceptionOccurred then st
  else match action with
    | .close =>
      if st.muted then { st with active := false, muted := false, buffered := [] } else st
    | .continueWithMuting => { st with active := true, muted := true }
    | .continueWithoutMuting => { st with active := true, muted := false }

/-- Clause 5.4.3.43 (Table 5.4.3.43-1): `SnssaiStatus`. -/
inductive SnssaiStatus where
  | available
  | unavailable
  deriving DecidableEq, Repr

/-- Wire string representation of `SnssaiStatus`. -/
def SnssaiStatus.toString : SnssaiStatus → String
  | .available => "AVAILABLE"
  | .unavailable => "UNAVAILABLE"

/-- Parses a wire string into `SnssaiStatus`. -/
def SnssaiStatus.ofString? : String → Option SnssaiStatus
  | "AVAILABLE" => some .available
  | "UNAVAILABLE" => some .unavailable
  | _ => none

theorem SnssaiStatus.ofString?_toString (e : SnssaiStatus) :
    SnssaiStatus.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.44 (Table 5.4.3.44-1): `TerminationIndication`. -/
inductive TerminationIndication where
  | newUesTermination
  | allUesTermination
  deriving DecidableEq, Repr

/-- Wire string representation of `TerminationIndication`. -/
def TerminationIndication.toString : TerminationIndication → String
  | .newUesTermination => "NEW_UES_TERMINATION"
  | .allUesTermination => "ALL_UES_TERMINATION"

/-- Parses a wire string into `TerminationIndication`. -/
def TerminationIndication.ofString? : String → Option TerminationIndication
  | "NEW_UES_TERMINATION" => some .newUesTermination
  | "ALL_UES_TERMINATION" => some .allUesTermination
  | _ => none

theorem TerminationIndication.ofString?_toString (e : TerminationIndication) :
    TerminationIndication.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Whether `TerminationIndication` terminates Network Slice Replacement for all
UEs and requires PDU sessions to move back from the alternative S-NSSAI. -/
def TerminationIndication.movesAllSessionsBack : TerminationIndication → Bool
  | .newUesTermination => false
  | .allUesTermination => true

/-- Clause 5.4.3.45 (Table 5.4.3.45-1): `DelayMeasurementProtocol`. -/
inductive DelayMeasurementProtocol where
  | twamp
  | owamp
  | stamp
  | other
  deriving DecidableEq, Repr

/-- Wire string representation of `DelayMeasurementProtocol`. -/
def DelayMeasurementProtocol.toString : DelayMeasurementProtocol → String
  | .twamp => "TWAMP"
  | .owamp => "OWAMP"
  | .stamp => "STAMP"
  | .other => "OTHER"

/-- Parses a wire string into `DelayMeasurementProtocol`. -/
def DelayMeasurementProtocol.ofString? : String → Option DelayMeasurementProtocol
  | "TWAMP" => some .twamp
  | "OWAMP" => some .owamp
  | "STAMP" => some .stamp
  | "OTHER" => some .other
  | _ => none

theorem DelayMeasurementProtocol.ofString?_toString (e : DelayMeasurementProtocol) :
    DelayMeasurementProtocol.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.4.3.46 (Table 5.4.3.46-1): `CagProvisionOperation`. -/
inductive CagProvisionOperation where
  | add
  | replace
  | remove
  deriving DecidableEq, Repr

/-- Wire string representation of `CagProvisionOperation`. -/
def CagProvisionOperation.toString : CagProvisionOperation → String
  | .add => "ADD"
  | .replace => "REPLACE"
  | .remove => "REMOVE"

/-- Parses a wire string into `CagProvisionOperation`. -/
def CagProvisionOperation.ofString? : String → Option CagProvisionOperation
  | "ADD" => some .add
  | "REPLACE" => some .replace
  | "REMOVE" => some .remove
  | _ => none

theorem CagProvisionOperation.ofString?_toString (e : CagProvisionOperation) :
    CagProvisionOperation.ofString? e.toString = some e := by
  cases e <;> rfl

/-! ## Clause 5.4.4: Structured Data Types -/

/-- Validity predicate for `Snssai.sd` (3-octet MSB-first hex string,
`^[A-Fa-f0-9]{6}$`). -/
@[req "REQ-29571-5.4.4.2-001"]
def isValidSliceDifferentiator (s : String) : Bool :=
  isHexDigitsLen 6 s

/-- Clause 5.4.4.2 (Table 5.4.4.2-1): `Snssai`. -/
structure Snssai where
  sst : Int
  sd : Option String := none
  deriving DecidableEq, Repr

/-- Validity predicate for `Snssai`: `sst` in `0..255` and optional 6-hex-digit
`sd`. -/
@[req "REQ-29571-5.4.4.2-001"]
def Snssai.valid (s : Snssai) : Bool :=
  0 ≤ s.sst && s.sst ≤ 255 &&
  match s.sd with
  | none => true
  | some d => isValidSliceDifferentiator d

/-- `sd` is absent when no SD value is associated with the SST. -/
@[req "REQ-29571-5.4.4.2-003"]
def Snssai.sdPresenceValid (s : Snssai) (hasSd : Bool) : Bool :=
  hasSd || s.sd.isNone

/-- Converts `Snssai` to its canonical map-key string representation. -/
def Snssai.toKeyString (s : Snssai) : String :=
  match s.sd with
  | none => toString s.sst
  | some d => toString s.sst ++ "-" ++ d

/-- Parses a `Snssai` key string matching
`^([0-9]|[1-9][0-9]|1[0-9][0-9]|2([0-4][0-9]|5[0-5]))(-[A-Fa-f0-9]{6})?$`. -/
@[req "REQ-29571-5.4.4.2-004"]
def Snssai.ofKeyString? (str : String) : Option Snssai :=
  match splitOnChar '-' str.toList with
  | [sstCs] =>
    match parseCanonicalNatInRange? 0 255 sstCs with
    | some n => some { sst := n, sd := none }
    | none => none
  | [sstCs, sdCs] =>
    let sdStr := String.ofList sdCs
    match parseCanonicalNatInRange? 0 255 sstCs with
    | some n =>
      if isValidSliceDifferentiator sdStr then some { sst := n, sd := some sdStr }
      else none
    | none => none
  | _ => none

/-- Validates the string key form of `Snssai`. -/
@[req "REQ-29571-5.4.4.2-004"]
def isValidSnssaiKeyString (str : String) : Bool :=
  (Snssai.ofKeyString? str).isSome

/-- Clause 5.4.4.3 (Table 5.4.4.3-1): `PlmnId`. -/
structure PlmnId where
  mcc : Mcc
  mnc : Mnc
  deriving DecidableEq, Repr

/-- Validity predicate for `PlmnId`. -/
def PlmnId.valid (p : PlmnId) : Bool :=
  isValidMcc p.mcc && isValidMnc p.mnc

/-- Converts `PlmnId` to its string form `"<mcc>-<mnc>"`. -/
def PlmnId.toKeyString (p : PlmnId) : String :=
  p.mcc ++ "-" ++ p.mnc

/-- Parses a `PlmnId` string matching `^[0-9]{3}-[0-9]{2,3}$`. -/
@[req "REQ-29571-5.4.4.3-001"]
def PlmnId.ofKeyString? (str : String) : Option PlmnId :=
  match splitOnChar '-' str.toList with
  | [mccCs, mncCs] =>
    let mcc := String.ofList mccCs
    let mnc := String.ofList mncCs
    if isValidMcc mcc && isValidMnc mnc then some { mcc, mnc } else none
  | _ => none

/-- Validates the string key form of `PlmnId`. -/
@[req "REQ-29571-5.4.4.3-001"]
def isValidPlmnIdKeyString (str : String) : Bool :=
  (PlmnId.ofKeyString? str).isSome

/-- Clause 5.4.4.33 (Table 5.4.4.33-1): `PlmnIdNid`. -/
structure PlmnIdNid where
  mcc : Mcc
  mnc : Mnc
  nid : Option Nid := none
  deriving DecidableEq, Repr

/-- Validity predicate for `PlmnIdNid`. -/
def PlmnIdNid.valid (p : PlmnIdNid) : Bool :=
  isValidMcc p.mcc && isValidMnc p.mnc && isValidNidRm p.nid

/-- Checks conditional presence of `nid` in `PlmnIdNid`: present iff identifying
an SNPN. -/
@[req "REQ-29571-5.4.4.33-001"]
def PlmnIdNid.validForNetwork (p : PlmnIdNid) (isSnpn : Bool) : Bool :=
  p.valid && p.nid.isSome == isSnpn

/-- Converts `PlmnIdNid` to its string form `"<mcc>-<mnc>-<nid>"` (when `nid`
is present). -/
def PlmnIdNid.toKeyString? (p : PlmnIdNid) : Option String :=
  p.nid.map fun n => p.mcc ++ "-" ++ p.mnc ++ "-" ++ n

/-- Parses a `PlmnIdNid` key string matching `^[0-9]{3}-[0-9]{2,3}-[A-Fa-f0-9]{11}$`. -/
@[req "REQ-29571-5.4.4.33-002"]
def PlmnIdNid.ofKeyString? (str : String) : Option PlmnIdNid :=
  match splitOnChar '-' str.toList with
  | [mccCs, mncCs, nidCs] =>
    let mcc := String.ofList mccCs
    let mnc := String.ofList mncCs
    let nid := String.ofList nidCs
    if isValidMcc mcc && isValidMnc mnc && isValidNid nid then
      some { mcc, mnc, nid := some nid }
    else none
  | _ => none

/-- Validates the string key form of `PlmnIdNid`. -/
@[req "REQ-29571-5.4.4.33-002"]
def isValidPlmnIdNidKeyString (str : String) : Bool :=
  (PlmnIdNid.ofKeyString? str).isSome

/-- Clause 5.4.4.4 (Table 5.4.4.4-1): `Tai`. -/
structure Tai where
  plmnId : PlmnId
  tac : Tac
  nid : Option Nid := none
  deriving DecidableEq, Repr

/-- Validity predicate for `Tai`. -/
def Tai.valid (t : Tai) : Bool :=
  t.plmnId.valid && isValidTac t.tac && isValidNidRm t.nid

/-- Checks `Tai` validity with SNPN condition (`nid` present in case of SNPN). -/
@[req "REQ-29571-5.4.4.4-001"]
def Tai.validForNetwork (t : Tai) (isSnpn : Bool) : Bool :=
  t.valid && (if isSnpn then t.nid.isSome else true)

/-- Helper structure for clause 5.4.4.5 `Ecgi` (referenced by `EutraLocation`
and `PresenceInfo`). -/
structure Ecgi where
  plmnId : PlmnId
  eutraCellId : EutraCellId
  nid : Option Nid := none
  deriving DecidableEq, Repr

/-- Validity predicate for `Ecgi`. -/
def Ecgi.valid (e : Ecgi) : Bool :=
  e.plmnId.valid && isValidEutraCellId e.eutraCellId && isValidNidRm e.nid

/-- Clause 5.4.4.6 (Table 5.4.4.6-1): `Ncgi`. -/
structure Ncgi where
  plmnId : PlmnId
  nrCellId : NrCellId
  nid : Option Nid := none
  deriving DecidableEq, Repr

/-- Validity predicate for `Ncgi`. -/
def Ncgi.valid (n : Ncgi) : Bool :=
  n.plmnId.valid && isValidNrCellId n.nrCellId && isValidNidRm n.nid

/-- Checks `Ncgi` validity with SNPN condition (`nid` present in case of SNPN). -/
@[req "REQ-29571-5.4.4.6-001"]
def Ncgi.validForNetwork (n : Ncgi) (isSnpn : Bool) : Bool :=
  n.valid && (if isSnpn then n.nid.isSome else true)

/-- Clause 5.4.4.29 (Table 5.4.4.29-1): `GNbId`. -/
structure GNbId where
  bitLength : Int
  gNBValue : String
  deriving DecidableEq, Repr

/-- Validity predicate for `GNbId`: `bitLength` in `22..32`, `gNBValue`
matches `^[A-Fa-f0-9]{6,8}$` with exact nibble-padded length
`ceil(bitLength / 4)` and value fitting in `bitLength` bits. -/
@[req "REQ-29571-5.4.4.29-001" "REQ-29571-5.4.4.29-002"
      "REQ-29571-5.4.4.29-003" "REQ-29571-5.4.4.29-004"]
def GNbId.valid (g : GNbId) : Bool :=
  22 ≤ g.bitLength && g.bitLength ≤ 32 &&
  isHexDigitsRange 6 8 g.gNBValue &&
  let bl := g.bitLength.toNat
  let expectedNibbles := (bl + 3) / 4
  g.gNBValue.length == expectedNibbles &&
  match decodeHex? g.gNBValue with
  | some v => v < 2 ^ bl
  | none => false

/-- Encodes a gNB ID of width `bitLength` (22..32 bits) into a `GNbId` with
leading `'0'` nibble padding. -/
@[req "REQ-29571-5.4.4.29-001" "REQ-29571-5.4.4.29-002"
      "REQ-29571-5.4.4.29-003" "REQ-29571-5.4.4.29-004"]
def GNbId.encode? (bitLength : Nat) (val : Nat) : Option GNbId :=
  if 22 ≤ bitLength && bitLength ≤ 32 && val < 2 ^ bitLength then
    let nibbles := (bitLength + 3) / 4
    some { bitLength := bitLength, gNBValue := encodeHexFixed nibbles val }
  else none

/-- Discriminator for the type of AN/RAN node represented by a `GlobalRanNodeId`. -/
inductive RanNodeKind where
  | n3iwf
  | gnb
  | ngenb
  | wagf
  | tngf
  | enb
  deriving DecidableEq, Repr

/-- Clause 5.4.4.28 (Table 5.4.4.28-1): `GlobalRanNodeId`. -/
structure GlobalRanNodeId where
  plmnId : PlmnId
  n3IwfId : Option N3IwfId := none
  gNbId : Option GNbId := none
  ngeNbId : Option NgeNbId := none
  wagfId : Option WAgfId := none
  tngfId : Option TngfId := none
  nid : Option Nid := none
  eNbId : Option ENbId := none
  deriving DecidableEq, Repr

/-- Counts how many of the six mutually exclusive node ID fields are present. -/
def GlobalRanNodeId.nodeIdCount (g : GlobalRanNodeId) : Nat :=
  (if g.n3IwfId.isSome then 1 else 0) +
  (if g.gNbId.isSome then 1 else 0) +
  (if g.ngeNbId.isSome then 1 else 0) +
  (if g.wagfId.isSome then 1 else 0) +
  (if g.tngfId.isSome then 1 else 0) +
  (if g.eNbId.isSome then 1 else 0)

/-- Validates the optional `n3IwfId` identifier format. -/
def GlobalRanNodeId.n3IwfIdFormatValid (g : GlobalRanNodeId) : Bool :=
  match g.n3IwfId with | none => true | some x => isValidN3IwfId x

/-- Validates the optional `gNbId` identifier format. -/
def GlobalRanNodeId.gNbIdFormatValid (g : GlobalRanNodeId) : Bool :=
  match g.gNbId with | none => true | some x => x.valid

/-- Validates the optional `ngeNbId` identifier format. -/
def GlobalRanNodeId.ngeNbIdFormatValid (g : GlobalRanNodeId) : Bool :=
  match g.ngeNbId with | none => true | some x => isValidNgeNbId x

/-- Validates the optional `wagfId` identifier format. -/
def GlobalRanNodeId.wagfIdFormatValid (g : GlobalRanNodeId) : Bool :=
  match g.wagfId with | none => true | some x => isValidWAgfId x

/-- Validates the optional `tngfId` identifier format. -/
def GlobalRanNodeId.tngfIdFormatValid (g : GlobalRanNodeId) : Bool :=
  match g.tngfId with | none => true | some x => isValidTngfId x

/-- Validates the optional `eNbId` identifier format. -/
def GlobalRanNodeId.eNbIdFormatValid (g : GlobalRanNodeId) : Bool :=
  match g.eNbId with | none => true | some x => isValidENbId x

/-- Structural validity predicate for `GlobalRanNodeId`: valid `plmnId`,
optional `nid`, exactly one of the six node identifiers present, and valid
format for the present identifier. -/
def GlobalRanNodeId.valid (g : GlobalRanNodeId) : Bool :=
  g.plmnId.valid &&
  isValidNidRm g.nid &&
  g.nodeIdCount == 1 &&
  g.n3IwfIdFormatValid &&
  g.gNbIdFormatValid &&
  g.ngeNbIdFormatValid &&
  g.wagfIdFormatValid &&
  g.tngfIdFormatValid &&
  g.eNbIdFormatValid

/-- Checks that `nid` is present for an SNPN. -/
@[req "REQ-29571-5.4.4.28-011"]
def GlobalRanNodeId.nidRequiredForSnpn (g : GlobalRanNodeId) (isSnpn : Bool) : Bool :=
  if isSnpn then g.nid.isSome else true

/-- Checks required `n3IwfId` presence when `kind = .n3iwf`. -/
@[req "REQ-29571-5.4.4.28-001"]
def GlobalRanNodeId.n3IwfPresenceFor (g : GlobalRanNodeId) (kind : RanNodeKind) : Bool :=
  if kind == .n3iwf then g.n3IwfId.isSome else true

/-- Checks required `gNbId` presence when `kind = .gnb`. -/
@[req "REQ-29571-5.4.4.28-003"]
def GlobalRanNodeId.gNbPresenceFor (g : GlobalRanNodeId) (kind : RanNodeKind) : Bool :=
  if kind == .gnb then g.gNbId.isSome else true

/-- Checks required `ngeNbId` presence when `kind = .ngenb`. -/
@[req "REQ-29571-5.4.4.28-005"]
def GlobalRanNodeId.ngeNbPresenceFor (g : GlobalRanNodeId) (kind : RanNodeKind) : Bool :=
  if kind == .ngenb then g.ngeNbId.isSome else true

/-- Checks required `wagfId` presence when `kind = .wagf`. -/
@[req "REQ-29571-5.4.4.28-007"]
def GlobalRanNodeId.wagfPresenceFor (g : GlobalRanNodeId) (kind : RanNodeKind) : Bool :=
  if kind == .wagf then g.wagfId.isSome else true

/-- Checks required `tngfId` presence when `kind = .tngf`. -/
@[req "REQ-29571-5.4.4.28-009"]
def GlobalRanNodeId.tngfPresenceFor (g : GlobalRanNodeId) (kind : RanNodeKind) : Bool :=
  if kind == .tngf then g.tngfId.isSome else true

/-- Checks required `eNbId` presence when `kind = .enb`. -/
@[req "REQ-29571-5.4.4.28-012"]
def GlobalRanNodeId.eNbPresenceFor (g : GlobalRanNodeId) (kind : RanNodeKind) : Bool :=
  if kind == .enb then g.eNbId.isSome else true

/-- Contextual validity predicate for `GlobalRanNodeId`, checking the required
identifier for `kind` and `nid` presence in case of SNPN. -/
def GlobalRanNodeId.validFor (g : GlobalRanNodeId) (kind : RanNodeKind) (isSnpn : Bool) : Bool :=
  g.valid &&
  g.nidRequiredForSnpn isSnpn &&
  g.n3IwfPresenceFor kind &&
  g.gNbPresenceFor kind &&
  g.ngeNbPresenceFor kind &&
  g.wagfPresenceFor kind &&
  g.tngfPresenceFor kind &&
  g.eNbPresenceFor kind

/-- An SNPN `GlobalRanNodeId` is valid only when `nid` is present. -/
theorem GlobalRanNodeId.validFor_snpn_requires_nid (g : GlobalRanNodeId) (kind : RanNodeKind)
    (h : g.validFor kind true = true) : g.nid.isSome = true := by
  simp only [GlobalRanNodeId.validFor, GlobalRanNodeId.nidRequiredForSnpn,
    Bool.and_eq_true, ↓reduceIte] at h
  exact h.1.1.1.1.1.1.2

/-- Helper structure for clause 5.4.4.62 `TnapId` (referenced by `N3gaLocation`). -/
structure TnapId where
  ssId : Option String := none
  bssId : Option String := none
  civicAddress : Option Bytes := none
  deriving DecidableEq, Repr

/-- Validity predicate for `TnapId`. -/
def TnapId.valid (t : TnapId) : Bool :=
  isValidBytesRm t.civicAddress

/-- Helper structure for clause 5.4.4.64 `TwapId` (referenced by `N3gaLocation`). -/
structure TwapId where
  ssId : String
  bssId : Option String := none
  civicAddress : Option Bytes := none
  deriving DecidableEq, Repr

/-- Validity predicate for `TwapId`. -/
def TwapId.valid (t : TwapId) : Bool :=
  !t.ssId.isEmpty && isValidBytesRm t.civicAddress

/-- Helper structure for clause 5.4.4.36 `HfcNodeId` (referenced by `N3gaLocation`). -/
structure HfcNodeId where
  hfcNId : HfcNId
  deriving DecidableEq, Repr

/-- Validity predicate for `HfcNodeId`. -/
def HfcNodeId.valid (h : HfcNodeId) : Bool :=
  isValidHfcNId h.hfcNId

/-- Helper structure for clause 5.4.4.94 `NtnTaiInfo` (referenced by `NrLocation`). -/
structure NtnTaiInfo where
  plmnId : PlmnIdNid
  tacList : List Tac
  derivedTac : Option Tac := none
  deriving DecidableEq, Repr

/-- Validity predicate for `NtnTaiInfo` (`tacList` cardinality `1..N`). -/
def NtnTaiInfo.valid (n : NtnTaiInfo) : Bool :=
  n.plmnId.valid &&
  !n.tacList.isEmpty &&
  n.tacList.all isValidTac &&
  isValidTacRm n.derivedTac

/-- Helper structure for clause 5.3.4.1 `Guami` (referenced by `BackupAmfInfo`). -/
structure Guami where
  plmnId : PlmnIdNid
  amfId : String
  deriving DecidableEq, Repr

/-- Validity predicate for `Guami` (`amfId` is 6 hex digits per clause 5.3.2). -/
def Guami.valid (g : Guami) : Bool :=
  g.plmnId.valid && isHexDigitsLen 6 g.amfId

/-- Reserved TAC values used when the TAI is unavailable: `0000` and `FFFE` for 2 octets
(TS 23.003 clause 19.4.2.3), `000000` and `FFFFFE` for 3 octets (clause 28.6). -/
def isReservedUnavailableTac (tac : Tac) : Bool :=
  ["0000", "FFFE", "000000", "FFFFFE"].contains (tac.map Char.toUpper)

/-- Clause 5.4.4.8 (Table 5.4.4.8-1): `EutraLocation`. -/
structure EutraLocation where
  tai : Tai
  ignoreTai : Option Bool := none
  ecgi : Ecgi
  ignoreEcgi : Option Bool := none
  ageOfLocationInformation : Option Int := none
  ueLocationTimestamp : Option DateTime := none
  geographicalInformation : Option String := none
  geodeticInformation : Option String := none
  globalNgenbId : Option GlobalRanNodeId := none
  globalENbId : Option GlobalRanNodeId := none
  deriving DecidableEq, Repr

/-- Validity predicate for `EutraLocation` (note: at least one of
`globalNgenbId` or `globalENbId` must be present). -/
def EutraLocation.valid (e : EutraLocation) : Bool :=
  e.tai.valid &&
  e.ecgi.valid &&
  (match e.ueLocationTimestamp with | none => true | some ts => isValidDateTime ts) &&
  (match e.geographicalInformation with | none => true | some s => isUpperHexString s) &&
  (match e.geodeticInformation with | none => true | some s => isUpperHexString s) &&
  (match e.globalNgenbId with | none => true | some g => g.valid) &&
  (match e.globalENbId with | none => true | some g => g.valid) &&
  (e.globalNgenbId.isSome || e.globalENbId.isSome)

/-- Checks `tai` reserved value when TAI information is unavailable. -/
@[req "REQ-29571-5.4.4.8-001"]
def EutraLocation.validForTaiAvailability (e : EutraLocation) (taiAvailable : Bool) : Bool :=
  e.valid && (if !taiAvailable then isReservedUnavailableTac e.tai.tac else true)

/-- Effective `tai` after applying `ignoreTai` (default `false`: do not ignore). -/
@[req "REQ-29571-5.4.4.8-002" "REQ-29571-5.4.4.8-003"
      "REQ-29571-5.4.4.8-004" "REQ-29571-5.4.4.8-005"]
def EutraLocation.effectiveTai (e : EutraLocation) : Option Tai :=
  if e.ignoreTai.getD false then none else some e.tai

/-- Effective `ecgi` after applying `ignoreEcgi` (default `false`: do not ignore). -/
@[req "REQ-29571-5.4.4.8-006" "REQ-29571-5.4.4.8-007"
      "REQ-29571-5.4.4.8-008" "REQ-29571-5.4.4.8-009"]
def EutraLocation.effectiveEcgi (e : EutraLocation) : Option Ecgi :=
  if e.ignoreEcgi.getD false then none else some e.ecgi

/-- Clause 5.4.4.9 (Table 5.4.4.9-1): `NrLocation`. -/
structure NrLocation where
  tai : Tai
  ncgi : Ncgi
  ignoreNcgi : Option Bool := none
  ageOfLocationInformation : Option Int := none
  ueLocationTimestamp : Option DateTime := none
  geographicalInformation : Option String := none
  geodeticInformation : Option String := none
  globalGnbId : Option GlobalRanNodeId := none
  ntnTaiInfo : Option NtnTaiInfo := none
  deriving DecidableEq, Repr

/-- Validity predicate for `NrLocation`. -/
def NrLocation.valid (n : NrLocation) : Bool :=
  n.tai.valid &&
  n.ncgi.valid &&
  (match n.ueLocationTimestamp with | none => true | some ts => isValidDateTime ts) &&
  (match n.geographicalInformation with | none => true | some s => isUpperHexString s) &&
  (match n.geodeticInformation with | none => true | some s => isUpperHexString s) &&
  (match n.globalGnbId with | none => true | some g => g.valid) &&
  (match n.ntnTaiInfo with | none => true | some info => info.valid)

/-- Checks consistency of `tai.tac` with `ntnTaiInfo` received from satellite NG-RAN:
uses `derivedTac` when present, otherwise the first unrestricted TAC in `tacList`. -/
def NrLocation.taiConsistentWithNtn (n : NrLocation) : Bool :=
  match n.ntnTaiInfo with
  | none => true
  | some info =>
    match info.derivedTac with
    | some d => n.tai.tac == d
    | none => info.tacList.head? == some n.tai.tac

/-- Effective `ncgi` after applying `ignoreNcgi` (default `false`: do not ignore). -/
@[req "REQ-29571-5.4.4.9-002" "REQ-29571-5.4.4.9-003"
      "REQ-29571-5.4.4.9-004" "REQ-29571-5.4.4.9-005"]
def NrLocation.effectiveNcgi (n : NrLocation) : Option Ncgi :=
  if n.ignoreNcgi.getD false then none else some n.ncgi

/-- Effective `tai` after considering `ntnTaiInfo`: when `ntnTaiInfo` is present
and supported by the receiver, `tai` is ignored. -/
@[req "REQ-29571-5.4.4.9-006"]
def NrLocation.effectiveTai (n : NrLocation) (supportsNtnTaiInfo : Bool) : Option Tai :=
  if supportsNtnTaiInfo && n.ntnTaiInfo.isSome then none else some n.tai

/-- Interface category governing presence rules in `N3gaLocation`. -/
inductive N3gaInterface where
  | plmnInternal
  | n5
  | n7N40EpcInterworking
  deriving DecidableEq, Repr

/-- Access scenario governing conditional presence rules in `N3gaLocation`. -/
inductive N3gaAccessScenario where
  | untrustedN3ga
  | trustedN3ga
  | n5cw
  | epdgEpcInterworking
  | crg5gOrFnCrg
  | brg5gOrFnBrg
  | n5gcWireline
  | aun3BehindCrg
  | aun3BehindBrg
  deriving DecidableEq, Repr

/-- Context for evaluating `N3gaLocation` conditional presence rules. -/
structure N3gaLocationContext where
  iface : N3gaInterface
  scenario : N3gaAccessScenario
  natDetected : Bool := false
  ipInfoAvailable : Bool := true
  portInfoAvailable : Bool := true
  deriving DecidableEq, Repr

/-- Clause 5.4.4.10 (Table 5.4.4.10-1): `N3gaLocation`. -/
structure N3gaLocation where
  n3gppTai : Option Tai := none
  n3IwfId : Option N3IwfId := none
  ueIpv4Addr : Option Ipv4Addr := none
  ueIpv6Addr : Option Ipv6Addr := none
  portNumber : Option Uinteger := none
  protocol : Option TransportProtocol := none
  tnapId : Option TnapId := none
  twapId : Option TwapId := none
  hfcNodeId : Option HfcNodeId := none
  gli : Option Gli := none
  w5gbanLineType : Option LineType := none
  gci : Option Gci := none
  deriving DecidableEq, Repr

/-- Validates the optional `n3gppTai` field of `N3gaLocation`. -/
def N3gaLocation.n3gppTaiValid (l : N3gaLocation) : Bool :=
  match l.n3gppTai with | none => true | some t => t.valid

/-- Validates the optional `n3IwfId` field (non-empty MSB-first hex string). -/
@[req "REQ-29571-5.4.4.10-004"]
def N3gaLocation.n3IwfIdValid (l : N3gaLocation) : Bool :=
  match l.n3IwfId with | none => true | some x => isValidN3IwfId x

/-- Validates the optional `protocol` field (UDP or TCP). -/
def N3gaLocation.protocolValid (l : N3gaLocation) : Bool :=
  match l.protocol with
  | none => true
  | some p => p == .udp || p == .tcp

/-- Validates the optional `tnapId` field of `N3gaLocation`. -/
def N3gaLocation.tnapIdValid (l : N3gaLocation) : Bool :=
  match l.tnapId with | none => true | some t => t.valid

/-- Validates the optional `hfcNodeId` field of `N3gaLocation`. -/
def N3gaLocation.hfcNodeIdValid (l : N3gaLocation) : Bool :=
  match l.hfcNodeId with | none => true | some h => h.valid

/-- Validates the optional `gli` field of `N3gaLocation`. -/
def N3gaLocation.gliValid (l : N3gaLocation) : Bool :=
  match l.gli with | none => true | some g => isValidGli g

/-- Validates the optional `w5gbanLineType` field (DSL or PON). -/
def N3gaLocation.lineTypeValid (l : N3gaLocation) : Bool :=
  match l.w5gbanLineType with
  | none => true
  | some lt => lt == .dsl || lt == .pon

/-- Validates the optional `gci` field of `N3gaLocation`. -/
def N3gaLocation.gciValid (l : N3gaLocation) : Bool :=
  match l.gci with | none => true | some g => isValidGci g

/-- Structural validity predicate for `N3gaLocation` (validates formats of all
present fields). -/
def N3gaLocation.valid (l : N3gaLocation) : Bool :=
  l.n3gppTaiValid &&
  l.n3IwfIdValid &&
  isValidIpv4AddrRm l.ueIpv4Addr &&
  isValidIpv6AddrRm l.ueIpv6Addr &&
  (match l.portNumber with | none => true | some p => isValidUinteger p && p ≤ 65535) &&
  l.protocolValid &&
  l.tnapIdValid &&
  (match l.twapId with | none => true | some t => t.valid) &&
  l.hfcNodeIdValid &&
  l.gliValid &&
  l.lineTypeValid &&
  l.gciValid

/-- Presence/absence check for `n3gppTai` depending on interface. -/
@[req "REQ-29571-5.4.4.10-001"]
def N3gaLocation.n3gppTaiContextOk (ctx : N3gaLocationContext) (l : N3gaLocation) : Bool :=
  if ctx.iface == .plmnInternal then l.n3gppTai.isSome
  else if ctx.iface == .n5 || ctx.iface == .n7N40EpcInterworking then l.n3gppTai.isNone
  else true

/-- Presence/absence check for `n3IwfId` depending on interface and scenario. -/
@[req "REQ-29571-5.4.4.10-007"]
def N3gaLocation.n3IwfIdContextOk (ctx : N3gaLocationContext) (l : N3gaLocation) : Bool :=
  if ctx.iface == .plmnInternal && ctx.scenario == .untrustedN3ga then l.n3IwfId.isSome
  else if ctx.iface == .n5 || ctx.iface == .n7N40EpcInterworking then l.n3IwfId.isNone
  else true

/-- Requires `ueIpv4Addr` or `ueIpv6Addr` for trusted/untrusted N3GA when available. -/
@[req "REQ-29571-5.4.4.10-008" "REQ-29571-5.4.4.10-009"]
def N3gaLocation.ueIpContextOk (ctx : N3gaLocationContext) (l : N3gaLocation) : Bool :=
  if (ctx.scenario == .trustedN3ga || ctx.scenario == .untrustedN3ga) && ctx.ipInfoAvailable then
    l.ueIpv4Addr.isSome || l.ueIpv6Addr.isSome
  else true

/-- Requires `portNumber` when NAT is detected and port info is available. -/
@[req "REQ-29571-5.4.4.10-010"]
def N3gaLocation.portContextOk (ctx : N3gaLocationContext) (l : N3gaLocation) : Bool :=
  if (ctx.scenario == .trustedN3ga || ctx.scenario == .untrustedN3ga || ctx.scenario == .n5cw) &&
     ctx.natDetected && ctx.portInfoAvailable then
    l.portNumber.isSome
  else true

/-- Requires `twapId` for N5CW and ePDG/EPC interworking scenarios. -/
@[req "REQ-29571-5.4.4.10-014" "REQ-29571-5.4.4.10-015"]
def N3gaLocation.twapContextOk (ctx : N3gaLocationContext) (l : N3gaLocation) : Bool :=
  if ctx.scenario == .n5cw || ctx.scenario == .epdgEpcInterworking then
    l.twapId.isSome
  else true

/-- Requires `hfcNodeId` for 5G-CRG/FN-CRG and AUN3 behind CRG. -/
@[req "REQ-29571-5.4.4.10-017"]
def N3gaLocation.hfcContextOk (ctx : N3gaLocationContext) (l : N3gaLocation) : Bool :=
  if ctx.scenario == .crg5gOrFnCrg || ctx.scenario == .aun3BehindCrg then
    l.hfcNodeId.isSome
  else true

/-- Requires `gli` for 5G-BRG/FN-BRG and AUN3 behind BRG. -/
@[req "REQ-29571-5.4.4.10-019"]
def N3gaLocation.gliContextOk (ctx : N3gaLocationContext) (l : N3gaLocation) : Bool :=
  if ctx.scenario == .brg5gOrFnBrg || ctx.scenario == .aun3BehindBrg then
    l.gli.isSome
  else true

/-- Requires `gci` for N5GC wireline and AUN3 behind CRG. -/
@[req "REQ-29571-5.4.4.10-023"]
def N3gaLocation.gciContextOk (ctx : N3gaLocationContext) (l : N3gaLocation) : Bool :=
  if ctx.scenario == .n5gcWireline || ctx.scenario == .aun3BehindCrg then
    l.gci.isSome
  else true

/-- Contextual validity predicate for `N3gaLocation`, checking every conditional
presence and absence requirement of Table 5.4.4.10-1. -/
def N3gaLocation.validInContext (ctx : N3gaLocationContext) (l : N3gaLocation) : Bool :=
  l.valid &&
  l.n3gppTaiContextOk ctx &&
  l.n3IwfIdContextOk ctx &&
  l.ueIpContextOk ctx &&
  l.portContextOk ctx &&
  l.twapContextOk ctx &&
  l.hfcContextOk ctx &&
  l.gliContextOk ctx &&
  l.gciContextOk ctx

/-- Every `TransportProtocol` value is a valid `protocol`. -/
theorem N3gaLocation.protocolValid_always (l : N3gaLocation) : l.protocolValid = true := by
  unfold N3gaLocation.protocolValid
  cases l.protocol with
  | none => rfl
  | some p => cases p <;> rfl

/-- Every `LineType` value is a valid `w5gbanLineType`. -/
theorem N3gaLocation.lineTypeValid_always (l : N3gaLocation) : l.lineTypeValid = true := by
  unfold N3gaLocation.lineTypeValid
  cases l.w5gbanLineType with
  | none => rfl
  | some t => cases t <;> rfl

/-- `protocol` may be present when `portNumber` is: adding it keeps a valid location valid. -/
@[req "REQ-29571-5.4.4.10-011"]
theorem N3gaLocation.protocol_permitted (ctx : N3gaLocationContext) (l : N3gaLocation)
    (t : TransportProtocol) (_hPort : l.portNumber.isSome = true)
    (h : l.validInContext ctx = true) :
    ({ l with protocol := some t }).validInContext ctx = true := by
  refine Eq.trans ?_ h
  unfold N3gaLocation.validInContext N3gaLocation.valid
  rw [N3gaLocation.protocolValid_always, N3gaLocation.protocolValid_always]
  rfl

/-- `w5gbanLineType` may be present for a 5G-BRG/FN-BRG accessing through wireline access. -/
@[req "REQ-29571-5.4.4.10-020"]
theorem N3gaLocation.lineType_permitted (ctx : N3gaLocationContext) (l : N3gaLocation)
    (t : LineType) (_hBrg : ctx.scenario = .brg5gOrFnBrg) (h : l.validInContext ctx = true) :
    ({ l with w5gbanLineType := some t }).validInContext ctx = true := by
  refine Eq.trans ?_ h
  unfold N3gaLocation.validInContext N3gaLocation.valid
  rw [N3gaLocation.lineTypeValid_always, N3gaLocation.lineTypeValid_always]
  rfl

/-- Over the N5 interface, `n3gppTai` must be absent in a valid `N3gaLocation`. -/
theorem N3gaLocation.n3gppTaiContextOk_n5 (sc : N3gaAccessScenario) (l : N3gaLocation)
    (h : l.n3gppTaiContextOk { iface := .n5, scenario := sc } = true) :
    l.n3gppTai = none := by
  unfold N3gaLocation.n3gppTaiContextOk at h
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at h
  exact Option.isNone_iff_eq_none.mp h

/-- Clause 5.4.4.11 (Table 5.4.4.11-1): `UpSecurity`. -/
structure UpSecurity where
  upIntegr : UpIntegrity
  upConfid : UpConfidentiality
  deriving DecidableEq, Repr

/-- Checks whether the applied UP integrity and confidentiality protection states
satisfy an `UpSecurity` policy. -/
@[req "REQ-29571-5.4.4.11-001" "REQ-29571-5.4.4.11-002"]
def UpSecurity.allowsProtection (sec : UpSecurity) (integrEnabled confidEnabled : Bool) : Bool :=
  sec.upIntegr.allowsProtectionState integrEnabled &&
  sec.upConfid.allowsProtectionState confidEnabled

/-- NGAP cause group enumeration matching TS 38.413 clause 9.4.5 ASN.1 values. -/
inductive NgApCauseGroup where
  | radioNetwork
  | transport
  | nas
  | protocol
  | misc
  deriving DecidableEq, Repr

/-- ASN.1 integer value for `NgApCauseGroup` (`0..4`). -/
@[req "REQ-29571-5.4.4.12-001" "REQ-29571-5.4.4.12-002"]
def NgApCauseGroup.toNat : NgApCauseGroup → Nat
  | .radioNetwork => 0
  | .transport => 1
  | .nas => 2
  | .protocol => 3
  | .misc => 4

/-- Parses an ASN.1 integer group code (`0..4`) into `NgApCauseGroup`. -/
@[req "REQ-29571-5.4.4.12-001" "REQ-29571-5.4.4.12-002"]
def NgApCauseGroup.ofNat? : Nat → Option NgApCauseGroup
  | 0 => some .radioNetwork
  | 1 => some .transport
  | 2 => some .nas
  | 3 => some .protocol
  | 4 => some .misc
  | _ => none

theorem NgApCauseGroup.ofNat?_toNat (g : NgApCauseGroup) :
    NgApCauseGroup.ofNat? g.toNat = some g := by
  cases g <;> rfl

/-- Clause 5.4.4.12 (Table 5.4.4.12-1): `NgApCause`. -/
structure NgApCause where
  group : Uinteger
  value : Uinteger
  deriving DecidableEq, Repr

/-- Validity predicate for `NgApCause`: `group` in `0..4` (TS 38.413 ASN.1
cause group) and non-negative `value`. -/
@[req "REQ-29571-5.4.4.12-001" "REQ-29571-5.4.4.12-002"]
def NgApCause.valid (c : NgApCause) : Bool :=
  0 ≤ c.group && c.group ≤ 4 && isValidUinteger c.value

/-- Clause 5.4.4.13 (Table 5.4.4.13-1): `BackupAmfInfo`. -/
structure BackupAmfInfo where
  backupAmf : AmfName
  guamiList : Option (List Guami) := none
  deriving DecidableEq, Repr

/-- Validity predicate for `BackupAmfInfo`: valid `backupAmf` FQDN, and when
`guamiList` is present it is non-empty (`1..N`) with valid entries. -/
def BackupAmfInfo.valid (info : BackupAmfInfo) : Bool :=
  isValidAmfName info.backupAmf &&
  match info.guamiList with
  | none => true
  | some gs => !gs.isEmpty && gs.all Guami.valid

/-- The GUAMIs listed for a backup AMF are GUAMIs supported by the primary AMF. -/
@[req "REQ-29571-5.4.4.13-002"]
def BackupAmfInfo.guamisOfPrimary (info : BackupAmfInfo) (primaryGuamis : List Guami) : Bool :=
  info.guamiList.all (·.all primaryGuamis.contains)

/-- Returns `true` if `info` can serve `target`: when `guamiList` is absent it
serves all GUAMIs of the primary AMF. -/
def BackupAmfInfo.servesGuami (info : BackupAmfInfo) (target : Guami) : Bool :=
  match info.guamiList with
  | none => true
  | some gs => gs.contains target

/-- Clause 5.4.4.14 (Table 5.4.4.14-1): `RefToBinaryData`. -/
structure RefToBinaryData where
  contentId : String
  deriving DecidableEq, Repr

/-- Validity predicate for `RefToBinaryData`: non-empty `Content-ID` header value. -/
def RefToBinaryData.valid (r : RefToBinaryData) : Bool :=
  !r.contentId.isEmpty

/-- Clause 5.4.4.17 (Table 5.4.4.17-1): `Area`. -/
structure Area where
  tacs : Option (List Tac) := none
  areaCode : Option AreaCode := none
  deriving DecidableEq, Repr

/-- Validity predicate for `Area`: `tacs` is present iff `areaCode` is absent;
when `tacs` is present it is non-empty (`1..N`) with valid TAC values. -/
@[req "REQ-29571-5.4.4.17-001" "REQ-29571-5.4.4.17-002"]
def Area.valid (a : Area) : Bool :=
  match a.tacs, a.areaCode with
  | some ts, none => !ts.isEmpty && ts.all isValidTac
  | none, some _ => true
  | _, _ => false

/-- Clause 5.4.4.18 (Table 5.4.4.18-1): `ServiceAreaRestriction`. -/
structure ServiceAreaRestriction where
  restrictionType : Option RestrictionType := none
  areas : Option (List Area) := none
  maxNumOfTAs : Option Uinteger := none
  maxNumOfTAsForNotAllowedAreas : Option Uinteger := none
  deriving DecidableEq, Repr

/-- Validity predicate for `ServiceAreaRestriction`:
`restrictionType` is present iff `areas` is present;
`maxNumOfTAs` is absent when `restrictionType = NOT_ALLOWED_AREAS`;
`maxNumOfTAsForNotAllowedAreas` is absent when `restrictionType = ALLOWED_AREAS`. -/
@[req "REQ-29571-5.4.4.18-001" "REQ-29571-5.4.4.18-002" "REQ-29571-5.4.4.18-003"]
def ServiceAreaRestriction.valid (s : ServiceAreaRestriction) : Bool :=
  (s.restrictionType.isSome == s.areas.isSome) &&
  (match s.areas with | none => true | some as => as.all Area.valid) &&
  (match s.maxNumOfTAs with | none => true | some n => isValidUinteger n) &&
  (match s.maxNumOfTAsForNotAllowedAreas with | none => true | some n => isValidUinteger n) &&
  (if s.restrictionType == some .notAllowedAreas then s.maxNumOfTAs.isNone else true) &&
  (if s.restrictionType == some .allowedAreas then s.maxNumOfTAsForNotAllowedAreas.isNone else true)

/-- Parses a Presence Reporting Area (PRA) identifier string (`0..16777215`). -/
@[req "REQ-29571-5.4.4.27-002"]
def parsePraId? (s : String) : Option Nat :=
  parseCanonicalNatInRange? 0 16777215 s.toList

/-- Validity predicate for a PRA identifier string (`0..16777215`). -/
@[req "REQ-29571-5.4.4.27-002"]
def isValidPraId (s : String) : Bool :=
  (parsePraId? s).isSome

/-- Returns `true` if `s` is a valid UE-dedicated PRA ID (`0..8388607`). -/
def isUeDedicatedPraId (s : String) : Bool :=
  match parsePraId? s with
  | some n => n ≤ 8388607
  | none => false

/-- Returns `true` if `s` is a valid Core Network predefined PRA ID (`8388608..16777215`). -/
def isCnPredefinedPraId (s : String) : Bool :=
  match parsePraId? s with
  | some n => 8388608 ≤ n && n ≤ 16777215
  | none => false

/-- Area of Interest kind for `PresenceInfo` conditional presence checks. -/
inductive PresenceAreaInterest where
  | pra
  | cnPredefinedPraSet
  | trackingAreas
  | eutranCells
  | nrCells
  | ngRanNodes
  | enodeBs
  deriving DecidableEq, Repr

/-- Clause 5.4.4.27 (Table 5.4.4.27-1): `PresenceInfo`. -/
structure PresenceInfo where
  praId : Option String := none
  additionalPraId : Option String := none
  presenceState : Option PresenceState := none
  trackingAreaList : Option (List Tai) := none
  ecgiList : Option (List Ecgi) := none
  ncgiList : Option (List Ncgi) := none
  globalRanNodeIdList : Option (List GlobalRanNodeId) := none
  globaleNbIdList : Option (List GlobalRanNodeId) := none
  deriving DecidableEq, Repr

/-- Structural validity predicate for `PresenceInfo`. -/
@[req "REQ-29571-5.4.4.27-002" "REQ-29571-5.4.4.27-003"]
def PresenceInfo.valid (p : PresenceInfo) : Bool :=
  (match p.praId with | none => true | some id => isValidPraId id) &&
  (match p.additionalPraId with
    | none => true
    | some id => isValidPraId id && (p.praId.map isCnPredefinedPraId == some true)) &&
  (match p.trackingAreaList with | none => true | some xs => !xs.isEmpty && xs.all Tai.valid) &&
  (match p.ecgiList with | none => true | some xs => !xs.isEmpty && xs.all Ecgi.valid) &&
  (match p.ncgiList with | none => true | some xs => !xs.isEmpty && xs.all Ncgi.valid) &&
  (match p.globalRanNodeIdList with
    | none => true
    | some xs => !xs.isEmpty && xs.all GlobalRanNodeId.valid) &&
  (match p.globaleNbIdList with
    | none => true
    | some xs => !xs.isEmpty && xs.all GlobalRanNodeId.valid)

/-- Effective PRA identifier to which `presenceState` applies (Table 5.4.4.27-1 NOTE). -/
def PresenceInfo.targetPraId (p : PresenceInfo) : Option String :=
  match p.additionalPraId with
  | some id => some id
  | none => p.praId

/-- `praId` is present when the area of interest is a PRA or a set of CN predefined PRAs. -/
@[req "REQ-29571-5.4.4.27-001"]
def PresenceInfo.praInterestOk (p : PresenceInfo) (interest : PresenceAreaInterest) : Bool :=
  (interest != .pra && interest != .cnPredefinedPraSet) || p.praId.isSome

/-- A non-empty `trackingAreaList`, with valid TAIs outside 3GPP access, when the area of
interest is a list of tracking areas. -/
@[req "REQ-29571-5.4.4.27-005"]
def PresenceInfo.trackingAreasInterestOk (p : PresenceInfo) (interest : PresenceAreaInterest)
    (isNon3gpp : Bool) : Bool :=
  interest != .trackingAreas ||
    match p.trackingAreaList with
    | none => false
    | some ts => !ts.isEmpty && (!isNon3gpp || ts.all Tai.valid)

/-- `ecgiList` is present when the area of interest is a list of E-UTRAN cells. -/
@[req "REQ-29571-5.4.4.27-007"]
def PresenceInfo.ecgiInterestOk (p : PresenceInfo) (interest : PresenceAreaInterest) : Bool :=
  interest != .eutranCells || p.ecgiList.isSome

/-- `ncgiList` is present when the area of interest is a list of NR cells. -/
@[req "REQ-29571-5.4.4.27-008"]
def PresenceInfo.ncgiInterestOk (p : PresenceInfo) (interest : PresenceAreaInterest) : Bool :=
  interest != .nrCells || p.ncgiList.isSome

/-- `globalRanNodeIdList` is present when the area of interest is a list of NG-RAN nodes. -/
@[req "REQ-29571-5.4.4.27-009"]
def PresenceInfo.ngRanNodeInterestOk (p : PresenceInfo) (interest : PresenceAreaInterest) : Bool :=
  interest != .ngRanNodes || p.globalRanNodeIdList.isSome

/-- `globaleNbIdList` is present when the area of interest is a list of eNodeBs. -/
@[req "REQ-29571-5.4.4.27-010"]
def PresenceInfo.eNbInterestOk (p : PresenceInfo) (interest : PresenceAreaInterest) : Bool :=
  interest != .enodeBs || p.globaleNbIdList.isSome

/-- Contextual validity predicate for `PresenceInfo` for a given Area of Interest. -/
def PresenceInfo.validForInterest (p : PresenceInfo) (interest : PresenceAreaInterest)
    (isNon3gpp : Bool := false) : Bool :=
  p.valid && p.praInterestOk interest && p.trackingAreasInterestOk interest isNon3gpp &&
  p.ecgiInterestOk interest && p.ncgiInterestOk interest && p.ngRanNodeInterestOk interest &&
  p.eNbInterestOk interest &&
  match interest with
  | .pra => p.additionalPraId.isNone
  | .cnPredefinedPraSet => p.praId.map isCnPredefinedPraId == some true
  | _ => true

/-- When `additionalPraId` is present, `targetPraId` selects it over `praId`. -/
theorem PresenceInfo.targetPraId_additional (p : PresenceInfo) (id : String)
    (h : p.additionalPraId = some id) : p.targetPraId = some id := by
  simp [PresenceInfo.targetPraId, h]

/-- Clause 5.4.4.32 (Table 5.4.4.32-1): `AtsssCapability`. -/
structure AtsssCapability where
  atsssLL : Option Bool := none
  mptcp : Option Bool := none
  mpquic : Option Bool := none
  rttWithoutPmf : Option Bool := none
  mpquicIp : Option Bool := none
  mpquicE : Option Bool := none
  deriving DecidableEq, Repr

/-- Validity predicate for `AtsssCapability`: if `rttWithoutPmf` is present and
`true`, then `mptcp` shall also be present and `true`. -/
@[req "REQ-29571-5.4.4.32-001"]
def AtsssCapability.valid (c : AtsssCapability) : Bool :=
  if c.rttWithoutPmf == some true then c.mptcp == some true else true

/-- Availability context for `SmallDataRateStatus`. -/
structure SmallDataRateAvailability where
  remainPacketsUlAvail : Bool
  remainPacketsDlAvail : Bool
  validityTimeAvail : Bool
  remainExReportsUlAvail : Bool
  remainExReportsDlAvail : Bool
  deriving DecidableEq, Repr

/-- Clause 5.4.4.35 (Table 5.4.4.35-1): `SmallDataRateStatus`. -/
structure SmallDataRateStatus where
  remainPacketsUl : Option Int := none
  remainPacketsDl : Option Int := none
  validityTime : Option DateTime := none
  remainExReportsUl : Option Int := none
  remainExReportsDl : Option Int := none
  deriving DecidableEq, Repr

/-- Validates `remainPacketsUl` is non-negative when present. -/
def SmallDataRateStatus.remainPacketsUlValid (s : SmallDataRateStatus) : Bool :=
  match s.remainPacketsUl with | none => true | some n => 0 ≤ n

/-- Validates `remainPacketsDl` is non-negative when present. -/
def SmallDataRateStatus.remainPacketsDlValid (s : SmallDataRateStatus) : Bool :=
  match s.remainPacketsDl with | none => true | some n => 0 ≤ n

/-- Validates `validityTime` is a valid RFC 3339 date-time when present. -/
def SmallDataRateStatus.validityTimeValid (s : SmallDataRateStatus) : Bool :=
  match s.validityTime with | none => true | some ts => isValidDateTime ts

/-- Validates `remainExReportsUl` is non-negative when present. -/
def SmallDataRateStatus.remainExReportsUlValid (s : SmallDataRateStatus) : Bool :=
  match s.remainExReportsUl with | none => true | some n => 0 ≤ n

/-- Validates `remainExReportsDl` is non-negative when present. -/
def SmallDataRateStatus.remainExReportsDlValid (s : SmallDataRateStatus) : Bool :=
  match s.remainExReportsDl with | none => true | some n => 0 ≤ n

/-- Format/value validity predicate for `SmallDataRateStatus`. -/
def SmallDataRateStatus.valid (s : SmallDataRateStatus) : Bool :=
  s.remainPacketsUlValid &&
  s.remainPacketsDlValid &&
  s.validityTimeValid &&
  s.remainExReportsUlValid &&
  s.remainExReportsDlValid

/-- Requires `remainPacketsUl` when available. -/
@[req "REQ-29571-5.4.4.35-001"]
def SmallDataRateStatus.remainPacketsUlPresent (avail : SmallDataRateAvailability)
    (s : SmallDataRateStatus) : Bool :=
  !avail.remainPacketsUlAvail || s.remainPacketsUl.isSome

/-- Requires `remainPacketsDl` when available. -/
@[req "REQ-29571-5.4.4.35-003"]
def SmallDataRateStatus.remainPacketsDlPresent (avail : SmallDataRateAvailability)
    (s : SmallDataRateStatus) : Bool :=
  !avail.remainPacketsDlAvail || s.remainPacketsDl.isSome

/-- Requires `validityTime` when available. -/
@[req "REQ-29571-5.4.4.35-005"]
def SmallDataRateStatus.validityTimePresent (avail : SmallDataRateAvailability)
    (s : SmallDataRateStatus) : Bool :=
  !avail.validityTimeAvail || s.validityTime.isSome

/-- Requires `remainExReportsUl` when available. -/
@[req "REQ-29571-5.4.4.35-007"]
def SmallDataRateStatus.remainExReportsUlPresent (avail : SmallDataRateAvailability)
    (s : SmallDataRateStatus) : Bool :=
  !avail.remainExReportsUlAvail || s.remainExReportsUl.isSome

/-- Requires `remainExReportsDl` when available. -/
@[req "REQ-29571-5.4.4.35-009"]
def SmallDataRateStatus.remainExReportsDlPresent (avail : SmallDataRateAvailability)
    (s : SmallDataRateStatus) : Bool :=
  !avail.remainExReportsDlAvail || s.remainExReportsDl.isSome

/-- Conditional presence check for `SmallDataRateStatus`: each IE is included
when available. -/
def SmallDataRateStatus.validFor (avail : SmallDataRateAvailability)
    (s : SmallDataRateStatus) : Bool :=
  s.valid &&
  s.remainPacketsUlPresent avail &&
  s.remainPacketsDlPresent avail &&
  s.validityTimePresent avail &&
  s.remainExReportsUlPresent avail &&
  s.remainExReportsDlPresent avail

/-- When `remainPacketsUlAvail = true`, `SmallDataRateStatus.validFor` guarantees presence. -/
theorem SmallDataRateStatus.validFor_ul_present (avail : SmallDataRateAvailability)
    (s : SmallDataRateStatus) (hAvail : avail.remainPacketsUlAvail = true)
    (h : s.validFor avail = true) : s.remainPacketsUl.isSome = true := by
  simp only [SmallDataRateStatus.validFor, SmallDataRateStatus.remainPacketsUlPresent,
    Bool.and_eq_true, hAvail, Bool.not_true, Bool.false_or] at h
  exact h.1.1.1.1.2

/-- Availability context for `ApnRateStatus`. -/
structure ApnRateAvailability where
  remainPacketsUlAvail : Bool
  remainPacketsDlAvail : Bool
  validityTimeAvail : Bool
  remainExReportsUlAvail : Bool
  remainExReportsDlAvail : Bool
  deriving DecidableEq, Repr

/-- Clause 5.4.4.40 (Table 5.4.4.40-1): `ApnRateStatus`. -/
structure ApnRateStatus where
  remainPacketsUl : Option Int := none
  remainPacketsDl : Option Int := none
  validityTime : Option DateTime := none
  remainExReportsUl : Option Int := none
  remainExReportsDl : Option Int := none
  deriving DecidableEq, Repr

/-- Validates `remainPacketsUl` is non-negative when present. -/
def ApnRateStatus.remainPacketsUlValid (s : ApnRateStatus) : Bool :=
  match s.remainPacketsUl with | none => true | some n => 0 ≤ n

/-- Validates `remainPacketsDl` is non-negative when present. -/
def ApnRateStatus.remainPacketsDlValid (s : ApnRateStatus) : Bool :=
  match s.remainPacketsDl with | none => true | some n => 0 ≤ n

/-- Validates `validityTime` is a valid RFC 3339 date-time when present. -/
def ApnRateStatus.validityTimeValid (s : ApnRateStatus) : Bool :=
  match s.validityTime with | none => true | some ts => isValidDateTime ts

/-- Validates `remainExReportsUl` is non-negative when present. -/
def ApnRateStatus.remainExReportsUlValid (s : ApnRateStatus) : Bool :=
  match s.remainExReportsUl with | none => true | some n => 0 ≤ n

/-- Validates `remainExReportsDl` is non-negative when present. -/
def ApnRateStatus.remainExReportsDlValid (s : ApnRateStatus) : Bool :=
  match s.remainExReportsDl with | none => true | some n => 0 ≤ n

/-- Format/value validity predicate for `ApnRateStatus`. -/
def ApnRateStatus.valid (s : ApnRateStatus) : Bool :=
  s.remainPacketsUlValid &&
  s.remainPacketsDlValid &&
  s.validityTimeValid &&
  s.remainExReportsUlValid &&
  s.remainExReportsDlValid

/-- Requires `remainPacketsUl` when available. -/
@[req "REQ-29571-5.4.4.40-001"]
def ApnRateStatus.remainPacketsUlPresent (avail : ApnRateAvailability)
    (s : ApnRateStatus) : Bool :=
  !avail.remainPacketsUlAvail || s.remainPacketsUl.isSome

/-- Requires `remainPacketsDl` when available. -/
@[req "REQ-29571-5.4.4.40-003"]
def ApnRateStatus.remainPacketsDlPresent (avail : ApnRateAvailability)
    (s : ApnRateStatus) : Bool :=
  !avail.remainPacketsDlAvail || s.remainPacketsDl.isSome

/-- Requires `validityTime` when available. -/
@[req "REQ-29571-5.4.4.40-005"]
def ApnRateStatus.validityTimePresent (avail : ApnRateAvailability)
    (s : ApnRateStatus) : Bool :=
  !avail.validityTimeAvail || s.validityTime.isSome

/-- Requires `remainExReportsUl` when available. -/
@[req "REQ-29571-5.4.4.40-007"]
def ApnRateStatus.remainExReportsUlPresent (avail : ApnRateAvailability)
    (s : ApnRateStatus) : Bool :=
  !avail.remainExReportsUlAvail || s.remainExReportsUl.isSome

/-- Requires `remainExReportsDl` when available. -/
@[req "REQ-29571-5.4.4.40-009"]
def ApnRateStatus.remainExReportsDlPresent (avail : ApnRateAvailability)
    (s : ApnRateStatus) : Bool :=
  !avail.remainExReportsDlAvail || s.remainExReportsDl.isSome

/-- Conditional presence check for `ApnRateStatus`: each IE is included when
available. -/
def ApnRateStatus.validFor (avail : ApnRateAvailability)
    (s : ApnRateStatus) : Bool :=
  s.valid &&
  s.remainPacketsUlPresent avail &&
  s.remainPacketsDlPresent avail &&
  s.validityTimePresent avail &&
  s.remainExReportsUlPresent avail &&
  s.remainExReportsDlPresent avail

/-- When `remainPacketsUlAvail = true`, `ApnRateStatus.validFor` guarantees presence. -/
theorem ApnRateStatus.validFor_ul_present (avail : ApnRateAvailability)
    (s : ApnRateStatus) (hAvail : avail.remainPacketsUlAvail = true)
    (h : s.validFor avail = true) : s.remainPacketsUl.isSome = true := by
  simp only [ApnRateStatus.validFor, ApnRateStatus.remainPacketsUlPresent,
    Bool.and_eq_true, hAvail, Bool.not_true, Bool.false_or] at h
  exact h.1.1.1.1.2

/-! ## Key round-trip and invariant theorems -/

/-- `ServiceAreaRestriction.valid` implies `restrictionType` and `areas` are
either both present or both absent. -/
theorem ServiceAreaRestriction.valid_iff_presence (s : ServiceAreaRestriction)
    (h : s.valid = true) :
    s.restrictionType.isSome = s.areas.isSome := by
  unfold ServiceAreaRestriction.valid at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1

/-- `AtsssCapability.valid` implies that `rttWithoutPmf = some true` forces
`mptcp = some true`. -/
theorem AtsssCapability.valid_rtt_implies_mptcp (c : AtsssCapability)
    (h : c.valid = true) (hrtt : c.rttWithoutPmf = some true) :
    c.mptcp = some true := by
  unfold AtsssCapability.valid at h
  simp [hrtt] at h
  exact h

/-- `Area.valid` ensures `tacs` and `areaCode` cannot both be present. -/
theorem Area.valid_not_both (a : Area) (h : a.valid = true) :
    ¬(a.tacs.isSome = true ∧ a.areaCode.isSome = true) := by
  intro ⟨ht, hc⟩
  cases hta : a.tacs <;> cases hco : a.areaCode <;> simp [Area.valid, hta, hco] at h ht hc

/-- `NotificationFlag.retrieval` always leaves muting active and empties the buffer. -/
theorem NotificationFlag.retrieval_remutes {α : Type} (st : SubscriptionMuteState α) :
    (NotificationFlag.retrieval.apply st).1.muted = true ∧
    (NotificationFlag.retrieval.apply st).1.buffered = [] ∧
    (NotificationFlag.retrieval.apply st).2 = st.buffered := by
  simp [NotificationFlag.apply]

/-- `SubscriptionAction.close` deactivates a muted subscription and clears state. -/
theorem SubscriptionAction.close_deactivates {α : Type} (st : SubscriptionMuteState α)
    (h : st.muted = true) :
    (SubscriptionAction.close.applyOnException true st).active = false ∧
    (SubscriptionAction.close.applyOnException true st).buffered = [] := by
  simp [SubscriptionAction.applyOnException, h]

end FiveGLean.TS29571
