/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Subscription

/-!
# TS 29.571 clause 5.3: subscription, identification and numbering types

Canonical definitions of the simple types of Table 5.3.2-1, for reuse by the
service specifications (TS 29.5xx). Identifiers are strings; the patterns of
Table 5.3.2-1 all end in a catch-all `.+` branch, so the validity predicates
accept any non-empty string and `classify` tells which branch applies.
-/

namespace FiveGLean.TS29571

open FiveGLean.Spec

/-- Table 5.3.2-1: `Dnn`. -/
abbrev Dnn := String

/-- A DNN: non-empty labels of letters, digits and hyphens separated by dots
(network identifier, optionally followed by the operator identifier). -/
@[req "REQ-29571-5.3.2-001" "REQ-29571-5.3.2-002"]
def isValidDnn (s : Dnn) : Bool :=
  (splitOnChar '.' s.toList).all fun p => !p.isEmpty && p.all fun c => isAsciiAlnum c || c == '-'

/-- DNNs are compared case-insensitively. -/
@[req "REQ-29571-5.3.2-003"]
def dnnEquiv (a b : Dnn) : Bool := asciiToLower a == asciiToLower b

theorem dnnEquiv_refl (a : Dnn) : dnnEquiv a a = true := by simp [dnnEquiv]

/-- Table 5.3.2-1: `WildcardDnn` is the string `"*"`. -/
@[req "REQ-29571-5.3.2-004"]
def isValidWildcardDnn (s : String) : Bool := s == "*"

/-- Kind of a subscriber or equipment identifier, from its prefix. -/
inductive IdPrefixKind where
  | imsi | nai | gci | gli | msisdn | extid | other
  deriving DecidableEq, Repr

/-- Wire prefix of each kind. -/
def IdPrefixKind.pfx : IdPrefixKind → String
  | .imsi => "imsi-" | .nai => "nai-" | .gci => "gci-" | .gli => "gli-"
  | .msisdn => "msisdn-" | .extid => "extid-" | .other => ""

/-- Body of `s` after the prefix of `k`, if `s` has that prefix. -/
def IdPrefixKind.body? (k : IdPrefixKind) (s : String) : Option (List Char) :=
  stripPrefix? k.pfx.toList s.toList

/-- Table 5.3.2-1: `Supi`. -/
abbrev Supi := String

/-- The `Supi` branches: IMSI, network specific identifier (NAI), GCI, GLI. -/
@[req "REQ-29571-5.3.2-011" "REQ-29571-5.3.2-012"]
def Supi.classify (s : Supi) : IdPrefixKind :=
  match IdPrefixKind.imsi.body? s, IdPrefixKind.nai.body? s,
      IdPrefixKind.gci.body? s, IdPrefixKind.gli.body? s with
  | some r, _, _, _ => if isDigits5to15 r then .imsi else .other
  | _, some r, _, _ => if r.isEmpty then .other else .nai
  | _, _, some r, _ => if r.isEmpty then .other else .gci
  | _, _, _, some r => if r.isEmpty then .other else .gli
  | _, _, _, _ => .other

/-- `"imsi-<imsi>"`. -/
@[req "REQ-29571-5.3.2-013"]
def Supi.ofImsi (imsi : String) : Supi := "imsi-" ++ imsi

/-- `"nai-<nai>"`. -/
@[req "REQ-29571-5.3.2-014"]
def Supi.ofNai (nai : String) : Supi := "nai-" ++ nai

/-- `"gci-<gci>"` and `"gli-<gli>"`. -/
@[req "REQ-29571-5.3.2-015" "REQ-29571-5.3.2-016"]
def Supi.ofWireline (global : Bool) (body : String) : Supi :=
  (if global then "gci-" else "gli-") ++ body

#guard Supi.classify (Supi.ofImsi "208930000000001") == .imsi
#guard Supi.classify (Supi.ofNai "user@example.com") == .nai
#guard Supi.classify (Supi.ofWireline true "001@example") == .gci

/-- The characters of the "lower-with-hyphen" convention of TS 29.501, as
clause 5.3.2 literally requires. NAIs do not satisfy it (AMB-2980). -/
@[req "REQ-29571-5.3.2-017"]
def Supi.lowerWithHyphenOnly (s : Supi) : Bool :=
  s.toList.all fun c => isAsciiDigit c || ('a' ≤ c && c ≤ 'z') || c == '-'

/-- An IMSI-based SUPI satisfies the rule, an NAI-based one does not. -/
theorem Supi.lowerWithHyphenOnly_examples :
    Supi.lowerWithHyphenOnly (Supi.ofImsi "208930000000001") = true ∧
    Supi.lowerWithHyphenOnly (Supi.ofNai "user@example.com") = false := by
  decide +kernel

/-- Table 5.3.2-1: `Gpsi`. -/
abbrev Gpsi := String

/-- A `Gpsi` is an External Identifier or an MSISDN. -/
@[req "REQ-29571-5.3.2-005" "REQ-29571-5.3.2-006"]
def Gpsi.classify (s : Gpsi) : IdPrefixKind :=
  match IdPrefixKind.msisdn.body? s, IdPrefixKind.extid.body? s with
  | some r, _ => if isDigits5to15 r then .msisdn else .other
  | _, some r =>
    match splitOnChar '@' r with
    | [l, d] => if l.isEmpty || d.isEmpty then .other else .extid
    | _ => .other
  | _, _ => .other

/-- `"extid-<local>@<domain>"`. -/
@[req "REQ-29571-5.3.2-007"]
def Gpsi.ofExternalId (localId domain : String) : Gpsi := "extid-" ++ localId ++ "@" ++ domain

/-- `"msisdn-<msisdn>"`. -/
@[req "REQ-29571-5.3.2-008"]
def Gpsi.ofMsisdn (msisdn : String) : Gpsi := "msisdn-" ++ msisdn

#guard Gpsi.classify (Gpsi.ofMsisdn "33612345678") == .msisdn
#guard Gpsi.classify (Gpsi.ofExternalId "device1" "example.com") == .extid

/-- Hexadecimal string of exactly `n` digits. -/
def isHexString (n : Nat) (cs : List Char) : Bool := cs.length == n && cs.all isHexChar

/-- Table 5.3.2-1: `GroupId`, `<8 hex>-<MCC>-<MNC>-<1..10 hex octets>`. -/
abbrev GroupId := String

def isValidGroupId (s : GroupId) : Bool :=
  match splitOnChar '-' s.toList with
  | [svc, mcc, mnc, loc] =>
    isHexString 8 svc && mcc.length == 3 && mcc.all isAsciiDigit &&
    (mnc.length == 2 || mnc.length == 3) && mnc.all isAsciiDigit &&
    loc.all isHexChar && loc.length % 2 == 0 && 2 ≤ loc.length && loc.length ≤ 20
  | _ => false

/-- Table 5.3.2-1: `ExternalGroupId`, `^extgroupid-[^@]+@[^@]+$`. -/
def isValidExternalGroupId (s : String) : Bool :=
  match stripPrefix? "extgroupid-".toList s.toList with
  | some r =>
    match splitOnChar '@' r with
    | [l, d] => !l.isEmpty && !d.isEmpty
    | _ => false
  | none => false

/-- Table 5.3.2-1: `Pei`. -/
abbrev Pei := String

/-- Kind of a Permanent Equipment Identifier. -/
@[req "REQ-29571-5.3.2-010"]
inductive PeiKind where
  | imei | imeisv | mac (untrusted : Bool) | eui64 | other
  deriving DecidableEq, Repr

/-- `n` groups `-HH`. -/
def isDashOctets : Nat → List Char → Bool
  | 0, [] => true
  | n + 1, '-' :: a :: b :: r => isHexChar a && isHexChar b && isDashOctets n r
  | _, _ => false

/-- IMEI, IMEISV, MAC address (possibly untrusted) or EUI-64. -/
def Pei.classify (s : Pei) : PeiKind :=
  let cs := s.toList
  match stripPrefix? "imeisv-".toList cs, stripPrefix? "imei-".toList cs,
      stripPrefix? "mac".toList cs, stripPrefix? "eui".toList cs with
  | some r, _, _, _ => if r.length == 16 && r.all isAsciiDigit then .imeisv else .other
  | _, some r, _, _ => if r.length == 15 && r.all isAsciiDigit then .imei else .other
  | _, _, some r, _ =>
    if isDashOctets 6 r then .mac false
    else if isDashOctets 6 (r.take 18) && r.drop 18 == "-untrusted".toList then .mac true
    else .other
  | _, _, _, some r => if isDashOctets 8 r then .eui64 else .other
  | _, _, _, _ => .other

#guard Pei.classify "imei-012345678901234" == .imei
#guard Pei.classify "imeisv-0123456789012345" == .imeisv
#guard Pei.classify "mac-00-00-5E-00-53-00" == .mac false
#guard Pei.classify "mac-00-00-5E-00-53-00-untrusted" == .mac true
#guard Pei.classify "eui-AC-DE-48-23-45-67-01-9F" == .eui64

/-- Table 5.3.2-1: `NfInstanceId`, a UUID version 4 (the version digit is the
first of the third group). Receivers accept any UUID (NOTE 3). -/
@[req "REQ-29571-5.3.2-018"]
def isUuidV4 (s : NfInstanceId) : Bool :=
  isValidUuid s && (s.toList[14]? == some '4')

/-- A sender formats hexadecimal letters in lower case; a receiver ignores case. -/
@[req "REQ-29571-5.3.2-019"]
def nfInstanceIdEquiv (a b : NfInstanceId) : Bool := asciiToLower a == asciiToLower b

#guard isUuidV4 "4ace9d34-2c69-4f99-92d5-a73a3fe8e23b"
#guard nfInstanceIdEquiv "4ACE9D34-2c69-4f99-92d5-a73a3fe8e23b" "4ace9d34-2c69-4f99-92d5-a73a3fe8e23b"

/-- Table 5.3.2-1: `AmfId` (region 8 bits, set 10 bits, pointer 6 bits). -/
abbrev AmfId := String
def isValidAmfId (s : AmfId) : Bool := isHexString 6 s.toList

/-- Table 5.3.2-1: `AmfRegionId` (8 bits). -/
def isValidAmfRegionId (s : String) : Bool := isHexString 2 s.toList

/-- Table 5.3.2-1: `AmfSetId` (10 bits), `^[0-3][A-Fa-f0-9]{2}$`. -/
def isValidAmfSetId (s : String) : Bool :=
  match s.toList with
  | [a, b, c] => ('0' ≤ a && a ≤ '3') && isHexChar b && isHexChar c
  | _ => false

/-- Table 5.3.2-1: `RfspIndex`, 1 to 256. -/
abbrev RfspIndex := Int
def isValidRfspIndex (n : RfspIndex) : Bool := 1 ≤ n && n ≤ 256

/-- Table 5.3.2-1: `NfGroupId`, `MtcProviderInformation`, `ApplicationlayerId`. -/
abbrev NfGroupId := String
abbrev MtcProviderInformation := String
abbrev ApplicationlayerId := String

/-- Table 5.3.2-1: `CagId`, 8 hexadecimal digits. -/
abbrev CagId := String
def isValidCagId (s : CagId) : Bool := isHexString 8 s.toList

/-- Table 5.3.2-1: `Imsi`, 5 to 15 digits. -/
abbrev Imsi := String
def isValidImsi (s : Imsi) : Bool := isDigits5to15 s.toList

/-- Table 5.3.2-1: `NsacSai`, with the reserved value `"ENTIRE_PLMN"`. -/
abbrev NsacSai := String
def NsacSai.entirePlmn : NsacSai := "ENTIRE_PLMN"

/-! ## Clause 5.3.3: `GroupServiceId` -/

/-- `GroupServiceId` values of Table 5.3.3.1-1. -/
abbrev GroupServiceId := Nat

/-- The service identified by a standardised `GroupServiceId`. -/
inductive GroupService where
  | nasCongestionControl
  | ueNumberMonitoring
  | lanType
  | operatorSpecific
  | unassigned
  deriving DecidableEq, Repr

/-- Values 1 to 3 are standardised; values above 1000 are for the home operator. -/
@[req "REQ-29571-5.3.2-009"]
def GroupServiceId.service (n : GroupServiceId) : GroupService :=
  if n = 1 then .nasCongestionControl
  else if n = 2 then .ueNumberMonitoring
  else if n = 3 then .lanType
  else if 1000 < n then .operatorSpecific
  else .unassigned

/-- Operator specific group identifiers stay in the HPLMN unless roaming
agreements allow otherwise. -/
@[req "REQ-29571-5.3.3.1-001"]
def GroupServiceId.maySendTo (n : GroupServiceId) (hplmn roamingAllows : Bool) : Bool :=
  hplmn || roamingAllows || !(1000 < n)

end FiveGLean.TS29571
