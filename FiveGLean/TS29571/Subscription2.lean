/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Generic

/-!
# TS 29.571 clauses 5.4.4.43–5.4.4.98 and 5.4.5: structured data types (part 2)

Computable formalization of the second half of TS 29.571 (Release 19) clause 5.4.4
and clause 5.4.5:

* **5.4.4.43** `BatteryIndication`
* **5.4.4.45** `AcsInfo`
* **5.4.4.47** `NrV2xAuth`
* **5.4.4.48** `LteV2xAuth`
* **5.4.4.49** `Pc5QoSPara`, **5.4.4.50** `Pc5QosFlowItem`, **5.4.4.51** `Pc5FlowBitRates`
* **5.4.4.60** `NssaaStatus`
* **5.4.4.62** `TnapId`, **5.4.4.64** `TwapId`
* **5.4.4.66** `SnssaiExtension`, **5.4.4.67** `SdRange`
* **5.4.4.68** `ProseServiceAuth`
* **5.4.4.69** `EcsServerAddr`, **5.4.4.71** `IpAddr`
* **5.4.4.72** `SACInfo`
* **5.4.4.74** `SpatialValidityCond`
* **5.4.4.77** `PcfUeCallbackInfo`
* **5.4.4.78** `PduSessionInfo`
* **5.4.4.79** `EasIpReplacementInfo`
* **5.4.4.83** `MutingExceptionInstructions`, **5.4.4.84** `MutingNotificationsSettings`
* **5.4.4.85** `VplmnOffloadingInfo`
* **5.4.4.86** `PartiallyAllowedSnssai`
* **5.4.4.87** `VarRepPeriod`
* **5.4.4.88** `RangingSlPosAuth`
* **5.4.4.89** `NrA2xAuth`, **5.4.4.90** `LteA2xAuth`
* **5.4.4.91** `SliceUsageControlInfo`
* **5.4.4.94** `NtnTaiInfo`
* **5.4.4.95** `MitigationInfo`
* **5.4.4.97** `LocalOffloadingManagementInfo`
* **5.4.4.98** `CagProvisionInformation`
* **5.4.5.1** `ExtSnssai`, **5.4.5.2** `SnssaiReplaceInfo`

Referenced types from earlier TS 29.571 clauses (5.3.2, 5.4.2, 5.4.3, 5.4.4.2–5.4.4.4,
5.4.4.33, 5.4.4.80, 5.4.4.82, 5.5.2) and external specifications (TS 29.503, TS 29.572)
are placed in the isolated `FiveGLean.TS29571.Sub2Deps` sub-namespace so that this
module builds independently without clashing with sibling TS 29.571 packets.

Status: formalized. Level target: N0/N1 (with computable N4-ready checks).
-/

namespace FiveGLean.TS29571.Part2

open FiveGLean.Spec FiveGLean.TS29571

/-! ## Referenced dependency types (`Sub2Deps`) -/

namespace Sub2Deps

/-- Simple type alias for TS 29.571 clause 5.4.2 `Mcc` (`^[0-9]{3}$`). -/
abbrev Mcc := String

/-- Validates a 3-digit Mobile Country Code (`^[0-9]{3}$`). -/
def isValidMcc (s : Mcc) : Bool :=
  let cs := s.toList
  cs.length == 3 && cs.all isAsciiDigit

/-- Simple type alias for TS 29.571 clause 5.4.2 `Mnc` (`^[0-9]{2,3}$`). -/
abbrev Mnc := String

/-- Validates a 2- or 3-digit Mobile Network Code (`^[0-9]{2,3}$`). -/
def isValidMnc (s : Mnc) : Bool :=
  let cs := s.toList
  (cs.length == 2 || cs.length == 3) && cs.all isAsciiDigit

/-- Simple type alias for TS 29.571 clause 5.4.2 `Tac` (4 or 6 hex chars). -/
abbrev Tac := String

/-- Validates a 2-octet or 3-octet hexadecimal Tracking Area Code. -/
def isValidTac (s : Tac) : Bool :=
  let cs := s.toList
  (cs.length == 4 || cs.length == 6) && cs.all isHexChar

/-- Simple type alias for TS 29.571 clause 5.4.2 `Nid` (`^[A-Fa-f0-9]{11}$`). -/
abbrev Nid := String

/-- Validates an 11-hex-character SNPN Network Identifier. -/
def isValidNid (s : Nid) : Bool :=
  let cs := s.toList
  cs.length == 11 && cs.all isHexChar

/-- Simple type alias for TS 29.571 clause 5.3.2 `Dnn` (dot-separated labels). -/
abbrev Dnn := String

/-- Validates that a DNN is a non-empty dot-separated sequence of non-empty labels. -/
def isValidDnn (s : Dnn) : Bool :=
  if s.isEmpty then false
  else
    let parts := splitOnChar '.' s.toList
    !parts.isEmpty && parts.all (fun p => !p.isEmpty && p.all (fun c => isAsciiAlnum c || c == '-'))

/-- Case-insensitive DNN equality (TS 29.571 clause 5.3.2, referencing TS 23.003 clause 9.1). -/
def dnnEquiv (a b : Dnn) : Bool :=
  asciiToLower a == asciiToLower b

/-- Simple type alias for TS 29.571 clause 5.3.2 `CagId` (`^[A-Fa-f0-9]{8}$`). -/
abbrev CagId := String

/-- Validates an 8-hex-character Closed Access Group Identifier. -/
def isValidCagId (s : CagId) : Bool :=
  let cs := s.toList
  cs.length == 8 && cs.all isHexChar

/-- Simple type alias for TS 29.571 clause 5.5.2 `5Qi` (`0..255`). -/
abbrev FiveQi := Uinteger

/-- Validates a 5G QoS Identifier (`0..255`). -/
def isValidFiveQi (q : FiveQi) : Bool :=
  0 ≤ q && q ≤ 255

/-- Simple type alias for TS 29.571 clause 5.5.2 `BitRate`. -/
abbrev BitRate := String

/-- Validates a decimal number (with optional fractional part) followed by a space and unit. -/
def isValidBitRate (s : BitRate) : Bool :=
  match s.splitOn " " with
  | [numStr, unit] =>
    let unitOk := unit == "bps" || unit == "Kbps" || unit == "Mbps" ||
                  unit == "Gbps" || unit == "Tbps"
    let numOk :=
      match numStr.splitOn "." with
      | [intPart] => !intPart.isEmpty && intPart.toList.all isAsciiDigit
      | [intPart, fracPart] =>
        !intPart.isEmpty && intPart.toList.all isAsciiDigit &&
        !fracPart.isEmpty && fracPart.toList.all isAsciiDigit
      | _ => false
    unitOk && numOk
  | _ => false

/-- Simple type alias for TS 29.571 clause 5.4.2 `OffloadIdentifier`. -/
abbrev OffloadIdentifier := String

/-- Validates `^[0-9]{3}-[0-9]{2,3}-[A-Fa-f0-9]{8}(-v[0-9]{1,2})?$`. -/
def isValidOffloadIdentifier (s : OffloadIdentifier) : Bool :=
  match s.splitOn "-" with
  | [mcc, mnc, id] =>
    isValidMcc mcc && isValidMnc mnc &&
    id.toList.length == 8 && id.toList.all isHexChar
  | [mcc, mnc, id, ver] =>
    isValidMcc mcc && isValidMnc mnc &&
    id.toList.length == 8 && id.toList.all isHexChar &&
    match ver.toList with
    | 'v' :: digits => (digits.length == 1 || digits.length == 2) && digits.all isAsciiDigit
    | _ => false
  | _ => false

/-- Validates a 6-hex-character Slice Differentiator (`^[A-Fa-f0-9]{6}$`). -/
def isValidSd (s : String) : Bool :=
  let cs := s.toList
  cs.length == 6 && cs.all isHexChar

/-- Parses a valid 6-hex-character SD string into its 24-bit natural number value. -/
def sdToNat? (s : String) : Option Nat :=
  if isValidSd s then
    s.toList.foldl (fun acc c =>
      match acc, hexVal? c with
      | some n, some d => some (n * 16 + d)
      | _, _ => none) (some 0)
  else none

/-- Returns `true` for the `"FFFFFF"` sentinel meaning "no SD associated with SST". -/
def isNoSdSentinel (s : String) : Bool :=
  asciiToLower s == "ffffff"

/-- Local mirror of TS 29.571 clause 5.4.4.3 `PlmnId`. -/
structure PlmnId where
  mcc : Mcc
  mnc : Mnc
  deriving DecidableEq, Repr

/-- Validates a `PlmnId` (`mcc` 3 digits, `mnc` 2 or 3 digits). -/
def PlmnId.valid (p : PlmnId) : Bool :=
  isValidMcc p.mcc && isValidMnc p.mnc

/-- Encodes a `PlmnId` as `"mcc-mnc"` string key. -/
def PlmnId.toKeyString (p : PlmnId) : String :=
  p.mcc ++ "-" ++ p.mnc

/-- Local mirror of TS 29.571 clause 5.4.4.33 `PlmnIdNid`. -/
structure PlmnIdNid where
  mcc : Mcc
  mnc : Mnc
  nid : Option Nid := none
  deriving DecidableEq, Repr

/-- Validates a `PlmnIdNid`. -/
def PlmnIdNid.valid (p : PlmnIdNid) : Bool :=
  isValidMcc p.mcc && isValidMnc p.mnc &&
  (match p.nid with | none => true | some n => isValidNid n)

/-- Local mirror of TS 29.571 clause 5.4.4.4 `Tai`. -/
structure Tai where
  plmnId : PlmnId
  tac : Tac
  nid : Option Nid := none
  deriving DecidableEq, Repr

/-- Validates a `Tai`. -/
def Tai.valid (t : Tai) : Bool :=
  t.plmnId.valid && isValidTac t.tac &&
  (match t.nid with | none => true | some n => isValidNid n)

/-- Local mirror of TS 29.571 clause 5.4.4.2 `Snssai`. -/
structure Snssai where
  sst : Int
  sd : Option String := none
  deriving DecidableEq, Repr

/-- Validates an `Snssai` (`0 ≤ sst ≤ 255` and optional 6-hex-char `sd`). -/
def Snssai.valid (s : Snssai) : Bool :=
  0 ≤ s.sst && s.sst ≤ 255 &&
  (match s.sd with | none => true | some d => isValidSd d)

/-- Encodes an `Snssai` to its string key form (`"<sst>"` or `"<sst>-<sd>"`). -/
def Snssai.toKeyString (s : Snssai) : String :=
  match s.sd with
  | none => toString s.sst
  | some d => toString s.sst ++ "-" ++ d

/-- Lightweight placeholder for external TS 29.572 `GeographicArea`. -/
structure GeographicArea where
  shapeEncoding : String
  deriving DecidableEq, Repr

/-- Validates a `GeographicArea` placeholder (non-empty encoding). -/
def GeographicArea.valid (g : GeographicArea) : Bool :=
  !g.shapeEncoding.isEmpty

/-- Lightweight placeholder for external TS 29.572 `CivicAddress`. -/
structure CivicAddress where
  encoded : String
  deriving DecidableEq, Repr

/-- Validates a `CivicAddress` placeholder (non-empty encoding). -/
def CivicAddress.valid (c : CivicAddress) : Bool :=
  !c.encoded.isEmpty

/-- Local mirror of TS 29.571 clause 5.4.4.82 `GeoServiceArea`. -/
structure GeoServiceArea where
  geographicAreaList : Option (List GeographicArea) := none
  civicAddressList : Option (List CivicAddress) := none
  deriving DecidableEq, Repr

/-- Validates a `GeoServiceArea` (present lists are non-empty and valid). -/
def GeoServiceArea.valid (g : GeoServiceArea) : Bool :=
  (match g.geographicAreaList with
    | none => true
    | some xs => !xs.isEmpty && xs.all GeographicArea.valid) &&
  (match g.civicAddressList with
    | none => true
    | some xs => !xs.isEmpty && xs.all CivicAddress.valid)

/-- Lightweight placeholder for external TS 29.503 `ValidTimePeriod`. -/
structure ValidTimePeriod where
  /-- Absent: valid immediately. -/
  startTime : Option DateTime := none
  /-- Absent: no end. -/
  endTime : Option DateTime := none
  deriving DecidableEq, Repr

/-- Validates a `ValidTimePeriod` using RFC 3339 `DateTime` checks from clause 5.2. -/
def ValidTimePeriod.valid (v : ValidTimePeriod) : Bool :=
  v.startTime.all isValidDateTime && v.endTime.all isValidDateTime

/-! ### Referenced enumerations (clause 5.4.3) -/

/-- Local mirror of TS 29.571 clause 5.4.3.28 `UeAuth`. -/
inductive UeAuth where
  | authorized
  | notAuthorized
  deriving DecidableEq, Repr

/-- Wire string for `UeAuth`. -/
def UeAuth.toString : UeAuth → String
  | .authorized => "AUTHORIZED"
  | .notAuthorized => "NOT_AUTHORIZED"

/-- Parser for `UeAuth`. -/
def UeAuth.ofString? : String → Option UeAuth
  | "AUTHORIZED" => some .authorized
  | "NOT_AUTHORIZED" => some .notAuthorized
  | _ => none

/-- Round-trip theorem for `UeAuth`. -/
theorem UeAuth.ofString_toString (v : UeAuth) : UeAuth.ofString? v.toString = some v := by
  cases v <;> rfl

/-- Reverse round-trip theorem for `UeAuth`. -/
theorem UeAuth.toString_ofString {s : String} {v : UeAuth}
    (h : UeAuth.ofString? s = some v) : v.toString = s := by
  unfold UeAuth.ofString? at h
  split at h <;> cases h <;> rfl

/-- Local mirror of TS 29.571 clause 5.4.3.32 `AuthStatus`. -/
inductive AuthStatus where
  | eapSuccess
  | eapFailure
  | pending
  deriving DecidableEq, Repr

/-- Wire string for `AuthStatus`. -/
def AuthStatus.toString : AuthStatus → String
  | .eapSuccess => "EAP_SUCCESS"
  | .eapFailure => "EAP_FAILURE"
  | .pending => "PENDING"

/-- Parser for `AuthStatus`. -/
def AuthStatus.ofString? : String → Option AuthStatus
  | "EAP_SUCCESS" => some .eapSuccess
  | "EAP_FAILURE" => some .eapFailure
  | "PENDING" => some .pending
  | _ => none

/-- Round-trip theorem for `AuthStatus`. -/
theorem AuthStatus.ofString_toString (v : AuthStatus) :
    AuthStatus.ofString? v.toString = some v := by
  cases v <;> rfl

/-- Reverse round-trip theorem for `AuthStatus`. -/
theorem AuthStatus.toString_ofString {s : String} {v : AuthStatus}
    (h : AuthStatus.ofString? s = some v) : v.toString = s := by
  unfold AuthStatus.ofString? at h
  split at h <;> cases h <;> rfl

/-- Local mirror of TS 29.571 clause 5.4.3.41 `BufferedNotificationsAction`. -/
inductive BufferedNotificationsAction where
  | sendAll
  | discardAll
  | dropOld
  deriving DecidableEq, Repr

/-- Wire string for `BufferedNotificationsAction`. -/
def BufferedNotificationsAction.toString : BufferedNotificationsAction → String
  | .sendAll => "SEND_ALL"
  | .discardAll => "DISCARD_ALL"
  | .dropOld => "DROP_OLD"

/-- Parser for `BufferedNotificationsAction`. -/
def BufferedNotificationsAction.ofString? : String → Option BufferedNotificationsAction
  | "SEND_ALL" => some .sendAll
  | "DISCARD_ALL" => some .discardAll
  | "DROP_OLD" => some .dropOld
  | _ => none

/-- Round-trip theorem for `BufferedNotificationsAction`. -/
theorem BufferedNotificationsAction.ofString_toString (v : BufferedNotificationsAction) :
    BufferedNotificationsAction.ofString? v.toString = some v := by
  cases v <;> rfl

/-- Reverse round-trip theorem for `BufferedNotificationsAction`. -/
theorem BufferedNotificationsAction.toString_ofString {s : String} {v : BufferedNotificationsAction}
    (h : BufferedNotificationsAction.ofString? s = some v) : v.toString = s := by
  unfold BufferedNotificationsAction.ofString? at h
  split at h <;> cases h <;> rfl

/-- Local mirror of TS 29.571 clause 5.4.3.42 `SubscriptionAction`. -/
inductive SubscriptionAction where
  | close
  | continueWithMuting
  | continueWithoutMuting
  deriving DecidableEq, Repr

/-- Wire string for `SubscriptionAction`. -/
def SubscriptionAction.toString : SubscriptionAction → String
  | .close => "CLOSE"
  | .continueWithMuting => "CONTINUE_WITH_MUTING"
  | .continueWithoutMuting => "CONTINUE_WITHOUT_MUTING"

/-- Parser for `SubscriptionAction`. -/
def SubscriptionAction.ofString? : String → Option SubscriptionAction
  | "CLOSE" => some .close
  | "CONTINUE_WITH_MUTING" => some .continueWithMuting
  | "CONTINUE_WITHOUT_MUTING" => some .continueWithoutMuting
  | _ => none

/-- Round-trip theorem for `SubscriptionAction`. -/
theorem SubscriptionAction.ofString_toString (v : SubscriptionAction) :
    SubscriptionAction.ofString? v.toString = some v := by
  cases v <;> rfl

/-- Reverse round-trip theorem for `SubscriptionAction`. -/
theorem SubscriptionAction.toString_ofString {s : String} {v : SubscriptionAction}
    (h : SubscriptionAction.ofString? s = some v) : v.toString = s := by
  unfold SubscriptionAction.ofString? at h
  split at h <;> cases h <;> rfl

/-- Local mirror of TS 29.571 clause 5.4.3.43 `SnssaiStatus`. -/
inductive SnssaiStatus where
  | available
  | unavailable
  deriving DecidableEq, Repr

/-- Wire string for `SnssaiStatus`. -/
def SnssaiStatus.toString : SnssaiStatus → String
  | .available => "AVAILABLE"
  | .unavailable => "UNAVAILABLE"

/-- Parser for `SnssaiStatus`. -/
def SnssaiStatus.ofString? : String → Option SnssaiStatus
  | "AVAILABLE" => some .available
  | "UNAVAILABLE" => some .unavailable
  | _ => none

/-- Round-trip theorem for `SnssaiStatus`. -/
theorem SnssaiStatus.ofString_toString (v : SnssaiStatus) :
    SnssaiStatus.ofString? v.toString = some v := by
  cases v <;> rfl

/-- Reverse round-trip theorem for `SnssaiStatus`. -/
theorem SnssaiStatus.toString_ofString {s : String} {v : SnssaiStatus}
    (h : SnssaiStatus.ofString? s = some v) : v.toString = s := by
  unfold SnssaiStatus.ofString? at h
  split at h <;> cases h <;> rfl

/-- Local mirror of TS 29.571 clause 5.4.3.44 `TerminationIndication`. -/
inductive TerminationIndication where
  | newUesTermination
  | allUesTermination
  deriving DecidableEq, Repr

/-- Wire string for `TerminationIndication`. -/
def TerminationIndication.toString : TerminationIndication → String
  | .newUesTermination => "NEW_UES_TERMINATION"
  | .allUesTermination => "ALL_UES_TERMINATION"

/-- Parser for `TerminationIndication`. -/
def TerminationIndication.ofString? : String → Option TerminationIndication
  | "NEW_UES_TERMINATION" => some .newUesTermination
  | "ALL_UES_TERMINATION" => some .allUesTermination
  | _ => none

/-- Round-trip theorem for `TerminationIndication`. -/
theorem TerminationIndication.ofString_toString (v : TerminationIndication) :
    TerminationIndication.ofString? v.toString = some v := by
  cases v <;> rfl

/-- Reverse round-trip theorem for `TerminationIndication`. -/
theorem TerminationIndication.toString_ofString {s : String} {v : TerminationIndication}
    (h : TerminationIndication.ofString? s = some v) : v.toString = s := by
  unfold TerminationIndication.ofString? at h
  split at h <;> cases h <;> rfl

/-- Local mirror of TS 29.571 clause 5.4.3.46 `CagProvisionOperation`. -/
inductive CagProvisionOperation where
  | add
  | replace
  | remove
  deriving DecidableEq, Repr

/-- Wire string for `CagProvisionOperation`. -/
def CagProvisionOperation.toString : CagProvisionOperation → String
  | .add => "ADD"
  | .replace => "REPLACE"
  | .remove => "REMOVE"

/-- Parser for `CagProvisionOperation`. -/
def CagProvisionOperation.ofString? : String → Option CagProvisionOperation
  | "ADD" => some .add
  | "REPLACE" => some .replace
  | "REMOVE" => some .remove
  | _ => none

/-- Round-trip theorem for `CagProvisionOperation`. -/
theorem CagProvisionOperation.ofString_toString (v : CagProvisionOperation) :
    CagProvisionOperation.ofString? v.toString = some v := by
  cases v <;> rfl

/-- Reverse round-trip theorem for `CagProvisionOperation`. -/
theorem CagProvisionOperation.toString_ofString {s : String} {v : CagProvisionOperation}
    (h : CagProvisionOperation.ofString? s = some v) : v.toString = s := by
  unfold CagProvisionOperation.ofString? at h
  split at h <;> cases h <;> rfl

end Sub2Deps

/-! ## Local helpers -/

/-- Checks whether an optional value is valid according to `p` (absent is valid). -/
private def optValid {α : Type} (o : Option α) (p : α → Bool) : Bool :=
  match o with
  | none => true
  | some x => p x

/-- Checks whether an optional list is either absent or non-empty with all elements valid. -/
private def optNonEmptyListValid {α : Type} (o : Option (List α)) (p : α → Bool) : Bool :=
  match o with
  | none => true
  | some xs => !xs.isEmpty && xs.all p

/-! ## Clause 5.4.4.43: `BatteryIndication` -/

/-- Clause 5.4.4.43 (Table 5.4.4.43-1): `BatteryIndication`. -/
@[req "REQ-29571-5.4.4.43-001" "REQ-29571-5.4.4.43-002" "REQ-29571-5.4.4.43-003"]
structure BatteryIndication where
  /-- Whether the UE is battery powered (`false` or absent means not battery powered). -/
  batteryInd : Option Bool := none
  /-- Whether the UE battery is replaceable (only included if `batteryInd = some true`). -/
  replaceableInd : Option Bool := none
  /-- Whether the UE battery is rechargeable (only included if `batteryInd = some true`). -/
  rechargeableInd : Option Bool := none
  deriving DecidableEq, Repr

/-- Interprets `batteryInd` (`false` when absent). -/
@[req "REQ-29571-5.4.4.43-001"]
def BatteryIndication.isBatteryPowered (b : BatteryIndication) : Bool :=
  b.batteryInd.getD false

/-- Interprets `replaceableInd` (`false` when absent). -/
@[req "REQ-29571-5.4.4.43-002"]
def BatteryIndication.isReplaceable (b : BatteryIndication) : Bool :=
  b.replaceableInd.getD false

/-- Interprets `rechargeableInd` (`false` when absent). -/
@[req "REQ-29571-5.4.4.43-003"]
def BatteryIndication.isRechargeable (b : BatteryIndication) : Bool :=
  b.rechargeableInd.getD false

/-- Validity predicate for `BatteryIndication` enforcing the Table 5.4.4.43-1 note:
`replaceableInd` and `rechargeableInd` may only be included when `batteryInd = some true`. -/
def BatteryIndication.valid (b : BatteryIndication) : Bool :=
  if b.replaceableInd.isSome || b.rechargeableInd.isSome then
    b.batteryInd == some true
  else true

/-! ## Clause 5.4.4.45: `AcsInfo` -/

/-- Clause 5.4.4.45 (Table 5.4.4.45-1): `AcsInfo`. -/
@[req "REQ-29571-5.4.4.45-001" "REQ-29571-5.4.4.45-002" "REQ-29571-5.4.4.45-003"]
structure AcsInfo where
  /-- Optional URL of the Auto-Configuration Server (ACS). -/
  acsUrl : Option Uri := none
  /-- Optional IPv4 address of the ACS. -/
  acsIpv4Addr : Option Ipv4Addr := none
  /-- Optional IPv6 address of the ACS. -/
  acsIpv6Addr : Option Ipv6Addr := none
  deriving DecidableEq, Repr

/-- Validity predicate for `AcsInfo`: at least one field must be present (Table 5.4.4.45-1 note)
and each present field must satisfy its clause 5.2 format predicate. -/
@[req "REQ-29571-5.4.4.45-001" "REQ-29571-5.4.4.45-002" "REQ-29571-5.4.4.45-003"]
def AcsInfo.valid (a : AcsInfo) : Bool :=
  (a.acsUrl.isSome || a.acsIpv4Addr.isSome || a.acsIpv6Addr.isSome) &&
  optValid a.acsUrl isValidUri &&
  optValid a.acsIpv4Addr isValidIpv4Addr &&
  optValid a.acsIpv6Addr isValidIpv6Addr

/-! ## Clauses 5.4.4.47 and 5.4.4.48: `NrV2xAuth` and `LteV2xAuth` -/

/-- Availability context for V2X authorization flags (clauses 5.4.4.47 and 5.4.4.48). -/
structure V2xAuthAvailability where
  /-- Whether Vehicle UE authorization status is available. -/
  vehicleUeAuthAvailable : Bool
  /-- Whether Pedestrian UE authorization status is available. -/
  pedestrianUeAuthAvailable : Bool
  deriving DecidableEq, Repr

/-- Clause 5.4.4.47 (Table 5.4.4.47-1): `NrV2xAuth`. -/
@[req "REQ-29571-5.4.4.47-002" "REQ-29571-5.4.4.47-004"]
structure NrV2xAuth where
  /-- Whether the UE is authorized as Vehicle UE over NR V2X. -/
  vehicleUeAuth : Option Sub2Deps.UeAuth := none
  /-- Whether the UE is authorized as Pedestrian UE over NR V2X. -/
  pedestrianUeAuth : Option Sub2Deps.UeAuth := none
  deriving DecidableEq, Repr

/-- Conditional presence check for `NrV2xAuth`. -/
@[req "REQ-29571-5.4.4.47-001" "REQ-29571-5.4.4.47-003"]
def NrV2xAuth.validInContext (a : NrV2xAuth) (ctx : V2xAuthAvailability) : Bool :=
  (!ctx.vehicleUeAuthAvailable || a.vehicleUeAuth.isSome) &&
  (!ctx.pedestrianUeAuthAvailable || a.pedestrianUeAuth.isSome)

/-- Clause 5.4.4.48 (Table 5.4.4.48-1): `LteV2xAuth`. -/
@[req "REQ-29571-5.4.4.48-002" "REQ-29571-5.4.4.48-004"]
structure LteV2xAuth where
  /-- Whether the UE is authorized as Vehicle UE over LTE V2X. -/
  vehicleUeAuth : Option Sub2Deps.UeAuth := none
  /-- Whether the UE is authorized as Pedestrian UE over LTE V2X. -/
  pedestrianUeAuth : Option Sub2Deps.UeAuth := none
  deriving DecidableEq, Repr

/-- Conditional presence check for `LteV2xAuth`. -/
@[req "REQ-29571-5.4.4.48-001" "REQ-29571-5.4.4.48-003"]
def LteV2xAuth.validInContext (a : LteV2xAuth) (ctx : V2xAuthAvailability) : Bool :=
  (!ctx.vehicleUeAuthAvailable || a.vehicleUeAuth.isSome) &&
  (!ctx.pedestrianUeAuthAvailable || a.pedestrianUeAuth.isSome)

/-! ## Clauses 5.4.4.49–5.4.4.51: PC5 QoS parameters -/

/-- Availability context for `Pc5FlowBitRates` (clause 5.4.4.51). -/
structure Pc5FlowBitRatesContext where
  /-- Whether the guaranteed flow bit rate is available. -/
  guaFbrAvailable : Bool
  /-- Whether the maximum flow bit rate is available. -/
  maxFbrAvailable : Bool
  deriving DecidableEq, Repr

/-- Clause 5.4.4.51 (Table 5.4.4.51-1): `Pc5FlowBitRates`. -/
@[req "REQ-29571-5.4.4.51-002" "REQ-29571-5.4.4.51-004"]
structure Pc5FlowBitRates where
  /-- Guaranteed bit rate for the PC5 QoS flow. -/
  guaFbr : Option Sub2Deps.BitRate := none
  /-- Maximum bit rate for the PC5 QoS flow. -/
  maxFbr : Option Sub2Deps.BitRate := none
  deriving DecidableEq, Repr

/-- Format validity predicate for `Pc5FlowBitRates`. -/
def Pc5FlowBitRates.valid (r : Pc5FlowBitRates) : Bool :=
  optValid r.guaFbr Sub2Deps.isValidBitRate &&
  optValid r.maxFbr Sub2Deps.isValidBitRate

/-- Validity and conditional presence check for `Pc5FlowBitRates`. -/
@[req "REQ-29571-5.4.4.51-001" "REQ-29571-5.4.4.51-003"]
def Pc5FlowBitRates.validInContext (r : Pc5FlowBitRates) (ctx : Pc5FlowBitRatesContext) : Bool :=
  r.valid &&
  (!ctx.guaFbrAvailable || r.guaFbr.isSome) &&
  (!ctx.maxFbrAvailable || r.maxFbr.isSome)

/-- Availability context for `Pc5QosFlowItem` (clause 5.4.4.50). -/
structure Pc5QosFlowItemContext where
  /-- Whether PC5 flow bit rates are available. -/
  pc5FlowBitRatesAvailable : Bool
  /-- Whether the communication range (in meters) is available. -/
  rangeAvailable : Bool
  deriving DecidableEq, Repr

/-- Clause 5.4.4.50 (Table 5.4.4.50-1): `Pc5QosFlowItem`. -/
@[req "REQ-29571-5.4.4.50-002" "REQ-29571-5.4.4.50-004"]
structure Pc5QosFlowItem where
  /-- PC5 5G QoS Identifier (PQI). -/
  pqi : Sub2Deps.FiveQi
  /-- Optional PC5 Flow Bit Rates. -/
  pc5FlowBitRates : Option Pc5FlowBitRates := none
  /-- Optional range in meters. -/
  range : Option Uinteger := none
  deriving DecidableEq, Repr

/-- Validity predicate for `Pc5QosFlowItem`. -/
def Pc5QosFlowItem.valid (item : Pc5QosFlowItem) : Bool :=
  Sub2Deps.isValidFiveQi item.pqi &&
  optValid item.pc5FlowBitRates Pc5FlowBitRates.valid &&
  optValid item.range isValidUinteger

/-- Validity and conditional presence check for `Pc5QosFlowItem`. -/
@[req "REQ-29571-5.4.4.50-001" "REQ-29571-5.4.4.50-003"]
def Pc5QosFlowItem.validInContext (item : Pc5QosFlowItem) (ctx : Pc5QosFlowItemContext) : Bool :=
  item.valid &&
  (!ctx.pc5FlowBitRatesAvailable || item.pc5FlowBitRates.isSome) &&
  (!ctx.rangeAvailable || item.range.isSome)

/-- Clause 5.4.4.49 (Table 5.4.4.49-1): `Pc5QoSPara`. -/
@[req "REQ-29571-5.4.4.49-001" "REQ-29571-5.4.4.49-003"]
structure Pc5QoSPara where
  /-- Non-empty list of PC5 QoS flows (`1..N`). -/
  pc5QosFlowList : List Pc5QosFlowItem
  /-- Optional PC5 Link Aggregated Maximum Bit Rate for Non-GBR QoS flows. -/
  pc5LinkAmbr : Option Sub2Deps.BitRate := none
  deriving DecidableEq, Repr

/-- Validity predicate for `Pc5QoSPara` checking cardinality (`1..N`) and field formats. -/
@[req "REQ-29571-5.4.4.49-001" "REQ-29571-5.4.4.49-003"]
def Pc5QoSPara.valid (p : Pc5QoSPara) : Bool :=
  !p.pc5QosFlowList.isEmpty &&
  p.pc5QosFlowList.all Pc5QosFlowItem.valid &&
  optValid p.pc5LinkAmbr Sub2Deps.isValidBitRate

/-- Validity and conditional presence check for `Pc5QoSPara`. -/
@[req "REQ-29571-5.4.4.49-002"]
def Pc5QoSPara.validInContext (p : Pc5QoSPara) (pc5LinkAmbrAvailable : Bool) : Bool :=
  p.valid && (!pc5LinkAmbrAvailable || p.pc5LinkAmbr.isSome)

/-! ## Clause 5.4.4.60: `NssaaStatus` -/

/-- Clause 5.4.4.60 (Table 5.4.4.60-1): `NssaaStatus`. -/
@[req "REQ-29571-5.4.4.60-001"]
structure NssaaStatus where
  /-- Subscribed S-NSSAI. -/
  snssai : Sub2Deps.Snssai
  /-- NSSAA authentication/authorization status of the S-NSSAI. -/
  status : Sub2Deps.AuthStatus
  deriving DecidableEq, Repr

/-- Validity predicate for `NssaaStatus`. -/
@[req "REQ-29571-5.4.4.60-001"]
def NssaaStatus.valid (n : NssaaStatus) : Bool :=
  n.snssai.valid

/-! ## Clauses 5.4.4.62 and 5.4.4.64: `TnapId` and `TwapId` -/

/-- Context capturing trusted WLAN access and attribute availability for `TnapId`. -/
structure TnapAccessContext where
  /-- Whether the UE accesses 5GC via a trusted WLAN access network. -/
  trustedWlanAccess : Bool
  /-- Whether the AP BSSID is available. -/
  bssidAvailable : Bool
  /-- Whether civic address information is available. -/
  civicAddressAvailable : Bool
  /-- Whether the UE behind a 5G-RG accesses 5GC via a trusted WLAN access network. -/
  ueBehind5gRgTrustedWlan : Bool
  deriving DecidableEq, Repr

/-- Clause 5.4.4.62 (Table 5.4.4.62-1): `TnapId`.
(The internal RFC 5580 attribute encoding of `civicAddress` is waived in
`WaiversSubscription2.md`.) -/
@[req "REQ-29571-5.4.4.62-002" "REQ-29571-5.4.4.62-004"]
structure TnapId where
  /-- SSID of the access point (IEEE Std 802.11-2012). -/
  ssId : Option String := none
  /-- BSSID of the access point (IEEE Std 802.11-2012). -/
  bssId : Option String := none
  /-- Base64-encoded civic address bytes of the TNAP/5G-RG. -/
  civicAddress : Option Bytes := none
  deriving DecidableEq, Repr

/-- Format validity predicate for `TnapId`. -/
def TnapId.valid (t : TnapId) : Bool :=
  optValid t.ssId (fun s => !s.isEmpty) &&
  optValid t.bssId (fun s => !s.isEmpty) &&
  optValid t.civicAddress isValidBytes

/-- Validity and conditional presence check for `TnapId`. -/
@[req "REQ-29571-5.4.4.62-001" "REQ-29571-5.4.4.62-003"
      "REQ-29571-5.4.4.62-005" "REQ-29571-5.4.4.62-006"]
def TnapId.validInContext (t : TnapId) (ctx : TnapAccessContext) : Bool :=
  t.valid &&
  (!ctx.trustedWlanAccess || t.ssId.isSome) &&
  (!(ctx.trustedWlanAccess && ctx.bssidAvailable) || t.bssId.isSome) &&
  (!((ctx.trustedWlanAccess && ctx.civicAddressAvailable) || ctx.ueBehind5gRgTrustedWlan) ||
    t.civicAddress.isSome)

/-- Availability context for `TwapId` (clause 5.4.4.64). -/
structure TwapAvailabilityContext where
  /-- Whether the AP BSSID is available. -/
  bssidAvailable : Bool
  /-- Whether civic address information is available. -/
  civicAddressAvailable : Bool
  deriving DecidableEq, Repr

/-- Clause 5.4.4.64 (Table 5.4.4.64-1): `TwapId`.
(The internal RFC 5580 attribute encoding of `civicAddress` is waived in
`WaiversSubscription2.md`.) -/
@[req "REQ-29571-5.4.4.64-001" "REQ-29571-5.4.4.64-003" "REQ-29571-5.4.4.64-005"]
structure TwapId where
  /-- Mandatory SSID of the access point (IEEE Std 802.11-2012). -/
  ssId : String
  /-- Optional BSSID of the access point. -/
  bssId : Option String := none
  /-- Optional base64-encoded civic address bytes of the TWAP. -/
  civicAddress : Option Bytes := none
  deriving DecidableEq, Repr

/-- Format validity predicate for `TwapId`. -/
@[req "REQ-29571-5.4.4.64-001"]
def TwapId.valid (t : TwapId) : Bool :=
  !t.ssId.isEmpty &&
  optValid t.bssId (fun s => !s.isEmpty) &&
  optValid t.civicAddress isValidBytes

/-- Validity and conditional presence check for `TwapId`. -/
@[req "REQ-29571-5.4.4.64-002" "REQ-29571-5.4.4.64-004"]
def TwapId.validInContext (t : TwapId) (ctx : TwapAvailabilityContext) : Bool :=
  t.valid &&
  (!ctx.bssidAvailable || t.bssId.isSome) &&
  (!ctx.civicAddressAvailable || t.civicAddress.isSome)

/-! ## Clauses 5.4.4.66 and 5.4.4.67: `SnssaiExtension` and `SdRange` -/

/-- Clause 5.4.4.67 (Table 5.4.4.67-1): `SdRange`.
The spec attribute `end` is named `endSd` because `end` is a Lean keyword. -/
@[req "REQ-29571-5.4.4.67-001" "REQ-29571-5.4.4.67-002"]
structure SdRange where
  /-- Start of the SD range (6 hexadecimal digits). -/
  start : String
  /-- End of the SD range (6 hexadecimal digits). -/
  endSd : String
  deriving DecidableEq, Repr

/-- Validates that both endpoints of `SdRange` match the 6-hex-digit SD format. -/
@[req "REQ-29571-5.4.4.67-001" "REQ-29571-5.4.4.67-002"]
def SdRange.valid (r : SdRange) : Bool :=
  Sub2Deps.isValidSd r.start && Sub2Deps.isValidSd r.endSd

/-- Checks whether `start ≤ endSd` numerically as 24-bit hexadecimal values. -/
def SdRange.ordered (r : SdRange) : Bool :=
  match Sub2Deps.sdToNat? r.start, Sub2Deps.sdToNat? r.endSd with
  | some s, some e => s ≤ e
  | _, _ => false

/-- Checks whether a valid SD value falls within the inclusive range `[start, endSd]`. -/
def SdRange.containsSd (r : SdRange) (sd : String) : Bool :=
  match Sub2Deps.sdToNat? r.start, Sub2Deps.sdToNat? r.endSd, Sub2Deps.sdToNat? sd with
  | some s, some e, some v => s ≤ v && v ≤ e
  | _, _, _ => false

/-- Clause 5.4.4.66 (Table 5.4.4.66-1): `SnssaiExtension`. -/
@[req "REQ-29571-5.4.4.66-001" "REQ-29571-5.4.4.66-002"]
structure SnssaiExtension where
  /-- Optional non-empty list of supported SD ranges (`1..N`). -/
  sdRanges : Option (List SdRange) := none
  /-- When present, must be `true` to indicate all SD values are supported. -/
  wildcardSd : Option Bool := none
  deriving DecidableEq, Repr

/-- Validity predicate for `SnssaiExtension`:
* `sdRanges` and `wildcardSd` are mutually exclusive (Table 5.4.4.66-1 note 1);
* `sdRanges`, when present, is non-empty and contains valid ranges;
* `wildcardSd`, when present, is set to `true`. -/
@[req "REQ-29571-5.4.4.66-001" "REQ-29571-5.4.4.66-002"]
def SnssaiExtension.valid (ext : SnssaiExtension) : Bool :=
  !(ext.sdRanges.isSome && ext.wildcardSd.isSome) &&
  optNonEmptyListValid ext.sdRanges SdRange.valid &&
  optValid ext.wildcardSd (fun b => b == true)

/-- Checks whether an SD value (including `"FFFFFF"` sentinel) is supported by `ext`. -/
def SnssaiExtension.supportsSd (ext : SnssaiExtension) (sd : String) : Bool :=
  if !Sub2Deps.isValidSd sd then false
  else
    match ext.wildcardSd, ext.sdRanges with
    | some true, none => true
    | none, some rs => rs.any (fun r => r.containsSd sd)
    | _, _ => false

/-! ## Clause 5.4.4.68: `ProseServiceAuth` -/

/-- Availability context for all 19 ProSe authorization attributes (clause 5.4.4.68). -/
structure ProseServiceAuthAvailability where
  proseDirectDiscoveryAuthAvailable : Bool
  proseDirectCommunicationAuthAvailable : Bool
  proseL2RelayAuthAvailable : Bool
  proseL3RelayAuthAvailable : Bool
  proseL2RemoteAuthAvailable : Bool
  proseL3RemoteAuthAvailable : Bool
  proseMultipathComL2RemoteAuthAvailable : Bool
  proseL2UeRelayAuthAvailable : Bool
  proseL3UeRelayAuthAvailable : Bool
  proseL2EndAuthAvailable : Bool
  proseL3EndAuthAvailable : Bool
  proseL3IntermediateRelayAuthAvailable : Bool
  proseL3RemoteMultihopAuthAvailable : Bool
  proseL3RelayMultihopAuthAvailable : Bool
  proseL3UeRelayMultihopAuthAvailable : Bool
  proseL3EndMultihopAuthAvailable : Bool
  proseL2IntermediateRelayAuthAvailable : Bool
  proseL2RemoteMultihopAuthAvailable : Bool
  proseL2RelayMultihopAuthAvailable : Bool
  deriving DecidableEq, Repr

/-- Clause 5.4.4.68 (Table 5.4.4.68-1): `ProseServiceAuth`. -/
structure ProseServiceAuth where
  /-- Authorization for ProSe Direct Discovery. -/
  proseDirectDiscoveryAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization for ProSe Direct Communication. -/
  proseDirectCommunicationAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization to act as 5G ProSe Layer-2 UE-to-Network Relay. -/
  proseL2RelayAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization to act as 5G ProSe Layer-3 UE-to-Network Relay. -/
  proseL3RelayAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization to act as 5G ProSe Layer-2 Remote UE. -/
  proseL2RemoteAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization to act as 5G ProSe Layer-3 Remote UE. -/
  proseL3RemoteAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization for multi-path communication via Uu and L2 UE-to-Network Relay. -/
  proseMultipathComL2RemoteAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization to act as 5G ProSe Layer-2 UE-to-UE Relay. -/
  proseL2UeRelayAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization to act as 5G ProSe Layer-3 UE-to-UE Relay. -/
  proseL3UeRelayAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization to act as 5G ProSe Layer-2 End UE. -/
  proseL2EndAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization to act as 5G ProSe Layer-3 End UE. -/
  proseL3EndAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization to act as 5G ProSe Layer-3 Intermediate UE-to-Network Relay. -/
  proseL3IntermediateRelayAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization as L3 Remote UE supporting Multi-hop L3 UE-to-Network Relay. -/
  proseL3RemoteMultihopAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization as L3 UE-to-Network Relay supporting Multi-hop L3 UE-to-Network Relay. -/
  proseL3RelayMultihopAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization as L3 UE-to-UE Relay supporting Multi-hop L3 UE-to-UE Relay. -/
  proseL3UeRelayMultihopAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization as L3 End UE supporting Multi-hop L3 UE-to-UE Relay. -/
  proseL3EndMultihopAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization to act as 5G ProSe Layer-2 Intermediate UE-to-Network Relay. -/
  proseL2IntermediateRelayAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization as L2 Remote UE supporting Multi-hop L2 UE-to-Network Relay. -/
  proseL2RemoteMultihopAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization as L2 UE-to-Network Relay supporting Multi-hop L2 UE-to-Network Relay. -/
  proseL2RelayMultihopAuth : Option Sub2Deps.UeAuth := none
  deriving DecidableEq, Repr

/-- Checks whether the UE is authorized for ProSe Direct Discovery. -/
@[req "REQ-29571-5.4.4.68-002"]
def ProseServiceAuth.isDirectDiscoveryAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseDirectDiscoveryAuth == some .authorized

/-- Checks whether the UE is authorized for ProSe Direct Communication. -/
@[req "REQ-29571-5.4.4.68-004"]
def ProseServiceAuth.isDirectCommunicationAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseDirectCommunicationAuth == some .authorized

/-- Checks whether the UE is authorized to act as 5G ProSe L2 UE-to-Network Relay. -/
@[req "REQ-29571-5.4.4.68-006"]
def ProseServiceAuth.isL2RelayAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseL2RelayAuth == some .authorized

/-- Checks whether the UE is authorized to act as 5G ProSe L3 UE-to-Network Relay. -/
@[req "REQ-29571-5.4.4.68-008"]
def ProseServiceAuth.isL3RelayAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseL3RelayAuth == some .authorized

/-- Checks whether the UE is authorized to act as 5G ProSe L2 Remote UE. -/
@[req "REQ-29571-5.4.4.68-010"]
def ProseServiceAuth.isL2RemoteAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseL2RemoteAuth == some .authorized

/-- Checks whether the UE is authorized to act as 5G ProSe L3 Remote UE. -/
@[req "REQ-29571-5.4.4.68-012"]
def ProseServiceAuth.isL3RemoteAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseL3RemoteAuth == some .authorized

/-- Checks whether the UE is authorized for multi-path Uu + L2 relay communication. -/
@[req "REQ-29571-5.4.4.68-014"]
def ProseServiceAuth.isMultipathComL2RemoteAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseMultipathComL2RemoteAuth == some .authorized

/-- Checks whether the UE is authorized to act as 5G ProSe L2 UE-to-UE Relay. -/
@[req "REQ-29571-5.4.4.68-016"]
def ProseServiceAuth.isL2UeRelayAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseL2UeRelayAuth == some .authorized

/-- Checks whether the UE is authorized to act as 5G ProSe L3 UE-to-UE Relay. -/
@[req "REQ-29571-5.4.4.68-018"]
def ProseServiceAuth.isL3UeRelayAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseL3UeRelayAuth == some .authorized

/-- Checks whether the UE is authorized to act as 5G ProSe L2 End UE. -/
@[req "REQ-29571-5.4.4.68-020"]
def ProseServiceAuth.isL2EndAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseL2EndAuth == some .authorized

/-- Checks whether the UE is authorized to act as 5G ProSe L3 End UE. -/
@[req "REQ-29571-5.4.4.68-022"]
def ProseServiceAuth.isL3EndAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseL3EndAuth == some .authorized

/-- Checks whether the UE is authorized as 5G ProSe L3 Intermediate UE-to-Network Relay. -/
@[req "REQ-29571-5.4.4.68-024"]
def ProseServiceAuth.isL3IntermediateRelayAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseL3IntermediateRelayAuth == some .authorized

/-- Checks whether the UE is authorized as L3 Remote UE supporting Multi-hop L3 U2N Relay. -/
@[req "REQ-29571-5.4.4.68-026"]
def ProseServiceAuth.isL3RemoteMultihopAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseL3RemoteMultihopAuth == some .authorized

/-- Checks whether the UE is authorized as L3 U2N Relay supporting Multi-hop L3 U2N Relay. -/
@[req "REQ-29571-5.4.4.68-028"]
def ProseServiceAuth.isL3RelayMultihopAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseL3RelayMultihopAuth == some .authorized

/-- Checks whether the UE is authorized as L3 U2U Relay supporting Multi-hop L3 U2U Relay. -/
@[req "REQ-29571-5.4.4.68-030"]
def ProseServiceAuth.isL3UeRelayMultihopAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseL3UeRelayMultihopAuth == some .authorized

/-- Checks whether the UE is authorized as L3 End UE supporting Multi-hop L3 U2U Relay. -/
@[req "REQ-29571-5.4.4.68-032"]
def ProseServiceAuth.isL3EndMultihopAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseL3EndMultihopAuth == some .authorized

/-- Checks whether the UE is authorized as 5G ProSe L2 Intermediate UE-to-Network Relay. -/
@[req "REQ-29571-5.4.4.68-034"]
def ProseServiceAuth.isL2IntermediateRelayAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseL2IntermediateRelayAuth == some .authorized

/-- Checks whether the UE is authorized as L2 Remote UE supporting Multi-hop L2 U2N Relay. -/
@[req "REQ-29571-5.4.4.68-036"]
def ProseServiceAuth.isL2RemoteMultihopAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseL2RemoteMultihopAuth == some .authorized

/-- Checks whether the UE is authorized as L2 U2N Relay supporting Multi-hop L2 U2N Relay. -/
@[req "REQ-29571-5.4.4.68-038"]
def ProseServiceAuth.isL2RelayMultihopAuthorized (a : ProseServiceAuth) : Bool :=
  a.proseL2RelayMultihopAuth == some .authorized

/-- Requires `proseDirectDiscoveryAuth` when available. -/
@[req "REQ-29571-5.4.4.68-001"]
def ProseServiceAuth.directDiscoveryPresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseDirectDiscoveryAuthAvailable || a.proseDirectDiscoveryAuth.isSome

/-- Requires `proseDirectCommunicationAuth` when available. -/
@[req "REQ-29571-5.4.4.68-003"]
def ProseServiceAuth.directCommunicationPresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseDirectCommunicationAuthAvailable || a.proseDirectCommunicationAuth.isSome

/-- Requires `proseL2RelayAuth` when available. -/
@[req "REQ-29571-5.4.4.68-005"]
def ProseServiceAuth.l2RelayPresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseL2RelayAuthAvailable || a.proseL2RelayAuth.isSome

/-- Requires `proseL3RelayAuth` when available. -/
@[req "REQ-29571-5.4.4.68-007"]
def ProseServiceAuth.l3RelayPresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseL3RelayAuthAvailable || a.proseL3RelayAuth.isSome

/-- Requires `proseL2RemoteAuth` when available. -/
@[req "REQ-29571-5.4.4.68-009"]
def ProseServiceAuth.l2RemotePresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseL2RemoteAuthAvailable || a.proseL2RemoteAuth.isSome

/-- Requires `proseL3RemoteAuth` when available. -/
@[req "REQ-29571-5.4.4.68-011"]
def ProseServiceAuth.l3RemotePresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseL3RemoteAuthAvailable || a.proseL3RemoteAuth.isSome

/-- Requires `proseMultipathComL2RemoteAuth` when available. -/
@[req "REQ-29571-5.4.4.68-013"]
def ProseServiceAuth.multipathComL2RemotePresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseMultipathComL2RemoteAuthAvailable || a.proseMultipathComL2RemoteAuth.isSome

/-- Requires `proseL2UeRelayAuth` when available. -/
@[req "REQ-29571-5.4.4.68-015"]
def ProseServiceAuth.l2UeRelayPresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseL2UeRelayAuthAvailable || a.proseL2UeRelayAuth.isSome

/-- Requires `proseL3UeRelayAuth` when available. -/
@[req "REQ-29571-5.4.4.68-017"]
def ProseServiceAuth.l3UeRelayPresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseL3UeRelayAuthAvailable || a.proseL3UeRelayAuth.isSome

/-- Requires `proseL2EndAuth` when available. -/
@[req "REQ-29571-5.4.4.68-019"]
def ProseServiceAuth.l2EndPresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseL2EndAuthAvailable || a.proseL2EndAuth.isSome

/-- Requires `proseL3EndAuth` when available. -/
@[req "REQ-29571-5.4.4.68-021"]
def ProseServiceAuth.l3EndPresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseL3EndAuthAvailable || a.proseL3EndAuth.isSome

/-- Requires `proseL3IntermediateRelayAuth` when available. -/
@[req "REQ-29571-5.4.4.68-023"]
def ProseServiceAuth.l3IntermediateRelayPresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseL3IntermediateRelayAuthAvailable || a.proseL3IntermediateRelayAuth.isSome

/-- Requires `proseL3RemoteMultihopAuth` when available. -/
@[req "REQ-29571-5.4.4.68-025"]
def ProseServiceAuth.l3RemoteMultihopPresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseL3RemoteMultihopAuthAvailable || a.proseL3RemoteMultihopAuth.isSome

/-- Requires `proseL3RelayMultihopAuth` when available. -/
@[req "REQ-29571-5.4.4.68-027"]
def ProseServiceAuth.l3RelayMultihopPresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseL3RelayMultihopAuthAvailable || a.proseL3RelayMultihopAuth.isSome

/-- Requires `proseL3UeRelayMultihopAuth` when available. -/
@[req "REQ-29571-5.4.4.68-029"]
def ProseServiceAuth.l3UeRelayMultihopPresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseL3UeRelayMultihopAuthAvailable || a.proseL3UeRelayMultihopAuth.isSome

/-- Requires `proseL3EndMultihopAuth` when available. -/
@[req "REQ-29571-5.4.4.68-031"]
def ProseServiceAuth.l3EndMultihopPresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseL3EndMultihopAuthAvailable || a.proseL3EndMultihopAuth.isSome

/-- Requires `proseL2IntermediateRelayAuth` when available. -/
@[req "REQ-29571-5.4.4.68-033"]
def ProseServiceAuth.l2IntermediateRelayPresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseL2IntermediateRelayAuthAvailable || a.proseL2IntermediateRelayAuth.isSome

/-- Requires `proseL2RemoteMultihopAuth` when available. -/
@[req "REQ-29571-5.4.4.68-035"]
def ProseServiceAuth.l2RemoteMultihopPresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseL2RemoteMultihopAuthAvailable || a.proseL2RemoteMultihopAuth.isSome

/-- Requires `proseL2RelayMultihopAuth` when available. -/
@[req "REQ-29571-5.4.4.68-037"]
def ProseServiceAuth.l2RelayMultihopPresent (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  !ctx.proseL2RelayMultihopAuthAvailable || a.proseL2RelayMultihopAuth.isSome

/-- Conditional presence check for `ProseServiceAuth`: every available attribute must be present. -/
def ProseServiceAuth.validInContext (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) : Bool :=
  a.directDiscoveryPresent ctx &&
  a.directCommunicationPresent ctx &&
  a.l2RelayPresent ctx &&
  a.l3RelayPresent ctx &&
  a.l2RemotePresent ctx &&
  a.l3RemotePresent ctx &&
  a.multipathComL2RemotePresent ctx &&
  a.l2UeRelayPresent ctx &&
  a.l3UeRelayPresent ctx &&
  a.l2EndPresent ctx &&
  a.l3EndPresent ctx &&
  a.l3IntermediateRelayPresent ctx &&
  a.l3RemoteMultihopPresent ctx &&
  a.l3RelayMultihopPresent ctx &&
  a.l3UeRelayMultihopPresent ctx &&
  a.l3EndMultihopPresent ctx &&
  a.l2IntermediateRelayPresent ctx &&
  a.l2RemoteMultihopPresent ctx &&
  a.l2RelayMultihopPresent ctx

/-- When ProSe Direct Discovery authorization is available, `validInContext` guarantees presence. -/
@[req "REQ-29571-5.4.4.68-001"]
theorem ProseServiceAuth.validInContext_directDiscovery (a : ProseServiceAuth)
    (ctx : ProseServiceAuthAvailability) (hAvail : ctx.proseDirectDiscoveryAuthAvailable = true)
    (h : a.validInContext ctx = true) : a.proseDirectDiscoveryAuth.isSome = true := by
  unfold ProseServiceAuth.validInContext ProseServiceAuth.directDiscoveryPresent at h
  simp only [Bool.and_eq_true, hAvail, Bool.not_true, Bool.false_or] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

/-! ## Clauses 5.4.4.71 and 5.4.4.69: `IpAddr` and `EcsServerAddr` -/

/-- Clause 5.4.4.71 (Table 5.4.4.71-1): `IpAddr`. -/
@[req "REQ-29571-5.4.4.71-001" "REQ-29571-5.4.4.71-002" "REQ-29571-5.4.4.71-003"]
structure IpAddr where
  /-- Optional IPv4 address. -/
  ipv4Addr : Option Ipv4Addr := none
  /-- Optional IPv6 address. -/
  ipv6Addr : Option Ipv6Addr := none
  /-- Optional IPv6 prefix. -/
  ipv6Prefix : Option Ipv6Prefix := none
  deriving DecidableEq, Repr

/-- Validity predicate for `IpAddr`: exactly one of `ipv4Addr`, `ipv6Addr`, `ipv6Prefix`
must be present (Table 5.4.4.71-1 note), and it must pass its format validator. -/
@[req "REQ-29571-5.4.4.71-001" "REQ-29571-5.4.4.71-002" "REQ-29571-5.4.4.71-003"]
def IpAddr.valid (a : IpAddr) : Bool :=
  let count :=
    (if a.ipv4Addr.isSome then 1 else 0) +
    (if a.ipv6Addr.isSome then 1 else 0) +
    (if a.ipv6Prefix.isSome then 1 else 0)
  count == 1 &&
  optValid a.ipv4Addr isValidIpv4Addr &&
  optValid a.ipv6Addr isValidIpv6Addr &&
  optValid a.ipv6Prefix isValidIpv6Prefix

/-- Availability context for `EcsServerAddr` (clause 5.4.4.69). -/
structure EcsServerAddrContext where
  ecsFqdnListAvailable : Bool
  ecsIpAddressListAvailable : Bool
  ecsUriListAvailable : Bool
  ecsProviderIdAvailable : Bool
  deriving DecidableEq, Repr

/-- Clause 5.4.4.69 (Table 5.4.4.69-1): `EcsServerAddr`. -/
@[req "REQ-29571-5.4.4.69-002" "REQ-29571-5.4.4.69-004"
      "REQ-29571-5.4.4.69-006" "REQ-29571-5.4.4.69-008"]
structure EcsServerAddr where
  /-- Optional list of Edge Configuration Server FQDNs (`1..N`). -/
  ecsFqdnList : Option (List Fqdn) := none
  /-- Optional list of Edge Configuration Server IP addresses (`1..N`). -/
  ecsIpAddressList : Option (List IpAddr) := none
  /-- Optional list of Edge Configuration Server URIs (`1..N`). -/
  ecsUriList : Option (List Uri) := none
  /-- Optional identifier of the Edge Configuration Server Provider. -/
  ecsProviderId : Option String := none
  deriving DecidableEq, Repr

/-- Cardinality and format validity predicate for `EcsServerAddr`. -/
@[req "REQ-29571-5.4.4.69-002" "REQ-29571-5.4.4.69-004"
      "REQ-29571-5.4.4.69-006" "REQ-29571-5.4.4.69-008"]
def EcsServerAddr.valid (e : EcsServerAddr) : Bool :=
  optNonEmptyListValid e.ecsFqdnList isValidFqdn &&
  optNonEmptyListValid e.ecsIpAddressList IpAddr.valid &&
  optNonEmptyListValid e.ecsUriList isValidUri &&
  optValid e.ecsProviderId (fun s => !s.isEmpty)

/-- Validity and conditional presence check for `EcsServerAddr`. -/
@[req "REQ-29571-5.4.4.69-001" "REQ-29571-5.4.4.69-003"
      "REQ-29571-5.4.4.69-005" "REQ-29571-5.4.4.69-007"]
def EcsServerAddr.validInContext (e : EcsServerAddr) (ctx : EcsServerAddrContext) : Bool :=
  e.valid &&
  (!ctx.ecsFqdnListAvailable || e.ecsFqdnList.isSome) &&
  (!ctx.ecsIpAddressListAvailable || e.ecsIpAddressList.isSome) &&
  (!ctx.ecsUriListAvailable || e.ecsUriList.isSome) &&
  (!ctx.ecsProviderIdAvailable || e.ecsProviderId.isSome)

/-! ## Clause 5.4.4.72: `SACInfo` -/

/-- Usage mode of `SACInfo` (clause 5.4.4.72). -/
inductive SACUsage where
  | configureThreshold
  | reportStatus
  | reportThreshold
  deriving DecidableEq, Repr

/-- Context for validating `SACInfo` presence rules (clause 5.4.4.72). -/
structure SACContext where
  usage : SACUsage
  uesThresholdWasNumeric : Bool := false
  uesThresholdWasPercent : Bool := false
  pduSessThresholdWasNumeric : Bool := false
  pduSessThresholdWasPercent : Bool := false
  deriving DecidableEq, Repr

/-- Clause 5.4.4.72 (Table 5.4.4.72-1): `SACInfo`. -/
structure SACInfo where
  /-- Numerical threshold or count of registered UEs. -/
  numericValNumUes : Option Int := none
  /-- Numerical threshold or count of established PDU sessions. -/
  numericValNumPduSess : Option Int := none
  /-- Percentage (`0..100`) threshold or count of registered UEs. -/
  percValueNumUes : Option Int := none
  /-- Percentage (`0..100`) threshold or count of established PDU sessions. -/
  percValueNumPduSess : Option Int := none
  /-- Whether UE counts reflect UEs with at least one PDU session (`false` when absent). -/
  uesWithPduSessionInd : Option Bool := none
  deriving DecidableEq, Repr

/-- Range validity for `numericValNumUes` (non-negative threshold or current UE count). -/
@[req "REQ-29571-5.4.4.72-001" "REQ-29571-5.4.4.72-002" "REQ-29571-5.4.4.72-003"]
def SACInfo.numUesValid (s : SACInfo) : Bool :=
  optValid s.numericValNumUes (fun n => 0 ≤ n)

/-- Range validity for `numericValNumPduSess` (non-negative threshold or current PDU session count). -/
@[req "REQ-29571-5.4.4.72-005" "REQ-29571-5.4.4.72-006" "REQ-29571-5.4.4.72-007"]
def SACInfo.numPduSessValid (s : SACInfo) : Bool :=
  optValid s.numericValNumPduSess (fun n => 0 ≤ n)

/-- Range validity for `percValueNumUes` (`0..100` percentage threshold or current UE share). -/
@[req "REQ-29571-5.4.4.72-009" "REQ-29571-5.4.4.72-010" "REQ-29571-5.4.4.72-011"]
def SACInfo.percUesValid (s : SACInfo) : Bool :=
  optValid s.percValueNumUes (fun p => 0 ≤ p && p ≤ 100)

/-- Range validity for `percValueNumPduSess` (`0..100` percentage threshold or current PDU session share). -/
@[req "REQ-29571-5.4.4.72-013" "REQ-29571-5.4.4.72-014" "REQ-29571-5.4.4.72-015"]
def SACInfo.percPduSessValid (s : SACInfo) : Bool :=
  optValid s.percValueNumPduSess (fun p => 0 ≤ p && p ≤ 100)

/-- Range validity predicate for `SACInfo`: non-negative counts and percentages in `[0, 100]`. -/
@[req "REQ-29571-5.4.4.72-010" "REQ-29571-5.4.4.72-014"]
def SACInfo.valid (s : SACInfo) : Bool :=
  s.numUesValid &&
  s.numPduSessValid &&
  s.percUesValid &&
  s.percPduSessValid

/-- Requires `numericValNumUes` for threshold-based reporting when configured numerically. -/
@[req "REQ-29571-5.4.4.72-004"]
def SACInfo.uesNumericReportOk (s : SACInfo) (ctx : SACContext) : Bool :=
  match ctx.usage with
  | .reportThreshold => !ctx.uesThresholdWasNumeric || s.numericValNumUes.isSome
  | _ => true

/-- Requires `numericValNumPduSess` for threshold-based reporting when configured numerically. -/
@[req "REQ-29571-5.4.4.72-008"]
def SACInfo.pduSessNumericReportOk (s : SACInfo) (ctx : SACContext) : Bool :=
  match ctx.usage with
  | .reportThreshold => !ctx.pduSessThresholdWasNumeric || s.numericValNumPduSess.isSome
  | _ => true

/-- Requires `percValueNumUes` for threshold-based reporting when configured as percentage. -/
@[req "REQ-29571-5.4.4.72-012"]
def SACInfo.uesPercentReportOk (s : SACInfo) (ctx : SACContext) : Bool :=
  match ctx.usage with
  | .reportThreshold => !ctx.uesThresholdWasPercent || s.percValueNumUes.isSome
  | _ => true

/-- Requires `percValueNumPduSess` for threshold-based reporting when configured as percentage. -/
@[req "REQ-29571-5.4.4.72-016"]
def SACInfo.pduSessPercentReportOk (s : SACInfo) (ctx : SACContext) : Bool :=
  match ctx.usage with
  | .reportThreshold => !ctx.pduSessThresholdWasPercent || s.percValueNumPduSess.isSome
  | _ => true

/-- Checks that `uesWithPduSessionInd` is only present when reporting status with a UE count/percentage. -/
@[req "REQ-29571-5.4.4.72-017"]
def SACInfo.uesWithPduSessionIndContextOk (s : SACInfo) (ctx : SACContext) : Bool :=
  if s.uesWithPduSessionInd.isSome then
    ctx.usage == .reportStatus && (s.numericValNumUes.isSome || s.percValueNumUes.isSome)
  else true

/-- Context-sensitive presence checks for `SACInfo`. -/
def SACInfo.validInContext (s : SACInfo) (ctx : SACContext) : Bool :=
  s.valid &&
  s.uesNumericReportOk ctx &&
  s.pduSessNumericReportOk ctx &&
  s.uesPercentReportOk ctx &&
  s.pduSessPercentReportOk ctx &&
  s.uesWithPduSessionIndContextOk ctx

/-- Interprets `uesWithPduSessionInd` (`false` default: registered UEs; `true`: UEs with at
least one PDU session/PDN connection). -/
@[req "REQ-29571-5.4.4.72-018"]
def SACInfo.reportsUesWithPduSession (s : SACInfo) : Bool :=
  s.uesWithPduSessionInd.getD false

/-- When `uesWithPduSessionInd` is absent, `reportsUesWithPduSession` defaults to `false`. -/
@[req "REQ-29571-5.4.4.72-018"]
theorem SACInfo.reportsUesWithPduSession_none (s : SACInfo)
    (h : s.uesWithPduSessionInd = none) : s.reportsUesWithPduSession = false := by
  simp [SACInfo.reportsUesWithPduSession, h]

/-! ## Clause 5.4.4.74: `SpatialValidityCond` -/

/-- Clause 5.4.4.74 (Table 5.4.4.74-1): `SpatialValidityCond`. -/
@[req "REQ-29571-5.4.4.74-002" "REQ-29571-5.4.4.74-003"]
structure SpatialValidityCond where
  /-- Optional non-empty list of TAIs (`1..N`). -/
  trackingAreaList : Option (List Sub2Deps.Tai) := none
  /-- Optional non-empty list of MCCs (`1..N`). -/
  countries : Option (List Sub2Deps.Mcc) := none
  /-- Optional Geographical Service Area (TS 23.558 clause 7.3.3.3). -/
  geographicalServiceArea : Option Sub2Deps.GeoServiceArea := none
  deriving DecidableEq, Repr

/-- Cardinality and element validity predicate for `SpatialValidityCond`. -/
@[req "REQ-29571-5.4.4.74-002" "REQ-29571-5.4.4.74-003"]
def SpatialValidityCond.valid (c : SpatialValidityCond) : Bool :=
  optNonEmptyListValid c.trackingAreaList Sub2Deps.Tai.valid &&
  optNonEmptyListValid c.countries Sub2Deps.isValidMcc &&
  optValid c.geographicalServiceArea Sub2Deps.GeoServiceArea.valid

/-- Validity and conditional presence check for `SpatialValidityCond`. -/
@[req "REQ-29571-5.4.4.74-001"]
def SpatialValidityCond.validInContext (c : SpatialValidityCond)
    (trackingAreaListAvailable : Bool) : Bool :=
  c.valid && (!trackingAreaListAvailable || c.trackingAreaList.isSome)

/-! ## Clause 5.4.4.77: `PcfUeCallbackInfo` -/

/-- Clause 5.4.4.77 (Table 5.4.4.77-1): `PcfUeCallbackInfo`.
(The exact `3gpp-Sbi-Binding` header syntax is defined in TS 29.500 clause 5.2.3.2.6
and waived in `WaiversSubscription2.md`.) -/
@[req "REQ-29571-5.4.4.77-001"]
structure PcfUeCallbackInfo where
  /-- Mandatory callback URI on the PCF for a UE. -/
  callbackUri : Uri
  /-- Optional binding indications value (without header name). -/
  bindingInfo : Option String := none
  deriving DecidableEq, Repr

/-- Format validity predicate for `PcfUeCallbackInfo`. -/
@[req "REQ-29571-5.4.4.77-001"]
def PcfUeCallbackInfo.valid (info : PcfUeCallbackInfo) : Bool :=
  isValidUri info.callbackUri &&
  optValid info.bindingInfo (fun s => !s.isEmpty)

/-- Validity and conditional presence check for `PcfUeCallbackInfo`. -/
@[req "REQ-29571-5.4.4.77-002"]
def PcfUeCallbackInfo.validInContext (info : PcfUeCallbackInfo)
    (bindingInfoAvailable : Bool) : Bool :=
  info.valid && (!bindingInfoAvailable || info.bindingInfo.isSome)

/-! ## Clause 5.4.4.78: `PduSessionInfo` -/

/-- Context for verifying DNN replacement in `PduSessionInfo` (clause 5.4.4.78). -/
structure PduSessionInfoContext where
  /-- Original DNN of the PDU session before replacement. -/
  originalDnn : Sub2Deps.Dnn
  /-- Optional DNN after DNN replacement when applicable. -/
  replacedDnn : Option Sub2Deps.Dnn := none
  deriving DecidableEq, Repr

/-- Clause 5.4.4.78 (Table 5.4.4.78-1): `PduSessionInfo`. -/
@[req "REQ-29571-5.4.4.78-001" "REQ-29571-5.4.4.78-002"]
structure PduSessionInfo where
  /-- S-NSSAI in the serving PLMN of the PDU session. -/
  snssai : Sub2Deps.Snssai
  /-- DNN (or replaced DNN when DNN replacement applies) of the PDU session. -/
  dnn : Sub2Deps.Dnn
  deriving DecidableEq, Repr

/-- Validity predicate for `PduSessionInfo`. -/
@[req "REQ-29571-5.4.4.78-001" "REQ-29571-5.4.4.78-002"]
def PduSessionInfo.valid (info : PduSessionInfo) : Bool :=
  info.snssai.valid && Sub2Deps.isValidDnn info.dnn

/-- Checks that `info.dnn` matches the replaced DNN when DNN replacement applies,
or the original DNN otherwise (case-insensitive per TS 29.571 clause 5.3.2). -/
@[req "REQ-29571-5.4.4.78-003"]
def PduSessionInfo.matchesContext (info : PduSessionInfo) (ctx : PduSessionInfoContext) : Bool :=
  info.valid &&
  match ctx.replacedDnn with
  | some newDnn => Sub2Deps.dnnEquiv info.dnn newDnn
  | none => Sub2Deps.dnnEquiv info.dnn ctx.originalDnn

/-! ## Clause 5.4.4.79: `EasIpReplacementInfo` -/

/-- Local mirror of TS 29.571 clause 5.4.4.80 `EasServerAddress`. -/
structure Sub2EasServerAddress where
  /-- IP address information. -/
  ip : IpAddr
  /-- IP port number. -/
  port : Uinteger
  deriving DecidableEq, Repr

/-- Validates an `EasServerAddress` (`ip` valid, `port` non-negative). -/
def Sub2EasServerAddress.valid (a : Sub2EasServerAddress) : Bool :=
  a.ip.valid && isValidUinteger a.port

/-- Clause 5.4.4.79 (Table 5.4.4.79-1): `EasIpReplacementInfo`. -/
@[req "REQ-29571-5.4.4.79-001" "REQ-29571-5.4.4.79-002"]
structure EasIpReplacementInfo where
  /-- Source EAS address used for traffic on the N3 side of the UPF(s). -/
  source : Sub2EasServerAddress
  /-- Target EAS address used for traffic on the N6 side of the UPF(s). -/
  target : Sub2EasServerAddress
  deriving DecidableEq, Repr

/-- Validity predicate for `EasIpReplacementInfo`. -/
@[req "REQ-29571-5.4.4.79-001" "REQ-29571-5.4.4.79-002"]
def EasIpReplacementInfo.valid (info : EasIpReplacementInfo) : Bool :=
  info.source.valid && info.target.valid

/-! ## Clauses 5.4.4.83 and 5.4.4.84: muting instructions and settings -/

/-- Clause 5.4.4.83 (Table 5.4.4.83-1): `MutingExceptionInstructions`. -/
@[req "REQ-29571-5.4.4.83-001" "REQ-29571-5.4.4.83-002"]
structure MutingExceptionInstructions where
  /-- Action applied to buffered notifications on exception while muted. -/
  bufferedNotifs : Option Sub2Deps.BufferedNotificationsAction := none
  /-- Action applied to the subscription on exception while muted. -/
  subscription : Option Sub2Deps.SubscriptionAction := none
  deriving DecidableEq, Repr

/-- Clause 5.4.4.84 (Table 5.4.4.84-1): `MutingNotificationsSettings`. -/
@[req "REQ-29571-5.4.4.84-001" "REQ-29571-5.4.4.84-002"]
structure MutingNotificationsSettings where
  /-- Maximum number of buffered notifications while muted. -/
  maxNoOfNotif : Option Int := none
  /-- Maximum buffering duration in seconds while muted. -/
  durationBufferedNotif : Option DurationSec := none
  deriving DecidableEq, Repr

/-- Validity predicate for `MutingNotificationsSettings`. -/
def MutingNotificationsSettings.valid (s : MutingNotificationsSettings) : Bool :=
  optValid s.maxNoOfNotif (fun n => 0 ≤ n) &&
  optValid s.durationBufferedNotif isValidDurationSec

/-- Returns `true` when buffering limits require applying `BufferedNotificationsAction`:
either `bufferedCount` strictly exceeds `maxNoOfNotif` or `elapsedSec` reaches
`durationBufferedNotif`. -/
@[req "REQ-29571-5.4.4.84-001" "REQ-29571-5.4.4.84-002"]
def MutingNotificationsSettings.shouldApplyBufferedAction
    (s : MutingNotificationsSettings) (bufferedCount : Int) (elapsedSec : DurationSec) : Bool :=
  let countExceeded :=
    match s.maxNoOfNotif with
    | some maxN => bufferedCount > maxN
    | none => false
  let durationReached :=
    match s.durationBufferedNotif with
    | some maxD => elapsedSec ≥ maxD
    | none => false
  countExceeded || durationReached

/-! ## Clause 5.4.4.85: `VplmnOffloadingInfo` -/

/-- Clause 5.4.4.85 (Table 5.4.4.85-1): `VplmnOffloadingInfo`. -/
@[req "REQ-29571-5.4.4.85-001" "REQ-29571-5.4.4.85-002"]
structure VplmnOffloadingInfo where
  /-- Optional offload identifier for the VPLMN offloading information. -/
  offloadIdentifier : Option Sub2Deps.OffloadIdentifier := none
  /-- Optional V-PLMN ID (when absent, the serving PLMN ID is assumed). -/
  vplmnId : Option Sub2Deps.PlmnId := none
  /-- Whether matching traffic is allowed (`true` default) or disallowed (`false`). -/
  allowedTraffic : Option Bool := none
  /-- Optional IPv4 address ranges (`1..N`). -/
  ipv4AddressRanges : Option (List Ipv4AddressRange) := none
  /-- Optional IPv4 address masks (`1..N`). -/
  ipv4AddrMasks : Option (List Ipv4AddrMask) := none
  /-- Optional IPv6 address ranges (`1..N`). -/
  ipv6AddressRanges : Option (List Ipv6AddressRange) := none
  /-- Optional IPv6 prefix ranges (`1..N`). -/
  ipv6PrefixRanges : Option (List Ipv6PrefixRange) := none
  /-- Optional FQDN list (`1..N`). -/
  fqdnList : Option (List Fqdn) := none
  /-- Optional FQDN pattern matching rules (`1..N`). -/
  fqdnPatterns : Option (List FqdnPatternMatchingRule) := none
  deriving DecidableEq, Repr

/-- Returns `true` if at least one traffic filter list is present in `VplmnOffloadingInfo`. -/
def VplmnOffloadingInfo.hasTrafficFilter (v : VplmnOffloadingInfo) : Bool :=
  v.ipv4AddressRanges.isSome || v.ipv4AddrMasks.isSome ||
  v.ipv6AddressRanges.isSome || v.ipv6PrefixRanges.isSome ||
  v.fqdnList.isSome || v.fqdnPatterns.isSome

/-- Effective `allowedTraffic` flag (`true` by default when absent). -/
@[req "REQ-29571-5.4.4.85-002"]
def VplmnOffloadingInfo.isAllowedTraffic (v : VplmnOffloadingInfo) : Bool :=
  v.allowedTraffic.getD true

/-- Resolves the effective V-PLMN ID, defaulting to `servingPlmnId` when absent. -/
@[req "REQ-29571-5.4.4.85-001"]
def VplmnOffloadingInfo.resolveVplmnId (v : VplmnOffloadingInfo)
    (servingPlmnId : Sub2Deps.PlmnId) : Sub2Deps.PlmnId :=
  v.vplmnId.getD servingPlmnId

/-- Validity predicate for `VplmnOffloadingInfo` checking formats, `1..N` cardinalities,
and the Table 5.4.4.85-1 note requiring at least one filter when `allowedTraffic = some false`. -/
def VplmnOffloadingInfo.valid (v : VplmnOffloadingInfo) : Bool :=
  optValid v.offloadIdentifier Sub2Deps.isValidOffloadIdentifier &&
  optValid v.vplmnId Sub2Deps.PlmnId.valid &&
  optNonEmptyListValid v.ipv4AddressRanges Ipv4AddressRange.valid &&
  optNonEmptyListValid v.ipv4AddrMasks isValidIpv4AddrMask &&
  optNonEmptyListValid v.ipv6AddressRanges Ipv6AddressRange.valid &&
  optNonEmptyListValid v.ipv6PrefixRanges Ipv6PrefixRange.valid &&
  optNonEmptyListValid v.fqdnList isValidFqdn &&
  optNonEmptyListValid v.fqdnPatterns FqdnPatternMatchingRule.valid &&
  (if v.allowedTraffic == some false then v.hasTrafficFilter else true)

/-! ## Clause 5.4.4.86: `PartiallyAllowedSnssai` -/

/-- Clause 5.4.4.86 (Table 5.4.4.86-1): `PartiallyAllowedSnssai`. -/
@[req "REQ-29571-5.4.4.86-001" "REQ-29571-5.4.4.86-002"]
structure PartiallyAllowedSnssai where
  /-- S-NSSAI that is partially allowed in the Registration Area. -/
  snssai : Sub2Deps.Snssai
  /-- Non-empty list of TAIs (`1..N`) where the S-NSSAI is allowed. -/
  allowedTaiList : List Sub2Deps.Tai
  deriving DecidableEq, Repr

/-- Validity predicate for `PartiallyAllowedSnssai`. -/
@[req "REQ-29571-5.4.4.86-001" "REQ-29571-5.4.4.86-002"]
def PartiallyAllowedSnssai.valid (p : PartiallyAllowedSnssai) : Bool :=
  p.snssai.valid && !p.allowedTaiList.isEmpty && p.allowedTaiList.all Sub2Deps.Tai.valid

/-! ## Clause 5.4.4.87: `VarRepPeriod` -/

/-- Clause 5.4.4.87 (Table 5.4.4.87-1): `VarRepPeriod`. -/
@[req "REQ-29571-5.4.4.87-001"]
structure VarRepPeriod where
  /-- Period time in seconds for variable event reports. -/
  repPeriod : DurationSec
  /-- NF service producer load percentage (`0..100`) when load-based. -/
  percValueNfLoad : Option Uinteger := none
  deriving DecidableEq, Repr

/-- Validity predicate for `VarRepPeriod`. -/
def VarRepPeriod.valid (v : VarRepPeriod) : Bool :=
  isValidDurationSec v.repPeriod &&
  optValid v.percValueNfLoad (fun p => 0 ≤ p && p ≤ 100)

/-- Conditional presence check for `VarRepPeriod`. -/
@[req "REQ-29571-5.4.4.87-001"]
def VarRepPeriod.validInContext (v : VarRepPeriod) (loadBased : Bool) : Bool :=
  v.valid && (!loadBased || v.percValueNfLoad.isSome)

/-- Selects the `repPeriod` associated with the highest `percValueNfLoad ≤ currentLoad`
(Table 5.4.4.87-1 note). -/
def VarRepPeriod.selectRepPeriod (entries : List VarRepPeriod) (currentLoad : Int) :
    Option DurationSec :=
  let best := entries.foldl (fun acc e =>
    match e.percValueNfLoad with
    | none => acc
    | some thr =>
      if thr ≤ currentLoad then
        match acc with
        | none => some (thr, e.repPeriod)
        | some (bestThr, _) => if thr > bestThr then some (thr, e.repPeriod) else acc
      else acc) none
  best.map Prod.snd

/-! ## Clause 5.4.4.88: `RangingSlPosAuth` -/

/-- Availability context for `RangingSlPosAuth` (clause 5.4.4.88). -/
structure RangingSlPosAuthAvailability where
  rgSlPosPc5AuthAvailable : Bool
  rgSlPosLocAuthAvailable : Bool
  rgSlPosClientAuthAvailable : Bool
  rgSlPosServerAuthAvailable : Bool
  deriving DecidableEq, Repr

/-- Clause 5.4.4.88 (Table 5.4.4.88-1): `RangingSlPosAuth`. -/
@[req "REQ-29571-5.4.4.88-002" "REQ-29571-5.4.4.88-004"
      "REQ-29571-5.4.4.88-006" "REQ-29571-5.4.4.88-008"]
structure RangingSlPosAuth where
  /-- Authorization to perform Ranging/Sidelink Positioning over PC5. -/
  rgSlPosPc5Auth : Option Sub2Deps.UeAuth := none
  /-- Authorization to act as Located UE. -/
  rgSlPosLocAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization to act as SL Positioning Client UE. -/
  rgSlPosClientAuth : Option Sub2Deps.UeAuth := none
  /-- Authorization to act as SL Positioning Server UE. -/
  rgSlPosServerAuth : Option Sub2Deps.UeAuth := none
  deriving DecidableEq, Repr

/-- Conditional presence check for `RangingSlPosAuth`. -/
@[req "REQ-29571-5.4.4.88-001" "REQ-29571-5.4.4.88-003"
      "REQ-29571-5.4.4.88-005" "REQ-29571-5.4.4.88-007"]
def RangingSlPosAuth.validInContext (a : RangingSlPosAuth)
    (ctx : RangingSlPosAuthAvailability) : Bool :=
  (!ctx.rgSlPosPc5AuthAvailable || a.rgSlPosPc5Auth.isSome) &&
  (!ctx.rgSlPosLocAuthAvailable || a.rgSlPosLocAuth.isSome) &&
  (!ctx.rgSlPosClientAuthAvailable || a.rgSlPosClientAuth.isSome) &&
  (!ctx.rgSlPosServerAuthAvailable || a.rgSlPosServerAuth.isSome)

/-! ## Clauses 5.4.4.89 and 5.4.4.90: `NrA2xAuth` and `LteA2xAuth` -/

/-- Clause 5.4.4.89 (Table 5.4.4.89-1): `NrA2xAuth`. -/
@[req "REQ-29571-5.4.4.89-002"]
structure NrA2xAuth where
  /-- Whether the UE is authorized as UAV UE over NR A2X. -/
  uavUeAuth : Option Sub2Deps.UeAuth := none
  deriving DecidableEq, Repr

/-- Conditional presence check for `NrA2xAuth`. -/
@[req "REQ-29571-5.4.4.89-001"]
def NrA2xAuth.validInContext (a : NrA2xAuth) (uavUeAuthAvailable : Bool) : Bool :=
  !uavUeAuthAvailable || a.uavUeAuth.isSome

/-- Clause 5.4.4.90 (Table 5.4.4.90-1): `LteA2xAuth`. -/
@[req "REQ-29571-5.4.4.90-002"]
structure LteA2xAuth where
  /-- Whether the UE is authorized as UAV UE over LTE A2X. -/
  uavUeAuth : Option Sub2Deps.UeAuth := none
  deriving DecidableEq, Repr

/-- Conditional presence check for `LteA2xAuth`. -/
@[req "REQ-29571-5.4.4.90-001"]
def LteA2xAuth.validInContext (a : LteA2xAuth) (uavUeAuthAvailable : Bool) : Bool :=
  !uavUeAuthAvailable || a.uavUeAuth.isSome

/-! ## Clause 5.4.4.91: `SliceUsageControlInfo` -/

/-- Access type to which slice usage control timers apply (clause 5.4.4.91). -/
inductive SliceAccessScope where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- Clause 5.4.4.91 (Table 5.4.4.91-1): `SliceUsageControlInfo`. -/
structure SliceUsageControlInfo where
  /-- S-NSSAI to which the inactivity timers apply. -/
  sNssai : Sub2Deps.Snssai
  /-- Optional slice deregistration inactivity timer. -/
  deregInactTimer : Option DurationSec := none
  /-- Optional PDU session inactivity timer. -/
  sessInactTimer : Option DurationSec := none
  deriving DecidableEq, Repr

/-- Validity predicate for `SliceUsageControlInfo`: `sNssai` valid, timers non-negative,
and at least one of `deregInactTimer` or `sessInactTimer` present (Table 5.4.4.91-1 note). -/
def SliceUsageControlInfo.valid (info : SliceUsageControlInfo) : Bool :=
  info.sNssai.valid &&
  (info.deregInactTimer.isSome || info.sessInactTimer.isSome) &&
  optValid info.deregInactTimer isValidDurationSec &&
  optValid info.sessInactTimer isValidDurationSec

/-- Returns the deregistration inactivity timer applicable to `scope` (applies to both
3GPP and Non-3GPP accesses). -/
@[req "REQ-29571-5.4.4.91-001"]
def SliceUsageControlInfo.deregTimerFor (info : SliceUsageControlInfo)
    (_scope : SliceAccessScope) : Option DurationSec :=
  info.deregInactTimer

/-- Returns the PDU session inactivity timer applicable to `scope` (applies to both
3GPP and Non-3GPP accesses). -/
@[req "REQ-29571-5.4.4.91-002"]
def SliceUsageControlInfo.sessTimerFor (info : SliceUsageControlInfo)
    (_scope : SliceAccessScope) : Option DurationSec :=
  info.sessInactTimer

/-- Theorem stating `deregInactTimer` applies identically to both 3GPP and Non-3GPP access. -/
@[req "REQ-29571-5.4.4.91-001"]
theorem SliceUsageControlInfo.deregTimer_both_accesses (info : SliceUsageControlInfo) :
    info.deregTimerFor .threeGpp = info.deregTimerFor .nonThreeGpp := rfl

/-- Theorem stating `sessInactTimer` applies identically to both 3GPP and Non-3GPP access. -/
@[req "REQ-29571-5.4.4.91-002"]
theorem SliceUsageControlInfo.sessTimer_both_accesses (info : SliceUsageControlInfo) :
    info.sessTimerFor .threeGpp = info.sessTimerFor .nonThreeGpp := rfl

/-! ## Clause 5.4.4.94: `NtnTaiInfo` -/

/-- Clause 5.4.4.94 (Table 5.4.4.94-1): `NtnTaiInfo`. -/
@[req "REQ-29571-5.4.4.94-001"]
structure NtnTaiInfo where
  /-- Serving PLMN (or SNPN) identity. -/
  plmnId : Sub2Deps.PlmnIdNid
  /-- Non-empty TAC list received from satellite NG-RAN (`1..N`). -/
  tacList : List Sub2Deps.Tac
  /-- Optional Derived TAC received from satellite NG-RAN. -/
  derivedTac : Option Sub2Deps.Tac := none
  deriving DecidableEq, Repr

/-- Validity predicate for `NtnTaiInfo`. -/
def NtnTaiInfo.valid (info : NtnTaiInfo) : Bool :=
  info.plmnId.valid &&
  !info.tacList.isEmpty &&
  info.tacList.all Sub2Deps.isValidTac &&
  optValid info.derivedTac Sub2Deps.isValidTac

/-- Context check ensuring `derivedTac` is only present when a Derived TAC was received. -/
@[req "REQ-29571-5.4.4.94-001"]
def NtnTaiInfo.validInContext (info : NtnTaiInfo) (derivedTacReceived : Bool) : Bool :=
  info.valid && (!info.derivedTac.isSome || derivedTacReceived)

/-! ## Clause 5.4.4.95: `MitigationInfo` -/

/-- Clause 5.4.4.95 (Table 5.4.4.95-1): `MitigationInfo`. -/
@[req "REQ-29571-5.4.4.95-002" "REQ-29571-5.4.4.95-004"]
structure MitigationInfo where
  /-- Percentage (`0..100`) of registered UEs for Network Slice Replacement. -/
  percValueNumUes : Option Int := none
  /-- When present, must be `true` to indicate application to new UEs. -/
  newUesInd : Option Bool := none
  deriving DecidableEq, Repr

/-- Validity predicate for `MitigationInfo`: at least one field present (Table 5.4.4.95-1 note),
percentage in `[0, 100]`, and `newUesInd` set to `true` when present. -/
@[req "REQ-29571-5.4.4.95-002" "REQ-29571-5.4.4.95-004"]
def MitigationInfo.valid (m : MitigationInfo) : Bool :=
  (m.percValueNumUes.isSome || m.newUesInd.isSome) &&
  optValid m.percValueNumUes (fun p => 0 ≤ p && p ≤ 100) &&
  optValid m.newUesInd (fun b => b == true)

/-- Validity and conditional presence check for `MitigationInfo`. -/
@[req "REQ-29571-5.4.4.95-001" "REQ-29571-5.4.4.95-003"]
def MitigationInfo.validInContext (m : MitigationInfo)
    (percAvailable newUesAvailable : Bool) : Bool :=
  m.valid &&
  (!percAvailable || m.percValueNumUes.isSome) &&
  (!newUesAvailable || m.newUesInd.isSome)

/-! ## Clause 5.4.4.97: `LocalOffloadingManagementInfo` -/

/-- Clause 5.4.4.97 (Table 5.4.4.97-1): `LocalOffloadingManagementInfo`. -/
@[req "REQ-29571-5.4.4.97-001" "REQ-29571-5.4.4.97-002"]
structure LocalOffloadingManagementInfo where
  /-- Optional identifier uniquely identifying this info within a PLMN. -/
  offloadIdentifier : Option Sub2Deps.OffloadIdentifier := none
  /-- Whether matching traffic is allowed (`true` default) or disallowed (`false`). -/
  allowedTraffic : Option Bool := none
  /-- Optional IPv4 address ranges (`1..N`). -/
  ipv4AddressRanges : Option (List Ipv4AddressRange) := none
  /-- Optional IPv4 address masks (`1..N`). -/
  ipv4AddrMasks : Option (List Ipv4AddrMask) := none
  /-- Optional IPv6 address ranges (`1..N`). -/
  ipv6AddressRanges : Option (List Ipv6AddressRange) := none
  /-- Optional IPv6 prefix ranges (`1..N`). -/
  ipv6PrefixRanges : Option (List Ipv6PrefixRange) := none
  /-- Optional FQDN list (`1..N`). -/
  fqdnList : Option (List Fqdn) := none
  /-- Optional FQDN pattern matching rules (`1..N`). -/
  fqdnPatterns : Option (List FqdnPatternMatchingRule) := none
  deriving DecidableEq, Repr

/-- Returns `true` if at least one traffic filter list is present. -/
def LocalOffloadingManagementInfo.hasTrafficFilter (l : LocalOffloadingManagementInfo) : Bool :=
  l.ipv4AddressRanges.isSome || l.ipv4AddrMasks.isSome ||
  l.ipv6AddressRanges.isSome || l.ipv6PrefixRanges.isSome ||
  l.fqdnList.isSome || l.fqdnPatterns.isSome

/-- Effective `allowedTraffic` flag (`true` by default when absent). -/
@[req "REQ-29571-5.4.4.97-002"]
def LocalOffloadingManagementInfo.isAllowedTraffic (l : LocalOffloadingManagementInfo) : Bool :=
  l.allowedTraffic.getD true

/-- Returns `true` when offloading falls back to stored policy (Table 5.4.4.97-1 note 1). -/
@[req "REQ-29571-5.4.4.97-001"]
def LocalOffloadingManagementInfo.usesStoredPolicy (l : LocalOffloadingManagementInfo) : Bool :=
  !l.hasTrafficFilter && l.offloadIdentifier.isSome

/-- Validity predicate for `LocalOffloadingManagementInfo`: checks formats, `1..N`
cardinalities, and Table 5.4.4.97-1 note 2 (at least one of the 7 attributes present). -/
@[req "REQ-29571-5.4.4.97-001" "REQ-29571-5.4.4.97-002"]
def LocalOffloadingManagementInfo.valid (l : LocalOffloadingManagementInfo) : Bool :=
  (l.offloadIdentifier.isSome || l.hasTrafficFilter) &&
  optValid l.offloadIdentifier Sub2Deps.isValidOffloadIdentifier &&
  optNonEmptyListValid l.ipv4AddressRanges Ipv4AddressRange.valid &&
  optNonEmptyListValid l.ipv4AddrMasks isValidIpv4AddrMask &&
  optNonEmptyListValid l.ipv6AddressRanges Ipv6AddressRange.valid &&
  optNonEmptyListValid l.ipv6PrefixRanges Ipv6PrefixRange.valid &&
  optNonEmptyListValid l.fqdnList isValidFqdn &&
  optNonEmptyListValid l.fqdnPatterns FqdnPatternMatchingRule.valid

/-! ## Clause 5.4.4.98: `CagProvisionInformation` -/

/-- Clause 5.4.4.98 (Table 5.4.4.98-1): `CagProvisionInformation`. -/
@[req "REQ-29571-5.4.4.98-002" "REQ-29571-5.4.4.98-003"]
structure CagProvisionInformation where
  /-- Non-empty list of CAG IDs (`1..N`). -/
  cagInfo : List Sub2Deps.CagId
  /-- Common validity time periods applied to all CAG IDs in `cagInfo` (`0..N`). -/
  commonValidTimePeriodList : Option (List Sub2Deps.ValidTimePeriod) := none
  /-- Per-CAG additional validity time periods (`1..M(1..N)`). -/
  additionalValidTimePeriodList : Option (List (Sub2Deps.CagId × List Sub2Deps.ValidTimePeriod)) := none
  /-- Provision operation (`REPLACE` default when absent). -/
  provisionOperation : Option Sub2Deps.CagProvisionOperation := none
  deriving DecidableEq, Repr

/-- Effective provision operation (`REPLACE` when `provisionOperation` is absent). -/
def CagProvisionInformation.effectiveOperation (c : CagProvisionInformation) :
    Sub2Deps.CagProvisionOperation :=
  c.provisionOperation.getD .replace

/-- Validity predicate for `CagProvisionInformation`:
* `cagInfo` is non-empty and all CAG IDs are valid;
* `commonValidTimePeriodList` is present when `provisionOperation` is absent, `ADD`, or `REPLACE`;
* `additionalValidTimePeriodList`, when present, is non-empty and maps valid CAG IDs to
  non-empty lists of valid time periods. -/
@[req "REQ-29571-5.4.4.98-001" "REQ-29571-5.4.4.98-003"]
def CagProvisionInformation.valid (c : CagProvisionInformation) : Bool :=
  let needCommon :=
    match c.effectiveOperation with
    | .add | .replace => true
    | .remove => false
  !c.cagInfo.isEmpty &&
  c.cagInfo.all Sub2Deps.isValidCagId &&
  (!needCommon || c.commonValidTimePeriodList.isSome) &&
  optValid c.commonValidTimePeriodList (fun ps => ps.all Sub2Deps.ValidTimePeriod.valid) &&
  optNonEmptyListValid c.additionalValidTimePeriodList (fun (id, ps) =>
    Sub2Deps.isValidCagId id && !ps.isEmpty && ps.all Sub2Deps.ValidTimePeriod.valid)

/-- Computes the validity time periods applicable to `cagId` from common and additional lists. -/
@[req "REQ-29571-5.4.4.98-002" "REQ-29571-5.4.4.98-003"]
def CagProvisionInformation.effectivePeriodsFor (c : CagProvisionInformation)
    (cagId : Sub2Deps.CagId) : List Sub2Deps.ValidTimePeriod :=
  let common :=
    if c.cagInfo.contains cagId then c.commonValidTimePeriodList.getD [] else []
  let extra :=
    match c.additionalValidTimePeriodList with
    | none => []
    | some entries =>
      entries.foldl (fun acc (id, ps) =>
        if asciiToLower id == asciiToLower cagId then acc ++ ps else acc) []
  common ++ extra

/-- Returns `true` if `cagId` has no associated validity time periods and is therefore
permanently allowed (Table 5.4.4.98-1 note). -/
def CagProvisionInformation.isPermanentlyAllowed (c : CagProvisionInformation)
    (cagId : Sub2Deps.CagId) : Bool :=
  (c.effectivePeriodsFor cagId).isEmpty

/-! ## Clause 5.4.5.1: `ExtSnssai` -/

/-- Clause 5.4.5.1 (Table 5.4.5.1-1): `ExtSnssai`, combining `Snssai` and `SnssaiExtension`. -/
structure ExtSnssai where
  /-- Base `Snssai` attributes (clause 5.4.4.2). -/
  snssai : Sub2Deps.Snssai
  /-- Range/wildcard extension attributes (clause 5.4.4.66). -/
  extension : SnssaiExtension
  deriving DecidableEq, Repr

/-- Validity predicate for `ExtSnssai` enforcing Table 5.4.5.1-1 note:
`sdRanges` and `wildcardSd` are mutually exclusive; when either is present, `snssai.sd`
must be present, and for `sdRanges` it must fall within one of the listed ranges. -/
def ExtSnssai.valid (e : ExtSnssai) : Bool :=
  e.snssai.valid && e.extension.valid &&
  match e.extension.sdRanges, e.extension.wildcardSd with
  | none, none => true
  | some rs, none =>
    match e.snssai.sd with
    | none => false
    | some sd => rs.any (fun r => r.containsSd sd)
  | none, some true => e.snssai.sd.isSome
  | _, _ => false

/-! ## Clause 5.4.5.2: `SnssaiReplaceInfo` -/

/-- Context capturing Network Slice Replacement conditions for `SnssaiReplaceInfo`. -/
structure SnssaiReplaceContext where
  /-- Whether the status of the impacted S-NSSAI changed. -/
  statusChanged : Bool
  /-- Whether an alternative S-NSSAI is requested to replace the impacted S-NSSAI. -/
  altSnssaiRequested : Bool
  /-- Whether this notification terminates Network Slice Replacement. -/
  isTerminationNotif : Bool
  /-- Whether this is a roaming scenario. -/
  isRoaming : Bool
  /-- Whether the impacted S-NSSAI is an HPLMN S-NSSAI. -/
  impactedIsHplmn : Bool
  /-- Whether this is a Network Slice Replacement notification. -/
  isReplacementNotif : Bool
  deriving DecidableEq, Repr

/-- Clause 5.4.5.2 (Table 5.4.5.2-1): `SnssaiReplaceInfo`. -/
structure SnssaiReplaceInfo where
  /-- Impacted S-NSSAI. -/
  snssai : Sub2Deps.Snssai
  /-- Optional availability status of the impacted S-NSSAI. -/
  status : Option Sub2Deps.SnssaiStatus := none
  /-- Optional alternative S-NSSAI (matching PLMN scope in roaming). -/
  altSnssai : Option Sub2Deps.Snssai := none
  /-- Optional termination indication for Network Slice Replacement. -/
  nsReplTerminInd : Option Sub2Deps.TerminationIndication := none
  /-- Optional PLMN ID of the impacted (and alternative) S-NSSAI. -/
  plmnId : Option Sub2Deps.PlmnId := none
  /-- Optional congestion mitigation information. -/
  mitigationInfo : Option MitigationInfo := none
  deriving DecidableEq, Repr

/-- Format validity predicate for `SnssaiReplaceInfo`. -/
def SnssaiReplaceInfo.valid (r : SnssaiReplaceInfo) : Bool :=
  r.snssai.valid &&
  optValid r.altSnssai Sub2Deps.Snssai.valid &&
  optValid r.plmnId Sub2Deps.PlmnId.valid &&
  optValid r.mitigationInfo MitigationInfo.valid

/-- Requires `status` when the impacted S-NSSAI status changed. -/
@[req "REQ-29571-5.4.5.2-001"]
def SnssaiReplaceInfo.statusContextOk (r : SnssaiReplaceInfo)
    (ctx : SnssaiReplaceContext) : Bool :=
  !ctx.statusChanged || r.status.isSome

/-- Requires valid `altSnssai` when requested to replace the impacted S-NSSAI. -/
@[req "REQ-29571-5.4.5.2-002" "REQ-29571-5.4.5.2-003" "REQ-29571-5.4.5.2-004"]
def SnssaiReplaceInfo.altSnssaiContextOk (r : SnssaiReplaceInfo)
    (ctx : SnssaiReplaceContext) : Bool :=
  (!ctx.altSnssaiRequested || r.altSnssai.isSome) &&
  optValid r.altSnssai Sub2Deps.Snssai.valid

/-- Requires `nsReplTerminInd` for termination notifications. -/
@[req "REQ-29571-5.4.5.2-005"]
def SnssaiReplaceInfo.terminationContextOk (r : SnssaiReplaceInfo)
    (ctx : SnssaiReplaceContext) : Bool :=
  !ctx.isTerminationNotif || r.nsReplTerminInd.isSome

/-- Requires valid `plmnId` in roaming when the impacted S-NSSAI is an HPLMN S-NSSAI. -/
@[req "REQ-29571-5.4.5.2-006" "REQ-29571-5.4.5.2-007" "REQ-29571-5.4.5.2-008"]
def SnssaiReplaceInfo.plmnIdContextOk (r : SnssaiReplaceInfo)
    (ctx : SnssaiReplaceContext) : Bool :=
  (!(ctx.isRoaming && ctx.impactedIsHplmn) || r.plmnId.isSome) &&
  optValid r.plmnId Sub2Deps.PlmnId.valid

/-- Checks optional `mitigationInfo` validity for Network Slice Replacement notifications. -/
@[req "REQ-29571-5.4.5.2-009" "REQ-29571-5.4.5.2-010"]
def SnssaiReplaceInfo.mitigationInfoContextOk (r : SnssaiReplaceInfo)
    (ctx : SnssaiReplaceContext) : Bool :=
  match r.mitigationInfo with
  | none => true
  | some m => ctx.isReplacementNotif && m.valid

/-- Context-sensitive conditional presence checks for `SnssaiReplaceInfo`. -/
def SnssaiReplaceInfo.validInContext (r : SnssaiReplaceInfo)
    (ctx : SnssaiReplaceContext) : Bool :=
  r.valid &&
  r.statusContextOk ctx &&
  r.altSnssaiContextOk ctx &&
  r.terminationContextOk ctx &&
  r.plmnIdContextOk ctx &&
  r.mitigationInfoContextOk ctx

/-- When `mitigationInfo` is absent, Network Slice Replacement applies to all registered
and new UEs. -/
@[req "REQ-29571-5.4.5.2-011"]
def SnssaiReplaceInfo.appliesToAllUes (r : SnssaiReplaceInfo) : Bool :=
  r.mitigationInfo.isNone

/-- Absent `mitigationInfo` implies Network Slice Replacement applies to all UEs. -/
@[req "REQ-29571-5.4.5.2-011"]
theorem SnssaiReplaceInfo.appliesToAllUes_none (r : SnssaiReplaceInfo)
    (h : r.mitigationInfo = none) : r.appliesToAllUes = true := by
  simp [SnssaiReplaceInfo.appliesToAllUes, h]

/-! ## Structural properties -/

/-- A valid `BatteryIndication` with `replaceableInd` present must have `batteryInd = some true`. -/
theorem BatteryIndication.replaceable_requires_battery (b : BatteryIndication)
    (h : b.valid = true) (hr : b.replaceableInd.isSome = true) :
    b.batteryInd = some true := by
  unfold BatteryIndication.valid at h
  simp [hr] at h
  exact h

/-- A valid `BatteryIndication` with `rechargeableInd` present must have `batteryInd = some true`. -/
theorem BatteryIndication.rechargeable_requires_battery (b : BatteryIndication)
    (h : b.valid = true) (hr : b.rechargeableInd.isSome = true) :
    b.batteryInd = some true := by
  unfold BatteryIndication.valid at h
  simp [hr] at h
  exact h

/-- A valid `SnssaiExtension` cannot have both `sdRanges` and `wildcardSd` present. -/
theorem SnssaiExtension.exclusive_sd (ext : SnssaiExtension) (h : ext.valid = true) :
    ¬ (ext.sdRanges.isSome = true ∧ ext.wildcardSd.isSome = true) := by
  intro ⟨hr, hw⟩
  unfold SnssaiExtension.valid at h
  simp [hr, hw] at h

/-- When `vplmnId` is absent, `resolveVplmnId` returns the serving PLMN ID. -/
theorem VplmnOffloadingInfo.resolveVplmnId_none (v : VplmnOffloadingInfo)
    (serving : Sub2Deps.PlmnId) (h : v.vplmnId = none) :
    v.resolveVplmnId serving = serving := by
  simp [VplmnOffloadingInfo.resolveVplmnId, h]

/-- When `provisionOperation` is absent, `effectiveOperation` defaults to `replace`. -/
theorem CagProvisionInformation.effectiveOperation_default (c : CagProvisionInformation)
    (h : c.provisionOperation = none) :
    c.effectiveOperation = .replace := by
  simp [CagProvisionInformation.effectiveOperation, h]

end FiveGLean.TS29571.Part2
