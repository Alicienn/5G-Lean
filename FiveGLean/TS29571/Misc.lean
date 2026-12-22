/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Qos
import FiveGLean.TS29571.Trace

/-!
# TS 29.571 clauses 5.7, 5.8, 5.10 and 5.12: operator determined barring,
charging, time synchronization and Ambient IoT types
-/

namespace FiveGLean.TS29571

open FiveGLean.Spec

/-! ## Enumerations -/

/-- Table 5.7.3.1-1: `RoamingOdb`. -/
@[req "REQ-29571-5.7.3.1-001"]
inductive RoamingOdb where
  | outsideHomePlmn
  | outsideHomePlmnCountry
  deriving DecidableEq, Repr

/-- Wire string of `RoamingOdb`. -/
def RoamingOdb.toString : RoamingOdb → String
  | .outsideHomePlmn => "OUTSIDE_HOME_PLMN"
  | .outsideHomePlmnCountry => "OUTSIDE_HOME_PLMN_COUNTRY"

/-- Parses the wire string of `RoamingOdb`. -/
def RoamingOdb.ofString? : String → Option RoamingOdb
  | "OUTSIDE_HOME_PLMN" => some .outsideHomePlmn
  | "OUTSIDE_HOME_PLMN_COUNTRY" => some .outsideHomePlmnCountry
  | _ => none

theorem RoamingOdb.ofString?_toString (e : RoamingOdb) : RoamingOdb.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.7.3.2-1: `OdbPacketServices`. -/
@[req "REQ-29571-5.7.3.2-001"]
inductive OdbPacketServices where
  | allPacketServices
  | roamerAccessHplmnAp
  | roamerAccessVplmnAp
  deriving DecidableEq, Repr

/-- Wire string of `OdbPacketServices`. -/
def OdbPacketServices.toString : OdbPacketServices → String
  | .allPacketServices => "ALL_PACKET_SERVICES"
  | .roamerAccessHplmnAp => "ROAMER_ACCESS_HPLMN_AP"
  | .roamerAccessVplmnAp => "ROAMER_ACCESS_VPLMN_AP"

/-- Parses the wire string of `OdbPacketServices`. -/
def OdbPacketServices.ofString? : String → Option OdbPacketServices
  | "ALL_PACKET_SERVICES" => some .allPacketServices
  | "ROAMER_ACCESS_HPLMN_AP" => some .roamerAccessHplmnAp
  | "ROAMER_ACCESS_VPLMN_AP" => some .roamerAccessVplmnAp
  | _ => none

theorem OdbPacketServices.ofString?_toString (e : OdbPacketServices) : OdbPacketServices.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.10.3.1-1: `SynchronizationState`. -/
inductive SynchronizationState where
  | locked
  | holdover
  | freerun
  deriving DecidableEq, Repr

/-- Wire string of `SynchronizationState`. -/
def SynchronizationState.toString : SynchronizationState → String
  | .locked => "LOCKED"
  | .holdover => "HOLDOVER"
  | .freerun => "FREERUN"

/-- Parses the wire string of `SynchronizationState`. -/
def SynchronizationState.ofString? : String → Option SynchronizationState
  | "LOCKED" => some .locked
  | "HOLDOVER" => some .holdover
  | "FREERUN" => some .freerun
  | _ => none

theorem SynchronizationState.ofString?_toString (e : SynchronizationState) : SynchronizationState.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.10.3.2-1: `TimeSource`. -/
inductive TimeSource where
  | syncE
  | ptp
  | gnss
  | atomicClock
  | terrestrialRadio
  | serialTimeCode
  | ntp
  | handSet
  | other
  deriving DecidableEq, Repr

/-- Wire string of `TimeSource`. -/
def TimeSource.toString : TimeSource → String
  | .syncE => "SYNC_E"
  | .ptp => "PTP"
  | .gnss => "GNSS"
  | .atomicClock => "ATOMIC_CLOCK"
  | .terrestrialRadio => "TERRESTRIAL_RADIO"
  | .serialTimeCode => "SERIAL_TIME_CODE"
  | .ntp => "NTP"
  | .handSet => "HAND_SET"
  | .other => "OTHER"

/-- Parses the wire string of `TimeSource`. -/
def TimeSource.ofString? : String → Option TimeSource
  | "SYNC_E" => some .syncE
  | "PTP" => some .ptp
  | "GNSS" => some .gnss
  | "ATOMIC_CLOCK" => some .atomicClock
  | "TERRESTRIAL_RADIO" => some .terrestrialRadio
  | "SERIAL_TIME_CODE" => some .serialTimeCode
  | "NTP" => some .ntp
  | "HAND_SET" => some .handSet
  | "OTHER" => some .other
  | _ => none

theorem TimeSource.ofString?_toString (e : TimeSource) : TimeSource.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.10.3.3-1: `ClockQualityDetailLevel`. -/
inductive ClockQualityDetailLevel where
  | clockQualityMetrics
  | acceptIndication
  deriving DecidableEq, Repr

/-- Wire string of `ClockQualityDetailLevel`. -/
def ClockQualityDetailLevel.toString : ClockQualityDetailLevel → String
  | .clockQualityMetrics => "CLOCK_QUALITY_METRICS"
  | .acceptIndication => "ACCEPT_INDICATION"

/-- Parses the wire string of `ClockQualityDetailLevel`. -/
def ClockQualityDetailLevel.ofString? : String → Option ClockQualityDetailLevel
  | "CLOCK_QUALITY_METRICS" => some .clockQualityMetrics
  | "ACCEPT_INDICATION" => some .acceptIndication
  | _ => none

theorem ClockQualityDetailLevel.ofString?_toString (e : ClockQualityDetailLevel) : ClockQualityDetailLevel.ofString? e.toString = some e := by
  cases e <;> rfl

/-! ## Operator Determined Barring (clause 5.7) -/

/-- Table 5.7.4.1-1: `OdbData`. -/
structure OdbData where
  roamingOdb : Option RoamingOdb := none
  deriving DecidableEq, Repr

/-! ## Charging (clause 5.8) -/

/-- Table 5.8.2-1: `ChargingId` (deprecated) is a `Uint32`. -/
abbrev ChargingId := Uint32
abbrev RatingGroup := Uint32
abbrev ServiceId := Uint32
abbrev ApplicationChargingId := String

/-- Table 5.8.2-1: `SmfChargingId`. -/
abbrev SmfChargingId := String

/-- First segment the base charging identifier, second `smf-` and the SMF NF Instance ID. -/
@[req "REQ-29571-5.8.2-001" "REQ-29571-5.8.2-002"]
def mkSmfChargingId (base : Nat) (smf : NfInstanceId) : SmfChargingId :=
  toString base ++ ".smf-" ++ smf

/-- Validity of an `SmfChargingId`: `Uint32` decimal and lower-case UUID. -/
def isValidSmfChargingId (s : SmfChargingId) : Bool :=
  match splitOnChar '.' s.toList with
  | [b, r] =>
    (parseCanonicalNatInRange? 0 4294967295 b).isSome &&
    match stripPrefix? "smf-".toList r with
    | some u => isValidUuid (String.ofList u) && u.all (fun c => !isAsciiUpper c)
    | none => false
  | _ => false

#guard mkSmfChargingId 9387 "4947a69a-f61b-4bc1-b9da-47c9c5d14b64"
  == "9387.smf-4947a69a-f61b-4bc1-b9da-47c9c5d14b64"
#guard isValidSmfChargingId "9387.smf-4947a69a-f61b-4bc1-b9da-47c9c5d14b64"

/-- Table 5.8.4.4-1: `VolumeTimedReport`. -/
structure VolumeTimedReport where
  startTimeStamp : DateTime
  endTimeStamp : DateTime
  downlinkVolume : Int64
  uplinkVolume : Int64
  deriving DecidableEq, Repr

/-- Table 5.8.4.2-1: `QosFlowUsageReport`. -/
structure QosFlowUsageReport extends VolumeTimedReport where
  qfi : Qfi
  deriving DecidableEq, Repr

/-- Table 5.8.4.1-1: `SecondaryRatUsageReport`. -/
structure SecondaryRatUsageReport where
  secondaryRatType : RatType
  qosFlowsUsageData : List QosFlowUsageReport
  deriving DecidableEq, Repr

/-- Table 5.8.4.3-1: `SecondaryRatUsageInfo`. -/
structure SecondaryRatUsageInfo where
  secondaryRatType : RatType
  qosFlowsUsageData : List QosFlowUsageReport := []
  pduSessionUsageData : List VolumeTimedReport := []
  deriving DecidableEq, Repr

/-! ## Time synchronization (clause 5.10) -/

/-- Table 5.10.4.2-1: `ClockQuality`. -/
structure ClockQuality where
  traceabilityToGnss : Option Bool := none
  traceabilityToUtc : Option Bool := none
  frequencyStability : Option Uint16 := none
  clockAccuracyIndex : Option String := none
  clockAccuracyValue : Option Int := none
  deriving DecidableEq, Repr

/-- Two hexadecimal digits of index; accuracy value in units of 25 ns, 1 to 40000000. -/
def ClockQuality.valid (c : ClockQuality) : Bool :=
  c.frequencyStability.all isValidUint16 &&
  c.clockAccuracyIndex.all (fun s => isHexString 2 s.toList) &&
  c.clockAccuracyValue.all (fun n => 1 ≤ n && n ≤ 40000000)

/-- Table 5.10.4.1-1: `ClockQualityAcceptanceCriterion`. -/
structure ClockQualityAcceptanceCriterion where
  synchronizationState : List SynchronizationState := []
  clockQuality : Option ClockQuality := none
  parentTimeSource : List TimeSource := []
  deriving DecidableEq, Repr

/-! ## Ambient IoT (clause 5.12) -/

/-- Table 5.12.2-1: `AiotAreaCode`: three octets as six hexadecimal characters. -/
abbrev AiotAreaCode := String

@[req "REQ-29571-5.12.2-001" "REQ-29571-5.12.2-002" "REQ-29571-5.12.2-003"]
def isValidAiotAreaCode (s : AiotAreaCode) : Bool := isHexString 6 s.toList

abbrev AiotFilteringInformation := Bytes
abbrev AiotDevPermId := Bytes

/-- Table 5.12.4.2-1: `AiotAreaId`. -/
structure AiotAreaId where
  plmnId : PlmnId
  nid : Option Nid := none
  aiotAreaCode : AiotAreaCode
  deriving DecidableEq, Repr

/-- Table 5.12.4.1-1: `AiotArea`. -/
structure AiotArea where
  areaIds : List AiotAreaId
  deriving DecidableEq, Repr

def AiotArea.valid (a : AiotArea) : Bool :=
  !a.areaIds.isEmpty && a.areaIds.all fun i => i.plmnId.valid && isValidAiotAreaCode i.aiotAreaCode

end FiveGLean.TS29571
