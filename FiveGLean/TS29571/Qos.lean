/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Identifiers

/-!
# TS 29.571 clause 5.5: common data types related to 5G QoS

Simple types (Table 5.5.2-1), enumerations (5.5.3) and structured types (5.5.4).
`x-Rm` (removable) variants are modelled with `Option (Option _)` in the merge
functions: absent means unchanged, `some none` means removed (JSON `null`).
-/

namespace FiveGLean.TS29571

open FiveGLean.Spec

/-! ## Simple data types (Table 5.5.2-1) -/

/-- Table 5.5.2-1: `Qfi`, 0 to 63. -/
abbrev Qfi := Int
def isValidQfi (n : Qfi) : Bool := 0 ≤ n && n ≤ 63

/-- Table 5.5.2-1: `5Qi`, 0 to 255. -/
abbrev FiveQi := Int
def isValidFiveQi (n : FiveQi) : Bool := 0 ≤ n && n ≤ 255

/-- `^\d+(\.\d+)?$`, the numeric part of the unit strings of Table 5.5.2-1. -/
def isDecimalNumber (cs : List Char) : Bool :=
  match splitOnChar '.' cs with
  | [i] => !i.isEmpty && i.all isAsciiDigit
  | [i, f] => !i.isEmpty && i.all isAsciiDigit && !f.isEmpty && f.all isAsciiDigit
  | _ => false

/-- `"<number> <unit>"` with `unit` in `units`. -/
def isNumberWithUnit (units : List String) (s : String) : Bool :=
  match splitOnChar ' ' s.toList with
  | [n, u] => isDecimalNumber n && units.contains (String.ofList u)
  | _ => false

/-- Units and their x1000 multipliers (NOTE of Table 5.5.2-1; `K` is kept for bit rates). -/
def bitRateUnits : List (String × Nat) :=
  [("bps", 1), ("Kbps", 1000), ("Mbps", 1000000), ("Gbps", 1000000000), ("Tbps", 1000000000000)]

/-- Table 5.5.2-1: `BitRate`. -/
abbrev BitRate := String

/-- Validity of a `BitRate` string. -/
@[req "REQ-29571-5.5.2-001"]
def isValidBitRate (s : BitRate) : Bool :=
  isNumberWithUnit (bitRateUnits.map Prod.fst) s

/-- Table 5.5.2-1: `PacketRate`. -/
abbrev PacketRate := String

/-- Validity of a `PacketRate` string. -/
@[req "REQ-29571-5.5.2-002"]
def isValidPacketRate (s : PacketRate) : Bool :=
  isNumberWithUnit ["pps", "kpps", "Mpps", "Gpps", "Tpps"] s

/-- Table 5.5.2-1: `TrafficVolume`. -/
abbrev TrafficVolume := String

/-- Validity of a `TrafficVolume` string. -/
@[req "REQ-29571-5.5.2-003"]
def isValidTrafficVolume (s : TrafficVolume) : Bool :=
  isNumberWithUnit ["B", "kB", "MB", "GB", "TB"] s

/-- Parses a decimal string into `(digits, number of fractional digits)`. -/
def parseDecimal? (cs : List Char) : Option (Nat × Nat) :=
  match splitOnChar '.' cs with
  | [i] => (parseDigits? i).map (·, 0)
  | [i, f] => (parseDigits? (i ++ f)).map (·, f.length)
  | _ => none

/-- Value of a `BitRate` as the fraction `(numerator, denominator)` in bit/s. -/
def bitRateValue? (s : BitRate) : Option (Nat × Nat) :=
  match splitOnChar ' ' s.toList with
  | [n, u] =>
    match parseDecimal? n, bitRateUnits.lookup (String.ofList u) with
    | some (d, k), some m => some (d * m, 10 ^ k)
    | _, _ => none
  | _ => none

/-- Two bit rates denote the same quantity. -/
def sameBitRate (a b : BitRate) : Bool :=
  match bitRateValue? a, bitRateValue? b with
  | some (n, d), some (n', d') => n * d' == n' * d
  | _, _ => false

-- The three spellings of the same rate given as examples in Table 5.5.2-1.
#guard sameBitRate "125 Mbps" "0.125 Gbps" && sameBitRate "125 Mbps" "125000 Kbps"

/-- Table 5.5.2-1: `ArpPriorityLevel`, 1 (highest) to 15 (lowest). -/
abbrev ArpPriorityLevel := Int
def isValidArpPriorityLevel (n : ArpPriorityLevel) : Bool := 1 ≤ n && n ≤ 15

/-- Table 5.5.2-1: `5QiPriorityLevel`, 1 (highest) to 127 (lowest). -/
abbrev FiveQiPriorityLevel := Int
def isValidFiveQiPriorityLevel (n : FiveQiPriorityLevel) : Bool := 1 ≤ n && n ≤ 127

/-- Table 5.5.2-1: `PacketDelBudget` in ms, at least 1. -/
abbrev PacketDelBudget := Int
def isValidPacketDelBudget (n : PacketDelBudget) : Bool := 1 ≤ n

/-- Table 5.5.2-1: `ExtPacketDelBudget` in units of 0.01 ms, at least 1. -/
abbrev ExtPacketDelBudget := Int
def isValidExtPacketDelBudget (n : ExtPacketDelBudget) : Bool := 1 ≤ n

/-- Table 5.5.2-1: `PacketErrRate`, pattern `^([0-9]E-[0-9])$`. -/
abbrev PacketErrRate := String

/-- `scalar x 10^-k` encoded as `"<scalar>E-<k>"`. -/
@[req "REQ-29571-5.5.2-004" "REQ-29571-5.5.2-005"]
def encodePacketErrRate (scalar k : Fin 10) : PacketErrRate :=
  s!"{scalar.val}E-{k.val}"

/-- Validity of a `PacketErrRate` string. -/
def isValidPacketErrRate (s : PacketErrRate) : Bool :=
  match s.toList with
  | [a, 'E', '-', k] => isAsciiDigit a && isAsciiDigit k
  | _ => false

#guard encodePacketErrRate 4 6 == "4E-6" && encodePacketErrRate 1 2 == "1E-2"

theorem isValidPacketErrRate_encode :
    ∀ a k : Fin 10, isValidPacketErrRate (encodePacketErrRate a k) = true := by
  decide +kernel

/-- Table 5.5.2-1: `PacketLossRate` in tenths of percent. -/
abbrev PacketLossRate := Int
def isValidPacketLossRate (n : PacketLossRate) : Bool := 0 ≤ n && n ≤ 1000

/-- Table 5.5.2-1: `AverWindow` in ms (default 2000). -/
abbrev AverWindow := Int
def isValidAverWindow (n : AverWindow) : Bool := 1 ≤ n && n ≤ 4095
def defaultAverWindow : AverWindow := 2000

/-- Table 5.5.2-1: `MaxDataBurstVol` in bytes. -/
abbrev MaxDataBurstVol := Int
def isValidMaxDataBurstVol (n : MaxDataBurstVol) : Bool := 1 ≤ n && n ≤ 4095

/-- Table 5.5.2-1: `ExtMaxDataBurstVol` in bytes. -/
abbrev ExtMaxDataBurstVol := Int
def isValidExtMaxDataBurstVol (n : ExtMaxDataBurstVol) : Bool := 4096 ≤ n && n ≤ 2000000

/-- Table 5.5.2-1: `SamplingRatio` in percent. -/
abbrev SamplingRatio := Int
def isValidSamplingRatio (n : SamplingRatio) : Bool := 1 ≤ n && n ≤ 100

/-- Table 5.5.2-1: `RgWirelineCharacteristics`: base64 `Bytes` (BBF TR-470 clause 7.5). -/
abbrev RgWirelineCharacteristics := Bytes

def isValidRgWirelineCharacteristics (b : RgWirelineCharacteristics) : Bool := isValidBytes b

/-- Table 5.5.2-1: `Metadata`, passed transparently to the N6-LAN service functions. -/
abbrev Metadata := Bytes

@[req "REQ-29571-5.5.2-007"]
def isValidMetadata (b : Metadata) : Bool := isValidBytes b

/-! ## Enumerations (clause 5.5.3) -/

/-- Table 5.5.3.1-1. -/
inductive PreemptionCapability where
  | notPreempt
  | mayPreempt
  deriving DecidableEq, Repr

/-- Wire string of `PreemptionCapability`. -/
def PreemptionCapability.toString : PreemptionCapability → String
  | .notPreempt => "NOT_PREEMPT"
  | .mayPreempt => "MAY_PREEMPT"

/-- Parses the wire string of `PreemptionCapability`. -/
@[req "REQ-29571-5.5.3.1-001"]
def PreemptionCapability.ofString? : String → Option PreemptionCapability
  | "NOT_PREEMPT" => some .notPreempt
  | "MAY_PREEMPT" => some .mayPreempt
  | _ => none

theorem PreemptionCapability.ofString?_toString (e : PreemptionCapability) : PreemptionCapability.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.5.3.2-1. -/
inductive PreemptionVulnerability where
  | notPreemptable
  | preemptable
  deriving DecidableEq, Repr

/-- Wire string of `PreemptionVulnerability`. -/
def PreemptionVulnerability.toString : PreemptionVulnerability → String
  | .notPreemptable => "NOT_PREEMPTABLE"
  | .preemptable => "PREEMPTABLE"

/-- Parses the wire string of `PreemptionVulnerability`. -/
@[req "REQ-29571-5.5.3.2-001"]
def PreemptionVulnerability.ofString? : String → Option PreemptionVulnerability
  | "NOT_PREEMPTABLE" => some .notPreemptable
  | "PREEMPTABLE" => some .preemptable
  | _ => none

theorem PreemptionVulnerability.ofString?_toString (e : PreemptionVulnerability) : PreemptionVulnerability.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.5.3.3-1. -/
inductive ReflectiveQosAttribute where
  | rqos
  | noRqos
  deriving DecidableEq, Repr

/-- Wire string of `ReflectiveQosAttribute`. -/
def ReflectiveQosAttribute.toString : ReflectiveQosAttribute → String
  | .rqos => "RQOS"
  | .noRqos => "NO_RQOS"

/-- Parses the wire string of `ReflectiveQosAttribute`. -/
@[req "REQ-29571-5.5.3.3-002"]
def ReflectiveQosAttribute.ofString? : String → Option ReflectiveQosAttribute
  | "RQOS" => some .rqos
  | "NO_RQOS" => some .noRqos
  | _ => none

theorem ReflectiveQosAttribute.ofString?_toString (e : ReflectiveQosAttribute) : ReflectiveQosAttribute.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.5.3.5-1. -/
inductive NotificationControl where
  | requested
  | notRequested
  deriving DecidableEq, Repr

/-- Wire string of `NotificationControl`. -/
def NotificationControl.toString : NotificationControl → String
  | .requested => "REQUESTED"
  | .notRequested => "NOT_REQUESTED"

/-- Parses the wire string of `NotificationControl`. -/
@[req "REQ-29571-5.5.3.5-001"]
def NotificationControl.ofString? : String → Option NotificationControl
  | "REQUESTED" => some .requested
  | "NOT_REQUESTED" => some .notRequested
  | _ => none

theorem NotificationControl.ofString?_toString (e : NotificationControl) : NotificationControl.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.5.3.6-1. -/
inductive QosResourceType where
  | nonGbr
  | nonCriticalGbr
  | criticalGbr
  deriving DecidableEq, Repr

/-- Wire string of `QosResourceType`. -/
def QosResourceType.toString : QosResourceType → String
  | .nonGbr => "NON_GBR"
  | .nonCriticalGbr => "NON_CRITICAL_GBR"
  | .criticalGbr => "CRITICAL_GBR"

/-- Parses the wire string of `QosResourceType`. -/
@[req "REQ-29571-5.5.3.6-001"]
def QosResourceType.ofString? : String → Option QosResourceType
  | "NON_GBR" => some .nonGbr
  | "NON_CRITICAL_GBR" => some .nonCriticalGbr
  | "CRITICAL_GBR" => some .criticalGbr
  | _ => none

theorem QosResourceType.ofString?_toString (e : QosResourceType) : QosResourceType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.5.3.12-1. -/
inductive AdditionalQosFlowInfo where
  | moreLikely
  deriving DecidableEq, Repr

/-- Wire string of `AdditionalQosFlowInfo`. -/
def AdditionalQosFlowInfo.toString : AdditionalQosFlowInfo → String
  | .moreLikely => "MORE_LIKELY"

/-- Parses the wire string of `AdditionalQosFlowInfo`. -/
@[req "REQ-29571-5.5.3.12-001"]
def AdditionalQosFlowInfo.ofString? : String → Option AdditionalQosFlowInfo
  | "MORE_LIKELY" => some .moreLikely
  | _ => none

theorem AdditionalQosFlowInfo.ofString?_toString (e : AdditionalQosFlowInfo) : AdditionalQosFlowInfo.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.5.3.13-1. -/
inductive PartitioningCriteria where
  | tac
  | subPlmn
  | geoArea
  | snssai
  | dnn
  deriving DecidableEq, Repr

/-- Wire string of `PartitioningCriteria`. -/
def PartitioningCriteria.toString : PartitioningCriteria → String
  | .tac => "TAC"
  | .subPlmn => "SUBPLMN"
  | .geoArea => "GEOAREA"
  | .snssai => "SNSSAI"
  | .dnn => "DNN"

/-- Parses the wire string of `PartitioningCriteria`. -/
@[req "REQ-29571-5.5.3.13-001"]
def PartitioningCriteria.ofString? : String → Option PartitioningCriteria
  | "TAC" => some .tac
  | "SUBPLMN" => some .subPlmn
  | "GEOAREA" => some .geoArea
  | "SNSSAI" => some .snssai
  | "DNN" => some .dnn
  | _ => none

theorem PartitioningCriteria.ofString?_toString (e : PartitioningCriteria) : PartitioningCriteria.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.5.3.15-1. -/
inductive PduSetHandlingInfo where
  | allPdusNeeded
  | allPdusNotNeeded
  deriving DecidableEq, Repr

/-- Wire string of `PduSetHandlingInfo`. -/
def PduSetHandlingInfo.toString : PduSetHandlingInfo → String
  | .allPdusNeeded => "ALL_PDUS_NEEDED"
  | .allPdusNotNeeded => "ALL_PDUS_NOT_NEEDED"

/-- Parses the wire string of `PduSetHandlingInfo`. -/
@[req "REQ-29571-5.5.3.15-001"]
def PduSetHandlingInfo.ofString? : String → Option PduSetHandlingInfo
  | "ALL_PDUS_NEEDED" => some .allPdusNeeded
  | "ALL_PDUS_NOT_NEEDED" => some .allPdusNotNeeded
  | _ => none

theorem PduSetHandlingInfo.ofString?_toString (e : PduSetHandlingInfo) : PduSetHandlingInfo.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.5.3.16-1. -/
inductive MediaTransportProto where
  | rtp
  | srtp
  | moqt
  deriving DecidableEq, Repr

/-- Wire string of `MediaTransportProto`. -/
def MediaTransportProto.toString : MediaTransportProto → String
  | .rtp => "RTP"
  | .srtp => "SRTP"
  | .moqt => "MOQT"

/-- Parses the wire string of `MediaTransportProto`. -/
def MediaTransportProto.ofString? : String → Option MediaTransportProto
  | "RTP" => some .rtp
  | "SRTP" => some .srtp
  | "MOQT" => some .moqt
  | _ => none

theorem MediaTransportProto.ofString?_toString (e : MediaTransportProto) : MediaTransportProto.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.5.3.17-1. -/
inductive RtpHeaderExtType where
  | pduSetMarking
  | dynChangingTrafficChar
  | expeditedTransferInd
  deriving DecidableEq, Repr

/-- Wire string of `RtpHeaderExtType`. -/
def RtpHeaderExtType.toString : RtpHeaderExtType → String
  | .pduSetMarking => "PDU_SET_MARKING"
  | .dynChangingTrafficChar => "DYN_CHANGING_TRAFFIC_CHAR"
  | .expeditedTransferInd => "EXPEDITED_TRANSFER_IND"

/-- Parses the wire string of `RtpHeaderExtType`. -/
def RtpHeaderExtType.ofString? : String → Option RtpHeaderExtType
  | "PDU_SET_MARKING" => some .pduSetMarking
  | "DYN_CHANGING_TRAFFIC_CHAR" => some .dynChangingTrafficChar
  | "EXPEDITED_TRANSFER_IND" => some .expeditedTransferInd
  | _ => none

theorem RtpHeaderExtType.ofString?_toString (e : RtpHeaderExtType) : RtpHeaderExtType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.5.3.18-1. -/
inductive RtpPayloadFormat where
  | h264
  | h265
  deriving DecidableEq, Repr

/-- Wire string of `RtpPayloadFormat`. -/
def RtpPayloadFormat.toString : RtpPayloadFormat → String
  | .h264 => "H264"
  | .h265 => "H265"

/-- Parses the wire string of `RtpPayloadFormat`. -/
def RtpPayloadFormat.ofString? : String → Option RtpPayloadFormat
  | "H264" => some .h264
  | "H265" => some .h265
  | _ => none

theorem RtpPayloadFormat.ofString?_toString (e : RtpPayloadFormat) : RtpPayloadFormat.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.5.3.23-1. -/
inductive MriTransferMethod where
  | udpOption
  deriving DecidableEq, Repr

/-- Wire string of `MriTransferMethod`. -/
def MriTransferMethod.toString : MriTransferMethod → String
  | .udpOption => "UDP_OPTION"

/-- Parses the wire string of `MriTransferMethod`. -/
def MriTransferMethod.ofString? : String → Option MriTransferMethod
  | "UDP_OPTION" => some .udpOption
  | _ => none

theorem MriTransferMethod.ofString?_toString (e : MriTransferMethod) : MriTransferMethod.ofString? e.toString = some e := by
  cases e <;> rfl

/-! ## Structured data types (clause 5.5.4) -/

/-- Table 5.5.4.1-1: `Arp`. -/
structure Arp where
  priorityLevel : ArpPriorityLevel
  preemptCap : PreemptionCapability
  preemptVuln : PreemptionVulnerability
  deriving DecidableEq, Repr

/-- Validity of an `Arp`. -/
def Arp.valid (a : Arp) : Bool := isValidArpPriorityLevel a.priorityLevel

/-- A request with `req` may take the resources of a lower-priority flow with `victim`:
it must be allowed to pre-empt, the victim must be pre-emptable and of lower priority. -/
@[req "REQ-29571-5.5.4.1-001" "REQ-29571-5.5.4.1-002"]
def Arp.mayPreempt (req victim : Arp) : Bool :=
  req.preemptCap == .mayPreempt && victim.preemptVuln == .preemptable &&
  req.priorityLevel < victim.priorityLevel

/-- A flow never pre-empts a flow of its own priority level. -/
theorem Arp.mayPreempt_irrefl (a : Arp) : Arp.mayPreempt a a = false := by
  simp [Arp.mayPreempt]

/-- Table 5.5.4.2-1 (`Ambr`) and Table 5.5.4.9-1 (`SliceMbr`). -/
structure Ambr where
  uplink : BitRate
  downlink : BitRate
  deriving DecidableEq, Repr

def Ambr.valid (a : Ambr) : Bool := isValidBitRate a.uplink && isValidBitRate a.downlink

abbrev SliceMbr := Ambr
/-- Clauses 5.5.4.5, 5.5.4.6 and 5.5.4.10: nullable variants. -/
abbrev ArpRm := Option Arp
abbrev AmbrRm := Option Ambr
abbrev SliceMbrRm := Option SliceMbr

/-- Table 5.5.4.3-1: `Dynamic5Qi`. -/
structure Dynamic5Qi where
  resourceType : QosResourceType
  priorityLevel : FiveQiPriorityLevel
  packetDelayBudget : PacketDelBudget
  packetErrRate : PacketErrRate
  averWindow : Option AverWindow := none
  maxDataBurstVol : Option MaxDataBurstVol := none
  extMaxDataBurstVol : Option ExtMaxDataBurstVol := none
  extPacketDelBudget : Option ExtPacketDelBudget := none
  cnPacketDelayBudgetDl : Option ExtPacketDelBudget := none
  cnPacketDelayBudgetUl : Option ExtPacketDelBudget := none
  deriving DecidableEq, Repr

/-- `averWindow` only for GBR flows; mandatory maximum data burst volume for delay critical GBR. -/
@[req "REQ-29571-5.5.4.3-001" "REQ-29571-5.5.4.3-002"]
def Dynamic5Qi.presenceValid (d : Dynamic5Qi) : Bool :=
  (d.averWindow.isNone || d.resourceType != .nonGbr) &&
  (d.resourceType != .criticalGbr || d.maxDataBurstVol.isSome)

/-- NOTE 1 of Tables 5.5.4.3-1 and 5.5.4.4-1: how a sender splits a burst volume `v`. -/
def splitBurstVol (extSupported : Bool) (v : Int) : MaxDataBurstVol × Option ExtMaxDataBurstVol :=
  if v ≤ 4095 then (v, none) else (4095, if extSupported then some v else none)

/-- NOTE 2: which of the two values a receiver uses. -/
def receivedBurstVol (extSupported : Bool) (base : MaxDataBurstVol)
    (ext : Option ExtMaxDataBurstVol) : Int :=
  match extSupported, ext with
  | true, some e => e
  | _, _ => base

/-- A receiver supporting the extension recovers exactly the volume sent. -/
theorem receivedBurstVol_split (v : Int) :
    receivedBurstVol true (splitBurstVol true v).1 (splitBurstVol true v).2 = v := by
  unfold splitBurstVol
  split <;> rfl

/-- The split values are always in range for volumes in `1 .. 2000000`. -/
theorem splitBurstVol_valid (s : Bool) (v : Int) (h1 : 1 ≤ v) (h2 : v ≤ 2000000) :
    isValidMaxDataBurstVol (splitBurstVol s v).1 = true ∧
    ∀ e, (splitBurstVol s v).2 = some e → isValidExtMaxDataBurstVol e = true := by
  unfold splitBurstVol
  split
  next h =>
    refine ⟨?_, fun e he => by simp at he⟩
    simp only [isValidMaxDataBurstVol, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h1, h⟩
  next h =>
    refine ⟨rfl, fun e he => ?_⟩
    cases s
    · simp at he
    · simp only [↓reduceIte, Option.some.injEq] at he
      subst he
      simp only [isValidExtMaxDataBurstVol, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Int.lt_of_not_ge h, h2⟩

/-- NOTE 3: packet delay budget used by a receiver, in units of 0.01 ms. -/
def receivedDelayBudget (extSupported : Bool) (base : PacketDelBudget)
    (ext : Option ExtPacketDelBudget) : Int :=
  match extSupported, ext with
  | true, some e => e
  | _, _ => base * 100

/-- Table 5.5.4.4-1: `NonDynamic5Qi` (overrides of standardized or preconfigured values). -/
structure NonDynamic5Qi where
  priorityLevel : Option FiveQiPriorityLevel := none
  averWindow : Option AverWindow := none
  maxDataBurstVol : Option MaxDataBurstVol := none
  extMaxDataBurstVol : Option ExtMaxDataBurstVol := none
  cnPacketDelayBudgetDl : Option ExtPacketDelBudget := none
  cnPacketDelayBudgetUl : Option ExtPacketDelBudget := none
  deriving DecidableEq, Repr

/-- `averWindow` may be present for a GBR or Delay Critical GBR QoS flow. `none` means that the
table says nothing for the resource type. -/
@[req "REQ-29571-5.5.4.4-001"]
def NonDynamic5Qi.averWindowMayBePresent : QosResourceType → Option Bool
  | .nonCriticalGbr | .criticalGbr => some true
  | .nonGbr => none

/-- `maxDataBurstVol` may be present for a Delay Critical GBR QoS flow (`none`: nothing is
said for the resource type). -/
@[req "REQ-29571-5.5.4.4-002"]
def NonDynamic5Qi.maxDataBurstVolMayBePresent : QosResourceType → Option Bool
  | .criticalGbr => some true
  | .nonCriticalGbr | .nonGbr => none

/-- `extMaxDataBurstVol` may be present for a Delay Critical GBR QoS flow (`none`: nothing is
said for the resource type). -/
@[req "REQ-29571-5.5.4.4-003"]
def NonDynamic5Qi.extMaxDataBurstVolMayBePresent : QosResourceType → Option Bool
  | .criticalGbr => some true
  | .nonCriticalGbr | .nonGbr => none

/-- Table 5.5.4.11-1: `PduSetQosPara`. -/
structure PduSetQosPara where
  pduSetDelayBudget : Option ExtPacketDelBudget := none
  pduSetErrRate : Option PacketErrRate := none
  pduSetHandlingInfo : Option PduSetHandlingInfo := none
  deriving DecidableEq, Repr

/-- NOTE of Table 5.5.4.11-1: handling info, or both delay budget and error rate. -/
def PduSetQosPara.valid (p : PduSetQosPara) : Bool :=
  p.pduSetHandlingInfo.isSome || (p.pduSetDelayBudget.isSome && p.pduSetErrRate.isSome)

/-- Table 5.5.4.12-1: `PduSetQosParaRm`. -/
structure PduSetQosParaRm where
  pduSetDelayBudget : Option (Option ExtPacketDelBudget) := none
  pduSetErrRate : Option (Option PacketErrRate) := none
  pduSetHandlingInfo : Option (Option PduSetHandlingInfo) := none
  deriving DecidableEq, Repr

/-- NOTE 1: delay budget and error rate are only removed together. -/
def PduSetQosParaRm.valid (m : PduSetQosParaRm) : Bool :=
  (m.pduSetDelayBudget == some none) == (m.pduSetErrRate == some none)

/-- Applies a modification: only the attributes present in it change. -/
def PduSetQosPara.modify (p : PduSetQosPara) (m : PduSetQosParaRm) : PduSetQosPara :=
  { pduSetDelayBudget := m.pduSetDelayBudget.getD p.pduSetDelayBudget
    pduSetErrRate := m.pduSetErrRate.getD p.pduSetErrRate
    pduSetHandlingInfo := m.pduSetHandlingInfo.getD p.pduSetHandlingInfo }

/-- The modification request that turns `old` into `new`: it carries the changed attributes
only, with `null` for a removed one. -/
@[req "REQ-29571-5.5.4.12-001"]
def PduSetQosPara.modification (old new : PduSetQosPara) : PduSetQosParaRm :=
  { pduSetDelayBudget :=
      if new.pduSetDelayBudget = old.pduSetDelayBudget then none else some new.pduSetDelayBudget
    pduSetErrRate :=
      if new.pduSetErrRate = old.pduSetErrRate then none else some new.pduSetErrRate
    pduSetHandlingInfo :=
      if new.pduSetHandlingInfo = old.pduSetHandlingInfo then none
      else some new.pduSetHandlingInfo }

theorem PduSetQosPara.modify_empty (p : PduSetQosPara) : p.modify {} = p := rfl

/-- Table 5.5.4.17-1: `MriTransferInfo`. -/
structure MriTransferInfo where
  transferMethod : Option MriTransferMethod := none
  deriving DecidableEq, Repr

/-- Table 5.5.4.14-1: `RtpHeaderExtInfo`. -/
structure RtpHeaderExtInfo where
  rtpHeaderExtType : Option RtpHeaderExtType := none
  rtpHeaderExtId : Option Int := none
  longFormat : Option Bool := none
  pduSetSizeActive : Option Bool := none
  pduSetPduCountActive : Option Bool := none
  deriving DecidableEq, Repr

/-- The extension identifier (RFC 8285, 1 to 255) accompanies the extension type. -/
@[req "REQ-29571-5.5.4.14-003"]
def RtpHeaderExtInfo.idValid (i : RtpHeaderExtInfo) : Bool :=
  (i.rtpHeaderExtType.isNone || i.rtpHeaderExtId.isSome) &&
  i.rtpHeaderExtId.all (fun n => 1 ≤ n && n ≤ 255)

/-- A sender of RTP or SRTP with a usable header extension signals its type. -/
@[req "REQ-29571-5.5.4.14-001"]
def RtpHeaderExtInfo.typeRequiredOk (usableExtension : Bool) (i : RtpHeaderExtInfo) : Bool :=
  !usableExtension || i.rtpHeaderExtType.isSome

def RtpHeaderExtInfo.valid (i : RtpHeaderExtInfo) : Bool :=
  i.idValid

/-- `longFormat` may be present with any of the three extension types: adding it keeps a valid
`RtpHeaderExtInfo` valid. -/
@[req "REQ-29571-5.5.4.14-005"]
theorem RtpHeaderExtInfo.longFormat_permitted (i : RtpHeaderExtInfo) (b : Bool)
    (_hType : i.rtpHeaderExtType = some .pduSetMarking ∨
      i.rtpHeaderExtType = some .dynChangingTrafficChar ∨
      i.rtpHeaderExtType = some .expeditedTransferInd)
    (h : i.valid = true) : ({ i with longFormat := some b }).valid = true := h

/-- `pduSetSizeActive` may be present for `PDU_SET_MARKING`. -/
@[req "REQ-29571-5.5.4.14-007"]
theorem RtpHeaderExtInfo.pduSetSizeActive_permitted (i : RtpHeaderExtInfo) (b : Bool)
    (_hType : i.rtpHeaderExtType = some .pduSetMarking) (h : i.valid = true) :
    ({ i with pduSetSizeActive := some b }).valid = true := h

/-- `pduSetPduCountActive` may be present for `PDU_SET_MARKING`. -/
@[req "REQ-29571-5.5.4.14-009"]
theorem RtpHeaderExtInfo.pduSetPduCountActive_permitted (i : RtpHeaderExtInfo) (b : Bool)
    (_hType : i.rtpHeaderExtType = some .pduSetMarking) (h : i.valid = true) :
    ({ i with pduSetPduCountActive := some b }).valid = true := h

/-- Table 5.5.4.14A-1: `RtpHeaderExtInfoRm` (`some none` removes an attribute). -/
structure RtpHeaderExtInfoRm where
  rtpHeaderExtType : Option (Option RtpHeaderExtType) := none
  rtpHeaderExtId : Option (Option Int) := none
  longFormat : Option (Option Bool) := none
  pduSetSizeActive : Option (Option Bool) := none
  pduSetPduCountActive : Option (Option Bool) := none
  deriving DecidableEq, Repr

/-- Applies an `RtpHeaderExtInfoRm` modification. -/
def RtpHeaderExtInfo.modify (i : RtpHeaderExtInfo) (m : RtpHeaderExtInfoRm) : RtpHeaderExtInfo :=
  { rtpHeaderExtType := m.rtpHeaderExtType.getD i.rtpHeaderExtType
    rtpHeaderExtId := m.rtpHeaderExtId.getD i.rtpHeaderExtId
    longFormat := m.longFormat.getD i.longFormat
    pduSetSizeActive := m.pduSetSizeActive.getD i.pduSetSizeActive
    pduSetPduCountActive := m.pduSetPduCountActive.getD i.pduSetPduCountActive }

/-- A modification that carries `rtpHeaderExtType` also carries `rtpHeaderExtId`, and the
resulting information obeys the identifier rules. -/
@[req "REQ-29571-5.5.4.14A-002"]
def RtpHeaderExtInfoRm.validFor (i : RtpHeaderExtInfo) (m : RtpHeaderExtInfoRm) : Bool :=
  (m.rtpHeaderExtType.join.isNone || m.rtpHeaderExtId.join.isSome) && (i.modify m).idValid

/-- `longFormat` may be present when the modified extension type is one of the three types:
adding it to a valid modification keeps the modification valid. -/
@[req "REQ-29571-5.5.4.14A-004"]
theorem RtpHeaderExtInfoRm.longFormat_permitted (i : RtpHeaderExtInfo) (m : RtpHeaderExtInfoRm)
    (b : Bool)
    (_hType : (i.modify m).rtpHeaderExtType = some .pduSetMarking ∨
      (i.modify m).rtpHeaderExtType = some .dynChangingTrafficChar ∨
      (i.modify m).rtpHeaderExtType = some .expeditedTransferInd)
    (h : RtpHeaderExtInfoRm.validFor i m = true) :
    RtpHeaderExtInfoRm.validFor i { m with longFormat := some (some b) } = true := h

/-- `pduSetSizeActive` may be present for `PDU_SET_MARKING` in a modification. -/
@[req "REQ-29571-5.5.4.14A-006"]
theorem RtpHeaderExtInfoRm.pduSetSizeActive_permitted (i : RtpHeaderExtInfo)
    (m : RtpHeaderExtInfoRm) (b : Bool)
    (_hType : (i.modify m).rtpHeaderExtType = some .pduSetMarking) (h : RtpHeaderExtInfoRm.validFor i m = true) :
    RtpHeaderExtInfoRm.validFor i { m with pduSetSizeActive := some (some b) } = true := h

/-- `pduSetPduCountActive` may be present for `PDU_SET_MARKING` in a modification. -/
@[req "REQ-29571-5.5.4.14A-008"]
theorem RtpHeaderExtInfoRm.pduSetPduCountActive_permitted (i : RtpHeaderExtInfo)
    (m : RtpHeaderExtInfoRm) (b : Bool)
    (_hType : (i.modify m).rtpHeaderExtType = some .pduSetMarking) (h : RtpHeaderExtInfoRm.validFor i m = true) :
    RtpHeaderExtInfoRm.validFor i { m with pduSetPduCountActive := some (some b) } = true := h

/-- Table 5.5.4.15-1: `RtpPayloadInfo`. An empty list stands for an absent list. -/
structure RtpPayloadInfo where
  rtpPayloadTypeList : List Nat := []
  rtpPayloadFormat : Option RtpPayloadFormat := none
  deriving DecidableEq, Repr

/-- Payload types are 0 to 127 and are mandatory with a payload format. -/
@[req "REQ-29571-5.5.4.15-001"]
def RtpPayloadInfo.valid (i : RtpPayloadInfo) : Bool :=
  (i.rtpPayloadFormat.isNone || !i.rtpPayloadTypeList.isEmpty) &&
  i.rtpPayloadTypeList.all (· ≤ 127)

/-- Table 5.5.4.16-1: `RtpPayloadInfoRm`. -/
structure RtpPayloadInfoRm where
  rtpPayloadTypeList : Option (Option (List Nat)) := none
  rtpPayloadFormat : Option (Option RtpPayloadFormat) := none
  deriving DecidableEq, Repr

/-- Applies an `RtpPayloadInfoRm` modification; the types in it stay in range. -/
def RtpPayloadInfo.modify (i : RtpPayloadInfo) (m : RtpPayloadInfoRm) : RtpPayloadInfo :=
  { rtpPayloadTypeList := (m.rtpPayloadTypeList.map (·.getD [])).getD i.rtpPayloadTypeList
    rtpPayloadFormat := m.rtpPayloadFormat.getD i.rtpPayloadFormat }

/-- Table 5.5.4.13-1: `ProtocolDescription`. Empty lists stand for absent ones. -/
structure ProtocolDescription where
  transportProto : Option MediaTransportProto := none
  rtpHeaderExtInfo : Option RtpHeaderExtInfo := none
  addRtpHeaderExtInfo : List RtpHeaderExtInfo := []
  rtpPayloadInfoList : List RtpPayloadInfo := []
  mriTransferInfo : Option MriTransferInfo := none
  deriving DecidableEq, Repr

/-- Each additional header extension is valid. -/
def ProtocolDescription.additionalValid (p : ProtocolDescription) : Bool :=
  p.addRtpHeaderExtInfo.all RtpHeaderExtInfo.valid

/-- A usable RTP header extension requires `rtpHeaderExtInfo`, unless the flow is MOQT. The
transport protocol attribute is optional, so an absent one does not lift the rule. -/
@[req "REQ-29571-5.5.4.13-002"]
def ProtocolDescription.headerExtOk (usableExtension : Bool) (p : ProtocolDescription) : Bool :=
  (!(usableExtension && p.transportProto != some .moqt)
    || p.rtpHeaderExtInfo.isSome) && p.rtpHeaderExtInfo.all RtpHeaderExtInfo.valid

/-- Transport protocol, payload information and media related information transfer. -/
def ProtocolDescription.valid (p : ProtocolDescription) : Bool :=
  p.additionalValid && p.rtpHeaderExtInfo.all RtpHeaderExtInfo.valid &&
  p.rtpPayloadInfoList.all RtpPayloadInfo.valid

/-- `addRtpHeaderExtInfo` may be present when `rtpHeaderExtInfo` is: adding valid additional
extensions keeps a valid description valid. -/
@[req "REQ-29571-5.5.4.13-004"]
theorem ProtocolDescription.addRtpHeaderExtInfo_permitted (p : ProtocolDescription)
    (extensions : List RtpHeaderExtInfo) (_hFirst : p.rtpHeaderExtInfo.isSome = true)
    (hx : extensions.all RtpHeaderExtInfo.valid = true) (h : p.valid = true) :
    ({ p with addRtpHeaderExtInfo := extensions }).valid = true := by
  simp only [ProtocolDescription.valid, ProtocolDescription.additionalValid,
    Bool.and_eq_true] at h ⊢
  exact ⟨⟨hx, h.1.2⟩, h.2⟩

/-- NOTE 1: which RTP packets the UPF parses for PDU Set information. -/
def ProtocolDescription.parsesPayloadType (p : ProtocolDescription) (pt : Nat) : Bool :=
  let types := p.rtpPayloadInfoList.flatMap (·.rtpPayloadTypeList)
  types.isEmpty || types.contains pt

/-- Table 5.5.4.13A-1: `ProtocolDescriptionRm`. -/
structure ProtocolDescriptionRm where
  transportProto : Option (Option MediaTransportProto) := none
  rtpHeaderExtInfo : Option (Option RtpHeaderExtInfoRm) := none
  addRtpHeaderExtInfo : Option (List RtpHeaderExtInfo) := none
  rtpPayloadInfoList : Option (Option (List RtpPayloadInfo)) := none
  mriTransferInfo : Option (Option MriTransferInfo) := none
  deriving DecidableEq, Repr

/-- Applies a `ProtocolDescriptionRm` modification. -/
def ProtocolDescription.modify (p : ProtocolDescription) (m : ProtocolDescriptionRm) :
    ProtocolDescription :=
  { transportProto := m.transportProto.getD p.transportProto
    rtpHeaderExtInfo := match m.rtpHeaderExtInfo with
      | none => p.rtpHeaderExtInfo
      | some none => none
      | some (some x) => some ((p.rtpHeaderExtInfo.getD {}).modify x)
    addRtpHeaderExtInfo := m.addRtpHeaderExtInfo.getD p.addRtpHeaderExtInfo
    rtpPayloadInfoList := (m.rtpPayloadInfoList.map (·.getD [])).getD p.rtpPayloadInfoList
    mriTransferInfo := m.mriTransferInfo.getD p.mriTransferInfo }

/-- The additional extensions of the modified description are valid. -/
def ProtocolDescriptionRm.validFor (p : ProtocolDescription) (m : ProtocolDescriptionRm) : Bool :=
  (p.modify m).additionalValid

/-- A modification may carry `addRtpHeaderExtInfo` when the modified description has
`rtpHeaderExtInfo`: adding valid additional extensions keeps the modification valid. -/
@[req "REQ-29571-5.5.4.13A-003"]
theorem ProtocolDescriptionRm.addRtpHeaderExtInfo_permitted (p : ProtocolDescription)
    (m : ProtocolDescriptionRm) (extensions : List RtpHeaderExtInfo)
    (_hFirst : (p.modify m).rtpHeaderExtInfo.isSome = true)
    (hx : extensions.all RtpHeaderExtInfo.valid = true) :
    ProtocolDescriptionRm.validFor p { m with addRtpHeaderExtInfo := some extensions } = true :=
  hx

end FiveGLean.TS29571
