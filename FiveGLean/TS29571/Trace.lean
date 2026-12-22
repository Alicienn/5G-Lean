/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Identifiers
import FiveGLean.TS29571.Qos

/-!
# TS 29.571 clause 5.6: common data types related to 5G Trace

Enumerations (5.6.3), trace, MDT and QoE measurement configuration types (5.6.4)
with their conditional presence rules. Empty lists stand for absent attributes.
-/

namespace FiveGLean.TS29571

open FiveGLean.Spec

/-! ## Enumerations (clause 5.6.3) -/

/-- Table 5.6.3.1-1: `TraceDepth`. -/
@[req "REQ-29571-5.6.3.1-001" "REQ-29571-5.6.3.1-002"]
inductive TraceDepth where
  | minimum
  | medium
  | maximum
  | minimumWoVendorExtension
  | mediumWoVendorExtension
  | maximumWoVendorExtension
  deriving DecidableEq, Repr

/-- Wire string of `TraceDepth`. -/
def TraceDepth.toString : TraceDepth → String
  | .minimum => "MINIMUM"
  | .medium => "MEDIUM"
  | .maximum => "MAXIMUM"
  | .minimumWoVendorExtension => "MINIMUM_WO_VENDOR_EXTENSION"
  | .mediumWoVendorExtension => "MEDIUM_WO_VENDOR_EXTENSION"
  | .maximumWoVendorExtension => "MAXIMUM_WO_VENDOR_EXTENSION"

/-- Parses the wire string of `TraceDepth`. -/
def TraceDepth.ofString? : String → Option TraceDepth
  | "MINIMUM" => some .minimum
  | "MEDIUM" => some .medium
  | "MAXIMUM" => some .maximum
  | "MINIMUM_WO_VENDOR_EXTENSION" => some .minimumWoVendorExtension
  | "MEDIUM_WO_VENDOR_EXTENSION" => some .mediumWoVendorExtension
  | "MAXIMUM_WO_VENDOR_EXTENSION" => some .maximumWoVendorExtension
  | _ => none

theorem TraceDepth.ofString?_toString (e : TraceDepth) : TraceDepth.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.3-1: `JobType`. -/
@[req "REQ-29571-5.6.3.3-001"]
inductive JobType where
  | immediateMdtOnly
  | loggedMdtOnly
  | traceOnly
  | immediateMdtAndTrace
  | loggedMbsfnMdt
  | fiveGcUeLevelMeasurementsOnly
  | traceAndFiveGcUeLevelMeasurementsOnly
  | immediateMdtAndFiveGcUeLevelMeasurements
  | traceImmediateMdtAndFiveGcUeLevelMeasurements
  deriving DecidableEq, Repr

/-- Wire string of `JobType`. -/
def JobType.toString : JobType → String
  | .immediateMdtOnly => "IMMEDIATE_MDT_ONLY"
  | .loggedMdtOnly => "LOGGED_MDT_ONLY"
  | .traceOnly => "TRACE_ONLY"
  | .immediateMdtAndTrace => "IMMEDIATE_MDT_AND_TRACE"
  | .loggedMbsfnMdt => "LOGGED_MBSFN_MDT"
  | .fiveGcUeLevelMeasurementsOnly => "5GC_UE_LEVEL_MEASUREMENTS_ONLY"
  | .traceAndFiveGcUeLevelMeasurementsOnly => "TRACE_AND_5GC_UE_LEVEL_MEASUREMENTS_ONLY"
  | .immediateMdtAndFiveGcUeLevelMeasurements => "IMMEDIATE_MDT_AND_5GC_UE_LEVEL_MEASUREMENTS"
  | .traceImmediateMdtAndFiveGcUeLevelMeasurements => "TRACE_IMMEDIATE_MDT_AND_5GC_UE_LEVEL_MEASUREMENTS"

/-- Parses the wire string of `JobType`. -/
def JobType.ofString? : String → Option JobType
  | "IMMEDIATE_MDT_ONLY" => some .immediateMdtOnly
  | "LOGGED_MDT_ONLY" => some .loggedMdtOnly
  | "TRACE_ONLY" => some .traceOnly
  | "IMMEDIATE_MDT_AND_TRACE" => some .immediateMdtAndTrace
  | "LOGGED_MBSFN_MDT" => some .loggedMbsfnMdt
  | "5GC_UE_LEVEL_MEASUREMENTS_ONLY" => some .fiveGcUeLevelMeasurementsOnly
  | "TRACE_AND_5GC_UE_LEVEL_MEASUREMENTS_ONLY" => some .traceAndFiveGcUeLevelMeasurementsOnly
  | "IMMEDIATE_MDT_AND_5GC_UE_LEVEL_MEASUREMENTS" => some .immediateMdtAndFiveGcUeLevelMeasurements
  | "TRACE_IMMEDIATE_MDT_AND_5GC_UE_LEVEL_MEASUREMENTS" => some .traceImmediateMdtAndFiveGcUeLevelMeasurements
  | _ => none

theorem JobType.ofString?_toString (e : JobType) : JobType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.4-1: `ReportTypeMdt`. -/
@[req "REQ-29571-5.6.3.4-001"]
inductive ReportTypeMdt where
  | periodical
  | eventTrigged
  deriving DecidableEq, Repr

/-- Wire string of `ReportTypeMdt`. -/
def ReportTypeMdt.toString : ReportTypeMdt → String
  | .periodical => "PERIODICAL"
  | .eventTrigged => "EVENT_TRIGGED"

/-- Parses the wire string of `ReportTypeMdt`. -/
def ReportTypeMdt.ofString? : String → Option ReportTypeMdt
  | "PERIODICAL" => some .periodical
  | "EVENT_TRIGGED" => some .eventTrigged
  | _ => none

theorem ReportTypeMdt.ofString?_toString (e : ReportTypeMdt) : ReportTypeMdt.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.5-1: `MeasurementLteForMdt`. -/
@[req "REQ-29571-5.6.3.5-001"]
inductive MeasurementLteForMdt where
  | m1
  | m2
  | m3
  | m4Dl
  | m4Ul
  | m5Dl
  | m5Ul
  | m6Dl
  | m6Ul
  | m7Dl
  | m7Ul
  | m8
  | m9
  deriving DecidableEq, Repr

/-- Wire string of `MeasurementLteForMdt`. -/
def MeasurementLteForMdt.toString : MeasurementLteForMdt → String
  | .m1 => "M1"
  | .m2 => "M2"
  | .m3 => "M3"
  | .m4Dl => "M4_DL"
  | .m4Ul => "M4_UL"
  | .m5Dl => "M5_DL"
  | .m5Ul => "M5_UL"
  | .m6Dl => "M6_DL"
  | .m6Ul => "M6_UL"
  | .m7Dl => "M7_DL"
  | .m7Ul => "M7_UL"
  | .m8 => "M8"
  | .m9 => "M9"

/-- Parses the wire string of `MeasurementLteForMdt`. -/
def MeasurementLteForMdt.ofString? : String → Option MeasurementLteForMdt
  | "M1" => some .m1
  | "M2" => some .m2
  | "M3" => some .m3
  | "M4_DL" => some .m4Dl
  | "M4_UL" => some .m4Ul
  | "M5_DL" => some .m5Dl
  | "M5_UL" => some .m5Ul
  | "M6_DL" => some .m6Dl
  | "M6_UL" => some .m6Ul
  | "M7_DL" => some .m7Dl
  | "M7_UL" => some .m7Ul
  | "M8" => some .m8
  | "M9" => some .m9
  | _ => none

theorem MeasurementLteForMdt.ofString?_toString (e : MeasurementLteForMdt) : MeasurementLteForMdt.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.6-1: `MeasurementNrForMdt`. -/
@[req "REQ-29571-5.6.3.6-001"]
inductive MeasurementNrForMdt where
  | m1
  | m2
  | m3
  | m4Dl
  | m4Ul
  | m5Dl
  | m5Ul
  | m6Dl
  | m6Ul
  | m7Dl
  | m7Ul
  | m8
  | m9
  deriving DecidableEq, Repr

/-- Wire string of `MeasurementNrForMdt`. -/
def MeasurementNrForMdt.toString : MeasurementNrForMdt → String
  | .m1 => "M1"
  | .m2 => "M2"
  | .m3 => "M3"
  | .m4Dl => "M4_DL"
  | .m4Ul => "M4_UL"
  | .m5Dl => "M5_DL"
  | .m5Ul => "M5_UL"
  | .m6Dl => "M6_DL"
  | .m6Ul => "M6_UL"
  | .m7Dl => "M7_DL"
  | .m7Ul => "M7_UL"
  | .m8 => "M8"
  | .m9 => "M9"

/-- Parses the wire string of `MeasurementNrForMdt`. -/
def MeasurementNrForMdt.ofString? : String → Option MeasurementNrForMdt
  | "M1" => some .m1
  | "M2" => some .m2
  | "M3" => some .m3
  | "M4_DL" => some .m4Dl
  | "M4_UL" => some .m4Ul
  | "M5_DL" => some .m5Dl
  | "M5_UL" => some .m5Ul
  | "M6_DL" => some .m6Dl
  | "M6_UL" => some .m6Ul
  | "M7_DL" => some .m7Dl
  | "M7_UL" => some .m7Ul
  | "M8" => some .m8
  | "M9" => some .m9
  | _ => none

theorem MeasurementNrForMdt.ofString?_toString (e : MeasurementNrForMdt) : MeasurementNrForMdt.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.7-1: `SensorMeasurement`. -/
@[req "REQ-29571-5.6.3.7-001"]
inductive SensorMeasurement where
  | barometricPressure
  | ueSpeed
  | ueOrientation
  deriving DecidableEq, Repr

/-- Wire string of `SensorMeasurement`. -/
def SensorMeasurement.toString : SensorMeasurement → String
  | .barometricPressure => "BAROMETRIC_PRESSURE"
  | .ueSpeed => "UE_SPEED"
  | .ueOrientation => "UE_ORIENTATION"

/-- Parses the wire string of `SensorMeasurement`. -/
def SensorMeasurement.ofString? : String → Option SensorMeasurement
  | "BAROMETRIC_PRESSURE" => some .barometricPressure
  | "UE_SPEED" => some .ueSpeed
  | "UE_ORIENTATION" => some .ueOrientation
  | _ => none

theorem SensorMeasurement.ofString?_toString (e : SensorMeasurement) : SensorMeasurement.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.8-1: `ReportingTrigger`. -/
@[req "REQ-29571-5.6.3.8-001"]
inductive ReportingTrigger where
  | periodical
  | eventA2
  | eventA2Periodic
  | allRrmEventTriggers
  deriving DecidableEq, Repr

/-- Wire string of `ReportingTrigger`. -/
def ReportingTrigger.toString : ReportingTrigger → String
  | .periodical => "PERIODICAL"
  | .eventA2 => "EVENT_A2"
  | .eventA2Periodic => "EVENT_A2_PERIODIC"
  | .allRrmEventTriggers => "ALL_RRM_EVENT_TRIGGERS"

/-- Parses the wire string of `ReportingTrigger`. -/
def ReportingTrigger.ofString? : String → Option ReportingTrigger
  | "PERIODICAL" => some .periodical
  | "EVENT_A2" => some .eventA2
  | "EVENT_A2_PERIODIC" => some .eventA2Periodic
  | "ALL_RRM_EVENT_TRIGGERS" => some .allRrmEventTriggers
  | _ => none

theorem ReportingTrigger.ofString?_toString (e : ReportingTrigger) : ReportingTrigger.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.9-1: `ReportIntervalMdt`. -/
@[req "REQ-29571-5.6.3.9-001"]
inductive ReportIntervalMdt where
  | n120
  | n240
  | n480
  | n640
  | n1024
  | n2048
  | n5120
  | n10240
  | n60000
  | n360000
  | n720000
  | n1800000
  | n3600000
  deriving DecidableEq, Repr

/-- Wire string of `ReportIntervalMdt`. -/
def ReportIntervalMdt.toString : ReportIntervalMdt → String
  | .n120 => "120"
  | .n240 => "240"
  | .n480 => "480"
  | .n640 => "640"
  | .n1024 => "1024"
  | .n2048 => "2048"
  | .n5120 => "5120"
  | .n10240 => "10240"
  | .n60000 => "60000"
  | .n360000 => "360000"
  | .n720000 => "720000"
  | .n1800000 => "1800000"
  | .n3600000 => "3600000"

/-- Parses the wire string of `ReportIntervalMdt`. -/
def ReportIntervalMdt.ofString? : String → Option ReportIntervalMdt
  | "120" => some .n120
  | "240" => some .n240
  | "480" => some .n480
  | "640" => some .n640
  | "1024" => some .n1024
  | "2048" => some .n2048
  | "5120" => some .n5120
  | "10240" => some .n10240
  | "60000" => some .n60000
  | "360000" => some .n360000
  | "720000" => some .n720000
  | "1800000" => some .n1800000
  | "3600000" => some .n3600000
  | _ => none

theorem ReportIntervalMdt.ofString?_toString (e : ReportIntervalMdt) : ReportIntervalMdt.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.10-1: `ReportAmountMdt`. -/
@[req "REQ-29571-5.6.3.10-001"]
inductive ReportAmountMdt where
  | n1
  | n2
  | n4
  | n8
  | n16
  | n32
  | n64
  | infinity
  deriving DecidableEq, Repr

/-- Wire string of `ReportAmountMdt`. -/
def ReportAmountMdt.toString : ReportAmountMdt → String
  | .n1 => "1"
  | .n2 => "2"
  | .n4 => "4"
  | .n8 => "8"
  | .n16 => "16"
  | .n32 => "32"
  | .n64 => "64"
  | .infinity => "infinity"

/-- Parses the wire string of `ReportAmountMdt`. -/
def ReportAmountMdt.ofString? : String → Option ReportAmountMdt
  | "1" => some .n1
  | "2" => some .n2
  | "4" => some .n4
  | "8" => some .n8
  | "16" => some .n16
  | "32" => some .n32
  | "64" => some .n64
  | "infinity" => some .infinity
  | _ => none

theorem ReportAmountMdt.ofString?_toString (e : ReportAmountMdt) : ReportAmountMdt.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.11-1: `EventForMdt`. -/
@[req "REQ-29571-5.6.3.11-001"]
inductive EventForMdt where
  | outOfCoverage
  | a2Event
  deriving DecidableEq, Repr

/-- Wire string of `EventForMdt`. -/
def EventForMdt.toString : EventForMdt → String
  | .outOfCoverage => "OUT_OF_COVERAGE"
  | .a2Event => "A2_EVENT"

/-- Parses the wire string of `EventForMdt`. -/
def EventForMdt.ofString? : String → Option EventForMdt
  | "OUT_OF_COVERAGE" => some .outOfCoverage
  | "A2_EVENT" => some .a2Event
  | _ => none

theorem EventForMdt.ofString?_toString (e : EventForMdt) : EventForMdt.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.12-1: `LoggingIntervalMdt`. -/
@[req "REQ-29571-5.6.3.12-001"]
inductive LoggingIntervalMdt where
  | n128
  | n256
  | n512
  | n1024
  | n2048
  | n3072
  | n4096
  | n6144
  deriving DecidableEq, Repr

/-- Wire string of `LoggingIntervalMdt`. -/
def LoggingIntervalMdt.toString : LoggingIntervalMdt → String
  | .n128 => "128"
  | .n256 => "256"
  | .n512 => "512"
  | .n1024 => "1024"
  | .n2048 => "2048"
  | .n3072 => "3072"
  | .n4096 => "4096"
  | .n6144 => "6144"

/-- Parses the wire string of `LoggingIntervalMdt`. -/
def LoggingIntervalMdt.ofString? : String → Option LoggingIntervalMdt
  | "128" => some .n128
  | "256" => some .n256
  | "512" => some .n512
  | "1024" => some .n1024
  | "2048" => some .n2048
  | "3072" => some .n3072
  | "4096" => some .n4096
  | "6144" => some .n6144
  | _ => none

theorem LoggingIntervalMdt.ofString?_toString (e : LoggingIntervalMdt) : LoggingIntervalMdt.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.13-1: `LoggingDurationMdt`. -/
@[req "REQ-29571-5.6.3.13-001"]
inductive LoggingDurationMdt where
  | n600
  | n1200
  | n2400
  | n3600
  | n5400
  | n7200
  deriving DecidableEq, Repr

/-- Wire string of `LoggingDurationMdt`. -/
def LoggingDurationMdt.toString : LoggingDurationMdt → String
  | .n600 => "600"
  | .n1200 => "1200"
  | .n2400 => "2400"
  | .n3600 => "3600"
  | .n5400 => "5400"
  | .n7200 => "7200"

/-- Parses the wire string of `LoggingDurationMdt`. -/
def LoggingDurationMdt.ofString? : String → Option LoggingDurationMdt
  | "600" => some .n600
  | "1200" => some .n1200
  | "2400" => some .n2400
  | "3600" => some .n3600
  | "5400" => some .n5400
  | "7200" => some .n7200
  | _ => none

theorem LoggingDurationMdt.ofString?_toString (e : LoggingDurationMdt) : LoggingDurationMdt.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.14-1: `PositioningMethodMdt`. -/
@[req "REQ-29571-5.6.3.14-001"]
inductive PositioningMethodMdt where
  | gnss
  | eCellId
  deriving DecidableEq, Repr

/-- Wire string of `PositioningMethodMdt`. -/
def PositioningMethodMdt.toString : PositioningMethodMdt → String
  | .gnss => "GNSS"
  | .eCellId => "E_CELL_ID"

/-- Parses the wire string of `PositioningMethodMdt`. -/
def PositioningMethodMdt.ofString? : String → Option PositioningMethodMdt
  | "GNSS" => some .gnss
  | "E_CELL_ID" => some .eCellId
  | _ => none

theorem PositioningMethodMdt.ofString?_toString (e : PositioningMethodMdt) : PositioningMethodMdt.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.15-1: `CollectionPeriodRmmLteMdt`. -/
@[req "REQ-29571-5.6.3.15-001"]
inductive CollectionPeriodRmmLteMdt where
  | n1024
  | n1280
  | n2048
  | n2560
  | n5120
  | n10240
  | n60000
  deriving DecidableEq, Repr

/-- Wire string of `CollectionPeriodRmmLteMdt`. -/
def CollectionPeriodRmmLteMdt.toString : CollectionPeriodRmmLteMdt → String
  | .n1024 => "1024"
  | .n1280 => "1280"
  | .n2048 => "2048"
  | .n2560 => "2560"
  | .n5120 => "5120"
  | .n10240 => "10240"
  | .n60000 => "60000"

/-- Parses the wire string of `CollectionPeriodRmmLteMdt`. -/
def CollectionPeriodRmmLteMdt.ofString? : String → Option CollectionPeriodRmmLteMdt
  | "1024" => some .n1024
  | "1280" => some .n1280
  | "2048" => some .n2048
  | "2560" => some .n2560
  | "5120" => some .n5120
  | "10240" => some .n10240
  | "60000" => some .n60000
  | _ => none

theorem CollectionPeriodRmmLteMdt.ofString?_toString (e : CollectionPeriodRmmLteMdt) : CollectionPeriodRmmLteMdt.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.16-1: `MeasurementPeriodLteMdt`. -/
@[req "REQ-29571-5.6.3.16-001"]
inductive MeasurementPeriodLteMdt where
  | n1024
  | n1280
  | n2048
  | n2560
  | n5120
  | n10240
  | n60000
  deriving DecidableEq, Repr

/-- Wire string of `MeasurementPeriodLteMdt`. -/
def MeasurementPeriodLteMdt.toString : MeasurementPeriodLteMdt → String
  | .n1024 => "1024"
  | .n1280 => "1280"
  | .n2048 => "2048"
  | .n2560 => "2560"
  | .n5120 => "5120"
  | .n10240 => "10240"
  | .n60000 => "60000"

/-- Parses the wire string of `MeasurementPeriodLteMdt`. -/
def MeasurementPeriodLteMdt.ofString? : String → Option MeasurementPeriodLteMdt
  | "1024" => some .n1024
  | "1280" => some .n1280
  | "2048" => some .n2048
  | "2560" => some .n2560
  | "5120" => some .n5120
  | "10240" => some .n10240
  | "60000" => some .n60000
  | _ => none

theorem MeasurementPeriodLteMdt.ofString?_toString (e : MeasurementPeriodLteMdt) : MeasurementPeriodLteMdt.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.17-1: `ReportIntervalNrMdt`. -/
@[req "REQ-29571-5.6.3.17-001"]
inductive ReportIntervalNrMdt where
  | n120
  | n240
  | n480
  | n640
  | n1024
  | n2048
  | n5120
  | n10240
  | n20480
  | n40960
  | n60000
  | n360000
  | n720000
  | n1800000
  | n3600000
  deriving DecidableEq, Repr

/-- Wire string of `ReportIntervalNrMdt`. -/
def ReportIntervalNrMdt.toString : ReportIntervalNrMdt → String
  | .n120 => "120"
  | .n240 => "240"
  | .n480 => "480"
  | .n640 => "640"
  | .n1024 => "1024"
  | .n2048 => "2048"
  | .n5120 => "5120"
  | .n10240 => "10240"
  | .n20480 => "20480"
  | .n40960 => "40960"
  | .n60000 => "60000"
  | .n360000 => "360000"
  | .n720000 => "720000"
  | .n1800000 => "1800000"
  | .n3600000 => "3600000"

/-- Parses the wire string of `ReportIntervalNrMdt`. -/
def ReportIntervalNrMdt.ofString? : String → Option ReportIntervalNrMdt
  | "120" => some .n120
  | "240" => some .n240
  | "480" => some .n480
  | "640" => some .n640
  | "1024" => some .n1024
  | "2048" => some .n2048
  | "5120" => some .n5120
  | "10240" => some .n10240
  | "20480" => some .n20480
  | "40960" => some .n40960
  | "60000" => some .n60000
  | "360000" => some .n360000
  | "720000" => some .n720000
  | "1800000" => some .n1800000
  | "3600000" => some .n3600000
  | _ => none

theorem ReportIntervalNrMdt.ofString?_toString (e : ReportIntervalNrMdt) : ReportIntervalNrMdt.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.18-1: `LoggingIntervalNrMdt`. -/
@[req "REQ-29571-5.6.3.18-001"]
inductive LoggingIntervalNrMdt where
  | n1280
  | n2560
  | n5120
  | n10240
  | n20480
  | n30720
  | n40960
  | n61440
  | n320
  | n640
  | infinity
  deriving DecidableEq, Repr

/-- Wire string of `LoggingIntervalNrMdt`. -/
def LoggingIntervalNrMdt.toString : LoggingIntervalNrMdt → String
  | .n1280 => "1280"
  | .n2560 => "2560"
  | .n5120 => "5120"
  | .n10240 => "10240"
  | .n20480 => "20480"
  | .n30720 => "30720"
  | .n40960 => "40960"
  | .n61440 => "61440"
  | .n320 => "320"
  | .n640 => "640"
  | .infinity => "infinity"

/-- Parses the wire string of `LoggingIntervalNrMdt`. -/
def LoggingIntervalNrMdt.ofString? : String → Option LoggingIntervalNrMdt
  | "1280" => some .n1280
  | "2560" => some .n2560
  | "5120" => some .n5120
  | "10240" => some .n10240
  | "20480" => some .n20480
  | "30720" => some .n30720
  | "40960" => some .n40960
  | "61440" => some .n61440
  | "320" => some .n320
  | "640" => some .n640
  | "infinity" => some .infinity
  | _ => none

theorem LoggingIntervalNrMdt.ofString?_toString (e : LoggingIntervalNrMdt) : LoggingIntervalNrMdt.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.19-1: `CollectionPeriodRmmNrMdt`. -/
@[req "REQ-29571-5.6.3.19-001"]
inductive CollectionPeriodRmmNrMdt where
  | n1024
  | n2048
  | n5120
  | n10240
  | n60000
  deriving DecidableEq, Repr

/-- Wire string of `CollectionPeriodRmmNrMdt`. -/
def CollectionPeriodRmmNrMdt.toString : CollectionPeriodRmmNrMdt → String
  | .n1024 => "1024"
  | .n2048 => "2048"
  | .n5120 => "5120"
  | .n10240 => "10240"
  | .n60000 => "60000"

/-- Parses the wire string of `CollectionPeriodRmmNrMdt`. -/
def CollectionPeriodRmmNrMdt.ofString? : String → Option CollectionPeriodRmmNrMdt
  | "1024" => some .n1024
  | "2048" => some .n2048
  | "5120" => some .n5120
  | "10240" => some .n10240
  | "60000" => some .n60000
  | _ => none

theorem CollectionPeriodRmmNrMdt.ofString?_toString (e : CollectionPeriodRmmNrMdt) : CollectionPeriodRmmNrMdt.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.20-1: `LoggingDurationNrMdt`. -/
@[req "REQ-29571-5.6.3.20-001"]
inductive LoggingDurationNrMdt where
  | n600
  | n1200
  | n2400
  | n3600
  | n5400
  | n7200
  deriving DecidableEq, Repr

/-- Wire string of `LoggingDurationNrMdt`. -/
def LoggingDurationNrMdt.toString : LoggingDurationNrMdt → String
  | .n600 => "600"
  | .n1200 => "1200"
  | .n2400 => "2400"
  | .n3600 => "3600"
  | .n5400 => "5400"
  | .n7200 => "7200"

/-- Parses the wire string of `LoggingDurationNrMdt`. -/
def LoggingDurationNrMdt.ofString? : String → Option LoggingDurationNrMdt
  | "600" => some .n600
  | "1200" => some .n1200
  | "2400" => some .n2400
  | "3600" => some .n3600
  | "5400" => some .n5400
  | "7200" => some .n7200
  | _ => none

theorem LoggingDurationNrMdt.ofString?_toString (e : LoggingDurationNrMdt) : LoggingDurationNrMdt.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.21-1: `QoeServiceType`. -/
@[req "REQ-29571-5.6.3.21-001" "REQ-29571-5.6.3.21-002"]
inductive QoeServiceType where
  | dash
  | mtsi
  | vr
  deriving DecidableEq, Repr

/-- Wire string of `QoeServiceType`. -/
def QoeServiceType.toString : QoeServiceType → String
  | .dash => "DASH"
  | .mtsi => "MTSI"
  | .vr => "VR"

/-- Parses the wire string of `QoeServiceType`. -/
def QoeServiceType.ofString? : String → Option QoeServiceType
  | "DASH" => some .dash
  | "MTSI" => some .mtsi
  | "VR" => some .vr
  | _ => none

theorem QoeServiceType.ofString?_toString (e : QoeServiceType) : QoeServiceType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.22-1: `AvailableRanVisibleQoeMetric`. -/
@[req "REQ-29571-5.6.3.22-001"]
inductive AvailableRanVisibleQoeMetric where
  | applicationLayerBufferLevelList
  | playoutDelayForMediaStartup
  deriving DecidableEq, Repr

/-- Wire string of `AvailableRanVisibleQoeMetric`. -/
def AvailableRanVisibleQoeMetric.toString : AvailableRanVisibleQoeMetric → String
  | .applicationLayerBufferLevelList => "APPLICATION_LAYER_BUFFER_LEVEL_LIST"
  | .playoutDelayForMediaStartup => "PLAYOUT_DELAY_FOR_MEDIA_STARTUP"

/-- Parses the wire string of `AvailableRanVisibleQoeMetric`. -/
def AvailableRanVisibleQoeMetric.ofString? : String → Option AvailableRanVisibleQoeMetric
  | "APPLICATION_LAYER_BUFFER_LEVEL_LIST" => some .applicationLayerBufferLevelList
  | "PLAYOUT_DELAY_FOR_MEDIA_STARTUP" => some .playoutDelayForMediaStartup
  | _ => none

theorem AvailableRanVisibleQoeMetric.ofString?_toString (e : AvailableRanVisibleQoeMetric) : AvailableRanVisibleQoeMetric.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.23-1: `MeasurementType`. -/
inductive MeasurementType where
  | gtpDelaydlpsaupfuemeanSnssaiQfi
  | gtpDelayulpsaupfuemeanexcd1SnssaiQfi
  | gtpDelaydlpsaupfuemeanincd1SnssaiQfi
  | gtpDelayulpsaupfngranmeanSnssaiQfi
  | gtpDelaydlpsaupfngranmeanSnssaiQfi
  | gtpRttdelaypsaupfngranmean
  | gtpRttdelaypsaupfngranmeanSnssai
  | gtpRttdelaypsaupfngranmeanQfi
  | gtpRttdelaypsaupfngranmeanSnssaiQfi
  deriving DecidableEq, Repr

/-- Wire string of `MeasurementType`. -/
def MeasurementType.toString : MeasurementType → String
  | .gtpDelaydlpsaupfuemeanSnssaiQfi => "GTP_DELAYDLPSAUPFUEMEAN_SNSSAI_QFI"
  | .gtpDelayulpsaupfuemeanexcd1SnssaiQfi => "GTP_DELAYULPSAUPFUEMEANEXCD1_SNSSAI_QFI"
  | .gtpDelaydlpsaupfuemeanincd1SnssaiQfi => "GTP_DELAYDLPSAUPFUEMEANINCD1_SNSSAI_QFI"
  | .gtpDelayulpsaupfngranmeanSnssaiQfi => "GTP_DELAYULPSAUPFNGRANMEAN_SNSSAI_QFI"
  | .gtpDelaydlpsaupfngranmeanSnssaiQfi => "GTP_DELAYDLPSAUPFNGRANMEAN_SNSSAI_QFI"
  | .gtpRttdelaypsaupfngranmean => "GTP_RTTDELAYPSAUPFNGRANMEAN"
  | .gtpRttdelaypsaupfngranmeanSnssai => "GTP_RTTDELAYPSAUPFNGRANMEAN_SNSSAI"
  | .gtpRttdelaypsaupfngranmeanQfi => "GTP_RTTDELAYPSAUPFNGRANMEAN_QFI"
  | .gtpRttdelaypsaupfngranmeanSnssaiQfi => "GTP_RTTDELAYPSAUPFNGRANMEAN_SNSSAI_QFI"

/-- Parses the wire string of `MeasurementType`. -/
def MeasurementType.ofString? : String → Option MeasurementType
  | "GTP_DELAYDLPSAUPFUEMEAN_SNSSAI_QFI" => some .gtpDelaydlpsaupfuemeanSnssaiQfi
  | "GTP_DELAYULPSAUPFUEMEANEXCD1_SNSSAI_QFI" => some .gtpDelayulpsaupfuemeanexcd1SnssaiQfi
  | "GTP_DELAYDLPSAUPFUEMEANINCD1_SNSSAI_QFI" => some .gtpDelaydlpsaupfuemeanincd1SnssaiQfi
  | "GTP_DELAYULPSAUPFNGRANMEAN_SNSSAI_QFI" => some .gtpDelayulpsaupfngranmeanSnssaiQfi
  | "GTP_DELAYDLPSAUPFNGRANMEAN_SNSSAI_QFI" => some .gtpDelaydlpsaupfngranmeanSnssaiQfi
  | "GTP_RTTDELAYPSAUPFNGRANMEAN" => some .gtpRttdelaypsaupfngranmean
  | "GTP_RTTDELAYPSAUPFNGRANMEAN_SNSSAI" => some .gtpRttdelaypsaupfngranmeanSnssai
  | "GTP_RTTDELAYPSAUPFNGRANMEAN_QFI" => some .gtpRttdelaypsaupfngranmeanQfi
  | "GTP_RTTDELAYPSAUPFNGRANMEAN_SNSSAI_QFI" => some .gtpRttdelaypsaupfngranmeanSnssaiQfi
  | _ => none

theorem MeasurementType.ofString?_toString (e : MeasurementType) : MeasurementType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.24-1: `BluetoothRssi`. -/
@[req "REQ-29571-5.6.3.24-001"]
inductive BluetoothRssi where
  | isTrue
  deriving DecidableEq, Repr

/-- Wire string of `BluetoothRssi`. -/
def BluetoothRssi.toString : BluetoothRssi → String
  | .isTrue => "TRUE"

/-- Parses the wire string of `BluetoothRssi`. -/
def BluetoothRssi.ofString? : String → Option BluetoothRssi
  | "TRUE" => some .isTrue
  | _ => none

theorem BluetoothRssi.ofString?_toString (e : BluetoothRssi) : BluetoothRssi.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.25-1: `WlanRssi`. -/
@[req "REQ-29571-5.6.3.25-001"]
inductive WlanRssi where
  | isTrue
  deriving DecidableEq, Repr

/-- Wire string of `WlanRssi`. -/
def WlanRssi.toString : WlanRssi → String
  | .isTrue => "TRUE"

/-- Parses the wire string of `WlanRssi`. -/
def WlanRssi.ofString? : String → Option WlanRssi
  | "TRUE" => some .isTrue
  | _ => none

theorem WlanRssi.ofString?_toString (e : WlanRssi) : WlanRssi.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.6.3.26-1: `WlanRtt`. -/
@[req "REQ-29571-5.6.3.26-001"]
inductive WlanRtt where
  | isTrue
  deriving DecidableEq, Repr

/-- Wire string of `WlanRtt`. -/
def WlanRtt.toString : WlanRtt → String
  | .isTrue => "TRUE"

/-- Parses the wire string of `WlanRtt`. -/
def WlanRtt.ofString? : String → Option WlanRtt
  | "TRUE" => some .isTrue
  | _ => none

theorem WlanRtt.ofString?_toString (e : WlanRtt) : WlanRtt.ofString? e.toString = some e := by
  cases e <;> rfl

/-! ## Simple data types (clause 5.6.2) -/

/-- Table 5.6.2-1: `PhysCellId`, 0 to 1007. -/
abbrev PhysCellId := Int
def isValidPhysCellId (n : PhysCellId) : Bool := 0 ≤ n && n ≤ 1007

/-- Table 5.6.2-1: `ArfcnValueNR`, 0 to 3279165. -/
abbrev ArfcnValueNR := Int
def isValidArfcnValueNR (n : ArfcnValueNR) : Bool := 0 ≤ n && n ≤ 3279165

/-- MCC (3 digits) and MNC (2 or 3 digits). -/
def isMccMnc (mcc mnc : List Char) : Bool :=
  mcc.length == 3 && mcc.all isAsciiDigit && (mnc.length == 2 || mnc.length == 3) &&
    mnc.all isAsciiDigit

/-- Table 5.6.2-1: `QoeReference`, `MCC-MNC-QMC ID`. -/
def isValidQoeReference (s : String) : Bool :=
  match splitOnChar '-' s.toList with
  | [mcc, mnc, qmc] => isMccMnc mcc mnc && isHexString 6 qmc
  | _ => false

/-- Table 5.6.2-1: `MdtAlignmentInfo`, trace reference and recording session reference. -/
def isValidMdtAlignmentInfo (s : String) : Bool :=
  match splitOnChar '-' s.toList with
  | [mcc, mnc, tid, sess] => isMccMnc mcc mnc && isHexString 6 tid && isHexString 4 sess
  | _ => false

/-! ## Trace data (Table 5.6.4.1-1) -/

/-- A Trace ID: three octets as six hexadecimal characters, most significant first. -/
@[req "REQ-29571-5.6.4.1-002" "REQ-29571-5.6.4.1-003"]
def isValidTraceId (s : String) : Bool := isHexString 6 s.toList

/-- Value of a hexadecimal string, most significant character first. -/
@[req "REQ-29571-5.6.4.1-004" "REQ-29571-5.6.4.1-007"]
def hexStringValue (s : String) : Nat :=
  s.toList.foldl (fun n c => 16 * n + (hexVal? c).getD 0) 0

#guard hexStringValue "000102" == 258

/-- `traceRef`: `<MCC><MNC>-<Trace ID>`. -/
@[req "REQ-29571-5.6.4.1-001"]
def isValidTraceRef (s : String) : Bool :=
  match splitOnChar '-' s.toList with
  | [plmn, tid] =>
    (plmn.length == 5 || plmn.length == 6) && plmn.all isAsciiDigit && isHexString 6 tid
  | _ => false

/-- Builds a `traceRef`. -/
def mkTraceRef (mcc mnc traceId : String) : String := mcc ++ mnc ++ "-" ++ traceId

#guard isValidTraceRef (mkTraceRef "208" "93" "0A1b2C")

/-- `neTypeList`: non-empty hexadecimal octet string coded as in TS 32.422. -/
@[req "REQ-29571-5.6.4.1-005" "REQ-29571-5.6.4.1-006" "REQ-29571-5.6.4.1-008"]
def isValidNeTypeList (s : String) : Bool := !s.isEmpty && s.toList.all isHexChar

/-- `eventList`: same coding as `neTypeList`. -/
@[req "REQ-29571-5.6.4.1-009" "REQ-29571-5.6.4.1-010" "REQ-29571-5.6.4.1-011"
  "REQ-29571-5.6.4.1-012"]
def isValidTraceEventList (s : String) : Bool := !s.isEmpty && s.toList.all isHexChar

/-- `interfaceList`: same coding as `neTypeList`. -/
@[req "REQ-29571-5.6.4.1-016" "REQ-29571-5.6.4.1-017" "REQ-29571-5.6.4.1-018"
  "REQ-29571-5.6.4.1-019"]
def isValidInterfaceList (s : String) : Bool := !s.isEmpty && s.toList.all isHexChar

/-- Table 5.6.4.1-1: `TraceData`. -/
structure TraceData where
  traceRef : String
  traceDepth : TraceDepth
  neTypeList : String
  eventList : String
  collectionEntityIpv4Addr : Option Ipv4Addr := none
  collectionEntityIpv6Addr : Option Ipv6Addr := none
  traceReportingConsumerUri : Option Uri := none
  interfaceList : Option String := none
  jobType : Option JobType := none
  deriving DecidableEq, Repr

/-- At least one address of the Trace Collection Entity is present. -/
@[req "REQ-29571-5.6.4.1-013" "REQ-29571-5.6.4.1-014"]
def TraceData.hasCollectionAddress (t : TraceData) : Bool :=
  t.collectionEntityIpv4Addr.isSome || t.collectionEntityIpv6Addr.isSome

/-- Where trace records go. -/
inductive TraceSink where
  | consumer (uri : Uri)
  | collector (v4 : Option Ipv4Addr) (v6 : Option Ipv6Addr)
  deriving DecidableEq, Repr

/-- The Trace Reporting Consumer URI takes precedence over the collector address. -/
@[req "REQ-29571-5.6.4.1-015"]
def TraceData.sink (t : TraceData) : TraceSink :=
  match t.traceReportingConsumerUri with
  | some u => .consumer u
  | none => .collector t.collectionEntityIpv4Addr t.collectionEntityIpv6Addr

theorem TraceData.sink_of_uri (t : TraceData) (u : Uri) (h : t.traceReportingConsumerUri = some u) :
    t.sink = .consumer u := by simp [TraceData.sink, h]

/-- Without `interfaceList`, all interfaces of the listed NE types are traced. -/
@[req "REQ-29571-5.6.4.1-020"]
def TraceData.tracedInterfaces (t : TraceData) (applicable listed : List String) : List String :=
  if t.interfaceList.isNone then applicable else listed

/-- The `jobType` of `TraceData` is present when available and is then `TRACE_ONLY`. -/
@[req "REQ-29571-5.6.4.1-021" "REQ-29571-5.6.4.1-022"]
def TraceData.jobTypeValid (t : TraceData) (available : Bool) : Bool :=
  (!available || t.jobType.isSome) && t.jobType.all (· == .traceOnly)

/-! ## Area scope (Tables 5.6.4.3-1, 5.6.4.4-1, 5.6.4.10-1 to 5.6.4.16-1) -/

/-- Table 5.6.4.4-1: `TacInfo`. -/
structure TacInfo where
  tacList : List Tac
  deriving DecidableEq, Repr

@[req "REQ-29571-5.6.4.4-001"]
def TacInfo.valid (i : TacInfo) : Bool := !i.tacList.isEmpty

/-- Table 5.6.4.10-1: `CagInfo`. -/
structure CagInfo where
  cagList : List CagId
  deriving DecidableEq, Repr

@[req "REQ-29571-5.6.4.10-001"]
def CagInfo.valid (i : CagInfo) : Bool := !i.cagList.isEmpty && i.cagList.all isValidCagId

/-- Table 5.6.4.11-1: `NidInfo`. -/
structure NidInfo where
  nidList : List Nid
  deriving DecidableEq, Repr

@[req "REQ-29571-5.6.4.11-001"]
def NidInfo.valid (i : NidInfo) : Bool := !i.nidList.isEmpty

/-- Table 5.6.4.14-1: `CellIdNid`. -/
structure CellIdNid where
  cellId : NrCellId
  nid : Nid
  deriving DecidableEq, Repr

/-- Table 5.6.4.13-1: `CellIdNidInfo`. -/
structure CellIdNidInfo where
  cellIdNidList : List CellIdNid
  deriving DecidableEq, Repr

@[req "REQ-29571-5.6.4.13-001" "REQ-29571-5.6.4.14-001" "REQ-29571-5.6.4.14-002"]
def CellIdNidInfo.valid (i : CellIdNidInfo) : Bool := !i.cellIdNidList.isEmpty

/-- Table 5.6.4.16-1: `TacNid`. -/
structure TacNid where
  tac : Tac
  nid : Nid
  deriving DecidableEq, Repr

/-- Table 5.6.4.15-1: `TacNidInfo`. -/
structure TacNidInfo where
  tacNidList : List TacNid
  deriving DecidableEq, Repr

@[req "REQ-29571-5.6.4.15-001" "REQ-29571-5.6.4.16-001" "REQ-29571-5.6.4.16-002"]
def TacNidInfo.valid (i : TacNidInfo) : Bool := !i.tacNidList.isEmpty

/-- Table 5.6.4.3-1: `AreaScope`; maps are keyed by the PLMN identity string. -/
structure AreaScope where
  eutraCellIdList : List EutraCellId := []
  nrCellIdList : List NrCellId := []
  tacList : List Tac := []
  tacInfoPerPlmn : List (String × TacInfo) := []
  cagInfoPerPlmn : List (String × CagInfo) := []
  nidInfoPerPlmn : List (String × NidInfo) := []
  cellIdNidInfoPerPlmn : List (String × CellIdNidInfo) := []
  tacNidInfoPerPlmn : List (String × TacNidInfo) := []
  cagList : List CagId := []
  deriving DecidableEq, Repr

/-- Whether an NR cell, identified with its TAC, is in the area where MDT data is collected. -/
@[req "REQ-29571-5.6.4.3-002" "REQ-29571-5.6.4.3-003"]
def AreaScope.containsNr (a : AreaScope) (cell : NrCellId) (tac : Tac) : Bool :=
  a.nrCellIdList.contains cell || a.tacList.contains tac

/-- Whether an E-UTRAN cell or a CAG is listed. -/
@[req "REQ-29571-5.6.4.3-001" "REQ-29571-5.6.4.3-004"]
def AreaScope.containsEutraOrCag (a : AreaScope) (cell : EutraCellId) (cag : Option CagId) : Bool :=
  a.eutraCellIdList.contains cell || cag.any a.cagList.contains

/-! ## MDT configuration (Table 5.6.4.2-1) -/

/-- Table 5.6.4.5-1: `MbsfnArea`. -/
structure MbsfnArea where
  mbsfnAreaId : Option Int := none
  carrierFrequency : Option Int := none
  deriving DecidableEq, Repr

/-- Value ranges of TS 36.331. -/
@[req "REQ-29571-5.6.4.5-001" "REQ-29571-5.6.4.5-002"]
def MbsfnArea.valid (a : MbsfnArea) : Bool :=
  a.mbsfnAreaId.all (fun n => 0 ≤ n && n ≤ 255) &&
  a.carrierFrequency.all (fun n => 0 ≤ n && n ≤ 262143)

/-- NOTE of Table 5.6.4.5-1: which MBSFN areas `(id, frequency)` are indicated. -/
def MbsfnArea.indicates (a : MbsfnArea) (id freq : Int) : Bool :=
  a.mbsfnAreaId.all (· == id) && a.carrierFrequency.all (· == freq)

theorem MbsfnArea.indicates_any (id freq : Int) : ({} : MbsfnArea).indicates id freq = true := rfl

/-- Table 5.6.4.6-1: `InterFreqTargetInfo`. -/
structure InterFreqTargetInfo where
  dlCarrierFreq : ArfcnValueNR
  cellIdList : List PhysCellId := []
  deriving DecidableEq, Repr

@[req "REQ-29571-5.6.4.6-001" "REQ-29571-5.6.4.6-002"]
def InterFreqTargetInfo.valid (i : InterFreqTargetInfo) : Bool :=
  isValidArfcnValueNR i.dlCarrierFreq && i.cellIdList.length ≤ 32 &&
  i.cellIdList.all isValidPhysCellId

/-- Without a cell list the UE logs measurements on all physical cells. -/
@[req "REQ-29571-5.6.4.6-003"]
def InterFreqTargetInfo.logs (i : InterFreqTargetInfo) (pci : PhysCellId) : Bool :=
  i.cellIdList.isEmpty || i.cellIdList.contains pci

/-- Table 5.6.4.19-1: `MeasurementName`. -/
structure MeasurementName where
  bluetoothName : Option String := none
  wlanName : Option String := none
  deriving DecidableEq, Repr

/-- A Bluetooth configuration carries the Bluetooth local name, a WLAN one the SSID. -/
@[req "REQ-29571-5.6.4.19-001" "REQ-29571-5.6.4.19-002"]
def MeasurementName.validBluetooth (n : MeasurementName) : Bool := n.bluetoothName.isSome

@[req "REQ-29571-5.6.4.19-003" "REQ-29571-5.6.4.19-004"]
def MeasurementName.validWlan (n : MeasurementName) : Bool := n.wlanName.isSome

/-- Table 5.6.4.17-1: `BluetoothMeasurement`. -/
structure BluetoothMeasurement where
  measurementNameList : List MeasurementName := []
  bluetoothRssi : Option BluetoothRssi := none
  deriving DecidableEq, Repr

/-- At most four names, present when available; optionally the M8 RSSI. -/
@[req "REQ-29571-5.6.4.17-001" "REQ-29571-5.6.4.17-002" "REQ-29571-5.6.4.17-003"]
def BluetoothMeasurement.valid (available : Bool) (m : BluetoothMeasurement) : Bool :=
  (!available || !m.measurementNameList.isEmpty) && m.measurementNameList.length ≤ 4 &&
  m.measurementNameList.all MeasurementName.validBluetooth

/-- Table 5.6.4.18-1: `WlanMeasurement`. -/
structure WlanMeasurement where
  measurementNameList : List MeasurementName := []
  wlanRssi : Option WlanRssi := none
  wlanRtt : Option WlanRtt := none
  deriving DecidableEq, Repr

/-- At most four names, present when available; optionally the M8 RSSI and M9 RTT. -/
@[req "REQ-29571-5.6.4.18-001" "REQ-29571-5.6.4.18-002" "REQ-29571-5.6.4.18-003"
  "REQ-29571-5.6.4.18-004"]
def WlanMeasurement.valid (available : Bool) (m : WlanMeasurement) : Bool :=
  (!available || !m.measurementNameList.isEmpty) && m.measurementNameList.length ≤ 4 &&
  m.measurementNameList.all MeasurementName.validWlan

/-- Table 5.6.4.20-1: `SliceScopePerPlmn`. -/
structure SliceScopePerPlmn where
  plmn : PlmnId
  sliceScope : List Snssai
  deriving DecidableEq, Repr

@[req "REQ-29571-5.6.4.20-001" "REQ-29571-5.6.4.20-002"]
def SliceScopePerPlmn.valid (s : SliceScopePerPlmn) : Bool :=
  s.plmn.valid && !s.sliceScope.isEmpty && s.sliceScope.length ≤ 1024 &&
  s.sliceScope.all Snssai.valid

/-- Table 5.6.4.2-1: `MdtConfiguration`. -/
structure MdtConfiguration where
  jobType : JobType
  reportType : Option ReportTypeMdt := none
  areaScope : Option AreaScope := none
  measurementLteList : List MeasurementLteForMdt := []
  measurementNrList : List MeasurementNrForMdt := []
  sensorMeasurementList : List SensorMeasurement := []
  sensorMeasurementLteList : List SensorMeasurement := []
  reportingTriggerList : List ReportingTrigger := []
  reportInterval : Option ReportIntervalMdt := none
  reportIntervalNr : Option ReportIntervalNrMdt := none
  reportAmount : Option ReportAmountMdt := none
  reportAmountPerMeasurementLte : List (MeasurementLteForMdt × ReportAmountMdt) := []
  reportAmountPerMeasurementNR : List (MeasurementNrForMdt × ReportAmountMdt) := []
  eventThresholdRsrp : Option Int := none
  eventThresholdRsrpNr : Option Int := none
  eventThresholdRsrq : Option Int := none
  eventThresholdRsrqNr : Option Int := none
  eventList : List EventForMdt := []
  loggingInterval : Option LoggingIntervalMdt := none
  loggingIntervalNr : Option LoggingIntervalNrMdt := none
  loggingDuration : Option LoggingDurationMdt := none
  loggingDurationNr : Option LoggingDurationNrMdt := none
  positioningMethod : Option PositioningMethodMdt := none
  addPositioningMethodList : List PositioningMethodMdt := []
  collectionPeriodRmmLte : Option CollectionPeriodRmmLteMdt := none
  collectionPeriodRmmNr : Option CollectionPeriodRmmNrMdt := none
  measurementPeriodLte : Option MeasurementPeriodLteMdt := none
  mdtAllowedPlmnIdList : List PlmnId := []
  mbsfnAreaList : List MbsfnArea := []
  interFreqTargetList : List InterFreqTargetInfo := []
  mnOnlyInd : Option Bool := none
  eventThresholdSinrNr : Option Int := none
  bluetoothMeasurementNr : Option BluetoothMeasurement := none
  bluetoothMeasurementLte : Option BluetoothMeasurement := none
  wlanMeasurementNr : Option WlanMeasurement := none
  wlanMeasurementLte : Option WlanMeasurement := none
  sliceAreaScope : List SliceScopePerPlmn := []
  deriving DecidableEq, Repr

/-- The radio access technology an MDT job is configured for. -/
inductive MdtRat where
  | lte | nr
  deriving DecidableEq, Repr

/-- Job types allowed in an MDT configuration. -/
@[req "REQ-29571-5.6.4.2-001" "REQ-29571-5.6.4.2-002"]
def MdtConfiguration.jobTypeValid (c : MdtConfiguration) : Bool :=
  c.jobType ∈ [.immediateMdtOnly, .loggedMdtOnly, .immediateMdtAndTrace, .loggedMbsfnMdt,
    .immediateMdtAndFiveGcUeLevelMeasurements, .traceImmediateMdtAndFiveGcUeLevelMeasurements]

/-- "Immediate MDT or combined Immediate MDT and Trace". -/
def JobType.immediate (j : JobType) : Bool := j == .immediateMdtOnly || j == .immediateMdtAndTrace

/-- Immediate MDT, including the combinations with 5GC UE level measurements. -/
def JobType.immediateExt (j : JobType) : Bool :=
  j.immediate || j == .immediateMdtAndFiveGcUeLevelMeasurements ||
    j == .traceImmediateMdtAndFiveGcUeLevelMeasurements

/-- Logged MDT or Logged MBSFN MDT. -/
def JobType.logged (j : JobType) : Bool := j == .loggedMdtOnly || j == .loggedMbsfnMdt

/-- `reportType` is present for logged MDT. -/
@[req "REQ-29571-5.6.4.2-003" "REQ-29571-5.6.4.2-004"]
def MdtConfiguration.reportTypePresent (c : MdtConfiguration) : Bool :=
  c.jobType != .loggedMdtOnly || c.reportType.isSome

/-- Measurement lists required by an immediate MDT job. -/
@[req "REQ-29571-5.6.4.2-006" "REQ-29571-5.6.4.2-007" "REQ-29571-5.6.4.2-008"
  "REQ-29571-5.6.4.2-009"]
def MdtConfiguration.measurementListsPresent (c : MdtConfiguration) : MdtRat → Bool
  | .lte => !c.jobType.immediate || !c.measurementLteList.isEmpty
  | .nr => !c.jobType.immediateExt || !c.measurementNrList.isEmpty

/-- UE side measurements (such as M1) are configured in an immediate job. -/
def MdtConfiguration.ueSide (c : MdtConfiguration) : MdtRat → Bool
  | .lte => c.jobType.immediate && c.measurementLteList.contains .m1
  | .nr => c.jobType.immediateExt && c.measurementNrList.contains .m1

/-- At most one of periodical, event based and event based periodic reporting. -/
@[req "REQ-29571-5.6.4.2-014"]
def MdtConfiguration.triggersExclusive (c : MdtConfiguration) : Bool :=
  ([ReportingTrigger.periodical, .eventA2, .eventA2Periodic].filter
    c.reportingTriggerList.contains).length ≤ 1

/-- Reporting triggers are present for UE side measurements. -/
@[req "REQ-29571-5.6.4.2-012" "REQ-29571-5.6.4.2-013"]
def MdtConfiguration.triggersPresent (c : MdtConfiguration) (rat : MdtRat) : Bool :=
  !c.ueSide rat || !c.reportingTriggerList.isEmpty

/-- Periodic UE side reporting is configured. -/
def MdtConfiguration.periodic (c : MdtConfiguration) (rat : MdtRat) : Bool :=
  c.ueSide rat && c.reportingTriggerList.contains .periodical

/-- The reporting interval of periodic reporting. -/
@[req "REQ-29571-5.6.4.2-015" "REQ-29571-5.6.4.2-016" "REQ-29571-5.6.4.2-017"
  "REQ-29571-5.6.4.2-018"]
def MdtConfiguration.reportIntervalPresent (c : MdtConfiguration) : MdtRat → Bool
  | .lte => !c.periodic .lte || c.reportInterval.isSome
  | .nr => !c.periodic .nr || c.reportIntervalNr.isSome

/-- The number of reports of periodic reporting. -/
@[req "REQ-29571-5.6.4.2-019" "REQ-29571-5.6.4.2-020"]
def MdtConfiguration.reportAmountPresent (c : MdtConfiguration) : Bool :=
  !c.periodic .lte || c.reportAmount.isSome

/-- Per measurement report amounts only refine a present `reportAmount`. -/
@[req "REQ-29571-5.6.4.2-021" "REQ-29571-5.6.4.2-022"]
def MdtConfiguration.perMeasurementValid (c : MdtConfiguration) : Bool :=
  (c.reportAmountPerMeasurementLte.isEmpty && c.reportAmountPerMeasurementNR.isEmpty) ||
    c.reportAmount.isSome

/-- An A2 event or A2 event triggered periodic report is configured in an immediate job. -/
def MdtConfiguration.a2 (c : MdtConfiguration) (rat : MdtRat) : Bool :=
  (match rat with | .lte => c.jobType.immediate | .nr => c.jobType.immediateExt) &&
  (c.reportingTriggerList.contains .eventA2 || c.reportingTriggerList.contains .eventA2Periodic)

/-- A2 reporting needs a threshold of the configured RAT. The specification words
each threshold as mandatory; see AMB-2981. -/
@[req "REQ-29571-5.6.4.2-023" "REQ-29571-5.6.4.2-025" "REQ-29571-5.6.4.2-027"
  "REQ-29571-5.6.4.2-029"]
def MdtConfiguration.thresholdPresent (c : MdtConfiguration) : MdtRat → Bool
  | .lte => !c.a2 .lte || c.eventThresholdRsrp.isSome || c.eventThresholdRsrq.isSome
  | .nr => !c.a2 .nr || c.eventThresholdRsrpNr.isSome || c.eventThresholdRsrqNr.isSome ||
      c.eventThresholdSinrNr.isSome

/-- RSRP and RSRQ threshold ranges. -/
@[req "REQ-29571-5.6.4.2-024" "REQ-29571-5.6.4.2-026" "REQ-29571-5.6.4.2-028"
  "REQ-29571-5.6.4.2-030"]
def MdtConfiguration.thresholdRangesValid (c : MdtConfiguration) : Bool :=
  c.eventThresholdRsrp.all (fun n => 0 ≤ n && n ≤ 97) &&
  c.eventThresholdRsrpNr.all (fun n => 0 ≤ n && n ≤ 127) &&
  c.eventThresholdRsrq.all (fun n => 0 ≤ n && n ≤ 34) &&
  c.eventThresholdRsrqNr.all (fun n => 0 ≤ n && n ≤ 127)

/-- SINR threshold: presence with A2 reporting and range. -/
@[req "REQ-29571-5.6.4.2-061" "REQ-29571-5.6.4.2-062"]
def MdtConfiguration.sinrValid (c : MdtConfiguration) : Bool :=
  c.eventThresholdSinrNr.all (fun n => 0 ≤ n && n ≤ 127) && c.thresholdPresent .nr

/-- Event triggered logged MDT lists its events. -/
@[req "REQ-29571-5.6.4.2-031" "REQ-29571-5.6.4.2-032"]
def MdtConfiguration.eventListPresent (c : MdtConfiguration) : Bool :=
  !(c.jobType.logged && c.reportType == some .eventTrigged) || !c.eventList.isEmpty

/-- Logging periodicity of a logged job. -/
@[req "REQ-29571-5.6.4.2-033" "REQ-29571-5.6.4.2-034" "REQ-29571-5.6.4.2-035"
  "REQ-29571-5.6.4.2-036"]
def MdtConfiguration.loggingIntervalPresent (c : MdtConfiguration) : MdtRat → Bool
  | .lte => !c.jobType.logged || c.loggingInterval.isSome
  | .nr => !c.jobType.logged || c.loggingIntervalNr.isSome

/-- Validity time of the logged configuration. -/
@[req "REQ-29571-5.6.4.2-037" "REQ-29571-5.6.4.2-038" "REQ-29571-5.6.4.2-039"
  "REQ-29571-5.6.4.2-040"]
def MdtConfiguration.loggingDurationPresent (c : MdtConfiguration) : MdtRat → Bool
  | .lte => !c.jobType.logged || c.loggingDuration.isSome
  | .nr => !c.jobType.logged || c.loggingDurationNr.isSome

/-- Positioning methods belong to immediate jobs; additional ones need a first one. -/
@[req "REQ-29571-5.6.4.2-041" "REQ-29571-5.6.4.2-042" "REQ-29571-5.6.4.2-044"
  "REQ-29571-5.6.4.2-045"]
def MdtConfiguration.positioningValid (c : MdtConfiguration) : Bool :=
  (c.positioningMethod.isNone || c.jobType.immediateExt) &&
  (c.addPositioningMethodList.isEmpty || c.positioningMethod.isSome)

/-- For LTE, `GNSS` may be selected only together with the M1 measurement. -/
@[req "REQ-29571-5.6.4.2-043" "REQ-29571-5.6.4.2-046"]
def MdtConfiguration.gnssValidLte (c : MdtConfiguration) : Bool :=
  !(c.positioningMethod == some .gnss || c.addPositioningMethodList.contains .gnss) ||
    c.measurementLteList.contains .m1

/-- LTE collection period when M2 or M3 is collected. -/
@[req "REQ-29571-5.6.4.2-047" "REQ-29571-5.6.4.2-048" "REQ-29571-5.6.4.2-049"]
def MdtConfiguration.collectionPeriodLtePresent (c : MdtConfiguration) : Bool :=
  !(c.jobType.immediate &&
    (c.measurementLteList.contains .m2 || c.measurementLteList.contains .m3)) ||
  c.collectionPeriodRmmLte.isSome

/-- NR collection period when M4 or M5 is collected. -/
@[req "REQ-29571-5.6.4.2-050" "REQ-29571-5.6.4.2-051" "REQ-29571-5.6.4.2-052"]
def MdtConfiguration.collectionPeriodNrPresent (c : MdtConfiguration) : Bool :=
  !(c.jobType.immediateExt &&
    c.measurementNrList.any (· ∈ [.m4Dl, .m4Ul, .m5Dl, .m5Ul])) ||
  c.collectionPeriodRmmNr.isSome

/-- Data volume and IP throughput measurement period (one value for UL and DL). -/
@[req "REQ-29571-5.6.4.2-053" "REQ-29571-5.6.4.2-054" "REQ-29571-5.6.4.2-055"]
def MdtConfiguration.measurementPeriodPresent (c : MdtConfiguration) : Bool :=
  !(c.jobType.immediate &&
    c.measurementLteList.any (· ∈ [.m4Dl, .m4Ul, .m5Dl, .m5Ul])) ||
  c.measurementPeriodLte.isSome

/-- At most 16 allowed PLMNs and 8 MBSFN areas, the latter for logged MBSFN MDT only. -/
@[req "REQ-29571-5.6.4.2-056" "REQ-29571-5.6.4.2-057" "REQ-29571-5.6.4.2-058"]
def MdtConfiguration.listsValid (c : MdtConfiguration) : Bool :=
  c.mdtAllowedPlmnIdList.length ≤ 16 && c.mbsfnAreaList.length ≤ 8 &&
  (c.mbsfnAreaList.isEmpty || c.jobType == .loggedMbsfnMdt) &&
  c.interFreqTargetList.length ≤ 8 && c.interFreqTargetList.all InterFreqTargetInfo.valid

/-- `mnOnlyInd` defaults to `false`: the configuration applies to master and secondary node. -/
@[req "REQ-29571-5.6.4.2-059" "REQ-29571-5.6.4.2-060"]
def MdtConfiguration.appliesToSecondaryNode (c : MdtConfiguration) : Bool :=
  !(c.mnOnlyInd.getD false)

/-- Sensor, Bluetooth and WLAN measurements to be collected, per RAT. -/
@[req "REQ-29571-5.6.4.2-010" "REQ-29571-5.6.4.2-011" "REQ-29571-5.6.4.2-063"
  "REQ-29571-5.6.4.2-064"]
def MdtConfiguration.sensorAndBluetooth (c : MdtConfiguration) :
    MdtRat → List SensorMeasurement × Option BluetoothMeasurement
  | .nr => (c.sensorMeasurementList, c.bluetoothMeasurementNr)
  | .lte => (c.sensorMeasurementLteList, c.bluetoothMeasurementLte)

@[req "REQ-29571-5.6.4.2-065" "REQ-29571-5.6.4.2-066"]
def MdtConfiguration.wlan (c : MdtConfiguration) : MdtRat → Option WlanMeasurement
  | .nr => c.wlanMeasurementNr
  | .lte => c.wlanMeasurementLte

/-- Area and slice scope of the data collection. -/
@[req "REQ-29571-5.6.4.2-005" "REQ-29571-5.6.4.2-067"]
def MdtConfiguration.scopeValid (c : MdtConfiguration) : Bool :=
  c.sliceAreaScope.length ≤ 16 && c.sliceAreaScope.all SliceScopePerPlmn.valid &&
  c.areaScope.all fun a => a.cagList.all isValidCagId

/-- All rules of Table 5.6.4.2-1 for a configuration of the given RAT. -/
def MdtConfiguration.valid (c : MdtConfiguration) (rat : MdtRat) : Bool :=
  c.jobTypeValid && c.reportTypePresent && c.measurementListsPresent rat &&
  c.triggersPresent rat && c.triggersExclusive && c.reportIntervalPresent rat &&
  c.reportAmountPresent && c.perMeasurementValid && c.thresholdPresent rat &&
  c.thresholdRangesValid && c.eventListPresent && c.loggingIntervalPresent rat &&
  c.loggingDurationPresent rat && c.positioningValid &&
  (rat != .lte || c.gnssValidLte) && c.collectionPeriodLtePresent &&
  c.collectionPeriodNrPresent && c.measurementPeriodPresent && c.listsValid && c.scopeValid

-- A minimal logged MDT configuration for NR is accepted.
#guard ({ jobType := .loggedMdtOnly, reportType := some .periodical,
          loggingIntervalNr := some .n1280,
          loggingDurationNr := some .n600 } : MdtConfiguration).valid .nr

/-! ## 5GC UE level measurements (Table 5.6.4.12-1) -/

structure UeLevelMeasurementsConfiguration where
  jobType : JobType
  ueLevelMeasurementsList : List MeasurementType
  granularityPeriod : Option DurationSec := none
  deriving DecidableEq, Repr

@[req "REQ-29571-5.6.4.12-001" "REQ-29571-5.6.4.12-002"]
def UeLevelMeasurementsConfiguration.valid (c : UeLevelMeasurementsConfiguration) : Bool :=
  c.jobType ∈ [.fiveGcUeLevelMeasurementsOnly, .traceAndFiveGcUeLevelMeasurementsOnly,
    .immediateMdtAndFiveGcUeLevelMeasurements,
    .traceImmediateMdtAndFiveGcUeLevelMeasurements] && !c.ueLevelMeasurementsList.isEmpty

/-! ## QoE measurement collection (Tables 5.6.4.7-1 to 5.6.4.9-1) -/

/-- Table 5.6.4.8-1: `QmcAreaScope`. -/
structure QmcAreaScope where
  nrCellIdList : List NrCellId := []
  tacList : List Tac := []
  taiList : List Tai := []
  plmnList : List PlmnId := []
  deriving DecidableEq, Repr

/-- Whether a cell is in the area where QoE measurements are collected. -/
@[req "REQ-29571-5.6.4.8-001" "REQ-29571-5.6.4.8-002" "REQ-29571-5.6.4.8-003"
  "REQ-29571-5.6.4.8-004"]
def QmcAreaScope.contains (a : QmcAreaScope) (cell : NrCellId) (tai : Tai) : Bool :=
  a.nrCellIdList.contains cell || a.tacList.contains tai.tac || a.taiList.contains tai ||
    a.plmnList.contains tai.plmnId

/-- Table 5.6.4.9-1: `QoeTarget`. -/
structure QoeTarget where
  supi : Option Supi := none
  imsi : Option Imsi := none
  deriving DecidableEq, Repr

/-- The target can carry an IMSI or a SUPI. -/
@[req "REQ-29571-5.6.4.7-003" "REQ-29571-5.6.4.9-001" "REQ-29571-5.6.4.9-002"]
def QoeTarget.valid (t : QoeTarget) : Bool :=
  t.imsi.all isValidImsi && t.supi.all (fun s => !s.isEmpty)

/-- Address of a QoE collection entity (IPv4 or IPv6). -/
inductive CollectionAddr where
  | v4 (a : Ipv4Addr)
  | v6 (a : Ipv6Addr)
  deriving DecidableEq, Repr

/-- Table 5.6.4.7-1: `QmcConfigInfo` (`MbsServiceType` kept as its wire string). -/
structure QmcConfigInfo where
  qoeReference : String
  serviceType : Option QoeServiceType := none
  sliceScope : List Snssai := []
  areaScope : Option QmcAreaScope := none
  qoeCollectionEntityAddress : Option CollectionAddr := none
  qoeTarget : Option QoeTarget := none
  mdtAlignmentInfo : Option String := none
  availableRanVisibleQoeMetrics : List AvailableRanVisibleQoeMetric := []
  containerForAppLayerMeasConfig : Option Bytes := none
  mbsCommunicationServiceType : Option String := none
  deriving DecidableEq, Repr

/-- Validity of the reference, area scope and collection address. -/
@[req "REQ-29571-5.6.4.7-001" "REQ-29571-5.6.4.7-002"]
def QmcConfigInfo.valid (q : QmcConfigInfo) : Bool :=
  isValidQoeReference q.qoeReference && q.sliceScope.all Snssai.valid &&
  q.qoeTarget.all QoeTarget.valid && q.mdtAlignmentInfo.all isValidMdtAlignmentInfo &&
  (match q.qoeCollectionEntityAddress with
   | none => true
   | some (.v4 a) => isValidIpv4Addr a
   | some (.v6 a) => isValidIpv6Addr a)

end FiveGLean.TS29571
