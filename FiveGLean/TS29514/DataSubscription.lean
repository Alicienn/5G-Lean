/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.DataCommon

/-!
# TS 29.514 clauses 5.6.2.6 and 5.6.2.25: conditions of the events subscription types
-/

namespace FiveGLean.TS29514.DataModel.EventsSubsc

open FiveGLean.Spec FiveGLean.TS29514 FiveGLean.TS29514.DataModel

/-- The QoS monitoring report thresholds that apply to packet delay. -/
def delayThresholds : List String := ["repThreshDl", "repThreshUl", "repThreshRp"]
/-- The thresholds that apply to the data rate. -/
def dataRateThresholds : List String := ["repThreshDatRateDl", "repThreshDatRateUl"]
/-- The thresholds that apply to congestion. -/
def congestionThresholds : List String := ["conThreshDl", "conThreshUl"]
/-- The thresholds that apply to the available bitrate. -/
def bitrateThresholds : List String := ["avlBitrateUlThrs", "avlBitrateDlThrs"]
/-- The values of the requested parameter for packet delay variation. -/
def pdvParameters : List String := ["DOWNLINK", "UPLINK", "ROUNDTRIP"]

namespace SubscReqData

@[req "REQ-29514-5.6.2.6-001"]
def congestionAndRate : R := permitted "reqQosMonParams" (F "feature:EnQoSMon")
  ["UPLINK_CONGESTION", "DOWNLINK_CONGESTION", "UPLINK_DATA_RATE", "DOWNLINK_DATA_RATE"]
@[req "REQ-29514-5.6.2.6-002"]
def availableBitrate : R := permitted "reqQosMonParams" (F "feature:EnQoSMon_v2")
  ["UPLINK_AVAILABLE_BITRATE", "DOWNLINK_AVAILABLE_BITRATE"]
@[req "REQ-29514-5.6.2.6-003"]
def reqParams : R := shall "reqQosMonParams" (F "event:QOS_MONITORING")
@[req "REQ-29514-5.6.2.6-004"]
def qosMonitoring : R := shall "qosMon"
  (All [F "event:QOS_MONITORING", F "delayMeasurement"])
/-- Content of `qosMon` for delay measurements. -/
@[req "REQ-29514-5.6.2.6-005"]
def qosMonContent (present : List String) : Bool := onlyThese delayThresholds present
@[req "REQ-29514-5.6.2.6-006"]
def dataRate : R := shall "qosMonDatRate"
  (All [F "event:QOS_MONITORING", F "dataRateMeasurement"])
/-- Content of `qosMonDatRate`. -/
@[req "REQ-29514-5.6.2.6-007"]
def dataRateContent (present : List String) : Bool := onlyThese dataRateThresholds present
/-- Content of `pdvReqMonParams`. -/
@[req "REQ-29514-5.6.2.6-008"]
def pdvParamsOk (values : List String) : Bool := onlyThese pdvParameters values
@[req "REQ-29514-5.6.2.6-009"]
def pdvMonitoring : R := permitted "pdvMon" (F "event:PACK_DEL_VAR")
/-- Content of `pdvMon`. -/
@[req "REQ-29514-5.6.2.6-010"]
def pdvContent (present : List String) : Bool := onlyThese delayThresholds present
@[req "REQ-29514-5.6.2.6-011"]
def congestion : R := shall "congestMon"
  (All [F "event:QOS_MONITORING", F "congestionMeasurement"])
/-- Content of `congestMon`. -/
@[req "REQ-29514-5.6.2.6-012"]
def congestionContent (present : List String) : Bool := onlyThese congestionThresholds present
@[req "REQ-29514-5.6.2.6-013"]
def roundTrip : R := permitted "rttMon" (F "event:RT_DELAY_TWO_QOS_FLOWS")
/-- Content of `rttMon`. -/
@[req "REQ-29514-5.6.2.6-014"]
def rttContent (present : List String) : Bool := onlyThese ["repThreshRp"] present
@[req "REQ-29514-5.6.2.6-015"]
def rttReference : R := shallNot "rttFlowRef" (N (H "rttMon"))
@[req "REQ-29514-5.6.2.6-016"]
def bitrate : R := permitted "avlBitRateMon" (F "event:QOS_MONITORING")
/-- Content of `avlBitRateMon`. -/
@[req "REQ-29514-5.6.2.6-017"]
def bitrateContent (present : List String) : Bool := onlyThese bitrateThresholds present
@[req "REQ-29514-5.6.2.6-018"]
def accessInfo : R := shall "reqAnis" (F "event:ANI_REPORT")
@[req "REQ-29514-5.6.2.6-019"]
def applications : R := shall "afAppIds" (F "event:APP_DETECTION")
@[req "REQ-29514-5.6.2.6-020"]
def directNotification : R := permitted "directNotifInd" (F "event:QOS_MONITORING")
/-- The value of `directNotifInd` when it is absent. -/
@[req "REQ-29514-5.6.2.6-021"]
def directNotifInd (value : Option Bool) : Bool := value.getD false
@[req "REQ-29514-5.6.2.6-022"]
def averagingWindow : R := permitted "avrgWndw" (H "qosMonDatRate")

theorem rttReference_needs_rttMon :
    rttReference.ok (ctx []) (msg [("rttFlowRef", "r")]) = false := rfl

/-- All rules of this block. -/
def rules : List R :=
  [congestionAndRate, availableBitrate, reqParams, qosMonitoring, dataRate, pdvMonitoring,
    congestion, roundTrip, rttReference, bitrate, accessInfo, applications, directNotification,
    averagingWindow]
end SubscReqData

namespace SubscReqDataRm

@[req "REQ-29514-5.6.2.25-001"]
def congestionAndRate : R := permitted "reqQosMonParams" (F "feature:EnQoSMon")
  ["UPLINK_CONGESTION", "DOWNLINK_CONGESTION", "UPLINK_DATA_RATE", "DOWNLINK_DATA_RATE", "null"]
@[req "REQ-29514-5.6.2.25-002"]
def availableBitrate : R := permitted "reqQosMonParams" (F "feature:EnQoSMon_v2")
  ["UPLINK_AVAILABLE_BITRATE", "DOWNLINK_AVAILABLE_BITRATE"]
@[req "REQ-29514-5.6.2.25-003"]
def reqParams : R := permitted "reqQosMonParams" (F "event:QOS_MONITORING")
/-- `reqQosMonParams` may be removed (null) only with the EnQoSMon feature. -/
@[req "REQ-29514-5.6.2.25-004"]
def removalAllowed (enQoSMon : Bool) (value : String) : Bool := value != "null" || enQoSMon
@[req "REQ-29514-5.6.2.25-005"]
def qosMonitoring : R := permitted "qosMon"
  (All [F "event:QOS_MONITORING", F "delayMeasurement"])
/-- Content of `qosMon`. -/
@[req "REQ-29514-5.6.2.25-006"]
def qosMonContent (present : List String) : Bool := onlyThese delayThresholds present
@[req "REQ-29514-5.6.2.25-007"]
def dataRate : R := permitted "qosMonDatRate"
  (All [F "event:QOS_MONITORING", F "dataRateMeasurement"])
/-- Content of `qosMonDatRate`. -/
@[req "REQ-29514-5.6.2.25-008"]
def dataRateContent (present : List String) : Bool := onlyThese dataRateThresholds present
/-- Content of `pdvReqMonParams`. -/
@[req "REQ-29514-5.6.2.25-009"]
def pdvParamsOk (values : List String) : Bool := onlyThese pdvParameters values
@[req "REQ-29514-5.6.2.25-010"]
def pdvMonitoring : R := permitted "pdvMon" (F "event:PACK_DEL_VAR")
/-- Content of `pdvMon`. -/
@[req "REQ-29514-5.6.2.25-011"]
def pdvContent (present : List String) : Bool := onlyThese delayThresholds present
@[req "REQ-29514-5.6.2.25-012"]
def congestion : R := permitted "congestMon"
  (All [F "event:QOS_MONITORING", F "congestionMeasurement"])
/-- Content of `congestMon`. -/
@[req "REQ-29514-5.6.2.25-013"]
def congestionContent (present : List String) : Bool := onlyThese congestionThresholds present
@[req "REQ-29514-5.6.2.25-014"]
def roundTrip : R := permitted "rttMon" (F "event:RT_DELAY_TWO_QOS_FLOWS")
@[req "REQ-29514-5.6.2.25-015"]
def bitrate : R := permitted "avlBitRateMon" (F "event:QOS_MONITORING")
/-- Content of `avlBitRateMon`. -/
@[req "REQ-29514-5.6.2.25-016"]
def bitrateContent (present : List String) : Bool := onlyThese bitrateThresholds present
@[req "REQ-29514-5.6.2.25-017"]
def accessInfo : R := shall "reqAnis" (F "event:ANI_REPORT")
@[req "REQ-29514-5.6.2.25-018"]
def dataRateRemoval : R := permitted "qosMonDatRate" (F "event:QOS_MONITORING")

theorem removal_needs_feature : removalAllowed false "null" = false := rfl

/-- All rules of this block. -/
def rules : List R :=
  [congestionAndRate, availableBitrate, reqParams, qosMonitoring, dataRate, pdvMonitoring,
    congestion, roundTrip, bitrate, accessInfo, dataRateRemoval]
end SubscReqDataRm

end FiveGLean.TS29514.DataModel.EventsSubsc

