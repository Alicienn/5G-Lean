/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.DataCommon

/-!
# TS 29.514 clause 5.6.2.9: conditions of `EventsNotification`

A fact `"event:X"` states that the notification reports the event `X`.
-/

namespace FiveGLean.TS29514.DataModel.EventsNotif

open FiveGLean.Spec FiveGLean.TS29514 FiveGLean.TS29514.DataModel

/-- The notification reports the event `e`. -/
def ev (e : String) : C := F ("event:" ++ e)

@[req "REQ-29514-5.6.2.9-001"]
def adReports : R := shall "adReports" (ev "APP_DETECTION")
@[req "REQ-29514-5.6.2.9-002"]
def accessType : R := shall "accessType" (ev "ACCESS_TYPE_CHANGE")
@[req "REQ-29514-5.6.2.9-003"]
def addAccessInfo : R := permitted "addAccessInfo"
  (All [ev "ACCESS_TYPE_CHANGE", F "multiAccessPduSession"])
@[req "REQ-29514-5.6.2.9-004"]
def relAccessInfo : R := permitted "relAccessInfo"
  (All [ev "ACCESS_TYPE_CHANGE", F "multiAccessPduSession"])
@[req "REQ-29514-5.6.2.9-005"]
def anChargAddr : R := shall "anChargAddr" (All [ev "CHARGING_CORRELATION", F "addressAvailable"])
@[req "REQ-29514-5.6.2.9-006"]
def anChargIds : R := shall "anChargIds" (ev "CHARGING_CORRELATION")
@[req "REQ-29514-5.6.2.9-007"]
def anGwAddr : R := shall "anGwAddr" (All [ev "ACCESS_TYPE_CHANGE", F "epdgApplicable"])
@[req "REQ-29514-5.6.2.9-008"]
def l4sReports : R := shall "l4sReports" (ev "L4S_SUPP")
@[req "REQ-29514-5.6.2.9-009"]
def failedAllocation : R := shall "failedResourcAllocReports" (ev "FAILED_RESOURCES_ALLOCATION")
@[req "REQ-29514-5.6.2.9-010"]
def successfulAllocation : R := permitted "succResourcAllocReports"
  (ev "SUCCESSFUL_RESOURCES_ALLOCATION")
@[req "REQ-29514-5.6.2.9-011"]
def outOfCredit : R := shall "outOfCredReports" (ev "OUT_OF_CREDIT")
@[req "REQ-29514-5.6.2.9-012"]
def plmnChange : R := shall "plmnId"
  (Any [ev "PLMN_CHG", All [ev "ANI_REPORT", F "locationRequired", F "locationUnavailable"]])
@[req "REQ-29514-5.6.2.9-013"]
def plmnOfCause : R := shall "plmnId" (All [ev "RAN_NAS_CAUSE", F "plmnAvailable"])
@[req "REQ-29514-5.6.2.9-014"]
def qncReports : R := shall "qncReports" (ev "QOS_NOTIF")
@[req "REQ-29514-5.6.2.9-015"]
def delayReports : R := shall "qosMonReports"
  (All [ev "QOS_MONITORING", F "delayMeasurementsAvailable"])
/-- Content of `qosMonReports` for packet delay. -/
@[req "REQ-29514-5.6.2.9-016"]
def delayContent (present : List String) : Bool :=
  onlyThese ["ulDelays", "dlDelays", "rtDelays", "pdmf"] present
@[req "REQ-29514-5.6.2.9-017"]
def dataRateReports : R := shall "qosMonDatRateReps"
  (All [ev "QOS_MONITORING", F "dataRateMeasurementsAvailable"])
/-- Content of the data rate reports. -/
@[req "REQ-29514-5.6.2.9-018"]
def dataRateContent (present : List String) : Bool :=
  onlyThese ["ulDataRate", "dlDataRate"] present
@[req "REQ-29514-5.6.2.9-019"]
def congestionReports : R := shall "congestReports"
  (All [ev "QOS_MONITORING", F "congestionAvailable"])
/-- Content of the congestion reports. -/
@[req "REQ-29514-5.6.2.9-020"]
def congestionContent (present : List String) : Bool :=
  onlyThese ["ulConInfo", "dlConInfo"] present
@[req "REQ-29514-5.6.2.9-021"]
def pdvReports : R := shall "pdvMonReports" (ev "PACK_DEL_VAR")
@[req "REQ-29514-5.6.2.9-022"]
def rttReports : R := shall "rttMonReports" (ev "RT_DELAY_TWO_QOS_FLOWS")
/-- Content of the round-trip reports. -/
@[req "REQ-29514-5.6.2.9-023"]
def rttContent (present : List String) : Bool := onlyThese ["rtDelays"] present
@[req "REQ-29514-5.6.2.9-024"]
def capabilityReports : R := shall "qosMonCapRepos" (ev "QOS_MON_CAP_REPO")
@[req "REQ-29514-5.6.2.9-025"]
def releaseCauses : R := shall "ranNasRelCauses"
  (All [ev "RAN_NAS_CAUSE", F "causeAvailable"])
@[req "REQ-29514-5.6.2.9-026"]
def ratType : R := shall "ratType" (All [ev "ACCESS_TYPE_CHANGE", F "ratTypeApplicable"])
@[req "REQ-29514-5.6.2.9-027"]
def satCategory : R := shall "satBackhaulCategory"
  (All [ev "SAT_CATEGORY_CHG", F "satCategoryApplicable"])
@[req "REQ-29514-5.6.2.9-028"]
def dynamicSatCategory : R := permitted "satBackhaulCategory" (F "feature:EnSatBackhaulCatChg")
  ["DYNAMIC_GEO", "DYNAMIC_MEO", "DYNAMIC_LEO", "DYNAMIC_OTHER_SAT"]
/-- Attributes of `N3gaLocation` that are never supplied here. -/
@[req "REQ-29514-5.6.2.9-029"]
def locationOk (present : List String) : Bool :=
  !present.contains "n3gppTai" && !present.contains "n3IwfId"
@[req "REQ-29514-5.6.2.9-030"]
def ueLocationRequired : R :=
  shall "ueLoc" (All [ev "ANI_REPORT", F "locationRequiredAndAvailable"])
@[req "REQ-29514-5.6.2.9-031"]
def ueLocationCause : R := shall "ueLoc" (All [ev "RAN_NAS_CAUSE", F "locationAvailable"])
@[req "REQ-29514-5.6.2.9-032"]
def timeZoneRequired : R := shall "ueTimeZone"
  (All [ev "ANI_REPORT", F "timeZoneRequiredAndAvailable"])
@[req "REQ-29514-5.6.2.9-033"]
def timeZoneCause : R := shall "ueTimeZone" (All [ev "RAN_NAS_CAUSE", F "timeZoneAvailable"])
@[req "REQ-29514-5.6.2.9-034"]
def usageReport : R := shall "usgRep" (ev "USAGE_REPORT")
@[req "REQ-29514-5.6.2.9-035"]
def urspReport : R := shall "urspEnfRep" (ev "URSP_ENF_INFO")
@[req "REQ-29514-5.6.2.9-036"]
def sscMode : R := permitted "sscMode" (ev "URSP_ENF_INFO")
@[req "REQ-29514-5.6.2.9-037"]
def requestedDnn : R := permitted "ueReqDnn" (ev "URSP_ENF_INFO")
@[req "REQ-29514-5.6.2.9-038"]
def requestedSessionType : R := permitted "ueReqPduSessionType" (ev "URSP_ENF_INFO")
@[req "REQ-29514-5.6.2.9-039"]
def batOffset : R := shall "batOffsetInfo" (All [ev "BAT_OFFSET_INFO", F "offsetAvailable"])
@[req "REQ-29514-5.6.2.9-040"]
def reachability : R := shallNot "ueReachStatus" (N (ev "UE_REACH_STATUS_CH"))
@[req "REQ-29514-5.6.2.9-041"]
def retryAfter : R := shallNot "retryAfter" (N (F "ueReachStatus:UNREACHABLE"))
@[req "REQ-29514-5.6.2.9-042"]
def satelliteRequired : R := shall "servSatId"
  (All [ev "ANI_REPORT", F "satelliteRequiredAndAvailable"])
@[req "REQ-29514-5.6.2.9-043"]
def satelliteCause : R := shall "servSatId" (All [ev "RAN_NAS_CAUSE", F "satelliteAvailable"])
@[req "REQ-29514-5.6.2.9-044"]
def rateLimit : R := shall "rateLimitRepo"
  (All [ev "RATE_LIMIT_INFO_REPO", F "rateLimitRequiredAndAvailable"])
@[req "REQ-29514-5.6.2.9-045"]
def dnaiChange : R := shall "dnaiChgType" (ev "UP_PATH_CHANGE")
@[req "REQ-29514-5.6.2.9-046"]
def sessionRecovery : R := shallNot "sessionRecovStatus" (N (ev "CN_HEALTH_MONITOR"))

/-- A notification of an access type change without the access type is rejected. -/
theorem accessType_missing_rejected :
    accessType.ok (ctx ["event:ACCESS_TYPE_CHANGE"])
      (msg ([] : List (String × String))) = false := rfl

theorem retryAfter_only_unreachable :
    retryAfter.ok (ctx []) (msg [("retryAfter", "5")]) = false := rfl

/-- All rules of this block. -/
def rules : List R :=
  [adReports, accessType, addAccessInfo, relAccessInfo, anChargAddr, anChargIds, anGwAddr,
    l4sReports, failedAllocation, successfulAllocation, outOfCredit, plmnChange, plmnOfCause,
    qncReports, delayReports, dataRateReports, congestionReports, pdvReports, rttReports,
    capabilityReports, releaseCauses, ratType, satCategory, dynamicSatCategory, ueLocationRequired,
    ueLocationCause, timeZoneRequired, timeZoneCause, usageReport, urspReport, sscMode,
    requestedDnn, requestedSessionType, batOffset, reachability, retryAfter, satelliteRequired,
    satelliteCause, rateLimit, dnaiChange, sessionRecovery]
end FiveGLean.TS29514.DataModel.EventsNotif

