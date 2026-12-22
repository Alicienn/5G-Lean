/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# TS 29.514 clause 5.6.3: values of the enumerations
-/

namespace FiveGLean.TS29514.DataModel

/-- Values of `MediaType` (clause 5.6.3.3). -/
def mediaTypeValues : List String :=
  ["AUDIO", "VIDEO", "DATA", "APPLICATION", "CONTROL", "TEXT", "MESSAGE", "OTHER"]

/-- Values of `ReservPriority` (clause 5.6.3.4). -/
def reservPriorityValues : List String :=
  ["PRIO_1", "PRIO_2", "PRIO_3", "PRIO_4", "PRIO_5", "PRIO_6", "PRIO_7", "PRIO_8", "PRIO_9",
   "PRIO_10", "PRIO_11", "PRIO_12", "PRIO_13", "PRIO_14", "PRIO_15", "PRIO_16"]

/-- Values of `ServAuthInfo` (clause 5.6.3.5). -/
def servAuthInfoValues : List String :=
  ["TP_NOT_KNOWN", "TP_EXPIRED", "TP_NOT_YET_OCURRED", "ROUT_REQ_NOT_AUTHORIZED",
   "DIRECT_NOTIF_NOT_POSSIBLE", "MPX_MEDIA_NOT_SUPPORTED_IN_UE"]

/-- Values of `SponsoringStatus` (clause 5.6.3.6). -/
def sponsoringStatusValues : List String :=
  ["SPONSOR_DISABLED", "SPONSOR_ENABLED"]

/-- Values of `AfEvent` (clause 5.6.3.7). -/
def afEventValues : List String :=
  ["ACCESS_TYPE_CHANGE", "ANI_REPORT", "APP_DETECTION", "CHARGING_CORRELATION",
   "UP_PATH_CHG_FAILURE", "L4S_SUPP", "EPS_FALLBACK", "EXTRA_UE_ADDR", "FAILED_QOS_UPDATE",
   "FAILED_RESOURCES_ALLOCATION", "OUT_OF_CREDIT", "PDU_SESSION_STATUS", "PLMN_CHG",
   "QOS_NOTIF", "QOS_MONITORING", "QOS_MON_CAP_REPO", "RAN_NAS_CAUSE", "REALLOCATION_OF_CREDIT",
   "SAT_CATEGORY_CHG", "SUCCESSFUL_QOS_UPDATE", "SUCCESSFUL_RESOURCES_ALLOCATION",
   "TSN_BRIDGE_INFO", "USAGE_REPORT", "UE_REACH_STATUS_CH", "BAT_OFFSET_INFO", "URSP_ENF_INFO",
   "PACK_DEL_VAR", "RT_DELAY_TWO_QOS_FLOWS", "RATE_LIMIT_INFO_REPO", "UP_PATH_CHANGE",
   "CN_HEALTH_MONITOR", "UE_TEMPORARILY_UNAVAILABLE"]

/-- Values of `AfNotifMethod` (clause 5.6.3.8). -/
def afNotifMethodValues : List String :=
  ["EVENT_DETECTION", "ONE_TIME", "PERIODIC"]

/-- Values of `QosNotifType` (clause 5.6.3.9). -/
def qosNotifTypeValues : List String :=
  ["GUARANTEED", "NOT_GUARANTEED", "NOT_GUARANTEED_DL", "NOT_GUARANTEED_UL"]

/-- Values of `TerminationCause` (clause 5.6.3.10). -/
def terminationCauseValues : List String :=
  ["ALL_SDF_DEACTIVATION", "PDU_SESSION_TERMINATION", "PS_TO_CS_HO",
   "INSUFFICIENT_SERVER_RESOURCES", "INSUFFICIENT_QOS_FLOW_RESOURCES",
   "SPONSORED_DATA_CONNECTIVITY_DISALLOWED", "REQUEST_QOS_NOT_SUPPORTED_IN_PLMN",
   "UE_ADDR_RELEASE", "REFLECTIVE_QOS_NOT_SUPPORTED_IN_UE", "SMF_FAILURE"]

/-- Values of `FlowStatus` (clause 5.6.3.12). -/
def flowStatusValues : List String :=
  ["ENABLED-UPLINK", "ENABLED-DOWNLINK", "ENABLED", "DISABLED", "REMOVED"]

/-- Values of `MediaComponentResourcesStatus` (clause 5.6.3.13). -/
def mediaComponentResourcesStatusValues : List String :=
  ["ACTIVE", "INACTIVE"]

/-- Values of `FlowUsage` (clause 5.6.3.14). -/
def flowUsageValues : List String :=
  ["NO_INFO", "RTCP", "AF_SIGNALLING"]

/-- Values of `RequiredAccessInfo` (clause 5.6.3.15). -/
def requiredAccessInfoValues : List String :=
  ["USER_LOCATION", "UE_TIME_ZONE", "UE_SAT_INFO"]

/-- Values of `ServiceInfoStatus` (clause 5.6.3.16). -/
def serviceInfoStatusValues : List String :=
  ["FINAL", "PRELIMINARY"]

/-- Values of `SipForkingIndication` (clause 5.6.3.17). -/
def sipForkingIndicationValues : List String :=
  ["SINGLE_DIALOGUE", "SEVERAL_DIALOGUES"]

/-- Values of `AfRequestedData` (clause 5.6.3.18). -/
def afRequestedDataValues : List String :=
  ["UE_IDENTITY"]

/-- Values of `PreemptionControlInformation` (clause 5.6.3.19). -/
def preemptionControlInformationValues : List String :=
  ["MOST_RECENT", "LEAST_RECENT", "HIGHEST_BW"]

/-- Values of `PrioritySharingIndicator` (clause 5.6.3.20). -/
def prioritySharingIndicatorValues : List String :=
  ["ENABLED", "DISABLED"]

/-- Values of `MpsAction` (clause 5.6.3.22). -/
def mpsActionValues : List String :=
  ["DISABLE_MPS_FOR_DTS", "ENABLE_MPS_FOR_DTS", "AUTHORIZE_AND_ENABLE_MPS_FOR_DTS",
   "AUTHORIZE_AND_ENABLE_MPS_FOR_AF_SIGNALLING", "DISABLE_MPS_FOR_MESSAGING_FOR_AF_SIGNALLING",
   "ENABLE_MPS_FOR_MESSAGING_FOR_AF_SIGNALLING"]

/-- Values of `AppDetectionNotifType` (clause 5.6.3.23). -/
def appDetectionNotifTypeValues : List String :=
  ["APP_START", "APP_STOP"]

/-- Values of `PduSessionStatus` (clause 5.6.3.24). -/
def pduSessionStatusValues : List String :=
  ["ESTABLISHED", "TERMINATED"]

/-- Values of `UplinkDownlinkSupport` (clause 5.6.3.25). -/
def uplinkDownlinkSupportValues : List String :=
  ["UL", "DL", "UL_DL"]

/-- Values of `L4sNotifType` (clause 5.6.3.26). -/
def l4sNotifTypeValues : List String :=
  ["AVAILABLE", "NOT_AVAILABLE"]

/-- Values of `NotifCap` (clause 5.6.3.27). -/
def notifCapValues : List String :=
  ["NOT_SUPPORTED", "SUPPORTED"]

/-- Values of `HeaderHandlingAction` (clause 5.6.3.28). -/
def headerHandlingActionValues : List String :=
  ["DETECT", "REMOVE", "REPLACE", "INSERT"]

/-- Values of `HeaderHandlingCond` (clause 5.6.3.29). -/
def headerHandlingCondValues : List String :=
  ["EVERY_MATCH", "FIRST_MATCH"]

/-- Values of `OnPathN6Method` (clause 5.6.3.30). -/
def onPathN6MethodValues : List String :=
  ["CONNECT_UDP"]

/-- Values of `NotifCapType` (clause 5.6.3.31). -/
def notifCapTypeValues : List String :=
  ["PACKET_DELAY", "CONGESTION", "AVAILABLE_BITRATE"]

/-- Values of `PcSessionRecoveryStatus` (clause 5.6.3.32). -/
def pcSessionRecoveryStatusValues : List String :=
  ["REST_REQUEST", "REST_TRIGGERED", "REST_NOT_TRIGGERED", "NOT_FOUND"]

/-- Every enumeration of clause 5.6.3 with its values. -/
def enumerations : List (String × List String) :=
  [("MediaType", mediaTypeValues),
    ("ReservPriority", reservPriorityValues),
    ("ServAuthInfo", servAuthInfoValues),
    ("SponsoringStatus", sponsoringStatusValues),
    ("AfEvent", afEventValues),
    ("AfNotifMethod", afNotifMethodValues),
    ("QosNotifType", qosNotifTypeValues),
    ("TerminationCause", terminationCauseValues),
    ("FlowStatus", flowStatusValues),
    ("MediaComponentResourcesStatus", mediaComponentResourcesStatusValues),
    ("FlowUsage", flowUsageValues),
    ("RequiredAccessInfo", requiredAccessInfoValues),
    ("ServiceInfoStatus", serviceInfoStatusValues),
    ("SipForkingIndication", sipForkingIndicationValues),
    ("AfRequestedData", afRequestedDataValues),
    ("PreemptionControlInformation", preemptionControlInformationValues),
    ("PrioritySharingIndicator", prioritySharingIndicatorValues),
    ("MpsAction", mpsActionValues),
    ("AppDetectionNotifType", appDetectionNotifTypeValues),
    ("PduSessionStatus", pduSessionStatusValues),
    ("UplinkDownlinkSupport", uplinkDownlinkSupportValues),
    ("L4sNotifType", l4sNotifTypeValues),
    ("NotifCap", notifCapValues),
    ("HeaderHandlingAction", headerHandlingActionValues),
    ("HeaderHandlingCond", headerHandlingCondValues),
    ("OnPathN6Method", onPathN6MethodValues),
    ("NotifCapType", notifCapTypeValues),
    ("PcSessionRecoveryStatus", pcSessionRecoveryStatusValues)]

end FiveGLean.TS29514.DataModel
