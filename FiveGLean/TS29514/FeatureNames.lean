/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# TS 29.514 clause 5.8: the feature numbers of the API
-/

namespace FiveGLean.TS29514.DataModel

/-- The features in the order of their numbers, starting at 1. -/
def featureNames : List String :=
  ["InfluenceOnTrafficRouting", "SponsoredConnectivity", "MediaComponentVersioning", "URLLC",
   "IMS_SBI", "NetLoc", "ProvAFsignalFlow", "ResourceSharing", "MCPTT", "MCVideo",
   "PrioritySharing", "MCPTT-Preemption", "MacAddressRange", "RAN-NAS-Cause",
   "EnhancedSubscriptionToNotification", "QoSMonitoring", "AuthorizationWithRequiredQoS",
   "TimeSensitiveNetworking", "PCSCF-Restoration-Enhancement", "CHEM", "FLUS",
   "EPSFallbackReport", "ATSSS", "QoSHint", "ReallocationOfCredit", "ES3XX",
   "DisableUENotification", "PatchCorrection", "MPSforDTS", "ApplicationDetectionEvents",
   "TimeSensitiveCommunication", "ExposureToEAS", "SatelliteBackhaul", "RoutingReqOutcome",
   "EASDiscovery", "AltSerReqsWithIndQoS", "SimultConnectivity", "EASIPreplacement",
   "AccNetChargId_String", "WLAN_Location", "AF_latency", "UEUnreachable",
   "AltQoSProfilesSupportReport", "PacketDelayFailureReport", "EnTSCAC",
   "SignalingPathValidation", "ExtQoS", "CommonEASDNAI", "SFC", "MultiMedia",
   "EnSatBackhaulCatChg", "MTU_Size", "ExtraUEaddrReport", "AuthorizationForMpsSignalling",
   "ExposureToTSC", "URSPEnforcement", "AddFlowDescriptionInformation", "QoSTiming_5G",
   "PDUSetHandling", "RTLatency", "EnQoSMon", "PowerSaving", "L4S", "QoSMonCapRepo",
   "MPSforMessaging", "VPLMNErrorRep", "TraffRouteReqOutcome", "MpxMedia", "TrafficCharChange",
   "N6DelayMeasurement", "ReleasedUEaddrReport", "UeSatUeComm", "HeaderHandling",
   "OnPathN6MediaInfo", "RateLimitReport", "EnCommonDnai", "AcceptableQosDetails", "ExtQoSR19",
   "SimConnFailure", "EnQoSMon_v2", "SmfFailureDetection", "CnHealthMonitor", "SmallBurstSizes"]

end FiveGLean.TS29514.DataModel
