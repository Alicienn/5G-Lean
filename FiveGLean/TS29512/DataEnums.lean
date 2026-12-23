/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.Types

/-!
# TS 29.512 clause 5.6.3: simple data types and enumerations, in particular the
reports of each policy control request trigger (5.6.3.6)
-/

namespace FiveGLean.TS29512

/-! ## Simple types and small enumerations -/

/-- A RAN/NAS cause is coded from octet 5 of the IE of TS 29.274 clause 8.103. -/
@[req "REQ-29512-5.6.3.2-001" "REQ-29512-5.6.3.2-002"]
def ranNasCauseOctets (ie : List UInt8) : List UInt8 := ie.drop 4

/-- The direction of a flow filter. -/
inductive FlowDir where
  | downlink | uplink | bidirectional | unspecified
  deriving DecidableEq, Repr

/-- An uplink filter is applied as bidirectional; the PCF does not create
"UNSPECIFIED" filters itself and only repeats a received one. -/
@[req "REQ-29512-5.6.3.3-001" "REQ-29512-5.6.3.3-002" "REQ-29512-5.6.3.3-003"]
def pcfDirectionAllowed (networkInitiated : Bool) (received : Option FlowDir) (d : FlowDir) :
    Bool :=
  d != .unspecified || (!networkInitiated && received == some .unspecified)

def appliedDirection : FlowDir → FlowDir
  | .uplink => .bidirectional
  | d => d

inductive ReportingLevel where
  | serviceId | ratingGroup | sponsoredConnectivity
  deriving DecidableEq, Repr

/-- What identifies the usage of a reporting level. -/
@[req "REQ-29512-5.6.3.4-001" "REQ-29512-5.6.3.4-002" "REQ-29512-5.6.3.4-003"]
def ReportingLevel.keys : ReportingLevel → List String
  | .serviceId => ["serviceId", "ratingGroup"]
  | .ratingGroup => ["ratingGroup"]
  | .sponsoredConnectivity => ["sponsorId", "ratingGroup"]

inductive MeteringMethod where
  | duration | volume | durationVolume | event
  deriving DecidableEq, Repr

/-- What is metered. -/
@[req "REQ-29512-5.6.3.5-001" "REQ-29512-5.6.3.5-002" "REQ-29512-5.6.3.5-003"
  "REQ-29512-5.6.3.5-004"]
def MeteringMethod.meters : MeteringMethod → List String
  | .duration => ["duration"]
  | .volume => ["volume"]
  | .durationVolume => ["duration", "volume"]
  | .event => ["events"]

/-! ## Reports of the triggers (5.6.3.6) -/

/-- A report: the triggers in "repPolicyCtrlReqTriggers" and the attributes
sent with them. -/
structure TriggerReport where
  triggers : List String
  attributes : List String := []
  deriving DecidableEq, Repr

private def rep (t : String) (attrs : List String) : TriggerReport :=
  { triggers := [t], attributes := attrs }

/-- The reports of resource allocation and packet filters, and of the triggers
the PCF provisions. -/
@[req "REQ-29512-5.6.3.6-001" "REQ-29512-5.6.3.6-002" "REQ-29512-5.6.3.6-003"
  "REQ-29512-5.6.3.6-004"]
def provisionableTriggers (alwaysReported : String → Bool) (triggers : List String) : List String :=
  triggers.filter fun t => !alwaysReported t

/-- Changes of serving network, UE resource requests, access type and RAT. -/
@[req "REQ-29512-5.6.3.6-005" "REQ-29512-5.6.3.6-006" "REQ-29512-5.6.3.6-007"
  "REQ-29512-5.6.3.6-008"]
def mobilityReport (ratApplicable : Bool) : String → Option TriggerReport
  | "PLMN_CH" => some (rep "PLMN_CH" ["servingNetwork"])
  | "RES_MO_RE" => some (rep "RES_MO_RE" ["ueInitResReq"])
  | "AC_TY_CH" =>
    some (rep "AC_TY_CH" (["accessType"] ++ (if ratApplicable then ["ratType"] else [])))
  | _ => none

/-- The additional access of a MA PDU session, and UE address changes. -/
@[req "REQ-29512-5.6.3.6-009" "REQ-29512-5.6.3.6-010" "REQ-29512-5.6.3.6-011"]
def addressReport (atsss ratApplicable released : Bool) (ipv4 ipv6 : Bool) :
    TriggerReport × List String :=
  (rep "UE_IP_CH"
     ((if ipv4 then [if released then "relIpv4Address" else "ipv4Address"] else []) ++
       (if ipv6 then [if released then "relIpv6AddressPrefix" else "ipv6AddressPrefix"] else [])),
   if atsss then "accessType" :: (if ratApplicable then ["ratType"] else []) else [])

/-- Additional IPv6 prefixes with "MultiIpv6AddrPrefix" or
"UnlimitedMultiIpv6Prefix". -/
@[req "REQ-29512-5.6.3.6-012" "REQ-29512-5.6.3.6-013"]
def extraPrefixAttributes (f : Features) (released : Bool) (count : Nat) : List String :=
  if f.has "UnlimitedMultiIpv6Prefix" && 1 < count then
    [if released then "multiRelIpv6Prefixes" else "multiIpv6Prefixes"]
  else if f.has "MultiIpv6AddrPrefix" && 0 < count then
    [if released then "addRelIpv6AddrPrefixes" else "addIpv6AddrPrefixes"]
  else []

/-- MAC address changes, the charging identifier and usage reports. -/
@[req "REQ-29512-5.6.3.6-014" "REQ-29512-5.6.3.6-015" "REQ-29512-5.6.3.6-016"]
def usageAndMacReport (released : Bool) : String → Option TriggerReport
  | "UE_MAC_CH" => some (rep "UE_MAC_CH" [if released then "relUeMac" else "ueMac"])
  | "AN_CH_COR" => some (rep "AN_CH_COR" ["accNetChIds"])
  | "US_RE" => some (rep "US_RE" ["accuUsageReports"])
  | _ => none

/-- Application start and stop, access network information and credit failures. -/
@[req "REQ-29512-5.6.3.6-017" "REQ-29512-5.6.3.6-018" "REQ-29512-5.6.3.6-019"
  "REQ-29512-5.6.3.6-020"]
def detectionReport : String → Option TriggerReport
  | "APP_STA" => some (rep "APP_STA" ["appDetectionInfos"])
  | "APP_STO" => some (rep "APP_STO" ["appDetectionInfos"])
  | "AN_INFO" => some (rep "AN_INFO" ["userLocationInfo", "ueTimeZone"])
  | "CM_SES_FAIL" => some (rep "CM_SES_FAIL" [])
  | _ => none

/-- A credit failure names the affected rules, or the session status. -/
@[req "REQ-29512-5.6.3.6-021"]
def creditFailureScope (affected all : List String) : List String × Option String :=
  if all.all affected.contains then ([], some "creditManageStatus")
  else (affected, none)

/-- PS Data Off, default QoS and Session-AMBR changes, QoS notifications and
exhausted or reallocated credit. -/
@[req "REQ-29512-5.6.3.6-022" "REQ-29512-5.6.3.6-023" "REQ-29512-5.6.3.6-024"
  "REQ-29512-5.6.3.6-025"]
def sessionReport : String → Option TriggerReport
  | "PS_DA_OFF" => some (rep "PS_DA_OFF" ["3gppPsDataOffStatus"])
  | "DEF_QOS_CH" => some (rep "DEF_QOS_CH" ["subsDefQos"])
  | "SE_AMBR_CH" => some (rep "SE_AMBR_CH" ["subsSessAmbr"])
  | "QOS_NOTIF" => some (rep "QOS_NOTIF" ["qncReports"])
  | _ => none

@[req "REQ-29512-5.6.3.6-026" "REQ-29512-5.6.3.6-027" "REQ-29512-5.6.3.6-028"]
def creditReport (f : Features) : String → Option TriggerReport
  | "NO_CREDIT" => some (rep "NO_CREDIT" ["finUnitAct", "ruleReports"])
  | "REALLO_OF_CREDIT" =>
    if f.has "ReallocationOfCredit" then some (rep "REALLO_OF_CREDIT" ["ruleReports"]) else none
  | "PRA_CH" => some (rep "PRA_CH" ["repPraInfos"])
  | _ => none

/-- Serving area, serving function and revalidation reports. -/
@[req "REQ-29512-5.6.3.6-029" "REQ-29512-5.6.3.6-030" "REQ-29512-5.6.3.6-031"
  "REQ-29512-5.6.3.6-032"]
def servingReport (isAmf : Bool) : String → Option TriggerReport
  | "SAREA_CH" => some (rep "SAREA_CH" ["userLocationInfo"])
  | "SCNN_CH" =>
    some (rep "SCNN_CH" ("servNfId" :: (if isAmf then ["servNfInstId", "guami"] else [])))
  | "RE_TIMEOUT" => some (rep "RE_TIMEOUT" [])
  | _ => none

/-- Release outcome, allocation confirmation and RAT changes. -/
@[req "REQ-29512-5.6.3.6-033" "REQ-29512-5.6.3.6-034" "REQ-29512-5.6.3.6-035"]
def resourceReport : String → Option TriggerReport
  | "RES_RELEASE" => some (rep "RES_RELEASE" ["ruleReports"])
  | "SUCC_RES_ALLO" => some (rep "SUCC_RES_ALLO" ["ruleReports"])
  | "RAT_TY_CH" => some (rep "RAT_TY_CH" ["ratType"])
  | _ => none

/-- A MA PDU session gives the RAT type at top level, with its access type, or in
"AdditionalAccessInfo". -/
@[req "REQ-29512-5.6.3.6-036" "REQ-29512-5.6.3.6-037"]
def maRatAttributes (additional : Bool) : List String :=
  if additional then ["addAccessInfo.ratType"] else ["ratType", "accessType"]

/-- Reflective QoS indication, packet filter number, resume and time zone. -/
@[req "REQ-29512-5.6.3.6-038" "REQ-29512-5.6.3.6-039" "REQ-29512-5.6.3.6-040"
  "REQ-29512-5.6.3.6-042"]
def indicationReport : String → Option TriggerReport
  | "REF_QOS_IND_CH" => some (rep "REF_QOS_IND_CH" ["refQosIndication"])
  | "NUM_OF_PACKET_FILTER" => some (rep "NUM_OF_PACKET_FILTER" ["numOfPackFilter"])
  | "UE_STATUS_RESUME" => some (rep "UE_STATUS_RESUME" [])
  | "UE_TZ_CH" => some (rep "UE_TZ_CH" ["ueTimeZone"])
  | _ => none

/-- The PCF updates the rules after a resume, when necessary. -/
@[req "REQ-29512-5.6.3.6-041"]
def updateAfterResume {α : Type} (necessary : Bool) (update : α) : Option α :=
  if necessary then some update else none

/-- DN authorization profile and TSC node information. -/
@[req "REQ-29512-5.6.3.6-043" "REQ-29512-5.6.3.6-044" "REQ-29512-5.6.3.6-045"]
def tscNodeReport (f : Features) (newPort container : Bool) : String → Option TriggerReport
  | "AUTH_PROF_CH" =>
    if f.has "DN-Authorization" then some (rep "AUTH_PROF_CH" ["authProfIndex"]) else none
  | "TSN_BRIDGE_INFO" =>
    some (rep "TSN_BRIDGE_INFO"
      ((if newPort then ["tsnBridgeInfo"] else []) ++
        (if container then ["tsnBridgeManCont", "tsnPortManContDstt", "tsnPortManContNwtts"]
         else [])))
  | _ => none

/-- QoS monitoring, serving cell and aggregated location reports and EPS
fallback. -/
@[req "REQ-29512-5.6.3.6-046" "REQ-29512-5.6.3.6-047" "REQ-29512-5.6.3.6-048"
  "REQ-29512-5.6.3.6-049"]
def locationReport (f : Features) (fallbackRule : Bool) : String → Option TriggerReport
  | "QOS_MONITORING" =>
    if f.has "QoSMonitoring" || f.has "EnQoSMon" then
      some (rep "QOS_MONITORING" ["qosMonReports"]) else none
  | "SCELL_CH" => some (rep "SCELL_CH" ["userLocationInfo"])
  | "USER_LOCATION_CH" =>
    if f.has "AggregatedUELocChanges" then
      some (rep "USER_LOCATION_CH" ["userLocationInfo"]) else none
  | "EPS_FALLBACK" =>
    if f.has "EPSFallbackReport" && fallbackRule then some (rep "EPS_FALLBACK" []) else none
  | _ => none

/-- MA PDU indication and 5G-RG multicast membership. -/
@[req "REQ-29512-5.6.3.6-050" "REQ-29512-5.6.3.6-051" "REQ-29512-5.6.3.6-052"]
def accessRgReport (f : Features) : String → Option TriggerReport
  | "MA_PDU" =>
    some (rep "MA_PDU" ["maPduInd", if f.has "EnATSSS_v3" then "atsssCapabs" else "atsssCapab"])
  | "5G_RG_JOIN" => if f.has "WWC" then some (rep "5G_RG_JOIN" ["mulAddrInfos"]) else none
  | "5G_RG_LEAVE" => if f.has "WWC" then some (rep "5G_RG_LEAVE" ["mulAddrInfos"]) else none
  | _ => none

/-- Downlink data notification events, group list and their cancellations. -/
@[req "REQ-29512-5.6.3.6-053" "REQ-29512-5.6.3.6-054" "REQ-29512-5.6.3.6-055"
  "REQ-29512-5.6.3.6-056"]
def ddnReport (f : Features) : String → Option TriggerReport
  | "DDN_FAILURE" =>
    if f.has "DDNEventPolicyControl" then
      some (rep "DDN_FAILURE" ["trafficDescriptors"]) else none
  | "DDN_DELIVERY_STATUS" =>
    if f.has "DDNEventPolicyControl" then
      some (rep "DDN_DELIVERY_STATUS" ["trafficDescriptors", "typesofNotif"]) else none
  | "GROUP_ID_LIST_CHG" =>
    if f.has "GroupIdListChange" then some (rep "GROUP_ID_LIST_CHG" ["interGrpIds"]) else none
  | "DDN_FAILURE_CANCELLATION" =>
    if f.has "DDNEventPolicyControl2" then
      some (rep "DDN_FAILURE_CANCELLATION" ["pccRuleId"]) else none
  | _ => none

/-- Cancellation of delivery status, VPLMN QoS constraints and MPS for DTS. -/
@[req "REQ-29512-5.6.3.6-057" "REQ-29512-5.6.3.6-058" "REQ-29512-5.6.3.6-059"]
def vplmnMpsReport (f : Features) (constraintsApply : Bool) : String → Option TriggerReport
  | "DDN_DELIVERY_STATUS_CANCELLATION" =>
    if f.has "DDNEventPolicyControl2" then
      some (rep "DDN_DELIVERY_STATUS_CANCELLATION" ["pccRuleId"]) else none
  | "VPLMN_QOS_CH" =>
    if f.has "VPLMN-QoS-Control" then
      some (rep "VPLMN_QOS_CH" [if constraintsApply then "vplmnQos" else "vplmnQosNotApp"])
    else none
  | "SUCC_QOS_UPDATE" =>
    if f.has "MPSforDTS" then some (rep "SUCC_QOS_UPDATE" []) else none
  | _ => none

/-- Satellite backhaul category, NWDAF data and policy container over EPC. -/
@[req "REQ-29512-5.6.3.6-060" "REQ-29512-5.6.3.6-061" "REQ-29512-5.6.3.6-062"
  "REQ-29512-5.6.3.6-063"]
def backhaulReport (f : Features) (failed : Bool) : String → Option TriggerReport
  | "SAT_CATEGORY_CHG" =>
    some (rep "SAT_CATEGORY_CHG" ["satBackhaulCategory"])
  | "NWDAF_DATA_CHG" => some (rep "NWDAF_DATA_CHG" ["nwdafDatas"])
  | "UE_POL_CONT_IND" =>
    if f.has "EpsUrsp" then
      some (rep "UE_POL_CONT_IND" [if failed then "uePolFailReport" else "uePolCont"]) else none
  | _ => none

/-- URSP enforcement information, home routed session breakout and L4S. -/
@[req "REQ-29512-5.6.3.6-064" "REQ-29512-5.6.3.6-065" "REQ-29512-5.6.3.6-066"
  "REQ-29512-5.6.3.6-067"]
def urspReport (f : Features) (notProvided : List String) : String → Option TriggerReport
  | "URSP_ENFORCEMENT_INFO" =>
    if f.has "URSPEnforcement" then
      some (rep "URSP_ENFORCEMENT_INFO" ("urspEnfInfo" :: notProvided)) else none
  | "HR_SBO_IND_CHG" => some (rep "HR_SBO_IND_CHG" ["hrsboInd"])
  | "L4S_SUPP" => if f.has "L4S" then some (rep "L4S_SUPP" ["ruleReports"]) else none
  | _ => none

/-- Alternative slice, BAT offset and UE reachability. -/
@[req "REQ-29512-5.6.3.6-068" "REQ-29512-5.6.3.6-069" "REQ-29512-5.6.3.6-070"]
def sliceTimeReport (f : Features) : String → Option TriggerReport
  | "NET_SLICE_REPL" => some (rep "NET_SLICE_REPL" ["altSliceInfo"])
  | "BAT_OFFSET_INFO" =>
    if f.has "EnTSCAC" then some (rep "BAT_OFFSET_INFO" ["batOffsetInfo"]) else none
  | "UE_REACH_STATUS_CH" =>
    if f.has "UEUnreachable" then
      some (rep "UE_REACH_STATUS_CH" ["ueReachStatus"]) else none
  | _ => none

/-- With "UNREACHABLE", a retry time may come; the PCF waits for it or for the UE
to be reachable before changing rules. -/
@[req "REQ-29512-5.6.3.6-071" "REQ-29512-5.6.3.6-072"]
def pcfMayChangeRules (now : Nat) (unreachableSince retryAfter : Option Nat)
    (reachableReported : Bool) : Bool :=
  reachableReported ||
    match unreachableSince, retryAfter with
    | some t, some r => decide (t + r ≤ now)
    | some _, none => false
    | none, _ => true

/-- QoS monitoring capability and non-3GPP device information. -/
@[req "REQ-29512-5.6.3.6-073" "REQ-29512-5.6.3.6-074"]
def capabilityReports (f : Features) : String → Option TriggerReport
  | "QOS_MON_CAP_REPO" =>
    if f.has "QoSMonCapRepo" then
      some (rep "QOS_MON_CAP_REPO" ["qosMonCapRepos"]) else none
  | "N3G_DEV_INFO" =>
    if f.has "Non3gppDevice" then some (rep "N3G_DEV_INFO" ["n3gDevInfos"]) else none
  | _ => none

/-! ## Failure codes and other enumerations -/

/-- An "AN_GW_FAILED" report makes the PCF hold decisions until recovery, and is
not used when only removing session rules. -/
@[req "REQ-29512-5.6.3.9-001" "REQ-29512-5.6.3.9-002"]
def anGwFailureUsable (removalOnly : Bool) : Bool := !removalOnly

/-- The session rule failures of a failed default QoS or Session-AMBR
modification. -/
@[req "REQ-29512-5.6.3.17-001" "REQ-29512-5.6.3.17-002" "REQ-29512-5.6.3.17-003"
  "REQ-29512-5.6.3.17-004"]
def sessionRuleFailureCode (anGwFailed removalOnly defQosFailed ambrFailed : Bool) :
    Option String :=
  if anGwFailed && !removalOnly then some "AN_GW_FAILED"
  else if defQosFailed then some "DEFAULT_QOS_MODIFICATION_FAILURE"
  else if ambrFailed then some "SESSION_AMBR_MODIFICATION_FAILURE"
  else none

/-- Whether a failure cause is permanent. -/
@[req "REQ-29512-5.6.3.14-001" "REQ-29512-5.6.3.14-002" "REQ-29512-5.6.3.14-003"
  "REQ-29512-5.6.3.14-004"]
def failureCauseRetry (permanent : Bool) : Bool := !permanent

/-- Redundant steering may duplicate the traffic on both accesses. -/
@[req "REQ-29512-5.6.3.19-001"]
def duplicatedAccesses (mode : String) : List String :=
  if mode == "REDUNDANT" then ["3GPP", "NON_3GPP"] else []

/-- The release causes follow table 5.6.3.23-1 (not extracted: the handling rule
only). -/
@[req "REQ-29512-5.6.3.23-001"]
def releaseCauseKnown (known : List String) (cause : String) : Bool := known.contains cause

/-- With UE autonomous distribution of the uplink the UE may tell the UPF how. -/
@[req "REQ-29512-5.6.3.31-001"]
def ueDistributionInfo (autonomous : Bool) (ratio : Option Nat) : Option Nat :=
  if autonomous then ratio else none

#guard (mobilityReport true "AC_TY_CH").map (·.attributes) == some ["accessType", "ratType"]
#guard sessionRuleFailureCode true true false true == some "SESSION_AMBR_MODIFICATION_FAILURE"

end FiveGLean.TS29512
