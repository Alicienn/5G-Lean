/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.DataPresence

/-!
# TS 29.512 clause 5.6.2: update context, reports and steering data types
-/

namespace FiveGLean.TS29512

/-! ## "SmPolicyUpdateContextData" (5.6.2.19) -/

/-- The measurements present on a "QOS_MONITORING" report. -/
@[req "REQ-29512-5.6.2.19-001" "REQ-29512-5.6.2.19-002" "REQ-29512-5.6.2.19-003"]
def qosMonReportOk (delay dataRate congestion : Bool) (delayRep rateRep congRep : Bool) : Bool :=
  requiredWhen delay delayRep && requiredWhen dataRate rateRep &&
    requiredWhen congestion congRep

/-- A reported presence area is keyed by "praId", with a presence state and no
additional identifier. -/
@[req "REQ-29512-5.6.2.19-004" "REQ-29512-5.6.2.19-005" "REQ-29512-5.6.2.19-006"]
def validReportedPra (key praId : String) (presenceState additional : Option String) : Bool :=
  key == praId && presenceState.isSome && additional.isNone

/-- Trace data: a new value replaces all, "NULL" deactivates. -/
@[req "REQ-29512-5.6.2.19-007" "REQ-29512-5.6.2.19-008" "REQ-29512-5.6.2.19-009"]
def replaceTrace (held : Option String) : Option (Option String) → Option String
  | none => held
  | some new => new

theorem applyTrace_null (h : Option String) : replaceTrace h (some none) = none := rfl

/-- Satellite categories, the gateway failure flag and URSP attributes. -/
@[req "REQ-29512-5.6.2.19-010" "REQ-29512-5.6.2.19-011" "REQ-29512-5.6.2.19-012"]
def anGatewayHolds (failed recovered : Bool) : Bool := failed && !recovered

@[req "REQ-29512-5.6.2.19-013" "REQ-29512-5.6.2.19-014" "REQ-29512-5.6.2.19-015"]
def urspAttributes (urspInfo : Bool) (ssc dnn : Option String) (reachEvent : Bool)
    (reach : Option String) : Bool :=
  absentWhen (!urspInfo) (ssc.isSome || dnn.isSome) && absentWhen (!reachEvent) reach.isSome

@[req "REQ-29512-5.6.2.19-016" "REQ-29512-5.6.2.19-017" "REQ-29512-5.6.2.19-018"]
def reportExtras (reach : Option String) (retryAfter : Bool) (capRepoEvent capRepo : Bool)
    (n3gTrigger n3gInfo : Bool) : Bool :=
  absentWhen (reach != some "UNREACHABLE") retryAfter &&
    absentWhen (!capRepoEvent) capRepo && requiredWhen n3gTrigger n3gInfo

/-! ## "UpPathChgEvent", "AppDetectionInfo" and "RequestedUsageData" -/

@[req "REQ-29512-5.6.2.20-001"]
def upPathNotifAddress (f : Features) (address : Option String) : Option String :=
  if f.has "UeSatUeComm" then address else none

/-- The flow information of a detected application only has description and
direction. -/
@[req "REQ-29512-5.6.2.22-001"]
def detectionFlow (description direction other : Option String) : Bool :=
  description.isSome && direction.isSome && other.isNone

/-- Identifiers are given only without "allUmIds". -/
@[req "REQ-29512-5.6.2.25-001" "REQ-29512-5.6.2.25-002"]
def requestedUmIds (allUmIds : Bool) (refUmIds : List String) (all : List String) :
    List String :=
  if allUmIds then all else refUmIds

/-! ## "UeCampingRep" (5.6.2.26) -/

/-- The attribute of the report that each trigger carries. -/
@[req "REQ-29512-5.6.2.26-001" "REQ-29512-5.6.2.26-002" "REQ-29512-5.6.2.26-003"
  "REQ-29512-5.6.2.26-004"]
def campingAttributes : String → List String
  | "AC_TY_CH" => ["accessType", "ratType"]
  | "RAT_TY_CH" => ["ratType"]
  | "SCNN_CH" => ["servNfId"]
  | "PLMN_CH" => ["servingNetwork"]
  | "SAREA_CH" | "SCELL_CH" | "USER_LOCATION_CH" => ["userLocationInfo"]
  | "UE_TZ_CH" => ["ueTimeZone"]
  | "SAT_CATEGORY_CHG" => ["satBackhaulCategory"]
  | "URSP_ENFORCEMENT_INFO" => ["urspEnfInfo"]
  | _ => []

@[req "REQ-29512-5.6.2.26-005" "REQ-29512-5.6.2.26-006" "REQ-29512-5.6.2.26-007"
  "REQ-29512-5.6.2.26-008"]
theorem campingAttributes_location :
    campingAttributes "SAREA_CH" = ["userLocationInfo"] ∧
    campingAttributes "UE_TZ_CH" = ["ueTimeZone"] ∧
    campingAttributes "SAT_CATEGORY_CHG" = ["satBackhaulCategory"] := ⟨rfl, rfl, rfl⟩

@[req "REQ-29512-5.6.2.26-009" "REQ-29512-5.6.2.26-010" "REQ-29512-5.6.2.26-011"
  "REQ-29512-5.6.2.26-012"]
def campingUrsp (urspInfo ssc dnn sessionType : Bool) : Bool :=
  absentWhen (!urspInfo) (ssc || dnn || sessionType)

/-! ## "RuleReport" (5.6.2.27) -/

/-- The content version accompanies the report under "RuleVersioning" when the
rule had one; the failure code on failures. -/
@[req "REQ-29512-5.6.2.27-001" "REQ-29512-5.6.2.27-002"]
def ruleReportOk (f : Features) (installedVersion reportedVersion : Option Nat)
    (failure : Bool) (failureCode : Option String) : Bool :=
  requiredWhen (f.has "RuleVersioning" && installedVersion.isSome)
      (reportedVersion == installedVersion) &&
    requiredWhen failure failureCode.isSome

/-- A retry time in seconds may come with a temporarily unavailable UE. -/
@[req "REQ-29512-5.6.2.27-003" "REQ-29512-5.6.2.27-004"]
def retryAfterSeconds (failureCode : String) (seconds : Option Nat) : Option Nat :=
  if failureCode == "UE_TEMPORARILY_UNAVAILABLE" then seconds else none

/-! ## "QosNotificationControlInfo" (5.6.2.32) -/

@[req "REQ-29512-5.6.2.32-001" "REQ-29512-5.6.2.32-002" "REQ-29512-5.6.2.32-004"]
def reportedVersions (f : Features) (installed : List Nat) : List Nat :=
  if f.has "RuleVersioning_Ext" then installed
  else if f.has "RuleVersioning" then installed.take 1
  else []

/-- The entries are keyed by a referred rule. -/
@[req "REQ-29512-5.6.2.32-003"]
def validRuleKeys (refPccRuleIds keys : List String) : Bool :=
  keys.all refPccRuleIds.contains

/-- Alternative profiles unsupported by NG-RAN: flag default false, only with
"NOT_GUARANTEED". -/
@[req "REQ-29512-5.6.2.32-005" "REQ-29512-5.6.2.32-006"]
def altQosUnsupported (notifType : String) (flag : Option Bool) : Bool :=
  notifType == "NOT_GUARANTEED" && flag == some true

@[req "REQ-29512-5.6.2.32-007"]
def altQosReportAllowed (f : Features) : Bool := f.has "AuthorizationWithRequiredQoS"

/-! ## Initial presence, error reports and serving function -/

@[req "REQ-29512-5.6.2.34-001" "REQ-29512-5.6.2.34-002"]
def initialDefaultQos (initial : Bool) (fiveQi arp : Option Nat) : Bool :=
  requiredWhen initial (fiveQi.isSome && arp.isSome)

@[req "REQ-29512-5.6.2.36-001" "REQ-29512-5.6.2.37-001"]
def errorReportOk (cause : Option String) (sessRuleFailure : Bool) (reports : List String) :
    Bool :=
  cause.isSome && requiredWhen sessRuleFailure (!reports.isEmpty)

/-! ## "SteeringMode" (5.6.2.39) -/

/-- A steering mode with its parameters. -/
structure SteeringModeData where
  steerModeValue : String
  active : Option String := none
  standby : Option String := none
  threeGLoad : Option Nat := none
  prioAcc : Option String := none
  thresValue : Option Nat := none
  steerModeInd : Option String := none
  deriving DecidableEq, Repr

/-- The load split is a multiple of ten up to a hundred. -/
@[req "REQ-29512-5.6.2.39-001" "REQ-29512-5.6.2.39-002" "REQ-29512-5.6.2.39-003"
  "REQ-29512-5.6.2.39-004"]
def SteeringModeData.valid (m : SteeringModeData) : Bool :=
  requiredWhen (m.steerModeValue == "ACTIVE_STANDBY") m.active.isSome &&
    absentWhen (m.steerModeValue != "ACTIVE_STANDBY") (m.active.isSome || m.standby.isSome) &&
    requiredWhen (m.steerModeValue == "LOAD_BALANCING") m.threeGLoad.isSome &&
    m.threeGLoad.all fun v => decide (v ≤ 100) && v % 10 == 0

/-- Priority needs "prioAcc"; thresholds and indicators need the ATSSS features
and the matching modes. -/
@[req "REQ-29512-5.6.2.39-005" "REQ-29512-5.6.2.39-006" "REQ-29512-5.6.2.39-007"
  "REQ-29512-5.6.2.39-008"]
def SteeringModeData.extrasOk (f : Features) (m : SteeringModeData) : Bool :=
  requiredWhen (m.steerModeValue == "PRIORITY_BASED") m.prioAcc.isSome &&
    requiredWhen m.thresValue.isSome
      (f.has "EnATSSS" &&
        (m.steerModeValue == "LOAD_BALANCING" || m.steerModeValue == "PRIORITY_BASED" ||
          (f.has "EnATSSS_v2" && m.steerModeValue == "REDUNDANT"))) &&
    requiredWhen m.steerModeInd.isSome
      ((f.has "EnATSSS" && m.steerModeValue == "LOAD_BALANCING") || m.steerModeValue == "REDUNDANT")

/-! ## "QosMonitoringData", "TsnBridgeInfo" and "TrafficParaData" -/

@[req "REQ-29512-5.6.2.40-001" "REQ-29512-5.6.2.40-002" "REQ-29512-5.6.2.40-003"]
def qosMonDataOk (f : Features) (packetDelayOnly freqPresent direct notifUri : Bool) : Bool :=
  requiredWhen (f.has "EnQoSMon" && !packetDelayOnly) freqPresent &&
    requiredWhen direct notifUri

@[req "REQ-29512-5.6.2.40-004"]
def dataRateThresholdExtras (dl ul extra : Bool) : Bool := absentWhen (!(dl || ul)) extra

@[req "REQ-29512-5.6.2.41-001"]
def bridgeIdentifier (mac assigned : Option String) : Option String := mac.or assigned

@[req "REQ-29512-5.6.2.56-001"]
def trafficParaOk (reqParas paraData : Bool) : Bool := requiredWhen reqParas paraData

end FiveGLean.TS29512
