/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.Update
import FiveGLean.TS29512.CreateFeatures

/-!
# TS 29.512 clauses 4.2.4.6 to 4.2.4.10: application detection, flow
termination, PS Data Off, access network information and usage reports
-/

namespace FiveGLean.TS29512

/-! ## Application detection (4.2.4.6) -/

/-- A detection rule of the SMF. -/
structure DetectionRule where
  pccRuleId : String
  appId : String
  muted : Bool := false
  deriving DecidableEq, Repr

/-- A service data flow description. -/
structure SdfDescription where
  flowDescription : String
  flowDirection : String
  deriving DecidableEq, Repr

/-- An "AppDetectionInfo" instance. -/
structure AppDetectionInfo where
  appId : String
  instanceId : Option String := none
  sdfDescriptions : List SdfDescription := []
  deriving DecidableEq, Repr

/-- The UPF instructions for an ADC rule: detect, and report start and stop with
the instance identifier and the flow descriptions when deducible. -/
@[req "REQ-29512-4.2.4.6-001" "REQ-29512-4.2.4.6-002" "REQ-29512-4.2.4.6-003"]
def adcInstructions (f : Features) (rule : DetectionRule) : List String :=
  if f.has "ADC" then
    ["detect " ++ rule.appId, "report start/stop with instance id and flow descriptions"]
  else []

/-- State of the SMF for application reports. -/
structure AdcState where
  /-- Application instances whose start was reported. -/
  started : List (String × Option String) := []
  deriving DecidableEq, Repr

/-- A start detected by the UPF is reported with "APP_STA", when that trigger is
provisioned and the rule is not muted, even if the traffic is discarded. -/
@[req "REQ-29512-4.2.4.6-004" "REQ-29512-4.2.4.6-005" "REQ-29512-4.2.4.6-006"
  "REQ-29512-4.2.4.6-007"]
def appStart (triggers : List String) (rule : DetectionRule) (info : AppDetectionInfo)
    (s : AdcState) : AdcState × Option (String × AppDetectionInfo) :=
  if triggers.contains "APP_STA" && !rule.muted then
    ({ started := (info.appId, info.instanceId) :: s.started }, some ("APP_STA", info))
  else (s, none)

/-- A stop is reported with "APP_STO" only if the start was reported, with the
application and instance identifiers. -/
@[req "REQ-29512-4.2.4.6-008" "REQ-29512-4.2.4.6-009" "REQ-29512-4.2.4.6-010"]
def appStop (appId : String) (instanceId : Option String) (s : AdcState) :
    AdcState × Option (String × AppDetectionInfo) :=
  if s.started.contains (appId, instanceId) then
    ({ started := s.started.filter (· != (appId, instanceId)) },
     some ("APP_STO", { appId := appId, instanceId := instanceId }))
  else (s, none)

/-- No stop report without a reported start. -/
theorem appStop_needs_start {appId i s} (h : (appId, i) ∉ s.started) :
    (appStop appId i s).2 = none := by
  simp [appStop, h]

/-- The PCF may derive and send updated PCC rules from a report. -/
@[req "REQ-29512-4.2.4.6-011"]
def pcfOnDetection (policy : AppDetectionInfo → List PccRule) (info : AppDetectionInfo) :
    SmPolicyDecision :=
  { pccRules := policy info }

/-- A removed PFD that hides the stop of a reported application still leads to
a stop report when the UPF signals the stop. -/
@[req "REQ-29512-4.2.4.6-012"]
def pfdRemovalStop (stopReceived : Bool) (appId : String) (instanceId : Option String)
    (s : AdcState) : AdcState × Option (String × AppDetectionInfo) :=
  if stopReceived then appStop appId instanceId s else (s, none)

/-- The mute indication of a provisioned rule cannot be updated: the SMF rejects
the change. -/
@[req "REQ-29512-4.2.4.6-013" "REQ-29512-4.2.4.6-014"]
def smfAcceptsMute (provisioned : DetectionRule) (update : DetectionRule) : Bool :=
  provisioned.muted == update.muted

/-! ## Access network information (4.2.4.7 and 4.2.4.9) -/

/-- What the SMF knows about the access network. -/
structure AccessInfo where
  userLocationInfo : Option String := none
  userLocationInfoTime : Option Nat := none
  servingNetwork : Option String := none
  ueTimeZone : Option String := none
  servSatId : Option String := none
  deriving DecidableEq, Repr

/-- What the PCF asked for ("reqData"). -/
structure AccessInfoRequest where
  userLocation : Bool := false
  timeZone : Bool := false
  satellite : Bool := false
  deriving DecidableEq, Repr

/-- The information reported for a request: the location and its time when they
were given, the serving network when the location was asked for but not given,
the time zone, and the satellite identity with "UeSatUeComm". -/
@[req "REQ-29512-4.2.4.9-005" "REQ-29512-4.2.4.9-006" "REQ-29512-4.2.4.9-007"
  "REQ-29512-4.2.4.9-008"]
def answerAccessRequest (f : Features) (q : AccessInfoRequest) (a : AccessInfo) : AccessInfo :=
  { userLocationInfo := if q.userLocation then a.userLocationInfo else none
    userLocationInfoTime :=
      if q.userLocation && a.userLocationInfo.isSome then a.userLocationInfoTime else none
    servingNetwork :=
      if q.userLocation && a.userLocationInfo.isNone then a.servingNetwork else none
    ueTimeZone := if q.timeZone then a.ueTimeZone else none
    servSatId := if f.has "UeSatUeComm" && q.satellite then a.servSatId else none }

/-- A "RuleReport" with access network causes. -/
structure FailedRuleReport where
  pccRuleIds : List String
  ruleStatus : RuleStatus
  failureCode : Option String := none
  ranNasRelCauses : List String := []
  contVers : List Nat := []
  altQosParamId : Option String := none
  deriving DecidableEq, Repr

/-- An Update request reporting rule status. -/
structure RuleUpdate where
  triggers : List String := []
  ruleReports : List FailedRuleReport := []
  access : AccessInfo := {}
  deriving DecidableEq, Repr

/-- A dedicated flow that could not be activated or was terminated: the rules
are removed and reported "INACTIVE" with "RES_ALLO_FAIL" and the causes. -/
@[req "REQ-29512-4.2.4.7-001" "REQ-29512-4.2.4.7-003"]
def flowTerminated (rules affected causes : List String) : List String × RuleUpdate :=
  (rules.filter fun r => !affected.contains r,
   { ruleReports := [{ pccRuleIds := affected, ruleStatus := .inactive,
                       failureCode := some "RES_ALLO_FAIL", ranNasRelCauses := causes }] })

/-- With "RAN-NAS-Cause", the location, its time and the time zone are added. -/
@[req "REQ-29512-4.2.4.7-002"]
def ranNasAccessInfo (f : Features) (a : AccessInfo) : AccessInfo :=
  if f.has "RAN-NAS-Cause" then
    { userLocationInfo := a.userLocationInfo, userLocationInfoTime := a.userLocationInfoTime,
      ueTimeZone := a.ueTimeZone }
  else {}

/-- With "NetLoc", for a rule listed in "refPccRuleIds", the requested access
information is reported when the flow is released by the RAN or by the SMF. -/
@[req "REQ-29512-4.2.4.7-004" "REQ-29512-4.2.4.7-005" "REQ-29512-4.2.4.7-006"
  "REQ-29512-4.2.4.7-007"]
def netLocOnTermination (f : Features) (requestedRules affected : List String)
    (ranReleased smfRemoved : Bool) (q : AccessInfoRequest) (a : AccessInfo) :
    Option AccessInfo :=
  if f.has "NetLoc" && affected.any requestedRules.contains && (ranReleased || smfRemoved) then
    some (answerAccessRequest f q a)
  else none

/-- With "NetLoc" the PCF may ask for access network information. -/
@[req "REQ-29512-4.2.4.9-001"]
def mayAskAccessInfo (f : Features) : Bool := f.has "NetLoc"

/-- With "AN_INFO" set, a received request leads the SMF to check availability
of the information; unavailable information is first requested from the access
network. -/
@[req "REQ-29512-4.2.4.9-002" "REQ-29512-4.2.4.9-003"]
def smfAccessInfoCheck (f : Features) (triggers : List String) (q : AccessInfoRequest)
    (a : AccessInfo) : Bool × Bool :=
  if !triggers.contains "AN_INFO" then (false, false)
  else
    let missing := (q.userLocation && a.userLocationInfo.isNone) ||
      (q.timeZone && a.ueTimeZone.isNone) ||
      (f.has "UeSatUeComm" && q.satellite && a.servSatId.isNone)
    (true, missing)

/-- When the access network information arrives, it is reported with "AN_INFO". -/
@[req "REQ-29512-4.2.4.9-004" "REQ-29512-4.2.4.9-009"]
def accessInfoReport (f : Features) (q : AccessInfoRequest) (a : AccessInfo) : RuleUpdate :=
  { triggers := ["AN_INFO"], access := answerAccessRequest f q a }

/-- Later updates are not reported without a new request of related rules,
except when the flow or the session is released. -/
@[req "REQ-29512-4.2.4.9-010"]
def reportLaterAccessInfo (newRequest released : Bool) : Bool := newRequest || released

/-! ## 3GPP PS Data Off (4.2.4.8) -/

/-- A change of the UE PS Data Off status is reported with "PS_DA_OFF". -/
@[req "REQ-29512-4.2.4.8-001"]
def psDataOffChange (status : Bool) : SmPolicyUpdateContextData :=
  { repPolicyCtrlReqTriggers := ["PS_DA_OFF"], threeGppPsDataOffStatus := some status }

/-- On "PS_DA_OFF" or "AC_TY_CH" the PCF evaluates whether the functionality is
active: status set and 3GPP access in use. -/
@[req "REQ-29512-4.2.4.8-002"]
def psDataOffActive (triggers : List String) (status : Bool) (accesses : List AccessType)
    (current : Bool) : Bool :=
  if triggers.contains "PS_DA_OFF" || triggers.contains "AC_TY_CH" then
    status && accesses.contains .access3gpp
  else current

/-- Active: over 3GPP access only exempt services are forwarded. Inactive: the
services allowed by subscription and operator policy. -/
@[req "REQ-29512-4.2.4.8-003" "REQ-29512-4.2.4.8-004" "REQ-29512-4.2.4.8-005"]
def psDataOffForwarding (active maNon3Gpp : Bool) (exempt allowed : PccRule → Bool)
    (rules : List PccRule) : List PccRule :=
  if !active then rules.filter allowed
  else if maNon3Gpp then
    (rules.filter allowed).map fun r => if exempt r then r else { r with non3GppOnly := true }
  else rules.filter fun r => allowed r && exempt r

theorem psDataOffForwarding_active {exempt allowed rules} :
    ∀ r ∈ psDataOffForwarding true false exempt allowed rules, exempt r = true := by
  intro r hr
  simp [psDataOffForwarding] at hr
  exact hr.2.2

/-! ## Usage monitoring (4.2.4.10) -/

/-- Usage counted for one level, in bytes or seconds. -/
structure Usage where
  time : Option Nat := none
  volume : Option Nat := none
  uplink : Option Nat := none
  downlink : Option Nat := none
  deriving DecidableEq, Repr

/-- An "AccuUsageReport": the usage before the monitoring time and, when the UPF
reports two parts, the usage after it. -/
structure UsageReport where
  umId : String
  usage : Usage
  nextUsage : Option Usage := none
  deriving DecidableEq, Repr

/-- The UPF reports for one instance, one or two parts. -/
@[req "REQ-29512-4.2.4.10.1-004" "REQ-29512-4.2.4.10.1-005"]
def accuUsageReport (umId : String) : List Usage → Option UsageReport
  | [u] => some { umId := umId, usage := u }
  | [u, v] => some { umId := umId, usage := u, nextUsage := some v }
  | _ => none

/-- On a UPF usage report the SMF sends "US_RE" with the accumulated reports. -/
@[req "REQ-29512-4.2.4.10.1-002" "REQ-29512-4.2.4.10.1-003"]
def usageUpdate (reports : List UsageReport) : Option (List String × List UsageReport) :=
  if reports.isEmpty then none else some (["US_RE"], reports)

/-- When one of the time and volume thresholds is reached, both measurements
since the last report are reported. -/
@[req "REQ-29512-4.2.4.10.1-010"]
def reachedUsage (timeThreshold volumeThreshold : Option Nat) (u : Usage) : Option Usage :=
  if timeThreshold.any (fun t => u.time.any (t ≤ ·)) ||
      volumeThreshold.any (fun v => u.volume.any (v ≤ ·)) then some u else none

/-- The thresholds of one usage monitoring instance. -/
structure Thresholds where
  volume : Option Nat := none
  uplink : Option Nat := none
  downlink : Option Nat := none
  time : Option Nat := none
  nextVolume : Option Nat := none
  nextUplink : Option Nat := none
  nextDownlink : Option Nat := none
  nextTime : Option Nat := none
  deriving DecidableEq, Repr

/-- Levels that the PCF keeps monitoring. -/
structure Continue where
  volume : Bool := false
  uplink : Bool := false
  downlink : Bool := false
  time : Bool := false

/-- The answer of the PCF to a usage report: new thresholds for the levels that
continue, none for stopped levels, "next" thresholds only with a monitoring time,
and no instance at all when monitoring of the instance stops. -/
@[req "REQ-29512-4.2.4.10.1-006" "REQ-29512-4.2.4.10.1-007" "REQ-29512-4.2.4.10.1-008"
  "REQ-29512-4.2.4.10.1-009"]
def usageAnswer (stopInstance monitoringTime : Bool) (k : Continue) (new : Thresholds) :
    Option Thresholds :=
  if stopInstance then none
  else
    let keep {α : Type} (b : Bool) (x : Option α) := if b then x else none
    some
      { volume := keep k.volume new.volume, uplink := keep k.uplink new.uplink
        downlink := keep k.downlink new.downlink, time := keep k.time new.time
        nextVolume := keep (monitoringTime && k.volume) new.nextVolume
        nextUplink := keep (monitoringTime && k.uplink) new.nextUplink
        nextDownlink := keep (monitoringTime && k.downlink) new.nextDownlink
        nextTime := keep (monitoringTime && k.time) new.nextTime }

/-- The PCF deducts the reported usage from the allowance; at zero it may apply
other policy decisions. -/
@[req "REQ-29512-4.2.4.10.1-011" "REQ-29512-4.2.4.10.1-012"]
def deductUsage (allowance used : Nat) : Nat × Bool :=
  (allowance - used, decide (allowance ≤ used))

/-- With "UMC" the PCF may provision usage monitoring. -/
@[req "REQ-29512-4.2.4.10.1-001"]
def mayProvisionUsage (f : Features) : Bool := f.has "UMC"

/-- A removal of the last rule of a monitoring key, in a message whose request
did not report that key, makes the SMF send its usage in a new Update request. -/
@[req "REQ-29512-4.2.4.10.2-001"]
def usageAfterRemoval (lastRuleRemoved keyBeingReported : Bool) (report : UsageReport) :
    Option (List String × List UsageReport) :=
  if lastRuleRemoved && !keyBeingReported then usageUpdate [report] else none

/-- Where the usage of the key of an inactive last rule goes: in the same request
when the rule report travels there, otherwise in a new Update request. -/
@[req "REQ-29512-4.2.4.10.2-002"]
def usageWithRuleReport (reportInRequest : Bool) : Bool × Bool :=
  if reportInRequest then (true, false) else (false, true)

end FiveGLean.TS29512
