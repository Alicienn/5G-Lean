/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.UpdateFeatures

/-!
# TS 29.512 clauses 4.2.3.25 and 4.2.3.29: QoS monitoring and N6 traffic parameters
-/

namespace FiveGLean.TS29512

/-- QoS monitoring parameters. -/
inductive QosMonParam where
  | downlink | uplink | roundTrip
  | downlinkCongestion | uplinkCongestion
  | downlinkDataRate | uplinkDataRate
  | downlinkAvailableBitrate | uplinkAvailableBitrate
  deriving DecidableEq, Repr

/-- The feature needed for a parameter. -/
def QosMonParam.supportedBy (f : Features) : QosMonParam → Bool
  | .downlink | .uplink | .roundTrip => f.has "QosMonitoring"
  | .downlinkCongestion | .uplinkCongestion | .downlinkDataRate | .uplinkDataRate =>
    f.has "EnQoSMon"
  | .downlinkAvailableBitrate | .uplinkAvailableBitrate => f.has "EnQoSMon_v2"

def QosMonParam.isDataRate (p : QosMonParam) : Bool :=
  p == .downlinkDataRate || p == .uplinkDataRate

/-- A "QosMonitoringData" instance. -/
structure QosMonData where
  qmId : String
  reqQosMonParams : List QosMonParam := []
  repFreqs : List String := []
  /-- Reporting thresholds per parameter, for event triggered reporting. -/
  repThresholds : List (QosMonParam × Nat) := []
  waitTime : Option Nat := none
  repPeriod : Option Nat := none
  notifyUri : Option String := none
  notifyCorreId : Option String := none
  directNotifInd : Bool := false
  avrgWndw : Option Nat := none
  dataCollAppId : Option String := none
  deriving DecidableEq, Repr

/-- The request for monitoring, from the AF or from local configuration. -/
structure QosMonRequest where
  params : List QosMonParam
  repFreqs : List String
  /-- Notification target of the AF or local NEF. -/
  afTarget : Option (String × String) := none
  directFromAf : Bool := false
  thresholds : List (QosMonParam × Nat) := []
  waitTime : Option Nat := none
  repPeriod : Option Nat := none
  avrgWndw : Option Nat := none

/-- What the PCF decides. -/
structure QosMonDecision where
  data : List QosMonData := []
  triggers : List String := []
  deriving DecidableEq, Repr

/-- The PCF may generate monitoring data for packet delay from the AF request or
local configuration, or for dynamic satellite backhaul. -/
@[req "REQ-29512-4.2.3.25.1-001"]
def mayMonitor (f : Features) (afRequest localConfig satellite : Bool) : Bool :=
  f.has "QosMonitoring" && (afRequest || localConfig ||
    (f.has "EnSatBackhaulCatChg" && satellite))

/-- With the AF notification target, the PCF chooses whether the SMF reports to
the AF bypassing it (`toAfDirectly`), and with "ExposureToEAS" whether the UPF
also notifies the AF directly (`upfDirect`), independently of the former. -/
@[req "REQ-29512-4.2.3.25.1-002" "REQ-29512-4.2.3.25.1-003" "REQ-29512-4.2.3.25.1-010"]
def monTarget (f : Features) (toAfDirectly upfDirect : Bool) (r : QosMonRequest)
    (d : QosMonData) : QosMonData :=
  let direct := upfDirect && r.directFromAf && (f.has "ExposureToEAS" || f.has "EnQoSMon")
  if toAfDirectly || direct then
    { d with
      notifyUri := r.afTarget.map (·.1)
      notifyCorreId := r.afTarget.map (·.2)
      directNotifInd := direct }
  else d

/-- One instance: the supported requested parameters, the reporting frequencies,
thresholds for event triggered reporting, the waiting time, the period (periodic
reporting or "PacketDelayFailureReport"), and with "EnQoSMon" the averaging
window for data rate. -/
@[req "REQ-29512-4.2.3.25.1-007" "REQ-29512-4.2.3.25.1-008" "REQ-29512-4.2.3.25.1-009"
  "REQ-29512-4.2.3.25.1-011"]
def monData (f : Features) (id : String) (r : QosMonRequest) : QosMonData :=
  let params := r.params.filter (·.supportedBy f)
  let event := r.repFreqs.contains "EVENT_TRIGGERED"
  { qmId := id
    reqQosMonParams := params
    repFreqs := r.repFreqs
    repThresholds := if event then r.thresholds.filter fun t => params.contains t.1 else []
    waitTime := if event then r.waitTime else none
    repPeriod :=
      if r.repFreqs.contains "PERIODIC" || f.has "PacketDelayFailureReport" then r.repPeriod
      else none
    avrgWndw :=
      if f.has "EnQoSMon" && params.any QosMonParam.isDataRate then r.avrgWndw else none }

/-- The data collection application identifier of "UPEAS". -/
@[req "REQ-29512-4.2.3.25.1-004"]
def monAppId (f : Features) (appId : Option String) (d : QosMonData) : QosMonData :=
  { d with dataCollAppId := if f.has "UPEAS" then appId else none }

/-- The decision: the instances, and the "QOS_MONITORING" trigger when the
report is to be sent by the SMF to the PCF. -/
@[req "REQ-29512-4.2.3.25.1-005"]
def monDecision (data : List QosMonData) (reportToPcf : Bool) (provisioned : List String) :
    QosMonDecision :=
  { data := data
    triggers :=
      if reportToPcf && !provisioned.contains "QOS_MONITORING" then ["QOS_MONITORING"]
      else [] }

/-- The NEF/AF monitoring support on Nsmf_EventExposure may be passed in
"nscSuppFeats". -/
@[req "REQ-29512-4.2.3.25.1-006"]
def monNscFeatures (f : Features) (afFeatures : Features) : Features :=
  if f.has "NscSupportedFeatures" then
    afFeatures.filter fun x => x == "QoSMonitoring" || x == "EnQoSMon"
  else []

/-- The rule refers to its monitoring data ("refQosMon"), sent with it if not yet. -/
@[req "REQ-29512-4.2.3.25.1-012"]
def monReference (data : QosMonData) (provisioned : List String) :
    String × Option QosMonData :=
  (data.qmId, if provisioned.contains data.qmId then none else some data)

/-- On a rule with monitoring the SMF requests it from the PSA UPF (N4) and the
NG-RAN (N2), asks the UPF to duplicate notifications for a direct notification
with the trigger, and associates the rule with the event subscription of the
application identifier. -/
@[req "REQ-29512-4.2.3.25.1-013" "REQ-29512-4.2.3.25.1-014" "REQ-29512-4.2.3.25.1-015"]
def smfMonitoring (f : Features) (triggers : List String) (d : QosMonData) : List String :=
  ["N4: QoS monitoring request to PSA UPF", "N2: QoS monitoring request to NG-RAN"] ++
  (if (f.has "ExposureToEAS" || f.has "EnQoSMon") && triggers.contains "QOS_MONITORING" &&
      d.directNotifInd then ["N4: duplicated notification"] else []) ++
  (if f.has "UPEAS" && d.dataCollAppId.isSome then ["associate event exposure subscription"]
   else [])

/-- Disabling all monitoring sets "refQosMon" of the rule to null. -/
@[req "REQ-29512-4.2.3.25.1-016"]
def monDisable (all : Bool) (refQosMon : Option String) : Option String :=
  if all then none else refQosMon

/-- Data instances that no rule refers to any more may be removed. -/
@[req "REQ-29512-4.2.3.25.1-017"]
def monPrune (referenced : List String) (data : List QosMonData) : List QosMonData :=
  data.filter fun d => referenced.contains d.qmId

/-- Switching reports to the PCF replaces the instance with one without
notification target and adds the trigger; switching to bypass the PCF sets the
target and removes the trigger. -/
@[req "REQ-29512-4.2.3.25.1-020" "REQ-29512-4.2.3.25.1-021"]
def monSwitch (toPcf : Bool) (target : String × String) (d : QosMonData)
    (triggers : List String) : QosMonData × List String :=
  if toPcf then
    ({ d with notifyUri := none, notifyCorreId := none },
     if triggers.contains "QOS_MONITORING" then triggers else triggers ++ ["QOS_MONITORING"])
  else
    ({ d with notifyUri := some target.1, notifyCorreId := some target.2 },
     triggers.filter (· != "QOS_MONITORING"))

/-- When the AF disables direct notification by the UPF, the PCF determines who
reports to the AF, and the SMF disables the notification in the UPF. -/
@[req "REQ-29512-4.2.3.25.1-018" "REQ-29512-4.2.3.25.1-019"]
def monDisableDirect (viaPcf : Bool) (target : String × String) (d : QosMonData)
    (triggers : List String) : (QosMonData × List String) × String :=
  (monSwitch viaPcf target { d with directNotifInd := false } triggers,
   "N4: disable direct notification")

/-- With "QoSMonCapRepo" the PCF may ask whether monitoring can still be performed. -/
@[req "REQ-29512-4.2.3.25.1-022"]
def monCapabilityTrigger (f : Features) (wanted : Bool) : List String :=
  if f.has "QoSMonCapRepo" && wanted then ["QOS_MON_CAP_REPO"] else []

/-- With dynamic satellite backhaul the PCF may measure packet delay, when
"QosMonitoring" and "EnSatBackhaulCatChg" are supported and it subscribed to
"SAT_CATEGORY_CHG". -/
@[req "REQ-29512-4.2.3.25.2-001" "REQ-29512-4.2.3.25.2-002"]
def satelliteMonitoring (f : Features) (dynamicBackhaul : Bool) (triggers : List String) :
    Bool :=
  f.has "QosMonitoring" && f.has "EnSatBackhaulCatChg" && dynamicBackhaul &&
    triggers.contains "SAT_CATEGORY_CHG"

/-- The satellite measurement is provisioned as monitoring data, referenced by
the affected rules, with the trigger if missing. -/
@[req "REQ-29512-4.2.3.25.2-003"]
def satelliteDecision (affected : List String) (d : QosMonData) (provisioned : List String) :
    QosMonDecision × List (String × String) :=
  (monDecision [d] true provisioned, affected.map fun r => (r, d.qmId))

/-! ## Periodicity and N6 traffic parameters (4.2.3.29) -/

/-- The "traffParaData" content. -/
structure TrafficParaData where
  periodUl : Option Nat := none
  periodDl : Option Nat := none
  reqTrafficParas : List String := []
  repFreqs : List String := []
  repPeriod : Option Nat := none
  dlN6JitterThr : Option Nat := none
  deriving DecidableEq, Repr

/-- With "PowerSaving" the PCF forwards the periodicity of the AF, and may by
local policy ask for measurements: the N6 jitter, the periodicity when the AF
gave none, and the notification methods with period or jitter threshold. -/
@[req "REQ-29512-4.2.3.29-001" "REQ-29512-4.2.3.29-002" "REQ-29512-4.2.3.29-003"
  "REQ-29512-4.2.3.29-004"]
def trafficData (f : Features) (periodUl periodDl : Option Nat) (measure : Bool)
    (repFreqs : List String) (repPeriod jitterThr : Option Nat) : Option TrafficParaData :=
  if !f.has "PowerSaving" then none
  else
    let paras := "N6_JITTER" ::
      (if periodUl.isNone && periodDl.isNone then ["UL_PERIODICITY", "DL_PERIODICITY"] else [])
    some
      { periodUl := periodUl, periodDl := periodDl
        reqTrafficParas := if measure then paras else []
        repFreqs := if measure then repFreqs else []
        repPeriod := if measure && repFreqs.contains "PERIODIC" then repPeriod else none
        dlN6JitterThr :=
          if measure && repFreqs.contains "EVENT_TRIGGERED" then jitterThr else none }

/-- The SMF requests the measurements from the UPF with the downlink periodicity. -/
@[req "REQ-29512-4.2.3.29-005"]
def smfTrafficMeasurement (d : TrafficParaData) : Option (List String × Option Nat) :=
  if d.reqTrafficParas.isEmpty then none else some (d.reqTrafficParas, d.periodDl)

end FiveGLean.TS29512
