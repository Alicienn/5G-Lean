/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.Types

/-!
# TS 29.512 clause 4.1: service description, rules and their information
elements
-/

namespace FiveGLean.TS29512.Model

/-! ## Network functions (4.1.3) -/

/-- What a PCF decision is based on. -/
inductive DecisionInput where
  | af
  | udr
  | amf
  | smf
  | other (source : String)
  deriving DecidableEq, Repr

@[req "REQ-29512-4.1.3.1-001" "REQ-29512-4.1.3.1-002" "REQ-29512-4.1.3.1-003"]
def decisionSources (available : List DecisionInput) : List DecisionInput :=
  available.eraseDups

/-- The duties of the SMF as NF service consumer. -/
inductive SmfDuty where
  | sendSessionAttributes
  | requestPccRules
  | bindFlows
  | deriveUpRules
  | deriveQosRules
  | deriveQosProfile
  | deriveAtsssRules
  | transferContainers
  | adaptTscai
  | handleTriggers
  | handleSessionPolicy
  deriving DecidableEq, Repr

@[req "REQ-29512-4.1.3.2-001" "REQ-29512-4.1.3.2-002" "REQ-29512-4.1.3.2-003"
  "REQ-29512-4.1.3.2-004"]
def smfPolicyDuties : List SmfDuty :=
  [.sendSessionAttributes, .requestPccRules, .bindFlows]

@[req "REQ-29512-4.1.3.2-005" "REQ-29512-4.1.3.2-006" "REQ-29512-4.1.3.2-007"
  "REQ-29512-4.1.3.2-008"]
def smfDerivationDuties (atsss : Bool) : List SmfDuty :=
  [.deriveUpRules, .deriveQosRules, .deriveQosProfile] ++
    (if atsss then [.deriveAtsssRules] else [])

@[req "REQ-29512-4.1.3.2-009" "REQ-29512-4.1.3.2-010" "REQ-29512-4.1.3.2-011"
  "REQ-29512-4.1.3.2-012"]
def smfOtherDuties (tsn : Bool) : List SmfDuty :=
  (if tsn then [.transferContainers, .adaptTscai] else []) ++
    [.handleTriggers, .handleSessionPolicy]

/-! ## PCC rules (4.1.4.2) -/

/-- Where a PCC rule is defined: in the PCF (dynamic or predefined), or in the
SMF, possibly grouped into rule bases. -/
inductive RuleOrigin where
  | dynamic
  | predefinedPcf (group : Option String)
  | predefinedSmf (ruleBase : Option String)
  deriving DecidableEq, Repr

/-- The identifiers a PCF activates for a predefined rule: the rule base
identifier in place of the rule identifier. -/
@[req "REQ-29512-4.1.4.2.1-001" "REQ-29512-4.1.4.2.1-002" "REQ-29512-4.1.4.2.1-003"]
def activationId (ruleId : String) : RuleOrigin → String
  | .dynamic => ruleId
  | .predefinedPcf group => group.getD ruleId
  | .predefinedSmf base => base.getD ruleId

/-- Gate status of a rule. -/
inductive Gate where
  | opened
  | closed
  deriving DecidableEq, Repr

@[req "REQ-29512-4.1.4.2.1-006"]
def Gate.passes (g : Gate) : Bool := g == .opened

/-- What the usage of a rule is measured in. -/
inductive MeteringMeasure where
  | volume
  | duration
  | volumeDuration
  | event
  deriving DecidableEq, Repr

/-- Charging and binding elements of a PCC rule. -/
structure PccRuleCharging where
  measurement : Option MeteringMeasure := none
  separateServiceReport : Bool := false
  bindToDefaultFlow : Bool := false
  averagingWindow : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-29512-4.1.4.2.1-004" "REQ-29512-4.1.4.2.1-005" "REQ-29512-4.1.4.2.1-007"
  "REQ-29512-4.1.4.2.1-008"]
def PccRuleCharging.reportsSeparately (c : PccRuleCharging) : Bool :=
  c.measurement.isSome && c.separateServiceReport

/-- Traffic routing elements of a PCC rule. -/
@[req "REQ-29512-4.1.4.2.1-009"]
structure PccRuleRouting where
  preserveUeIp : Bool := false
  correlateDnai : Bool := false
  sourcePsaGuidance : Option String := none
  transportMode : Option String := none
  steeringFunctionality : Option String := none
  directNotification : Bool := false
  deriving DecidableEq, Repr

/-- The functionalities allowing a transport mode. -/
def mpquicFunctionalities : List String := ["MPQUIC-UDP", "MPQUIC-IP", "MPQUIC-E"]

/-- The transport mode only comes with an MPQUIC steering functionality. -/
@[req "REQ-29512-4.1.4.2.1-010" "REQ-29512-4.1.4.2.1-011" "REQ-29512-4.1.4.2.1-012"]
def PccRuleRouting.valid (r : PccRuleRouting) : Bool :=
  r.transportMode.isNone || r.steeringFunctionality.any (mpquicFunctionalities.contains ·)

@[req "REQ-29512-4.1.4.2.1-013" "REQ-29512-4.1.4.2.1-014"]
theorem transportMode_needs_functionality (r : PccRuleRouting) (h : r.valid = true)
    (t : r.transportMode.isSome = true) : r.steeringFunctionality.isSome = true := by
  cases hf : r.steeringFunctionality
  · simp_all [PccRuleRouting.valid]
  · rfl

/-! ## Session rules (4.1.4.3) -/

/-- A session rule: an identifier, the authorized AMBR and default QoS, and
references to usage monitoring and condition data. -/
structure SessionRule where
  sessRuleId : String
  authSessAmbr : Option Ambr := none
  authDefQos : Option DefaultQos := none
  refUmData : Option String := none
  refUmN3gData : Option String := none
  refCondData : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-29512-4.1.4.3.1-001" "REQ-29512-4.1.4.3.1-002" "REQ-29512-4.1.4.3.1-003"
  "REQ-29512-4.1.4.3.1-004"]
def SessionRule.ofId (id : String) : SessionRule := { sessRuleId := id }

@[req "REQ-29512-4.1.4.3.1-005" "REQ-29512-4.1.4.3.1-006" "REQ-29512-4.1.4.3.1-007"
  "REQ-29512-4.1.4.3.1-008"]
def SessionRule.references (r : SessionRule) : List String :=
  r.refUmData.toList ++ r.refUmN3gData.toList ++ r.refCondData.toList

/-! ## Traffic control data (4.1.4.4.2) -/

/-- Flow status, ECN marking, redirection and muting. -/
structure TcGating where
  flowStatus : Option String := none
  l4sInd : Bool := false
  redirectInfo : Option String := none
  muteNotif : Bool := false
  deriving DecidableEq, Repr

/-- Steering policies, metadata and routing requirements. -/
structure TcSteering where
  trafficSteeringPolIdUl : Option String := none
  trafficSteeringPolIdDl : Option String := none
  metadata : Option String := none
  routeToLocs : List String := []
  deriving DecidableEq, Repr

/-- AF driven requirements on the user plane path. -/
structure TcUserPlane where
  upPathChgEvent : Option String := none
  maxAllowedUpLat : Option Nat := none
  easIpReplaceInfos : List String := []
  traffCorreInd : Bool := false
  deriving DecidableEq, Repr

/-- Correlation and continuity across edge relocation. -/
structure TcContinuity where
  correlationInfo : Option String := none
  simConnInd : Bool := false
  /-- Inactivity time of the source path before it is removed, in seconds. -/
  simConnTerm : Option Nat := none
  considerN6Delay : Option Bool := none
  atsssCapa : Option String := none
  deriving DecidableEq, Repr

/-- `simConnTerm` only goes with `simConnInd` (Table 5.6.2.10-1). -/
def TcContinuity.simConnTermOk (c : TcContinuity) : Bool := c.simConnTerm.isNone || c.simConnInd

/-- A steering mode with its indicator or thresholds. -/
structure TcSteerMode where
  mode : String
  indicator : Option String := none
  threshold : Option Nat := none
  deriving DecidableEq, Repr

/-- Access traffic steering of a MA PDU session. -/
structure TcAtsss where
  transMode : Option String := none
  steerModeDl : Option TcSteerMode := none
  steerModeUl : Option TcSteerMode := none
  mulAccCtrl : Option String := none
  deriving DecidableEq, Repr

/-- Markings and signalling towards the access network. -/
structure TcMarking where
  datEndMarkInd : Bool := false
  payloadHeaderHandling : Option String := none
  datBurstSizeInd : Bool := false
  onPathN6SigInfo : Option String := none
  timetoNextBurstInd : Bool := false
  deriving DecidableEq, Repr

/-- "TrafficControlData". -/
structure TrafficControlData where
  tcId : String
  gating : TcGating := {}
  steering : TcSteering := {}
  userPlane : TcUserPlane := {}
  continuity : TcContinuity := {}
  atsss : TcAtsss := {}
  marking : TcMarking := {}
  deriving DecidableEq, Repr

@[req "REQ-29512-4.1.4.4.2-001" "REQ-29512-4.1.4.4.2-002" "REQ-29512-4.1.4.4.2-003"]
def TrafficControlData.ofId (id : String) : TrafficControlData := { tcId := id }

@[req "REQ-29512-4.1.4.4.2-004" "REQ-29512-4.1.4.4.2-005" "REQ-29512-4.1.4.4.2-006"
  "REQ-29512-4.1.4.4.2-007"]
def TrafficControlData.gatingItems (d : TrafficControlData) : TcGating := d.gating

@[req "REQ-29512-4.1.4.4.2-008" "REQ-29512-4.1.4.4.2-009" "REQ-29512-4.1.4.4.2-010"
  "REQ-29512-4.1.4.4.2-011"]
def TrafficControlData.steeringItems (d : TrafficControlData) : TcSteering := d.steering

@[req "REQ-29512-4.1.4.4.2-012" "REQ-29512-4.1.4.4.2-013" "REQ-29512-4.1.4.4.2-014"
  "REQ-29512-4.1.4.4.2-015"]
def TrafficControlData.userPlaneItems (d : TrafficControlData) : TcUserPlane := d.userPlane

@[req "REQ-29512-4.1.4.4.2-016" "REQ-29512-4.1.4.4.2-017" "REQ-29512-4.1.4.4.2-018"
  "REQ-29512-4.1.4.4.2-019"]
def TrafficControlData.continuityItems (d : TrafficControlData) : TcContinuity := d.continuity

/-- A transport mode only comes with an MPQUIC functionality. -/
@[req "REQ-29512-4.1.4.4.2-020"]
def TrafficControlData.transportModeValid (d : TrafficControlData) : Bool :=
  d.atsss.transMode.isNone ||
    d.continuity.atsssCapa.any (["MPQUIC-UDP", "MPQUIC-IP", "MPQUIC-E"].contains ·)

/-- Downlink and uplink steering modes, each with an indicator or thresholds. -/
def TcSteerMode.valid (m : TcSteerMode) : Bool := m.indicator.isNone || m.threshold.isNone

@[req "REQ-29512-4.1.4.4.2-021" "REQ-29512-4.1.4.4.2-022" "REQ-29512-4.1.4.4.2-023"
  "REQ-29512-4.1.4.4.2-024"]
def TrafficControlData.steerModesValid (d : TrafficControlData) : Bool :=
  d.atsss.steerModeDl.all (·.valid) && d.atsss.steerModeUl.all (·.valid)

@[req "REQ-29512-4.1.4.4.2-025" "REQ-29512-4.1.4.4.2-026" "REQ-29512-4.1.4.4.2-027"
  "REQ-29512-4.1.4.4.2-028"]
def TrafficControlData.accessControl (d : TrafficControlData) : Option String × Bool :=
  (d.atsss.mulAccCtrl, d.marking.datEndMarkInd)

@[req "REQ-29512-4.1.4.4.2-029" "REQ-29512-4.1.4.4.2-030" "REQ-29512-4.1.4.4.2-031"
  "REQ-29512-4.1.4.4.2-032"]
def TrafficControlData.markingItems (d : TrafficControlData) : TcMarking := d.marking

/-! ## QoS data (4.1.4.4.3) -/

/-- Identity, class and priority of a QoS data decision. -/
structure QosClass where
  fiveQi : Option Nat := none
  arp : Option Arp := none
  qnc : Bool := false
  maxPacketLossRateUl : Option Nat := none
  maxPacketLossRateDl : Option Nat := none
  priorityLevel : Option Nat := none
  averWindow : Option Nat := none
  maxDataBurstVol : Option Nat := none
  deriving DecidableEq, Repr

/-- Bit rates. -/
@[req "REQ-29512-4.1.4.4.3-012"]
structure QosRates where
  maxbrUl : Option Nat := none
  maxbrDl : Option Nat := none
  gbrUl : Option Nat := none
  gbrDl : Option Nat := none
  deriving DecidableEq, Repr

/-- Binding, sharing and reflective QoS, and packet and PDU Set parameters. -/
structure QosHandling where
  defQosFlowIndication : Bool := false
  sharingKeyUl : Option String := none
  sharingKeyDl : Option String := none
  reflectiveQos : Bool := false
  packetDelayBudget : Option Nat := none
  packetErrorRate : Option String := none
  pduSetQosUl : Option String := none
  pduSetQosDl : Option String := none
  deriving DecidableEq, Repr

/-- "QosData". -/
structure QosDecision where
  qosId : String
  cls : QosClass := {}
  rates : QosRates := {}
  handling : QosHandling := {}
  deriving DecidableEq, Repr

@[req "REQ-29512-4.1.4.4.3-001" "REQ-29512-4.1.4.4.3-002" "REQ-29512-4.1.4.4.3-003"]
def QosDecision.ofId (id : String) : QosDecision := { qosId := id }

@[req "REQ-29512-4.1.4.4.3-004" "REQ-29512-4.1.4.4.3-005" "REQ-29512-4.1.4.4.3-006"
  "REQ-29512-4.1.4.4.3-007"]
def QosDecision.classItems (d : QosDecision) : QosClass := d.cls

@[req "REQ-29512-4.1.4.4.3-008" "REQ-29512-4.1.4.4.3-009" "REQ-29512-4.1.4.4.3-010"
  "REQ-29512-4.1.4.4.3-011"]
def QosDecision.rateItems (d : QosDecision) : QosRates := d.rates

@[req "REQ-29512-4.1.4.4.3-013" "REQ-29512-4.1.4.4.3-014" "REQ-29512-4.1.4.4.3-015"]
def QosDecision.windowItems (d : QosDecision) : Option Nat × Option Nat × Option Nat :=
  (d.cls.priorityLevel, d.cls.averWindow, d.cls.maxDataBurstVol)

@[req "REQ-29512-4.1.4.4.3-016" "REQ-29512-4.1.4.4.3-017" "REQ-29512-4.1.4.4.3-018"
  "REQ-29512-4.1.4.4.3-019"]
def QosDecision.handlingItems (d : QosDecision) : QosHandling := d.handling

@[req "REQ-29512-4.1.4.4.3-020" "REQ-29512-4.1.4.4.3-021" "REQ-29512-4.1.4.4.3-022"
  "REQ-29512-4.1.4.4.3-023"]
def QosDecision.packetItems (d : QosDecision) : Option Nat × Option String :=
  (d.handling.packetDelayBudget, d.handling.packetErrorRate)

/-! ## Charging data (4.1.4.4.4) -/

/-- Optional charging elements. -/
structure ChargingOptions where
  meteringMethod : Option MeteringMeasure := none
  offline : Bool := false
  online : Bool := false
  sdfHandl : Option Bool := none
  reportingLevel : Option String := none
  serviceId : Option Nat := none
  sponsorId : Option String := none
  appSvcProvId : Option String := none
  afChargId : Option String := none
  /-- Replaced by `afChargId` with "AF_Charging_Identifier" (Table 5.6.2.11-1, NOTE 4). -/
  afChargingIdentifier : Option Nat := none
  deriving DecidableEq, Repr

/-- `afChargingIdentifier` is absent once "AF_Charging_Identifier" is supported. -/
@[req "REQ-29512-4.1.4.4.4-012"]
def ChargingOptions.afIdentifierOk (afChargingIdFeature : Bool) (o : ChargingOptions) : Bool :=
  !afChargingIdFeature || o.afChargingIdentifier.isNone

/-- "ChargingData". -/
structure ChargingData where
  chgId : String
  ratingGroup : Nat
  options : ChargingOptions := {}
  deriving DecidableEq, Repr

@[req "REQ-29512-4.1.4.4.4-001" "REQ-29512-4.1.4.4.4-002" "REQ-29512-4.1.4.4.4-003"
  "REQ-29512-4.1.4.4.4-004"]
def ChargingData.ofKey (id : String) (ratingGroup : Nat) : ChargingData :=
  { chgId := id, ratingGroup := ratingGroup }

@[req "REQ-29512-4.1.4.4.4-005" "REQ-29512-4.1.4.4.4-006" "REQ-29512-4.1.4.4.4-007"
  "REQ-29512-4.1.4.4.4-008"]
def ChargingData.handlingItems (d : ChargingData) : Option MeteringMeasure × Option Bool :=
  (d.options.meteringMethod, d.options.sdfHandl)

@[req "REQ-29512-4.1.4.4.4-009" "REQ-29512-4.1.4.4.4-010" "REQ-29512-4.1.4.4.4-011"
  "REQ-29512-4.1.4.4.4-012"]
def ChargingData.identifiers (d : ChargingData) : List String :=
  d.options.sponsorId.toList ++ d.options.appSvcProvId.toList ++
    d.options.afChargId.toList

/-! ## Usage monitoring data (4.1.4.4.5) -/

/-- The volume and time thresholds, now and after the monitoring time. -/
structure UmThresholds where
  volume : Option Nat := none
  volumeUl : Option Nat := none
  volumeDl : Option Nat := none
  time : Option Nat := none
  deriving DecidableEq, Repr

/-- "UsageMonitoringData". -/
structure UsageData where
  umId : String
  thresholds : UmThresholds := {}
  monitoringTime : Option Nat := none
  next : UmThresholds := {}
  inactivityTime : Option Nat := none
  exUsagePccRuleIds : List String := []
  deriving DecidableEq, Repr

@[req "REQ-29512-4.1.4.4.5-001" "REQ-29512-4.1.4.4.5-002" "REQ-29512-4.1.4.4.5-003"]
def UsageData.ofId (id : String) : UsageData := { umId := id }

@[req "REQ-29512-4.1.4.4.5-004" "REQ-29512-4.1.4.4.5-005" "REQ-29512-4.1.4.4.5-006"
  "REQ-29512-4.1.4.4.5-007"]
def UsageData.current (d : UsageData) : UmThresholds := d.thresholds

@[req "REQ-29512-4.1.4.4.5-008" "REQ-29512-4.1.4.4.5-009" "REQ-29512-4.1.4.4.5-010"
  "REQ-29512-4.1.4.4.5-011"]
def UsageData.afterTime (d : UsageData) : Option Nat × UmThresholds := (d.monitoringTime, d.next)

@[req "REQ-29512-4.1.4.4.5-012" "REQ-29512-4.1.4.4.5-013" "REQ-29512-4.1.4.4.5-014"]
def UsageData.idleAndExclusions (d : UsageData) : Option Nat × List String :=
  (d.inactivityTime, d.exUsagePccRuleIds)

/-! ## QoS monitoring data (4.1.4.4.6) -/

/-- "QosMonitoringData". -/
structure QosMonData where
  qmId : String
  /-- The monitored parameter; may be omitted when it is packet delay. -/
  qosMonParamType : Option String := none
  reqQosMonParams : List String
  repFreqs : List String
  repThresholds : List (String × Nat) := []
  waitTime : Option Nat := none
  repPeriod : Option Nat := none
  notifyUri : Option String := none
  directNotifInd : Bool := false
  dataCollAppId : Option String := none
  deriving DecidableEq, Repr

/-- With "EnQoSMon", a parameter other than packet delay is named in `qosMonParamType`. -/
@[req "REQ-29512-5.6.2.40-001"]
def QosMonData.paramTypeOk (enQosMon : Bool) (monitored : String) (d : QosMonData) : Bool :=
  !enQosMon || monitored == "PACKET_DELAY" || d.qosMonParamType == some monitored

@[req "REQ-29512-4.1.4.4.6-001" "REQ-29512-4.1.4.4.6-002" "REQ-29512-4.1.4.4.6-003"
  "REQ-29512-4.1.4.4.6-004"]
def QosMonData.mandatory (id : String) (params freqs : List String) : QosMonData :=
  { qmId := id, reqQosMonParams := params, repFreqs := freqs }

@[req "REQ-29512-4.1.4.4.6-005" "REQ-29512-4.1.4.4.6-006" "REQ-29512-4.1.4.4.6-007"
  "REQ-29512-4.1.4.4.6-008"]
def QosMonData.reporting (d : QosMonData) : List (String × Nat) × Option Nat × Option Nat :=
  (d.repThresholds, d.waitTime, d.repPeriod)

@[req "REQ-29512-4.1.4.4.6-009" "REQ-29512-4.1.4.4.6-010" "REQ-29512-4.1.4.4.6-011"]
def QosMonData.target (d : QosMonData) : Option String × Bool × Option String :=
  (d.notifyUri, d.directNotifInd, d.dataCollAppId)

/-! ## Triggers, requested data and condition data (4.1.5 to 4.1.8) -/

/-- A trigger is preconfigured (always reported) or provisioned by the PCF. -/
@[req "REQ-29512-4.1.5-001"]
def armedTriggers (preconfigured provisioned : List String) : List String :=
  (preconfigured ++ provisioned).eraseDups

/-- The report carries the met triggers with the changed attributes. -/
@[req "REQ-29512-4.1.5-002"]
def triggerReport (armed : List String) (met : List (String × Option String)) :
    List (String × Option String) :=
  met.filter fun m => armed.contains m.1

/-- The data types asked for in "lastReqRuleData", with the missing triggers. -/
@[req "REQ-29512-4.1.6-001"]
def ruleDataRequest (set : List String) (types : List (String × String)) :
    List String × List String :=
  (types.map (·.1), ((types.map (·.2)).filter fun t => !set.contains t).eraseDups)

@[req "REQ-29512-4.1.6-002"]
def answerRuleData (info : String → Option String) (asked : List String) :
    List (String × String) :=
  asked.filterMap fun r => (info r).map (r, ·)

/-- Accumulated usage reports of the asked decisions; the request lapses with the
report. -/
@[req "REQ-29512-4.1.7-001" "REQ-29512-4.1.7-002"]
def answerUsage (usage : String → Nat) (asked : List String) :
    List (String × Nat) × List String :=
  (asked.map fun i => (i, usage i), [])

theorem answerUsage_lapses (u a) : (answerUsage u a).2 = [] := rfl

/-- "ConditionData". -/
structure Condition where
  condId : String
  activationTime : Option Nat := none
  deactivationTime : Option Nat := none
  accessType : Option AccessType := none
  ratType : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-29512-4.1.8-001" "REQ-29512-4.1.8-002" "REQ-29512-4.1.8-003" "REQ-29512-4.1.8-004"]
def Condition.ofId (id : String) : Condition := { condId := id }

@[req "REQ-29512-4.1.8-005" "REQ-29512-4.1.8-006" "REQ-29512-4.1.8-007"]
def Condition.restrictions (c : Condition) :
    Option Nat × Option AccessType × Option String :=
  (c.deactivationTime, c.accessType, c.ratType)

end FiveGLean.TS29512.Model
