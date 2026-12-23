/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.UpdateIp

/-!
# TS 29.512 clauses 4.2.4.18 to 4.2.4.26: trace, IMS flow, QoS notification,
session rule errors, termination, TSC, QoS monitoring, ATSSS, decision errors
-/

namespace FiveGLean.TS29512

/-! ## Trace control and IMS signalling (4.2.4.18, 4.2.4.19) -/

/-- State of a trace session. -/
inductive TraceRequest where
  | activate (parameters : String) | update (parameters : String) | deactivate
  deriving DecidableEq, Repr

/-- The SMF may give trace parameters to activate, and later update or
deactivate, a trace session with the Update operation. -/
@[req "REQ-29512-4.2.4.18-001" "REQ-29512-4.2.4.18-002"]
def applyTrace (_current : Option String) : TraceRequest → Option String
  | .activate p | .update p => some p
  | .deactivate => none

/-- A UE request for a flow dedicated to IMS signalling accepted by the PCF is
answered with "IMS_SIG", and the rules then use the IMS signalling 5QI. -/
@[req "REQ-29512-4.2.4.19-001" "REQ-29512-4.2.4.19-002"]
def imsFlowAnswer (requested accepted : Bool) (imsFiveQi : Nat) (rules : List PccRule) :
    SmPolicyDecision :=
  if requested && accepted then
    { qosFlowUsage := some .imsSig
      pccRules := rules.map fun r => { r with fiveQi := some imsFiveQi } }
  else { pccRules := rules }

/-! ## QoS notification control (4.2.4.20) -/

/-- Whether the GBR targets are guaranteed. -/
inductive QosNotifType where
  | notGuaranteed | guaranteedAgain
  deriving DecidableEq, Repr

/-- What the NG-RAN tells the SMF. -/
structure QncIndication where
  notifType : QosNotifType
  refPccRuleIds : List String
  /-- Matching alternative profile that the NG-RAN can guarantee. -/
  altProfile : Option String := none
  /-- The lowest priority alternative profile cannot be fulfilled either. -/
  noneFulfilled : Bool := false
  altSupported : Bool := true
  /-- Whether the PCF provisioned "refAltQosParams" for the rules. -/
  altProvisioned : Bool := false
  contVers : List Nat := []
  deriving DecidableEq, Repr

/-- A "QosNotificationControlInfo" instance. -/
structure QosNotificationControlInfo where
  notifType : QosNotifType
  refPccRuleIds : List String
  altQosParamId : Option String := none
  contVer : Option Nat := none
  extContVers : List Nat := []
  altQosNotSuppInd : Bool := false
  deriving DecidableEq, Repr

/-- The report: notification type and affected rules; the alternative profile
with "AuthorizationWithRequiredQoS", omitted when even the lowest priority one
cannot be met; content versions according to "RuleVersioning_Ext"; and the
indication that the NG-RAN does not support alternative profiles. -/
@[req "REQ-29512-4.2.4.20-003" "REQ-29512-4.2.4.20-004" "REQ-29512-4.2.4.20-005"
  "REQ-29512-4.2.4.20-007"]
def qncInfo (f : Features) (i : QncIndication) : QosNotificationControlInfo :=
  { notifType := i.notifType
    refPccRuleIds := i.refPccRuleIds
    altQosParamId :=
      if f.has "AuthorizationWithRequiredQoS" && i.notifType == .notGuaranteed &&
          !i.noneFulfilled then i.altProfile else none
    contVer := if f.has "RuleVersioning_Ext" then none else i.contVers.head?
    extContVers := if f.has "RuleVersioning_Ext" then i.contVers else []
    altQosNotSuppInd :=
      f.has "AuthorizationWithRequiredQoS" && f.has "AltQoSProfilesSupportReport" &&
        i.altProvisioned && i.notifType == .notGuaranteed && i.altProfile.isNone &&
        !i.noneFulfilled && !i.altSupported }

/-- With "RuleVersioning_Ext" the versions go in "extContVers"; otherwise a single
one in "contVer" may combine several rule versions. -/
@[req "REQ-29512-4.2.4.20-008" "REQ-29512-4.2.4.20-009" "REQ-29512-4.2.4.20-010"
  "REQ-29512-4.2.4.20-011"]
theorem qncInfo_versions (f : Features) (i : QncIndication) :
    (qncInfo f i).contVer.toList.length ≤ 1 ∧
    (f.has "RuleVersioning_Ext" = true → (qncInfo f i).extContVers = i.contVers) ∧
    (i.altSupported = true → (qncInfo f i).altQosNotSuppInd = false) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · cases h : (qncInfo f i).contVer <;> simp
  · simp [qncInfo, h]
  · simp [qncInfo, h]

/-- The SMF reports with "QOS_NOTIF" that the targets can no longer, or can
again, be guaranteed. -/
@[req "REQ-29512-4.2.4.20-001" "REQ-29512-4.2.4.20-002"]
def qncUpdate (f : Features) (inds : List QncIndication) :
    Option (List String × List QosNotificationControlInfo) :=
  if inds.isEmpty then none else some (["QOS_NOTIF"], inds.map (qncInfo f))

/-- With "DisableUENotification" the fulfilled profile is also sent to the UE
unless the rule disables it. -/
@[req "REQ-29512-4.2.4.20-006"]
def notifyUeOfProfile (f : Features) (disUeNotif : Bool) : Bool :=
  f.has "DisableUENotification" && !disUeNotif

/-- The PCF acknowledges the report with 200 and then notifies the AF. -/
@[req "REQ-29512-4.2.4.20-012"]
def pcfOnQnc (rules : List String) : Nat × List (String × String) :=
  (200, rules.map fun r => ("notify AF", r))

/-! ## Session rule errors (4.2.4.21) -/

/-- Outcome for a session rule whose installation or enforcement failed. -/
inductive SessRuleOutcome where
  | report (status : RuleStatus) | terminateSession | noReport
  deriving DecidableEq, Repr

/-- A failed installation or enforcement: with "ImmediateTermination" the SMF
may terminate the session at once; otherwise the rule is reported "INACTIVE", a
failed modification keeps the old rule unless affected, and removal never fails. -/
@[req "REQ-29512-4.2.4.21-003" "REQ-29512-4.2.4.21-004" "REQ-29512-4.2.4.21-006"
  "REQ-29512-4.2.4.21-010"]
def sessRuleOutcome (f : Features) (p : RuleProblem) (keepSession : Bool) : SessRuleOutcome :=
  match p with
  | .removal => .noReport
  | .modificationFailed affects => .report (if affects then .inactive else .active)
  | .installationFailed => .report .inactive
  | .noLongerEnforceable =>
    if f.has "ImmediateTermination" && !keepSession then .terminateSession
    else .report .inactive

/-- With "SessionRuleErrorHandling" the report names the failed rules, the
failure code and the status. -/
@[req "REQ-29512-4.2.4.21-001" "REQ-29512-4.2.4.21-002" "REQ-29512-4.2.4.21-007"]
def sessRuleReport (f : Features) (ids : List String) (code : String) (o : SessRuleOutcome) :
    Option RuleReport :=
  match o with
  | .report st =>
    if f.has "SessionRuleErrorHandling" then
      some { ruleIds := ids, ruleStatus := st, failureCode := code }
    else none
  | _ => none

/-- Pending removals are conducted when possible. -/
@[req "REQ-29512-4.2.4.21-005"]
def retainedSessRemovals (ueReachable : Bool) (pending : List String) : List String :=
  retainedRemovals ueReachable pending

/-- With "ImmediateTermination", operator policy decides whether the session is
kept; a termination deletes the SM Policy Association. -/
@[req "REQ-29512-4.2.4.21-008" "REQ-29512-4.2.4.21-009"]
def smfTerminationDecision (o : SessRuleOutcome) : List String :=
  match o with
  | .terminateSession => ["Npcf_SMPolicyControl_Delete"]
  | _ => []

/-- The PCF chooses its action from "sessRuleFailureCode". -/
@[req "REQ-29512-4.2.4.21-011"]
def pcfSessRuleAction (policy : String → PcfRuleAction) (r : RuleReport) : PcfRuleAction :=
  policy r.failureCode

/-! ## Termination requested in the response (4.2.4.22) -/

/-- With "RespBasedSessionRel" the PCF may put "relCause" in the response; the
SMF then deletes the association and terminates the session. -/
@[req "REQ-29512-4.2.4.22-001" "REQ-29512-4.2.4.22-002"]
def pcfRelCause (f : Features) (wanted : Bool) (cause : String) : Option String :=
  if f.has "RespBasedSessionRel" && wanted then some cause else none

@[req "REQ-29512-4.2.4.22-003"]
def smfOnRelCause (status : Nat) (relCause : Option String) : List String :=
  if status == 200 && relCause.isSome then
    ["Npcf_SMPolicyControl_Delete", "release PDU session"]
  else []

/-! ## TSC management information (4.2.4.23) -/

/-- Information on a new TSC user plane node port. -/
structure TscNodeInfo where
  dsttPortNum : Option Nat := none
  bridgeId : Option Nat := none
  dsttAddr : Option String := none
  dsttResidTime : Option Nat := none
  mtuIpv4 : Option Nat := none
  mtuIpv6 : Option Nat := none
  deriving DecidableEq, Repr

/-- What the SMF sends; the containers are forwarded unchanged. -/
structure TscReport where
  repPolicyCtrlReqTriggers : List String := ["TSN_BRIDGE_INFO"]
  tsnBridgeInfo : TscNodeInfo := {}
  tsnBridgeManCont : Option String := none
  tsnPortManContDstt : Option String := none
  tsnPortManContNwtts : List String := []
  deriving DecidableEq, Repr

/-- With a TSC feature and "TSN_BRIDGE_INFO" provisioned: the node information
(address and residence time only with DS-TT, MTU sizes only for deterministic
networking with "MTU_Size") and the management information containers. -/
@[req "REQ-29512-4.2.4.23-001" "REQ-29512-4.2.4.23-002" "REQ-29512-4.2.4.23-003"]
def tscReport (f : Features) (provisioned : List String) (dsTt detNet : Bool)
    (node : TscNodeInfo) (umic dsttPmic : Option String) (nwttPmics : List String) :
    Option TscReport :=
  if (f.has "TimeSensitiveNetworking" || f.has "TimeSensitiveCommunication") &&
      provisioned.contains "TSN_BRIDGE_INFO" then
    let mtu := detNet && f.has "MTU_Size"
    some
      { tsnBridgeInfo :=
          { node with
            dsttAddr := if dsTt then node.dsttAddr else none
            dsttResidTime := if dsTt then node.dsttResidTime else none
            mtuIpv4 := if mtu then node.mtuIpv4 else none
            mtuIpv6 := if mtu then node.mtuIpv6 else none }
        tsnBridgeManCont := umic, tsnPortManContDstt := dsttPmic,
        tsnPortManContNwtts := nwttPmics }
  else none

/-! ## QoS monitoring reports (4.2.4.24) -/

/-- Measurements received from the UPF for one or more service data flows. -/
structure QosMeasurement where
  refPccRuleIds : List String
  ulDelays : List Nat := []
  dlDelays : List Nat := []
  rtDelays : List Nat := []
  ulDataRate : Option Nat := none
  dlDataRate : Option Nat := none
  ulCongInfo : Option Nat := none
  dlCongInfo : Option Nat := none
  /-- Packet delay measurement failure. -/
  pdmf : Bool := false
  deriving DecidableEq, Repr

/-- The reports of one Update request. -/
structure QosMonReports where
  repPolicyCtrlReqTriggers : List String
  qosMonReports : List QosMeasurement := []
  qosMonDatRateReps : List QosMeasurement := []
  qosMonCongReps : List QosMeasurement := []
  deriving DecidableEq, Repr

def QosMeasurement.hasDelay (m : QosMeasurement) : Bool :=
  !m.ulDelays.isEmpty || !m.dlDelays.isEmpty || !m.rtDelays.isEmpty

/-- Delay reports: uplink, downlink and round trip delays of the affected rules. -/
@[req "REQ-29512-4.2.4.24-013" "REQ-29512-4.2.4.24-014" "REQ-29512-4.2.4.24-015"
  "REQ-29512-4.2.4.24-016"]
def delayReports (f : Features) (l : List QosMeasurement) : List QosMeasurement :=
  let failure := fun (m : QosMeasurement) => f.has "PacketDelayFailureReport" && m.pdmf
  (l.filter fun m => m.hasDelay || failure m).map fun m =>
    { refPccRuleIds := m.refPccRuleIds, ulDelays := m.ulDelays, dlDelays := m.dlDelays,
      rtDelays := m.rtDelays, pdmf := failure m }

/-- Every report carries measured delays, or the failure indicator. -/
@[req "REQ-29512-4.2.4.24-017" "REQ-29512-4.2.4.24-018"]
theorem delayReports_content (f : Features) (l : List QosMeasurement) :
    ∀ m ∈ delayReports f l, (m.hasDelay || m.pdmf) = true := by
  intro m hm
  simp only [delayReports, List.mem_map, List.mem_filter] at hm
  obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hm
  simpa [QosMeasurement.hasDelay] using hx

/-- Data rate and congestion reports, with "EnQoSMon". -/
@[req "REQ-29512-4.2.4.24-019" "REQ-29512-4.2.4.24-020" "REQ-29512-4.2.4.24-021"
  "REQ-29512-4.2.4.24-022"]
def rateReports (f : Features) (l : List QosMeasurement) : List QosMeasurement :=
  if f.has "EnQoSMon" then
    (l.filter fun m => m.ulDataRate.isSome || m.dlDataRate.isSome).map fun m =>
      { refPccRuleIds := m.refPccRuleIds, ulDataRate := m.ulDataRate,
        dlDataRate := m.dlDataRate }
  else []

@[req "REQ-29512-4.2.4.24-023" "REQ-29512-4.2.4.24-024"]
def congestionReports (f : Features) (l : List QosMeasurement) : List QosMeasurement :=
  if f.has "EnQoSMon" then
    (l.filter fun m => m.ulCongInfo.isSome || m.dlCongInfo.isSome).map fun m =>
      { refPccRuleIds := m.refPccRuleIds, ulCongInfo := m.ulCongInfo,
        dlCongInfo := m.dlCongInfo }
  else []

/-- The items that lead to a report: delays, and with "EnQoSMon" congestion and
data rate. -/
@[req "REQ-29512-4.2.4.24-002" "REQ-29512-4.2.4.24-003" "REQ-29512-4.2.4.24-004"
  "REQ-29512-4.2.4.24-005"]
def reportableDelay (m : QosMeasurement) : Bool := m.hasDelay

@[req "REQ-29512-4.2.4.24-006" "REQ-29512-4.2.4.24-007" "REQ-29512-4.2.4.24-008"]
def reportableCongestion (f : Features) (m : QosMeasurement) : Bool :=
  f.has "EnQoSMon" && (m.ulCongInfo.isSome || m.dlCongInfo.isSome)

@[req "REQ-29512-4.2.4.24-009" "REQ-29512-4.2.4.24-010" "REQ-29512-4.2.4.24-011"]
def reportableRate (f : Features) (m : QosMeasurement) : Bool :=
  f.has "EnQoSMon" && (m.ulDataRate.isSome || m.dlDataRate.isSome)

/-- With the "QOS_MONITORING" trigger provisioned, the SMF informs the PCF. -/
@[req "REQ-29512-4.2.4.24-001" "REQ-29512-4.2.4.24-012"]
def qosMonUpdate (f : Features) (provisioned : List String) (l : List QosMeasurement) :
    Option QosMonReports :=
  if provisioned.contains "QOS_MONITORING" && !l.isEmpty then
    some { repPolicyCtrlReqTriggers := ["QOS_MONITORING"], qosMonReports := delayReports f l,
           qosMonDatRateReps := rateReports f l, qosMonCongReps := congestionReports f l }
  else none

/-- A change of the monitoring capability, reported with "QoSMonCapRepo". -/
@[req "REQ-29512-4.2.4.24-025" "REQ-29512-4.2.4.24-026"]
def capabilityReport (f : Features) (provisioned : List String) (supported : Bool)
    (capType : String) : Option (List String × Bool × String) :=
  if f.has "QoSMonCapRepo" && provisioned.contains "QOS_MON_CAP_REPO" then
    some (["QOS_MON_CAP_REPO"], supported, capType)
  else none

/-- The PCF may forward reports to the AF. -/
@[req "REQ-29512-4.2.4.24-027"]
def forwardToAf (subscribed : Bool) (reports : QosMonReports) : Option QosMonReports :=
  if subscribed then some reports else none

/-! ## Access changes of a MA PDU session (4.2.4.25) -/

/-- Adding or releasing an access is reported with "AC_TY_CH" and the access and
RAT type in "addAccessInfo" or "relAccessInfo". -/
structure AccessChange where
  repPolicyCtrlReqTriggers : List String := ["AC_TY_CH"]
  addAccessInfo : Option (AccessType × Option String) := none
  relAccessInfo : Option (AccessType × Option String) := none
  deriving DecidableEq, Repr

@[req "REQ-29512-4.2.4.25-001" "REQ-29512-4.2.4.25-002"]
def accessChange (f : Features) (provisioned : List String) (added : Bool)
    (access : AccessType) (rat : Option String) : Option AccessChange :=
  if f.has "ATSSS" && provisioned.contains "AC_TY_CH" then
    some (if added then { addAccessInfo := some (access, rat) }
          else { relAccessInfo := some (access, rat) })
  else none

/-- The PCF may then provide ATSSS rules. -/
@[req "REQ-29512-4.2.4.25-003"]
def rulesOnAccessChange (provide : Bool) (rules : List PccRule) : SmPolicyDecision :=
  { pccRules := if provide then rules else [] }

/-! ## Policy decision errors (4.2.4.26) -/

/-- What the SMF reports about decisions it could not store or enforce. -/
structure DecisionReport where
  policyDecFailureReports : List String
  invalidPolicyDecs : List String := []
  deriving DecidableEq, Repr

/-- Without the extended feature: the failed types. -/
@[req "REQ-29512-4.2.4.26.1-001"]
def decisionReportBase (f : Features) (failed : List String) : Option DecisionReport :=
  if f.has "PolicyDecisionErrorHandling" && !f.has "ExtPolicyDecisionErrorHandling" &&
      !failed.isEmpty then some { policyDecFailureReports := failed }
  else none

/-- With the extended feature, when the session can be kept. -/
@[req "REQ-29512-4.2.4.26.2-001"]
def decisionReportExt (f : Features) (sessionKept : Bool) (failed details : List String) :
    Option DecisionReport :=
  if f.has "ExtPolicyDecisionErrorHandling" && sessionKept && !failed.isEmpty then
    some { policyDecFailureReports := failed, invalidPolicyDecs := details }
  else none

/-- A removal of a policy decision never fails. -/
@[req "REQ-29512-4.2.4.26.1-002"]
def failedDecisions (removal : String → Bool) (failed : List String) : List String :=
  failed.filter fun d => !removal d

/-- Without the extended feature, the PCF considers the failed decisions that no
rule or session refers to as removed from the SMF. -/
@[req "REQ-29512-4.2.4.26.1-001"]
def pcfViewAfterReportBase (new : List (String × Nat)) (failed : List String)
    (unreferred : String → Bool) : List (String × Nat) :=
  new.filter fun d => !(failed.contains d.1 && unreferred d.1)

/-- With it, the failed unreferred decisions are removed too; for the others the
new ones are not installed and the modified ones stay unmodified. -/
@[req "REQ-29512-4.2.4.26.2-002" "REQ-29512-4.2.4.26.2-003" "REQ-29512-4.2.4.26.2-004"]
def pcfViewAfterReport (previous new : List (String × Nat)) (failed : List String)
    (unreferred : String → Bool) : List (String × Nat) :=
  new.filterMap fun d =>
    if failed.contains d.1 then
      if unreferred d.1 then none else previous.find? (·.1 == d.1)
    else some d

end FiveGLean.TS29512
