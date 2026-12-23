/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.CreatePolicy

/-!
# TS 29.512 clause 4.2.2: feature dependent policies of the Create operation
-/

namespace FiveGLean.TS29512

/-! ## Maximum data burst volume (4.2.2.1) -/

/-- Value signalled for a maximum data burst volume in bytes: the pair
("maxDataBurstVol", "extMaxDataBurstVol"). -/
@[req "REQ-29512-4.2.2.1-001" "REQ-29512-4.2.2.1-002" "REQ-29512-4.2.2.1-003"]
def signalledBurstVolume (pcfEmdbv smfEmdbv : Bool) (v : Nat) : Option Nat × Option Nat :=
  if v ≤ 4095 then (some v, none)
  else if pcfEmdbv && smfEmdbv then (none, some v)
  else (some 4095, none)

theorem signalledBurstVolume_short (p s : Bool) (v : Nat) :
    ∀ x, (signalledBurstVolume p s v).1 = some x → x ≤ 4095 := by
  intro x h
  unfold signalledBurstVolume at h
  split at h
  · simp at h; omega
  · split at h <;> simp at h; omega

/-! ## Application detection, usage monitoring, reports (4.2.2.7, 4.2.2.10 to 4.2.2.13) -/

/-- ADC rules are provisioned with the "ADC" feature when the subscription asks for them. -/
@[req "REQ-29512-4.2.2.7-001"]
def addAdcRules (f : Features) (subscriptionRequiresAdc : Bool) (adc : List PccRule)
    (d : SmPolicyDecision) : SmPolicyDecision :=
  if f.has "ADC" && subscriptionRequiresAdc then { d with pccRules := d.pccRules ++ adc }
  else d

/-- The SMF instructs the UPF to detect the application traffic of an ADC rule. -/
@[req "REQ-29512-4.2.2.7-002"]
def smfDetectionInstructions (adc : List PccRule) : List (String × List String) :=
  adc.map fun r => (r.pccRuleId, r.flows)

/-- Features that allow the PCF to provision usage monitoring, resource
allocation notification and presence reporting area information. -/
@[req "REQ-29512-4.2.2.10-001" "REQ-29512-4.2.2.13-001"]
def mayProvision (f : Features) (information : String) : Bool :=
  match information with
  | "usageMonitoring" => f.has "UMC"
  | "presenceReportingArea" => f.has "PRA" || f.has "ePRA"
  | _ => false

/-- The PCF asks for a confirmation of resource allocation through the
"SUCC_RES_ALLO" trigger of clause 4.2.6.5.5. -/
@[req "REQ-29512-4.2.2.12-001"]
def requestResourceNotification (wanted : Bool) (d : SmPolicyDecision) : SmPolicyDecision :=
  if wanted then
    { d with policyCtrlReqTriggers := d.policyCtrlReqTriggers ++ ["SUCC_RES_ALLO"] }
  else d

/-- The access network charging identifier sent by the SMF. `pcfString` is
what the SMF knows about the PCF support of "AccNetChargId_String", and a value
outside the Uint32 range can only be sent as a string. -/
@[req "REQ-29512-4.2.2.11-001" "REQ-29512-4.2.2.11-002" "REQ-29512-4.2.2.11-004"
  "REQ-29512-4.2.2.11-005"]
def smfAccNetChId (smfString : Bool) (pcfString : Option Bool) (value : Nat) :
    Option AccNetChId :=
  if value < 2 ^ 32 then
    some { accNetChaIdValue := some value, sessionChScope := true }
  else if smfString && pcfString == some true then
    some { accNetChargId := some (toString value) }
  else none

/-- The charging entity address accompanies the charging identifier. -/
@[req "REQ-29512-4.2.2.11-003"]
def addAccessCharging (id : Option AccNetChId) (entity : Option String)
    (c : SmPolicyContextData) : SmPolicyContextData :=
  { c with accNetChId := id, chargEntityAddr := entity }

/-! ## 3GPP PS Data Off (4.2.2.8) -/

/-- The SMF reports an active 3GPP PS Data Off status. -/
@[req "REQ-29512-4.2.2.8-001"]
def addPsDataOff (f : Features) (active : Bool) (c : SmPolicyContextData) :
    SmPolicyContextData :=
  { c with threeGppPsDataOffStatus := f.has "3GPP-PS-Data-Off" && active }

/-- Whether PS Data Off applies to this request: status active over 3GPP access. -/
def psDataOffApplies (c : SmPolicyContextData) : Bool :=
  c.threeGppPsDataOffStatus &&
  (c.accessType == some .access3gpp || c.addAccessInfo.map (·.1) == some .access3gpp)

/-- PCC rules when PS Data Off applies. A single access PDU session keeps the
rules of exempt services only. For a MA PDU session the PCF may instead keep the
others, steered to non-3GPP access, when `steerOthers` (non-3GPP access is
available and the PCF chooses so). -/
@[req "REQ-29512-4.2.2.8-002" "REQ-29512-4.2.2.8-003" "REQ-29512-4.2.2.8-006"
  "REQ-29512-4.2.2.8-007"]
def psDataOffRules (atsss steerOthers : Bool) (exempt : String → Bool)
    (c : SmPolicyContextData) (rules : List PccRule) : List PccRule :=
  if !psDataOffApplies c then rules
  else if atsss && c.maPduInd.isSome && steerOthers then
    rules.map fun r => if exempt r.service then r else { r with non3GppOnly := true }
  else rules.filter fun r => exempt r.service

/-- On a single access session, only exempt services remain. -/
theorem psDataOffRules_exempt {atsss steer exempt c rules} (ha : psDataOffApplies c = true)
    (hm : c.maPduInd = none) :
    ∀ r ∈ psDataOffRules atsss steer exempt c rules, exempt r.service = true := by
  intro r hr
  simp [psDataOffRules, ha, hm] at hr
  exact hr.2

/-- The "maPduInd" case applies the steering configuration only with "ATSSS". -/
@[req "REQ-29512-4.2.2.8-005"]
def psDataOffSteers (f : Features) (c : SmPolicyContextData) : Bool :=
  f.has "ATSSS" && c.maPduInd.isSome && psDataOffApplies c

/-- With a possible non-3GPP access, the PCF subscribes to "AC_TY_CH". -/
@[req "REQ-29512-4.2.2.8-004"]
def addAccessTypeTrigger (non3GppAllowed : Bool) (d : SmPolicyDecision) : SmPolicyDecision :=
  if non3GppAllowed then
    { d with policyCtrlReqTriggers := d.policyCtrlReqTriggers ++ ["AC_TY_CH"] }
  else d

/-! ## IMS emergency sessions (4.2.2.9) -/

/-- The request of the SMF for an IMS emergency session. `supiValue` is the SUPI
or an implementation specific value, and `authenticated` whether it is usable. -/
@[req "REQ-29512-4.2.2.9-001" "REQ-29512-4.2.2.9-002" "REQ-29512-4.2.2.9-003"
  "REQ-29512-4.2.2.9-004"]
def emergencyContext (base : SmPolicyContextData) (emergencyDnn : String)
    (supiValue : Option String) (authenticated : Bool) (pei : String) :
    SmPolicyContextData :=
  if supiValue.isSome && authenticated then
    { base with dnn := some emergencyDnn, supi := supiValue }
  else
    { base with dnn := some emergencyDnn, supi := supiValue, pei := some pei,
                invalidSupi := true }

@[req "REQ-29512-4.2.2.9-005"]
def addGpsi (gpsi : Option String) (c : SmPolicyContextData) : SmPolicyContextData :=
  { c with gpsi := gpsi }

/-- A session is an emergency session when its DNN is one of the emergency DNs. -/
@[req "REQ-29512-4.2.2.9-006"]
def isEmergency (emergencyDns : List String) (c : SmPolicyContextData) : Bool :=
  c.dnn.any emergencyDns.contains

/-- Local operator policy for emergency sessions. -/
structure EmergencyPolicy where
  emergencyDns : List String
  /-- PCC rules giving access to emergency services only. -/
  rules : List PccRule
  authDefQos : Option DefaultQos := none
  arp : Arp
  sessAmbr : Option Ambr := none

/-- Decision for an emergency session: the restricted rules, and a default QoS
and Session-AMBR when configured. -/
@[req "REQ-29512-4.2.2.9-007" "REQ-29512-4.2.2.9-008" "REQ-29512-4.2.2.9-011"]
def emergencyDecision (p : EmergencyPolicy) : SmPolicyDecision :=
  { pccRules := p.rules, authDefQos := p.authDefQos, sessAmbr := p.sessAmbr }

/-- The ARP of the default QoS flow comes from local policy: priority level
always, pre-emption values for 3GPP access. -/
@[req "REQ-29512-4.2.2.9-009" "REQ-29512-4.2.2.9-010"]
def emergencyArp (p : EmergencyPolicy) (access : Option AccessType) (a : Arp) : Arp :=
  if access == some .access3gpp then p.arp
  else { a with priorityLevel := p.arp.priorityLevel }

/-- A failed provisioning of PCC rules is handled by the PCC rule error handling. -/
@[req "REQ-29512-4.2.2.9-012" "REQ-29512-4.2.2.21-012"]
def smfFailedRules (provisioned installed : List PccRule) : List String :=
  (provisioned.filter fun r => !installed.contains r).map (·.pccRuleId)

/-! ## IP index, QoS flow for IMS signalling, DNN selection (4.2.2.14, .15, .18) -/

/-- IP index information may be given when an IP session has no address yet. -/
@[req "REQ-29512-4.2.2.14-001"]
def addIpIndex (v4 v6 : Option Nat) (c : SmPolicyContextData) (d : SmPolicyDecision) :
    SmPolicyDecision :=
  let t := c.pduSessionType
  { d with
    ipv4Index := if (t == some .ipv4 || t == some .ipv4v6) && c.ipv4Address.isNone
      then v4 else d.ipv4Index
    ipv6Index := if (t == some .ipv6 || t == some .ipv4v6) && c.ipv6AddressPrefix.isNone
      then v6 else d.ipv6Index }

/-- The SMF may use the index to choose the address allocation method. -/
@[req "REQ-29512-4.2.2.14-002"]
def smfAllocationMethod (methods : List (Nat × String)) (index : Option Nat) : Option String :=
  index.bind fun i => (methods.find? fun m => m.1 == i).map (·.2)

/-- The PCF answers a requested QoS flow usage with the authorized usage. -/
@[req "REQ-29512-4.2.2.15-001" "REQ-29512-4.2.2.15-002"]
def addQosFlowUsage (acceptIms : Bool) (c : SmPolicyContextData) (d : SmPolicyDecision) :
    SmPolicyDecision :=
  { d with qosFlowUsage :=
      c.qosFlowUsage.map fun u => if u == .imsSig && acceptIms then .imsSig else .general }

/-- 5QI constraints of the default QoS flow depending on the authorized usage:
dedicated to IMS signalling with its 5QI, or with another 5QI. -/
@[req "REQ-29512-4.2.2.15-003" "REQ-29512-4.2.2.15-004"]
def imsRulesAllowed (imsFiveQi : Nat) (requested authorized : Option QosFlowUsage)
    (defQos : Option DefaultQos) (rules : List PccRule) : Bool :=
  if authorized == some .imsSig then
    defQos.all (·.fiveQi == imsFiveQi) && rules.all fun r => r.fiveQi == none || r.fiveQi == some imsFiveQi
  else if requested == some .imsSig then
    rules.all fun r => r.fiveQi != some imsFiveQi
  else true

/-- With "DNNSelectionMode", when "dnnSelMode" says that the DNN is not
explicitly subscribed the PCF may use the rules of its local configuration;
otherwise it proceeds as usual. -/
@[req "REQ-29512-4.2.2.18-002"]
def rulesForDnn (f : Features) (useLocalConfig : Bool)
    (normal fromConfig : List PccRule) (c : SmPolicyContextData) : List PccRule :=
  if f.has "DNNSelectionMode" && useLocalConfig &&
      c.dnnSelMode.any (· != "VERIFIED") then fromConfig
  else normal

/-! ## TSC, redundancy and onboarding (4.2.2.19 to 4.2.2.21) -/

/-- The "TSN_BRIDGE_INFO" trigger asks for new TSC user plane node information. -/
@[req "REQ-29512-4.2.2.19-001"]
def addTsnTrigger (wanted : Bool) (d : SmPolicyDecision) : SmPolicyDecision :=
  if wanted then
    { d with policyCtrlReqTriggers := d.policyCtrlReqTriggers ++ ["TSN_BRIDGE_INFO"] }
  else d

/-- With the dual connectivity redundancy feature, the PCF decides at
establishment whether the session is redundant and says so when it is. -/
@[req "REQ-29512-4.2.2.20-001" "REQ-29512-4.2.2.20-002"]
def addRedundancy (f : Features) (redundantByPolicy : Bool) (d : SmPolicyDecision) :
    SmPolicyDecision :=
  if f.has "Dual-Connectivity-redundant-UP-paths" && redundantByPolicy then
    { d with redSessIndication := some true }
  else d

/-- On reception of the redundancy indication the SMF sets up redundant user
plane paths towards the access network and the UPF. -/
@[req "REQ-29512-4.2.2.20-002"]
def smfRedundantPaths (d : SmPolicyDecision) : List EnforcementTarget :=
  if d.redSessIndication == some true then [.accessNetwork, .upf] else []

/-- The redundancy indication never changes after establishment. -/
@[req "REQ-29512-4.2.2.20-003"]
def keepRedundancy (initial update : SmPolicyDecision) : SmPolicyDecision :=
  { update with redSessIndication := initial.redSessIndication }

/-- The SMF reports the onboarding indication and the Provisioning Servers. -/
@[req "REQ-29512-4.2.2.21-002" "REQ-29512-4.2.2.21-008"]
def addOnboarding (f : Features) (onboardingSnpnProvisioning : Bool)
    (servers : List PvsInfo) (c : SmPolicyContextData) : SmPolicyContextData :=
  if f.has "PvsSupport" && onboardingSnpnProvisioning then
    { c with onboardInd := true, pvsInfo := servers }
  else c

/-- Onboarding Configuration Data stored in the PCF for a DNN and S-NSSAI. -/
structure OnboardingConfig where
  pvsAddresses : List String
  dnsAddresses : List String := []
  fiveQi : Nat
  precedence : Nat

/-- Flow filters of the Provisioning Servers: from the request when present,
otherwise from the configuration, plus the configured DNS servers. -/
@[req "REQ-29512-4.2.2.21-005" "REQ-29512-4.2.2.21-006" "REQ-29512-4.2.2.21-007"]
def onboardingFlows (cfg : OnboardingConfig) (pvs : List PvsInfo) : List String :=
  (if pvs.isEmpty then cfg.pvsAddresses else pvs.flatMap fun p => p.addresses ++ p.fqdns)
    ++ cfg.dnsAddresses

/-- The decision for onboarding restricts the session to those flows, without
checking subscription data with the UDR. -/
@[req "REQ-29512-4.2.2.21-001" "REQ-29512-4.2.2.21-003" "REQ-29512-4.2.2.21-004"
  "REQ-29512-4.2.2.21-009"]
def onboardingDecision (cfg : OnboardingConfig) (c : SmPolicyContextData) : SmPolicyDecision :=
  { pccRules :=
      [{ pccRuleId := "onboarding", service := "onboarding",
         flows := onboardingFlows cfg c.pvsInfo, fiveQi := some cfg.fiveQi,
         precedence := cfg.precedence }] }

/-- The derived rules are installed in the response and take precedence over the
rules stored in the SMF: a stored rule applies only when no provisioned one does. -/
@[req "REQ-29512-4.2.2.21-010" "REQ-29512-4.2.2.21-011"]
def smfSelectRule (provisioned stored : List PccRule) (applies : PccRule → Bool) :
    Option PccRule :=
  (provisioned.find? applies).or (stored.find? applies)

/-! ## Network slice and group policies (4.2.2.22 to 4.2.2.24) -/

/-- Data rate control applied at Create time to slices and groups that are
subject to it, with the cap of clauses 4.2.6.8 and 4.2.6.9. -/
@[req "REQ-29512-4.2.2.22-001" "REQ-29512-4.2.2.22-002" "REQ-29512-4.2.2.23-001"]
def rateControlCap (sliceCaps : String → Option Ambr) (groupCaps : String → Option Ambr)
    (c : SmPolicyContextData) : List Ambr :=
  (c.sliceInfo.bind sliceCaps).toList ++ c.interGrpIds.filterMap groupCaps

/-- Slice usage control information (the inactivity timer) is provisioned for a
controlled slice when "NetSliceUsageCtrl" is supported. -/
@[req "REQ-29512-4.2.2.24-001" "REQ-29512-4.2.2.24-002"]
def addSliceUsageControl (f : Features) (timer : String → Option Nat)
    (c : SmPolicyContextData) (d : SmPolicyDecision) : SmPolicyDecision :=
  if f.has "NetSliceUsageCtrl" then { d with sliceUsgCtrlInfo := c.sliceInfo.bind timer }
  else d

/-! ## Offloading policies and multiplexed media (4.2.2.25 to 4.2.2.27) -/

/-- VPLMN specific offloading policy for HR-SBO, with the "PLMN_CH" trigger. -/
@[req "REQ-29512-4.2.2.25-001" "REQ-29512-4.2.2.25-002" "REQ-29512-4.2.2.25-003"
  "REQ-29512-4.2.2.2-029"]
def addVplmnOffload (f : Features) (infos : List String) (dlAmbr : Option Nat)
    (c : SmPolicyContextData) (d : SmPolicyDecision) : SmPolicyDecision :=
  if f.has "HR-SBO" && c.hrsboInd then
    { d with vplmnOffloadInfos := infos, vplmnDlAmbr := dlAmbr,
             policyCtrlReqTriggers := d.policyCtrlReqTriggers ++ ["PLMN_CH"] }
  else d

/-- Local Offloading Management Policy. Each entry is an offload identifier and
its policy, which is omitted when the I-SMF is preconfigured with it. -/
@[req "REQ-29512-4.2.2.26-001" "REQ-29512-4.2.2.26-002" "REQ-29512-4.2.2.26-003"
  "REQ-29512-4.2.2.2-030"]
def addLocalOffload (f : Features) (roaming preconfiguredIsmf : Bool)
    (infos : List (String × String)) (c : SmPolicyContextData) (d : SmPolicyDecision) :
    SmPolicyDecision :=
  if f.has "LocalOffloading" && !roaming && c.locOffloadInd then
    { d with locOffloadInfos :=
        infos.map fun i => (i.1, if preconfiguredIsmf then none else some i.2) }
  else d

/-- Multiplexed media identification applies when the request indicates support. -/
@[req "REQ-29512-4.2.2.27-001"]
def appliesMpxMedia (f : Features) (c : SmPolicyContextData) : Bool :=
  f.has "MpxMedia" && c.mpxMediaInd

/-- A received "traceReq" activates trace, and listed NWDAF instances may be selected. -/
@[req "REQ-29512-4.2.2.2-027" "REQ-29512-4.2.2.2-028"]
def pcfSideActions (c : SmPolicyContextData) : Option String × List String :=
  (c.traceReq, c.nwdafDatas.map (·.1))

end FiveGLean.TS29512
