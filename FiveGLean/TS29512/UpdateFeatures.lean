/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.CreatePolicy
import FiveGLean.TS29512.CreateFeatures
import FiveGLean.TS29512.UpdateNotify

/-!
# TS 29.512 clause 4.2.3: policies the PCF provisions during the session
-/

namespace FiveGLean.TS29512

/-- A change that the PCF may push at any time with the procedure of 4.2.3.2. -/
structure PolicyUpdate where
  sessAmbr : Option Ambr := none
  authDefQos : Option DefaultQos := none
  revalidationTime : Option Nat := none
  addTriggers : List String := []
  removeTriggers : List String := []
  deriving DecidableEq, Repr

/-! ## Temporal invalidity and collisions (4.2.3.2) -/

/-- A time interval during which an AF request is not valid. -/
structure TimeInterval where
  start : Nat
  stop : Nat

def TimeInterval.contains (i : TimeInterval) (t : Nat) : Bool := i.start ≤ t && t < i.stop

/-- The PCF evaluates the temporal invalidity conditions of an AF request: the
rules apply outside the invalid intervals and are removed inside them. -/
@[req "REQ-29512-4.2.3.2-006"]
def temporalRules (invalid : List TimeInterval) (now : Nat) (rules : List PccRule) :
    List (RuleChange PccRule) :=
  if invalid.any (·.contains now) then rules.map fun r => .remove r.pccRuleId
  else rules.map fun r => .provision r

/-! ## Revalidation time (4.2.3.4) -/

/-- The revalidation timer of the SMF. -/
structure RevalidationTimer where
  revalidationTime : Option Nat := none
  running : Bool := false
  deriving DecidableEq, Repr

/-- The PCF provides or updates the time with the "RE_TIMEOUT" trigger, and
disables revalidation by removing the trigger. -/
@[req "REQ-29512-4.2.3.4-001" "REQ-29512-4.2.3.4-002" "REQ-29512-4.2.3.4-003"]
def revalidationUpdate (current : Option Nat) (enable : Bool) (newTime : Option Nat) :
    PolicyUpdate :=
  if enable then
    { revalidationTime := newTime.or current, addTriggers := ["RE_TIMEOUT"] }
  else { removeTriggers := ["RE_TIMEOUT"] }

/-- The SMF stores a received time and starts the timer, and stops it when the
trigger is removed. -/
@[req "REQ-29512-4.2.3.4-004" "REQ-29512-4.2.3.4-006"]
def smfRevalidation (t : RevalidationTimer) (u : PolicyUpdate) : RevalidationTimer :=
  if u.removeTriggers.contains "RE_TIMEOUT" then { t with running := false }
  else match u.revalidationTime with
    | some x => { revalidationTime := some x, running := true }
    | none => t

/-- The PCC rule request is sent before the revalidation time, as long as the
timer runs and that time lies ahead. -/
@[req "REQ-29512-4.2.3.4-005"]
def revalidationDue (now margin : Nat) (t : RevalidationTimer) : Bool :=
  t.running && t.revalidationTime.any fun x => decide (now < x ∧ x ≤ now + margin + 1)

theorem revalidationDue_before {now margin t} (h : revalidationDue now margin t = true) :
    ∃ x, t.revalidationTime = some x ∧ now < x := by
  obtain ⟨time, running⟩ := t
  cases time <;> simp_all [revalidationDue]

/-! ## Session-AMBR and default QoS (4.2.3.5, 4.2.3.6) -/

/-- The PCF may modify the authorized Session-AMBR at any time, within the VPLMN
limit with "VPLMN-QoS-Control". -/
@[req "REQ-29512-4.2.3.5-001" "REQ-29512-4.2.3.5-002" "REQ-29512-4.2.3.5-003"]
def ambrUpdate (f : Features) (vplmn : Option Ambr) (wanted : Ambr) : PolicyUpdate :=
  let a := if f.has "VPLMN-QoS-Control" then
    (vplmn.map wanted.cap).getD wanted else wanted
  { sessAmbr := some a }

theorem ambrUpdate_le {f v wanted a} (hf : f.has "VPLMN-QoS-Control" = true)
    (h : (ambrUpdate f (some v) wanted).sessAmbr = some a) : a.le v := by
  simp [ambrUpdate, hf] at h
  subst h
  exact ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩

/-- The SMF enforces the new Session-AMBR towards access network, UE and UPF. -/
@[req "REQ-29512-4.2.3.5-004"]
def smfAmbrUpdate (u : PolicyUpdate) : List (EnforcementTarget × Ambr) :=
  smfEnforceAmbr { sessAmbr := u.sessAmbr }

/-- The PCF may modify the authorized default QoS, keeping it supported by the
VPLMN, with its 5QI priority level only when that feature is supported. -/
@[req "REQ-29512-4.2.3.6-001" "REQ-29512-4.2.3.6-002" "REQ-29512-4.2.3.6-003"]
def defQosUpdate (p : SessionPolicy) (f : Features) (vplmn : Option DefaultQos)
    (wanted : DefaultQos) : PolicyUpdate :=
  { authDefQos := some (authorizeDefQos p f
      (if f.has "VPLMN-QoS-Control" then vplmn else none) wanted) }

/-- The SMF enforces the new default QoS, which may change the subscribed one. -/
@[req "REQ-29512-4.2.3.6-004" "REQ-29512-4.2.3.6-005"]
def smfDefQosUpdate (subscribed : Option DefaultQos) (u : PolicyUpdate) :
    Option DefaultQos × List (EnforcementTarget × DefaultQos) :=
  smfEnforceDefQos subscribed { authDefQos := u.authDefQos }

/-! ## Application detection (4.2.3.7) -/

/-- An ADC rule with its mute indication for start and stop notifications. -/
structure AdcRule where
  rule : PccRule
  muted : Bool
  deriving DecidableEq, Repr

/-- ADC rules may be pushed when the feature is supported, the subscription
enables detection and the PCF determines that it is required. -/
@[req "REQ-29512-4.2.3.7-001"]
def pcfAdcProvision (f : Features) (enabled required : Bool) (rules : List AdcRule) :
    List AdcRule :=
  if f.has "ADC" && enabled && required then rules else []

/-- The mute indication of an installed ADC rule cannot change: the SMF rejects
a modification that changes it. -/
@[req "REQ-29512-4.2.3.7-002" "REQ-29512-4.2.3.7-003"]
def smfModifyAdc (installed : List AdcRule) (r : AdcRule) : Option (List AdcRule) :=
  match installed.find? (·.rule.pccRuleId == r.rule.pccRuleId) with
  | some old =>
    if old.muted == r.muted then
      some (r :: installed.filter (·.rule.pccRuleId != r.rule.pccRuleId))
    else none
  | none => some (r :: installed)

theorem smfModifyAdc_keeps_mute {installed r old}
    (hf : installed.find? (·.rule.pccRuleId == r.rule.pccRuleId) = some old)
    (h : old.muted ≠ r.muted) : smfModifyAdc installed r = none := by
  simp [smfModifyAdc, hf, h]

/-- The SMF instructs the UPF to detect the traffic of the received ADC rules. -/
@[req "REQ-29512-4.2.3.7-004"]
def smfAdcInstructions (rules : List AdcRule) : List (String × List String) :=
  smfDetectionInstructions (rules.map (·.rule))

/-! ## 3GPP PS Data Off (4.2.3.8) -/

/-- Outcome of AF service information while PS Data Off is active. -/
inductive AfOutcome where
  | updateRules (rules : List PccRule)
  | rejectAf
  deriving DecidableEq, Repr

/-- Service information while PS Data Off is active: an exempt service that the
subscription and policies permit gets its rules; for a MA PDU session another
service gets rules restricted to non-3GPP access, when that access is available
and the policies allow it; otherwise the AF request is rejected. -/
@[req "REQ-29512-4.2.3.8-001" "REQ-29512-4.2.3.8-002" "REQ-29512-4.2.3.8-003"
  "REQ-29512-4.2.3.8-004"]
def psDataOffService (exempt permitted : String → Bool)
    (maSession non3GppAvailable allowNon3Gpp : Bool) (service : String)
    (rules : List PccRule) : AfOutcome :=
  if exempt service && permitted service then .updateRules rules
  else if maSession && !exempt service && non3GppAvailable && allowNon3Gpp then
    .updateRules (rules.map fun r => { r with non3GppOnly := true })
  else .rejectAf

/-- When PS Data Off becomes inactive the rules follow subscription and operator
policy again, whether or not the service is exempt. -/
@[req "REQ-29512-4.2.3.8-005"]
def psDataOffEnded (allowed : PccRule → Bool) (candidates : List PccRule) : List PccRule :=
  (candidates.filter allowed).map fun r => { r with non3GppOnly := false }

/-! ## IMS emergency sessions (4.2.3.9) -/

/-- ARP of the QoS decision of an emergency service rule, from operator policy. -/
@[req "REQ-29512-4.2.3.9.1-001"]
def emergencyServiceArp (p : EmergencyPolicy) : Arp := p.arp

/-- Rules derived from emergency service information are provisioned at once,
each with its authorized QoS. -/
@[req "REQ-29512-4.2.3.9.1-002"]
def emergencyProvision (p : EmergencyPolicy) (derived : List PccRule) :
    List (RuleChange PccRule) × Arp :=
  (derived.map fun r => .provision r, emergencyServiceArp p)

/-- A UE initiated resource reservation ("RES_MO_RE") for an emergency service
is rejected with 403 "ERROR_TRAFFIC_MAPPING_INFO_REJECTED". -/
@[req "REQ-29512-4.2.3.9.1-004"]
def rejectUeReservation (emergency : Bool) (repTriggers : List String) :
    Option (Nat × String) :=
  if emergency && repTriggers.contains "RES_MO_RE" then
    some (403, "ERROR_TRAFFIC_MAPPING_INFO_REJECTED")
  else none

/-- State of the SMF for an emergency PDU session. -/
structure EmergencySmf where
  /-- Installed rules with the 5QI of the QoS flow they are bound to. -/
  rules : List PccRule := []
  inactivityTimer : Bool := false
  deriving DecidableEq, Repr

/-- QoS flow procedure that the SMF starts. -/
inductive FlowProcedure where
  | establish | modify | terminate
  deriving DecidableEq, Repr

/-- Installing emergency rules that need a dedicated flow establishes it and
cancels a running inactivity timer; a failure goes to rule error handling. -/
@[req "REQ-29512-4.2.3.9.1-003" "REQ-29512-4.2.3.9.1-005" "REQ-29512-4.2.3.9.1-006"]
def smfInstallEmergency (s : EmergencySmf) (r : PccRule) (dedicated installed : Bool) :
    EmergencySmf × Option FlowProcedure × List String :=
  if installed then
    ({ rules := upsertPcc s.rules r,
       inactivityTimer := s.inactivityTimer && !dedicated },
     if dedicated then some .establish else none, [])
  else (s, none, [r.pccRuleId])

/-- The QoS flow procedure for removed rules: termination of a flow that loses
all its rules, modification otherwise. -/
@[req "REQ-29512-4.2.3.9.2-001" "REQ-29512-4.2.3.9.2-002" "REQ-29512-4.2.3.9.2-003"]
def removalProcedure (flowRules removed : List String) : Option FlowProcedure :=
  if !flowRules.any removed.contains then none
  else if flowRules.all removed.contains then some .terminate else some .modify

/-- The inactivity timer starts when no rule remains with a 5QI other than those
of the default flow and of IMS signalling. -/
@[req "REQ-29512-4.2.3.9.2-004"]
def smfRemoveEmergency (s : EmergencySmf) (defaultFiveQi imsFiveQi : Nat)
    (removed : List String) : EmergencySmf :=
  let rest := s.rules.filter fun r => !removed.contains r.pccRuleId
  let other := fun (r : PccRule) =>
    r.fiveQi.any fun q => q != defaultFiveQi && q != imsFiveQi
  { rules := rest
    inactivityTimer := s.inactivityTimer ||
      (s.rules.any (fun r => removed.contains r.pccRuleId && other r) && !rest.any other) }

/-- Expiry of the inactivity timer terminates the PDU session. -/
@[req "REQ-29512-4.2.3.9.2-005"]
def smfInactivityExpiry (s : EmergencySmf) : Bool := s.inactivityTimer

/-! ## Requests for reports and information (4.2.3.10 to 4.2.3.15, 4.2.3.19) -/

/-- Information the PCF may ask for, with the feature it requires. -/
inductive InfoRequest where
  | accessNetworkInfo | usageMonitoring | ruleRemovalResult | accessChargingId
  | resourceAllocation | presenceReportingArea
  deriving DecidableEq, Repr

/-- Whether the negotiated features allow each request. -/
@[req "REQ-29512-4.2.3.10-001" "REQ-29512-4.2.3.11-001" "REQ-29512-4.2.3.13-001"
  "REQ-29512-4.2.3.19-001"]
def mayRequest (f : Features) : InfoRequest → Bool
  | .accessNetworkInfo => f.has "NetLoc"
  | .usageMonitoring => f.has "UMC"
  | .ruleRemovalResult => f.has "RAN-NAS-Cause"
  | .presenceReportingArea => f.has "PRA" || f.has "ePRA"
  | .accessChargingId | .resourceAllocation => true

/-- The charging identifier and resource allocation confirmations are requested
per PCC rule. -/
@[req "REQ-29512-4.2.3.14-001" "REQ-29512-4.2.3.15-001"]
def perRuleRequests (wanted : InfoRequest → Bool) (ruleIds : List String) :
    List (InfoRequest × String) :=
  [InfoRequest.accessChargingId, .resourceAllocation].flatMap fun q =>
    if wanted q then ruleIds.map fun r => (q, r) else []

/-- Asked for the removal result, the SMF keeps the removed rules until the
network reports the release outcome. -/
@[req "REQ-29512-4.2.3.13-002"]
def removedRulesHeld (resultRequested outcomeReceived : Bool) (removed : List PccRule) :
    List PccRule :=
  if resultRequested && !outcomeReceived then removed else []

/-! ## Multi-homing, IMS restoration, P-CSCF restoration, ATSSS (4.2.3.12, .17, .18, .21) -/

/-- For a multi-homed PDU session the PCF provisions PCC and session rules. -/
@[req "REQ-29512-4.2.3.12-001"]
def multiHomingNotification (uri : String) (pcc : List PccRule) (sess : List SessRule) :
    SmPolicyNotification :=
  buildNotification uri (pcc.map fun r => .provision r) (sess.map fun r => .provision r) []

/-- The SMF derives the policies and provisions them where applicable. -/
@[req "REQ-29512-4.2.3.12-002"]
def multiHomingEnforcement (hasUpf hasAn hasUe : Bool) : List EnforcementTarget :=
  (if hasUpf then [.upf] else []) ++ (if hasAn then [.accessNetwork] else []) ++
    (if hasUe then [.ue] else [])

/-- A rule describing the signalling flows between the UE and the AF. -/
structure AfSignallingRule where
  rule : PccRule
  flowInfos : List String
  afSigProtocol : String
  deriving DecidableEq, Repr

/-- With "ProvAFsignalFlow", when the AF gives its signalling flows the PCF
installs the rules (unless installed) with "flowInfos" and "afSigProtocol", and
removes them when the AF de-provisions the information. -/
@[req "REQ-29512-4.2.3.17-001" "REQ-29512-4.2.3.17-002" "REQ-29512-4.2.3.17-005"
  "REQ-29512-4.2.3.17-006"]
def imsRestorationChange (f : Features) (installed : List String) (provisioning : Bool)
    (r : AfSignallingRule) : List (RuleChange PccRule) :=
  if !f.has "ProvAFsignalFlow" then []
  else if provisioning then
    if installed.contains r.rule.pccRuleId then []
    else [.provision { r.rule with flows := r.flowInfos,
                                   afSigProtocol := some r.afSigProtocol }]
  else [.remove r.rule.pccRuleId]

/-- The SMF answers 204, initiates the QoS flow procedures that are required,
extracts the AF address for monitoring, and answers removals too. -/
@[req "REQ-29512-4.2.3.17-003" "REQ-29512-4.2.3.17-004" "REQ-29512-4.2.3.17-007"]
def smfImsRestoration (afAddress : String → Option String) (flows : List String)
    (required : List FlowProcedure) : Nat × List String × List FlowProcedure :=
  (204, flows.filterMap afAddress, required)

/-- With "PCSCF-Restoration-Enhancement" the PCF forwards a P-CSCF restoration
request with "pcscfRestIndication"; the SMF acknowledges it and starts the flow
procedures of TS 23.380 (a parameter). -/
@[req "REQ-29512-4.2.3.18-001" "REQ-29512-4.2.3.18-002"]
def pcscfRestoration (f : Features) (requested : Bool) (procedures : List FlowProcedure) :
    Option (Bool × List FlowProcedure) :=
  if f.has "PCSCF-Restoration-Enhancement" && requested then some (true, procedures)
  else none

/-- ATSSS rules for a MA PDU session are provisioned only by a PCF supporting ATSSS. -/
@[req "REQ-29512-4.2.3.21-001"]
def pcfAtsssUpdate (pcf : Features) (maSession : Bool) (rules : List PccRule) :
    List (RuleChange PccRule) :=
  if pcf.has "ATSSS" && maSession then rules.map fun r => .provision r else []

/-! ## AF sessions with required QoS (4.2.3.22) -/

/-- QoS requirements of an AF: a reference or individual parameters. -/
inductive AfQos where
  | reference (id : String)
  | individual (maxBr gbr : Ambr)
  deriving DecidableEq, Repr

/-- A QoS data decision, with the parameters of an alternative profile. -/
structure QosData where
  qosId : String
  packetDelayBudget : Option Nat := none
  packetErrorRate : Option String := none
  gbrUl : Option Nat := none
  gbrDl : Option Nat := none
  maxbrUl : Option Nat := none
  maxbrDl : Option Nat := none
  fiveQi : Option Nat := none
  maxDataBurstVol : Option Nat := none
  arp : Option Arp := none
  deriving DecidableEq, Repr

/-- The QoS related content of a PCC rule derived from AF requirements. -/
structure QosRule where
  pccRuleId : String
  qos : QosData
  refAltQosParams : List String := []
  disUeNotif : Bool := false
  qosNotificationControl : Bool := false
  deriving DecidableEq, Repr

/-- The PCF derives the parameters of the rule from the reference or the
individual parameters, and derives them again when the AF changes them. -/
@[req "REQ-29512-4.2.3.22-001" "REQ-29512-4.2.3.22-002"]
def deriveQosRule (ofReference : String → QosData) (ruleId : String) : AfQos → QosRule
  | .reference id => { pccRuleId := ruleId, qos := ofReference id }
  | .individual m g =>
    { pccRuleId := ruleId,
      qos := { qosId := ruleId, gbrUl := some g.uplink, gbrDl := some g.downlink,
               maxbrUl := some m.uplink, maxbrDl := some m.downlink } }

/-- Alternative QoS parameter sets: one QoS data decision per alternative,
referenced from the rule, with "AuthorizationWithRequiredQoS"; QoS notification
control is enabled. A new set of alternatives replaces the previous one. -/
@[req "REQ-29512-4.2.3.22-004" "REQ-29512-4.2.3.22-005" "REQ-29512-4.2.3.22-007"
  "REQ-29512-4.2.3.22-008"]
def addAlternatives (f : Features) (alts : List QosData) (r : QosRule) :
    QosRule × List QosData :=
  if f.has "AuthorizationWithRequiredQoS" && !alts.isEmpty then
    ({ r with refAltQosParams := alts.map (·.qosId), qosNotificationControl := true }, alts)
  else (r, [])

/-- Each alternative decision carries its identifier, delay budget, error rate
and guaranteed bandwidths. The alternative requirements come with the initial
service information when notification control is subscribed. -/
@[req "REQ-29512-4.2.3.22-003" "REQ-29512-4.2.3.22-006"]
def alternativeData (subscribed : Bool) (requirements : List QosData) : List QosData :=
  if subscribed then requirements else []

/-- UE notifications about alternative profiles are disabled when the feature is
supported, the AF says so and the PCF decides it. -/
@[req "REQ-29512-4.2.3.22-009"]
def disableUeNotification (f : Features) (afSays pcfDecides : Bool) (r : QosRule) : QosRule :=
  { r with disUeNotif := f.has "DisableUENotification" && afSays && pcfDecides }

/-- The SMF enforces the rule and derives the alternative QoS profiles. -/
@[req "REQ-29512-4.2.3.22-010"]
def smfAlternativeProfiles (r : QosRule) (decs : List QosData) : List QosData :=
  r.refAltQosParams.filterMap fun i => decs.find? (·.qosId == i)

/-- With "PDUSetHandling" the PCF may derive PDU Set QoS parameters. -/
@[req "REQ-29512-4.2.3.22-011"]
def pduSetQos (f : Features) (dl ul : Option QosData) : Option QosData × Option QosData :=
  if f.has "PDUSetHandling" then (dl, ul) else (none, none)

end FiveGLean.TS29512
