/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.PccRules

/-!
# TS 29.512 clauses 4.2.6.2.11 and 4.2.6.2.13 to 4.2.6.2.16: application
detection, sponsored connectivity, rule versioning, background data transfer
and packet filter limits
-/

namespace FiveGLean.TS29512

/-! ## Application detection and control (4.2.6.2.11) -/

/-- The conditions for instructing detection. -/
structure AdcContext where
  subscriptionEnabled : Bool
  localTrigger : Bool := false
  /-- A consumer subscribed to application start and stop. -/
  consumerSubscribed : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-29512-4.2.6.2.11-001"]
def adcRequired (f : Features) (c : AdcContext) : Bool :=
  f.has "ADC" && c.subscriptionEnabled && (c.localTrigger || c.consumerSubscribed)

/-- The detection rule with the application identifier and its QoS and traffic
control references, the start and stop triggers when notification is wanted;
muting is in the traffic control data. -/
@[req "REQ-29512-4.2.6.2.11-002" "REQ-29512-4.2.6.2.11-003" "REQ-29512-4.2.6.2.11-004"]
def detectionRule (id app qos tc : String) (notify : Bool) : PccRuleData × List String :=
  ({ pccRuleId := id, appId := some app, refQosData := some qos, refTcData := some tc },
   if notify then ["APP_STA", "APP_STO"] else [])

/-- The SMF checks the application identifier, and refuses any change of the mute
indication of a provisioned rule, an absent indication meaning not muted. -/
@[req "REQ-29512-4.2.6.2.11-005" "REQ-29512-4.2.6.2.11-006"]
def smfDetectionCheck (known : String → Bool) (provisioned : Bool) (oldMute newMute : Option Bool)
    (app : String) : Option String :=
  if !known app then some "APP_ID_ERR"
  else if provisioned && oldMute.getD false != newMute.getD false then
    some "MUTE_CHG_NOT_ALLOWED"
  else none

/-- On unsubscription the triggers are withdrawn unless used otherwise. -/
@[req "REQ-29512-4.2.6.2.11-007"]
def withdrawDetectionTriggers (provisioned : List String) (usedElsewhere : String → Bool) :
    List String :=
  provisioned.filter fun t => !(t == "APP_STA" || t == "APP_STO") || usedElsewhere t

/-! ## Sponsored data connectivity (4.2.6.2.13) -/

/-- The charging data fields involved. -/
structure SponsorCharging where
  reportingLevel : String
  sponsorId : Option String := none
  appSvcProvId : Option String := none
  ratingGroup : Option Nat := none
  umId : Option String := none
  deriving DecidableEq, Repr

/-- The sponsoring information of the AF. -/
structure SponsorInfo where
  sponsor : String
  asp : String
  thresholds : Option Nat := none
  disabled : Bool := false
  deriving DecidableEq, Repr

/-- Sponsored charging data: identities with "SPON_CON_LEVEL", and a usage
monitoring identifier built from the sponsor when thresholds are given. -/
@[req "REQ-29512-4.2.6.2.13-001" "REQ-29512-4.2.6.2.13-002" "REQ-29512-4.2.6.2.13-003"
  "REQ-29512-4.2.6.2.13-004"]
def sponsorCharging (i : SponsorInfo) : Option SponsorCharging :=
  if i.disabled then none
  else some
    { reportingLevel := "SPON_CON_LEVEL", sponsorId := some i.sponsor,
      appSvcProvId := some i.asp, umId := i.thresholds.map fun _ => "um-" ++ i.sponsor }

@[req "REQ-29512-4.2.6.2.13-005" "REQ-29512-4.2.6.2.13-006"]
theorem sponsorCharging_ids (i : SponsorInfo) (c : SponsorCharging)
    (h : sponsorCharging i = some c) :
    c.sponsorId.isSome ∧ c.appSvcProvId.isSome ∧ c.umId.isSome = i.thresholds.isSome := by
  unfold sponsorCharging at h
  split at h
  · simp at h
  · cases h; simp

/-- When sponsoring ends: a level without the identities, possibly a new rating
group, and usage monitoring disabled. -/
@[req "REQ-29512-4.2.6.2.13-007" "REQ-29512-4.2.6.2.13-008" "REQ-29512-4.2.6.2.13-009"]
def stopSponsoring (ratLevel : Bool) (ratingGroup : Option Nat) (c : SponsorCharging) :
    SponsorCharging :=
  { reportingLevel := if ratLevel then "RAT_GR_LEVEL" else "SER_ID_LEVEL"
    ratingGroup := ratingGroup.or c.ratingGroup }

theorem stopSponsoring_cleared (r g c) :
    (stopSponsoring r g c).sponsorId = none ∧ (stopSponsoring r g c).umId = none := ⟨rfl, rfl⟩

/-! ## PCC rule versioning (4.2.6.2.14) -/

/-- A rule with its content version. -/
structure VersionedRule where
  rule : PccRuleData
  contVer : Option Nat := none
  deriving DecidableEq, Repr

/-- A first version, when operator policy asks for it and "RuleVersioning" is
supported. -/
@[req "REQ-29512-4.2.6.2.14-001" "REQ-29512-4.2.6.2.14-002"]
def assignVersion (f : Features) (wanted : Bool) (r : PccRuleData) : VersionedRule :=
  { rule := r, contVer := if f.has "RuleVersioning" && wanted then some 1 else none }

/-- A modification of the rule, or of data it refers to, sends the whole rule with
a new version. -/
@[req "REQ-29512-4.2.6.2.14-003" "REQ-29512-4.2.6.2.14-004" "REQ-29512-4.2.6.2.14-005"
  "REQ-29512-4.2.6.2.14-006"]
def modifyVersioned (change : PccRuleData → PccRuleData) (v : VersionedRule) : VersionedRule :=
  { rule := change v.rule, contVer := v.contVer.map (· + 1) }

/-- A change of referred data only still sends the rules that refer to it. -/
@[req "REQ-29512-4.2.6.2.14-007"]
def versionedOnDataChange (changed : List DataRef) (rules : List VersionedRule) :
    List VersionedRule :=
  (rules.filter fun v => v.contVer.isSome && v.rule.refs.any changed.contains).map
    (modifyVersioned id)

theorem modifyVersioned_new (c v n) (h : v.contVer = some n) :
    (modifyVersioned c v).contVer = some (n + 1) := by simp [modifyVersioned, h]

/-- A report about versioned rules: one instance per rule, with all the combined
versions and the final status. -/
structure VersionReport where
  pccRuleIds : List String
  contVers : List Nat
  ruleStatus : String
  deriving DecidableEq, Repr

@[req "REQ-29512-4.2.6.2.14-008" "REQ-29512-4.2.6.2.14-009" "REQ-29512-4.2.6.2.14-010"
  "REQ-29512-4.2.6.2.14-011"]
def versionReports (finalStatus : String → String) (reported : List (String × List Nat)) :
    List VersionReport :=
  reported.map fun r =>
    { pccRuleIds := [r.1], contVers := r.2, ruleStatus := finalStatus r.1 }

theorem versionReports_single (s l) : ∀ r ∈ versionReports s l, r.pccRuleIds.length = 1 := by
  intro r hr
  simp only [versionReports, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  rfl

/-! ## Background data transfer (4.2.6.2.15) -/

/-- A transfer policy retrieved from the UDR. -/
structure TransferPolicy where
  refId : String
  chargingKey : Nat
  window : Nat × Nat
  /-- "bdtpStatus" set to "INVALID". -/
  invalid : Bool := false
  deriving DecidableEq, Repr

/-- The policies of the reference identifiers from the AF, or from the
subscription data with "EnhancedBackgroundDataTransfer". -/
@[req "REQ-29512-4.2.6.2.15-001"]
def transferPolicies (f : Features) (fromAf fromUdr : List String)
    (retrieve : String → Option TransferPolicy) : List TransferPolicy :=
  (fromAf ++ if f.has "EnhancedBackgroundDataTransfer" then fromUdr else []).filterMap retrieve

/-- The decision input: charging key and activation window of the policy. -/
@[req "REQ-29512-4.2.6.2.15-002"]
def transferDecisionInput (p : TransferPolicy) : Nat × Nat × Nat :=
  (p.chargingKey, p.window.1, p.window.2)

/-- The answer of the PCF to the establishment. -/
inductive BdtAnswer where
  | proceed
  | reject (status : Nat) (cause : String)
  | defer
  deriving DecidableEq, Repr

/-- Rejection when the validation conditions are not met, or when the policy is
invalid and the PCF does not defer. -/
@[req "REQ-29512-4.2.6.2.15-003" "REQ-29512-4.2.6.2.15-007" "REQ-29512-4.2.6.2.15-008"]
def bdtOnCreate (f : Features) (valid : Bool) (p : TransferPolicy)
    (deferInvalid rejectUnmet : Bool) : BdtAnswer :=
  if f.has "BDTPolicyRenegotiation" && p.invalid then
    if deferInvalid then .defer else .reject 403 "INVALID_BDT_POLICY"
  else if f.has "EnhancedBackgroundDataTransfer" && !valid && rejectUnmet then
    .reject 403 "VALIDATION_CONDITION_NOT_MET"
  else .proceed

/-- The SMF rejects the session setup on a rejection. -/
@[req "REQ-29512-4.2.6.2.15-004"]
def smfAcceptsSetup : BdtAnswer → Bool
  | .reject _ _ => false
  | _ => true

/-- Later invalid conditions, or a renegotiation without result, terminate the
association with the cause in the TerminationNotification. -/
@[req "REQ-29512-4.2.6.2.15-005" "REQ-29512-4.2.6.2.15-006" "REQ-29512-4.2.6.2.15-009"]
def bdtTermination (f : Features) (stillValid : Bool) : Option String :=
  if f.has "EnhancedBackgroundDataTransfer" && !stillValid then
    some "VALIDATION_CONDITION_NOT_MET"
  else none

/-! ## Packet filter limits (4.2.6.2.16) -/

/-- Number of signalled packet filters of the rules. -/
def signalledCount (rules : List PccRuleData) : Nat := (usageFilters rules).length

/-- The PCF keeps the signalled filters within "numOfPackFilter". -/
@[req "REQ-29512-4.2.6.2.16-001"]
def withinFilterLimit (limit : Option Nat) (rules : List PccRuleData) : Bool :=
  limit.all (signalledCount rules ≤ ·)

/-- With interworking over N26 and "PackFiltAllocPrecedence", a possible
restriction is handled as in annex B. -/
@[req "REQ-29512-4.2.6.2.16-002"]
def useAllocationPrecedence (f : Features) (n26 mayExceed : Bool) : Bool :=
  f.has "PackFiltAllocPrecedence" && n26 && mayExceed

end FiveGLean.TS29512
