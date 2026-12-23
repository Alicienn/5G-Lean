/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29214.Session

/-!
# TS 29.214 clauses 4.4.6 and 5.3.13: notifications of the PCRF

Subscriptions with `Specific-Action`, the content of the Re-Auth-Request for each action, the
choice between re-authorization and abort when service data flows are lost, access network
information reporting, usage reporting and the health monitoring report.
-/

namespace FiveGLean.TS29214

open FiveGLean.Spec

/-! ## Subscribing (clause 5.3.13) -/

/-- The actions reported once, after which the AF must ask again. -/
def SpecificAction.oneTime : SpecificAction → Bool
  | .accessNetworkInfoReport | .cnHealthMonitor => true
  | _ => false

/-- Actions which the AF cannot subscribe to: they are provided without request. -/
def SpecificAction.unsolicited : SpecificAction → Bool
  | .accessNetworkInfoReportingFailure | .transferPolicyExpired => true
  | _ => false

/-- Which actions an AA-Request may carry: any action in the initial request; later requests
only one-time actions. -/
@[req "REQ-29214-5.3.13-001" "REQ-29214-5.3.13-002" "REQ-29214-5.3.13-003"]
def actionAllowedInRequest (initial : Bool) (a : SpecificAction) : Bool :=
  initial || a.oneTime

theorem later_request_one_time (a : SpecificAction) (h : actionAllowedInRequest false a = true) :
    a.oneTime = true := by
  simpa [actionAllowedInRequest] using h

/-- The subscriptions of an Rx session: the actions of the initial request and, for one-time
actions, the outstanding requests. -/
structure Subscriptions where
  permanent : List SpecificAction := []
  pendingOnce : List SpecificAction := []
  deriving DecidableEq, Repr

/-- The effect of the `Specific-Action` AVPs of a request. -/
@[req "REQ-29214-4.4.1-061" "REQ-29214-4.3.2-010"]
def Subscriptions.receive (s : Subscriptions) (initial : Bool) (actions : List SpecificAction) :
    Subscriptions :=
  { permanent := if initial then actions.filter (fun a => !a.oneTime) else s.permanent
    pendingOnce := s.pendingOnce ++ actions.filter (·.oneTime) }

def Subscriptions.wants (s : Subscriptions) (a : SpecificAction) : Bool :=
  if a.oneTime then s.pendingOnce.contains a else s.permanent.contains a

theorem wants_after_initial (s : Subscriptions) (l : List SpecificAction) (a : SpecificAction)
    (h : a ∈ l) : (s.receive true l).wants a = true := by
  unfold Subscriptions.receive Subscriptions.wants
  cases hot : a.oneTime
  · simp [h, hot]
  · simp [h, hot]

/-- Reporting a one-time action consumes the request; the other actions stay. -/
def Subscriptions.reported (s : Subscriptions) (a : SpecificAction) : Subscriptions :=
  if a.oneTime then { s with pendingOnce := s.pendingOnce.filter (· != a) } else s

/-- A one-time action is not reported again without a new request. -/
theorem reported_once (s : Subscriptions) (a : SpecificAction) (h : a.oneTime = true) :
    (s.reported a).wants a = false := by
  simp [Subscriptions.reported, Subscriptions.wants, h, List.mem_filter]

theorem permanent_stays (s : Subscriptions) (a b : SpecificAction) (ha : a.oneTime = false) :
    (s.reported b).wants a = s.wants a := by
  unfold Subscriptions.reported
  split <;> simp [Subscriptions.wants, ha]

/-- The PCRF informs the AF of the events it asked for. -/
@[req "REQ-29214-4.4.1-062"]
def mustNotify (s : Subscriptions) (a : SpecificAction) : Bool := s.wants a

/-! ## When each value is used (clause 5.3.13) -/

/-- What happens in the access network or at the PCRF which is worth a report. -/
inductive PcrfEvent where
  | chargingIdentifierAssigned | bearerLost | bearerRecovered | bearerReleased | ipCanChanged
  | creditExhausted | resourcesAllocated | resourcesFailed | limitedDeployment
  | usageThresholdReached | accessInfoReceived | deploymentRecovered | accessInfoUnavailable
  | transferPolicyExpired | plmnChanged | epsFallbackIndicated | creditReallocated
  | qosUpdateSucceeded | qosUpdateFailed | healthReportReceived
  deriving DecidableEq, Repr

/-- The `Specific-Action` value which reports an event. -/
def PcrfEvent.action : PcrfEvent → SpecificAction
  | .chargingIdentifierAssigned => .chargingCorrelationExchange
  | .bearerLost => .lossOfBearer
  | .bearerRecovered => .recoveryOfBearer
  | .bearerReleased => .releaseOfBearer
  | .ipCanChanged => .ipCanChange
  | .creditExhausted => .outOfCredit
  | .resourcesAllocated => .successfulResourcesAllocation
  | .resourcesFailed => .failedResourcesAllocation
  | .limitedDeployment => .limitedPccDeployment
  | .usageThresholdReached => .usageReport
  | .accessInfoReceived => .accessNetworkInfoReport
  | .deploymentRecovered => .recoveryFromLimitedPccDeployment
  | .accessInfoUnavailable => .accessNetworkInfoReportingFailure
  | .transferPolicyExpired => .transferPolicyExpired
  | .plmnChanged => .plmnChange
  | .epsFallbackIndicated => .epsFallback
  | .creditReallocated => .reallocationOfCredit
  | .qosUpdateSucceeded => .successfulQosUpdate
  | .qosUpdateFailed => .failedQosUpdate
  | .healthReportReceived => .cnHealthMonitor

/-- Different events are reported with different values. -/
theorem PcrfEvent.action_injective : Function.Injective PcrfEvent.action := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

@[req "REQ-29214-5.3.13-004" "REQ-29214-5.3.13-006" "REQ-29214-5.3.13-008"
  "REQ-29214-5.3.13-010"]
theorem bearer_event_values :
    PcrfEvent.chargingIdentifierAssigned.action = .chargingCorrelationExchange ∧
      PcrfEvent.bearerLost.action = .lossOfBearer ∧
      PcrfEvent.bearerRecovered.action = .recoveryOfBearer ∧
      PcrfEvent.bearerReleased.action = .releaseOfBearer := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29214-5.3.13-013" "REQ-29214-5.3.13-017" "REQ-29214-5.3.13-019"
  "REQ-29214-5.3.13-021"]
theorem resource_event_values :
    PcrfEvent.ipCanChanged.action = .ipCanChange ∧
      PcrfEvent.creditExhausted.action = .outOfCredit ∧
      PcrfEvent.resourcesAllocated.action = .successfulResourcesAllocation ∧
      PcrfEvent.resourcesFailed.action = .failedResourcesAllocation := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29214-5.3.13-024" "REQ-29214-5.3.13-025" "REQ-29214-5.3.13-026"
  "REQ-29214-5.3.13-027"]
theorem report_event_values :
    PcrfEvent.limitedDeployment.action = .limitedPccDeployment ∧
      PcrfEvent.usageThresholdReached.action = .usageReport ∧
      PcrfEvent.accessInfoReceived.action = .accessNetworkInfoReport ∧
      PcrfEvent.deploymentRecovered.action = .recoveryFromLimitedPccDeployment :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29214-5.3.13-028" "REQ-29214-5.3.13-030" "REQ-29214-5.3.13-031"
  "REQ-29214-5.3.13-033"]
theorem network_event_values :
    PcrfEvent.accessInfoUnavailable.action = .accessNetworkInfoReportingFailure ∧
      PcrfEvent.transferPolicyExpired.action = .transferPolicyExpired ∧
      PcrfEvent.plmnChanged.action = .plmnChange ∧
      PcrfEvent.epsFallbackIndicated.action = .epsFallback := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29214-5.3.13-034" "REQ-29214-5.3.13-036" "REQ-29214-5.3.13-037"
  "REQ-29214-5.3.13-038"]
theorem update_event_values :
    PcrfEvent.creditReallocated.action = .reallocationOfCredit ∧
      PcrfEvent.qosUpdateSucceeded.action = .successfulQosUpdate ∧
      PcrfEvent.qosUpdateFailed.action = .failedQosUpdate ∧
      PcrfEvent.healthReportReceived.action = .cnHealthMonitor := ⟨rfl, rfl, rfl, rfl⟩

/-- An event is reported when the AF subscribed to its value, or when the value is one which
is provided without subscription. -/
def eventReport (s : Subscriptions) (e : PcrfEvent) : Option SpecificAction :=
  if s.wants e.action || e.action.unsolicited then some e.action else none

theorem eventReport_unsubscribed (e : PcrfEvent) (h : e.action.unsolicited = false) :
    eventReport {} e = none := by
  unfold eventReport Subscriptions.wants
  cases e.action.oneTime <;> simp [h]

/-! ## The content of the Re-Auth-Request (clause 5.3.13) -/

/-- The conditions which change the content of a Re-Auth-Request. -/
structure RarContext where
  ratApplicable : Bool := true
  trustedApplicable : Bool := false
  anGwApplicable : Bool := false
  partialFlows : Bool := false
  atsssMultiAccess : Bool := false
  modificationFailed : Bool := false
  snpn : Bool := false
  netlocNotSupported : Bool := false
  contentVersionProvisioned : Bool := false
  deriving DecidableEq, Repr

/-- The AVPs which the Re-Auth-Request with a given `Specific-Action` carries. -/
def rarAvps (ctx : RarContext) : SpecificAction → List String
  | .chargingCorrelationExchange => ["Access-Network-Charging-Identifier"]
  | .lossOfBearer => ["Flows"]
  | .recoveryOfBearer => ["Flows"]
  | .releaseOfBearer =>
    "Flows" :: (if ctx.contentVersionProvisioned then ["Content-Version"] else [])
  | .ipCanChange =>
    "IP-CAN-Type" :: ((if ctx.ratApplicable then ["RAT-Type"] else []) ++
      (if ctx.trustedApplicable then ["AN-Trusted"] else []) ++
      (if ctx.anGwApplicable then ["AN-GW-Address"] else []) ++
      (if ctx.partialFlows then ["Flows"] else []) ++
      (if ctx.atsssMultiAccess then ["MA-Information"] else []))
  | .outOfCredit => ["Flows", "Final-Unit-Action"]
  | .successfulResourcesAllocation =>
    "Flows" :: (if ctx.contentVersionProvisioned then ["Content-Version"] else [])
  | .failedResourcesAllocation =>
    "Flows" :: ((if ctx.modificationFailed then ["Media-Component-Status"] else []) ++
      (if ctx.contentVersionProvisioned then ["Content-Version"] else []))
  | .usageReport => ["Sponsored-Connectivity-Data"]
  | .accessNetworkInfoReport => ["3GPP-User-Location-Info"]
  | .accessNetworkInfoReportingFailure =>
    if ctx.netlocNotSupported then ["NetLoc-Access-Support"] else []
  | .plmnChange => "3GPP-SGSN-MCC-MNC" :: (if ctx.snpn then ["NID"] else [])
  | .cnHealthMonitor => ["PC-Session-Recovery-Status"]
  | .reallocationOfCredit => ["Flows"]
  | .limitedPccDeployment | .recoveryFromLimitedPccDeployment | .transferPolicyExpired
  | .epsFallback | .successfulQosUpdate | .failedQosUpdate => []

/-- A charging identifier report carries the identifier. -/
@[req "REQ-29214-5.3.13-005" "REQ-29214-4.4.6.5-004"]
theorem charging_report_content (c : RarContext) :
    "Access-Network-Charging-Identifier" ∈ rarAvps c .chargingCorrelationExchange := by
  simp [rarAvps]

/-- Loss, recovery and release of a bearer carry the affected flows. -/
@[req "REQ-29214-5.3.13-007" "REQ-29214-5.3.13-009"]
theorem bearer_report_flows (c : RarContext) :
    "Flows" ∈ rarAvps c .lossOfBearer ∧ "Flows" ∈ rarAvps c .recoveryOfBearer := by
  simp [rarAvps]

@[req "REQ-29214-5.3.13-011" "REQ-29214-5.3.13-012"]
theorem release_report_flows (c : RarContext) :
    "Flows" ∈ rarAvps c .releaseOfBearer ∧
      (c.contentVersionProvisioned = true → "Content-Version" ∈ rarAvps c .releaseOfBearer) := by
  refine ⟨by simp [rarAvps], fun h => by simp [rarAvps, h]⟩

/-- An IP-CAN change carries the new IP-CAN type and, when applicable, RAT type, trust and
access gateway. -/
@[req "REQ-29214-5.3.13-014"]
theorem ipcan_report (c : RarContext) :
    "IP-CAN-Type" ∈ rarAvps c .ipCanChange ∧
      (c.ratApplicable = true → "RAT-Type" ∈ rarAvps c .ipCanChange) := by
  refine ⟨by simp [rarAvps], fun h => by simp [rarAvps, h]⟩

/-- With IP flow mobility of part of the flows these are listed; an MA PDU session adds
`MA-Information`. -/
@[req "REQ-29214-5.3.13-015" "REQ-29214-5.3.13-016"]
theorem ipcan_report_extra (c : RarContext) (h : c.partialFlows = true)
    (ha : c.atsssMultiAccess = true) :
    "Flows" ∈ rarAvps c .ipCanChange ∧ "MA-Information" ∈ rarAvps c .ipCanChange := by
  simp [rarAvps, h, ha]

/-- One `Flows` AVP for each affected flow. -/
def impactedFlows (flows : List (Nat × Nat)) : List Flows := mobilityFlows flows

theorem impactedFlows_cover (l : List (Nat × Nat)) (p : Nat × Nat) (h : p ∈ l) :
    ∃ f ∈ impactedFlows l, f.covers p.1 p.2 = true := by
  refine ⟨{ component := p.1, flowNumbers := [p.2] }, ?_, ?_⟩
  · exact List.mem_map.2 ⟨p, h, rfl⟩
  · simp [Flows.covers]

/-- Out of credit and reallocation of credit name the impacted flows. -/
@[req "REQ-29214-5.3.13-018" "REQ-29214-5.3.13-035"]
theorem credit_report_flows (c : RarContext) :
    "Flows" ∈ rarAvps c .outOfCredit ∧ "Final-Unit-Action" ∈ rarAvps c .outOfCredit ∧
      "Flows" ∈ rarAvps c .reallocationOfCredit := by
  simp [rarAvps]

@[req "REQ-29214-5.3.13-020" "REQ-29214-5.3.13-022"]
theorem allocation_report_flows (c : RarContext) :
    "Flows" ∈ rarAvps c .successfulResourcesAllocation ∧
      "Flows" ∈ rarAvps c .failedResourcesAllocation := by
  simp [rarAvps]

@[req "REQ-29214-5.3.13-023"]
theorem failed_modification_status (c : RarContext) (h : c.modificationFailed = true) :
    "Media-Component-Status" ∈ rarAvps c .failedResourcesAllocation := by
  simp [rarAvps, h]

/-- A reporting failure may say that the access network does not support it. -/
@[req "REQ-29214-5.3.13-029"]
theorem netloc_failure_report (c : RarContext) (h : c.netlocNotSupported = true) :
    "NetLoc-Access-Support" ∈ rarAvps c .accessNetworkInfoReportingFailure := by
  simp [rarAvps, h]

@[req "REQ-29214-5.3.13-032"]
theorem plmn_report (c : RarContext) :
    "3GPP-SGSN-MCC-MNC" ∈ rarAvps c .plmnChange ∧
      (c.snpn = true → "NID" ∈ rarAvps c .plmnChange) := by
  refine ⟨by simp [rarAvps], fun h => by simp [rarAvps, h]⟩

/-! ## Loss of service data flows (clause 4.4.6.2) -/

/-- Why the rules of flows are deactivated. -/
inductive DeactivationCause where
  | bearerRelease | bearerLoss | outOfCredit | allocationFailed
  deriving DecidableEq, Repr

/-- The action which describes a cause. -/
def DeactivationCause.action : DeactivationCause → SpecificAction
  | .bearerRelease => .releaseOfBearer
  | .bearerLoss => .lossOfBearer
  | .outOfCredit => .outOfCredit
  | .allocationFailed => .failedResourcesAllocation

/-- What the PCRF sends about deactivated flows. -/
inductive Notification where
  | rar (action : SpecificAction) (flows : List Flows)
  | asr (cause : AbortCause)
  | none
  deriving DecidableEq, Repr

/-- Some flows gone: a Re-Auth-Request with the flows and the cause, if subscribed. All flows
of the AF session gone: an Abort-Session-Request. -/
@[req "REQ-29214-4.4.6.2-001" "REQ-29214-4.4.6.2-002" "REQ-29214-4.4.6.2-003"
  "REQ-29214-4.4.6.2-010"]
def deactivation (s : Subscriptions) (cause : DeactivationCause) (affected all : List (Nat × Nat)) :
    Notification :=
  if affected.isEmpty then .none
  else if all.all (fun f => affected.contains f) then .asr .bearerReleased
  else if s.wants cause.action then .rar cause.action (impactedFlows affected)
  else .none

/-- When every flow of the session is gone the PCRF aborts the session, subscribed or not. -/
theorem deactivation_all (s : Subscriptions) (c : DeactivationCause) (all : List (Nat × Nat))
    (h : all ≠ []) : deactivation s c all all = .asr .bearerReleased := by
  have h1 : all.isEmpty = false := by simpa using h
  simp [deactivation, h1]

/-- A partial loss gives a re-authorization only when the AF subscribed. -/
theorem deactivation_partial_unsubscribed (s : Subscriptions) (c : DeactivationCause)
    (a all : List (Nat × Nat)) (hs : s.wants c.action = false)
    (hp : all.all (fun f => a.contains f) = false) : deactivation s c a all = .none := by
  unfold deactivation
  rw [hp]
  simp [hs]

/-- The AVPs of the Re-Auth-Request for partial loss: the flows, the cause and the content
version when it was provisioned. -/
@[req "REQ-29214-4.4.6.2-004"]
def lossAvps (versionProvisioned : Bool) : List String :=
  ["Flows", "Specific-Action"] ++ (if versionProvisioned then ["Content-Version"] else [])

/-- With `RAN-NAS-Cause` the access information and release causes follow the loss. -/
@[req "REQ-29214-4.4.6.2-005" "REQ-29214-4.4.6.2-006" "REQ-29214-4.4.6.2-009"]
def lossAccessAvps (ranNasCause netlocWlan : Bool) (d : AccessData) : List String :=
  if ranNasCause then
    accessDataAvps d netlocWlan ++
      (if !d.releaseCauses.isEmpty then ["RAN-NAS-Release-Cause"] else [])
  else []

theorem lossAccessAvps_without_feature (w : Bool) (d : AccessData) :
    lossAccessAvps false w d = [] := rfl

/-- The PCRF acknowledges each request of the AF with its answer command; the answers of the
AF are not acknowledged. -/
def pcrfReply : AfMessage → Option String
  | .aar _ => some "AA-Answer"
  | .str => some "ST-Answer"
  | .raa | .asa => none

@[req "REQ-29214-4.4.6.2-009"]
theorem aar_acknowledged (r : AaRequest) : pcrfReply (.aar r) = some "AA-Answer" := rfl

/-! ## Status of the AF signalling path (clause 4.4.6.3) -/

/-- Loss or release of the AF signalling bearer is reported with the flow. -/
@[req "REQ-29214-4.4.6.3-001" "REQ-29214-4.4.6.3-002"]
def signallingPathRar (release : Bool) (flow : Nat × Nat) : Notification :=
  .rar (if release then .releaseOfBearer else .lossOfBearer) (impactedFlows [flow])

theorem signallingPathRar_action (r : Bool) (f : Nat × Nat) :
    ∃ a l, signallingPathRar r f = .rar a l ∧ (a = .lossOfBearer ∨ a = .releaseOfBearer) := by
  cases r
  · exact ⟨_, _, rfl, Or.inl rfl⟩
  · exact ⟨_, _, rfl, Or.inr rfl⟩

@[req "REQ-29214-4.4.6.3-003" "REQ-29214-4.4.6.3-004"]
def signallingAccessAvps (ranNasCause netlocWlan : Bool) (d : AccessData) : List String :=
  lossAccessAvps ranNasCause netlocWlan d

/-- What the AF does with the rest of its sessions after a loss of the signalling path: it may
end the status session and any other session whose signalling is gone. -/
@[req "REQ-29214-4.4.6.3-006" "REQ-29214-4.4.6.3-007" "REQ-29214-4.4.6.3-008"]
def afTerminatesUnreachable (sessions : List (Nat × Bool)) : List Nat :=
  (sessions.filter (fun p => !p.2)).map (·.1)

theorem afTerminates_only_lost (l : List (Nat × Bool)) (i : Nat) (h : i ∈ afTerminatesUnreachable l) :
    (i, false) ∈ l := by
  simp only [afTerminatesUnreachable, List.mem_map, List.mem_filter, Bool.not_eq_true'] at h
  obtain ⟨⟨a, b⟩, ⟨hm, hb⟩, rfl⟩ := h
  subst hb
  exact hm

/-! ## IP-CAN type, charging identifier and PLMN (clauses 4.4.6.4, 4.4.6.5 and 4.4.6.9) -/

/-- The IP-CAN and RAT type information of one access. -/
structure AccessType where
  ipCanType : Nat
  ratType : Option Nat := none
  anTrusted : Option Bool := none
  anGwAddress : Option Nat := none
  deriving DecidableEq, Repr

/-- A subscribed AF is told when the IP-CAN type or RAT type changes or becomes available. -/
@[req "REQ-29214-4.4.6.4-001" "REQ-29214-4.4.6.4-002"]
def ipCanNotification (s : Subscriptions) (old new : Option AccessType) :
    Option (SpecificAction × AccessType) :=
  if s.wants .ipCanChange && old != new then new.map (fun t => (.ipCanChange, t)) else none

theorem ipCan_unchanged_silent (s : Subscriptions) (t : Option AccessType) :
    ipCanNotification s t t = none := by
  simp [ipCanNotification]

/-- Flows moved by IP flow mobility are reported with their access. -/
@[req "REQ-29214-4.4.6.4-003"]
def mobilityNotification (moved : List (Nat × Nat)) (access : AccessType) :
    List (Flows × AccessType) :=
  (mobilityFlows moved).map (fun f => (f, access))

/-- A subscribed charging identifier is given in the answer when known, otherwise with a
Re-Auth-Request when the PCEF reports it, per flow when they differ. -/
@[req "REQ-29214-4.4.6.5-001" "REQ-29214-4.4.6.5-002" "REQ-29214-4.4.6.5-003"
  "REQ-29214-4.4.6.5-004"]
def chargingNotification (subscribed : Bool) (known : Option String)
    (perFlow : List ((Nat × Nat) × String)) : Option String × List ((Nat × Nat) × String) :=
  if !subscribed then (none, [])
  else (known, if known.isNone then perFlow else [])

theorem chargingNotification_known (p : List ((Nat × Nat) × String)) (i : String) :
    chargingNotification true (some i) p = (some i, []) := rfl

/-- A subscribed AF is told when the PLMN of the UE changes or becomes available. -/
@[req "REQ-29214-4.4.6.9-001" "REQ-29214-4.4.6.9-002"]
def plmnNotification (s : Subscriptions) (old new : Option String) :
    Option (SpecificAction × String) :=
  if s.wants .plmnChange && old != new then new.map (fun p => (.plmnChange, p)) else none

theorem plmn_unchanged_silent (s : Subscriptions) (p : Option String) :
    plmnNotification s p p = none := by
  simp [plmnNotification]

/-! ## Usage of sponsored data connectivity (clauses 4.4.4 and 4.4.6.6) -/

/-- Why the PCRF reports usage. -/
inductive UsageTrigger where
  | thresholdReached | sponsoringDisabled | sessionTerminated
  deriving DecidableEq, Repr

/-- Where the accumulated usage goes: a Re-Auth-Request on threshold or disabling, the STA when
the session ends. -/
inductive UsageCarrier where
  | rar | sta
  deriving DecidableEq, Repr

@[req "REQ-29214-4.4.6.6-002"]
def usageCarrier : UsageTrigger → UsageCarrier
  | .sessionTerminated => .sta
  | _ => .rar

/-- Usage is monitored only when the feature is supported, sponsoring is enabled and the AF
gave a threshold. -/
@[req "REQ-29214-4.4.6.6-001" "REQ-29214-4.4.4-010"]
def usageMonitored (connectivity change enabled thresholdGiven : Bool) : Bool :=
  (connectivity || change && enabled) && thresholdGiven

theorem usageMonitored_needs_threshold (a b c : Bool) : usageMonitored a b c false = false := by
  simp [usageMonitored]

/-- The usage is reported in `Used-Service-Unit` of `Sponsored-Connectivity-Data`. -/
@[req "REQ-29214-4.4.6.6-003"]
theorem usage_reported_in_sponsored_data (d : SponsoredData) (o s : Nat)
    (h : d.grantedOctets = some o) : (usageReport d o s).usedOctets = some o := by
  simp [usageReport, h]

/-- What the AF does when told that the threshold is reached. -/
inductive ThresholdReaction where
  | terminateSession
  | newThreshold (octets : Nat)
  | continueWithout
  deriving DecidableEq, Repr

@[req "REQ-29214-4.4.6.6-004" "REQ-29214-4.4.6.6-005"]
def afReaction (r : AaRequest) : ThresholdReaction → Option AaRequest
  | .terminateSession => none
  | .newThreshold n =>
    some { r with sponsored := r.sponsored.map (fun d => { d with grantedOctets := some n }) }
  | .continueWithout => some r

theorem afReaction_terminate (r : AaRequest) : afReaction r .terminateSession = none := rfl

/-! ## Access network information (clause 4.4.6.7) -/

/-- The request of an AF for access network information, in an AAR or an STR. -/
@[req "REQ-29214-4.4.6.7-001" "REQ-29214-4.4.6.7-002" "REQ-29214-4.4.6.7-003"
  "REQ-29214-4.4.6.7-004"]
def netlocRequest (info : List RequiredAccessInfo) : Option (SpecificAction × List RequiredAccessInfo) :=
  if info.isEmpty then none else some (.accessNetworkInfoReport, info)

theorem netlocRequest_action (info : List RequiredAccessInfo) (h : info ≠ []) :
    netlocRequest info = some (.accessNetworkInfoReport, info) := by
  cases info with
  | nil => exact absurd rfl h
  | cons a t => rfl

@[req "REQ-29214-4.4.6.7-005"]
def strNetlocNeeds (info : List RequiredAccessInfo) : TerminationNeeds :=
  strNeeds info {}

/-- Whether the access network can report: not with the access or the RAT, and only when the
PCEF or BBERF supports `NetLoc`. -/
def netlocSupported (ipCanCapable ratCapable pcefNetLoc : Bool) : Bool :=
  ipCanCapable && ratCapable && pcefNetLoc

/-- The PCRF answers `NETLOC_ACCESS_NOT_SUPPORTED` (0) when the information cannot be
obtained, else configures the PCEF at once. -/
@[req "REQ-29214-4.4.6.7-006"]
def netlocDecision (ipCanCapable ratCapable pcefNetLoc : Bool) : Option Nat × Bool :=
  if netlocSupported ipCanCapable ratCapable pcefNetLoc then (none, true)
  else (some 0, false)

theorem netlocDecision_cases (a b c : Bool) :
    netlocDecision a b c = (none, true) ∨ netlocDecision a b c = (some 0, false) := by
  unfold netlocDecision; split <;> simp

/-- The reporting procedure of one request: after one report the request is spent. -/
structure NetlocState where
  requested : Bool := false
  deriving DecidableEq, Repr

inductive NetlocEvent where
  | afRequest
  | pcefReport (data : AccessData)
  | pcefNotSupported
  deriving Repr

/-- Where the information goes: a RAR when the Rx session stays, the STA when it ends. -/
structure NetlocOutput where
  action : Option SpecificAction := none
  data : Option AccessData := none
  notSupported : Bool := false
  deriving DecidableEq, Repr

def NetlocState.step (s : NetlocState) (terminating : Bool) :
    NetlocEvent → NetlocState × Option NetlocOutput
  | .afRequest => ({ requested := true }, none)
  | .pcefReport d =>
    if s.requested then
      ({ requested := false }, some
        { action := if terminating then none else some .accessNetworkInfoReport, data := some d })
    else (s, none)
  | .pcefNotSupported =>
    if s.requested then
      ({ requested := false }, some
        { action := if terminating then none else some .accessNetworkInfoReportingFailure,
          notSupported := true })
    else (s, none)

/-- A report received after the AF's request was served is not forwarded. -/
@[req "REQ-29214-4.4.6.7-011"]
theorem netloc_report_once (s : NetlocState) (t : Bool) (d e : AccessData) :
    ((s.step t (.pcefReport d)).1.step t (.pcefReport e)).2 = none := by
  unfold NetlocState.step
  cases h : s.requested <;> simp [h]

/-- The report goes in a RAR with `ACCESS_NETWORK_INFO_REPORT` while the session stays, and
in the STA without it when the session ends. -/
@[req "REQ-29214-4.4.6.7-008" "REQ-29214-4.4.6.7-009"]
theorem netloc_report_carrier (s : NetlocState) (h : s.requested = true) (t : Bool)
    (d : AccessData) :
    (s.step t (.pcefReport d)).2 =
      some { action := if t then none else some .accessNetworkInfoReport, data := some d } := by
  simp [NetlocState.step, h]

/-- When the PCEF says the access cannot report, the AF gets the failure indication (RAR) or
the `NetLoc-Access-Support` value in the STA. -/
@[req "REQ-29214-4.4.6.7-010"]
theorem netloc_failure_carrier (s : NetlocState) (h : s.requested = true) (t : Bool) :
    (s.step t .pcefNotSupported).2 =
      some { action := if t then none else some .accessNetworkInfoReportingFailure,
             notSupported := true } := by
  simp [NetlocState.step, h]

/-- The PCEF failure of an access information request is answered with `PCEF_FAILURE`. -/
@[req "REQ-29214-4.4.6.7-007"]
def netlocPcefFailure (supported detected : Bool) : Option RxError :=
  if supported && detected then some .pcefFailure else none

/-! ## The information which `Required-Access-Info` asks for (clause 5.3.34) -/

/-- The AVPs reported for each value of `Required-Access-Info`. -/
def requiredInfoAvps (d : AccessData) : RequiredAccessInfo → List String
  | .userLocation =>
    accessDataAvps { d with timeZone := none } true ++
      accessExtraAvps { d with satelliteId := none }
  | .msTimeZone => if d.timeZone.isSome then ["3GPP-MS-TimeZone"] else []
  | .ueSatInfo => if d.satelliteId.isSome then ["Serving-Satellite-Identity"] else []

/-- User location: the location (or PLMN) with NID, the TWAN identifier, the local address
and the ports, as available. -/
@[req "REQ-29214-5.3.34-001"]
theorem location_report (d : AccessData) (h : d.userLocation.isSome = true) :
    "3GPP-User-Location-Info" ∈ requiredInfoAvps d .userLocation := by
  simp [requiredInfoAvps, accessDataAvps, h]

@[req "REQ-29214-5.3.34-002"]
theorem timezone_report (d : AccessData) (h : d.timeZone.isSome = true) :
    requiredInfoAvps d .msTimeZone = ["3GPP-MS-TimeZone"] := by
  simp [requiredInfoAvps, h]

@[req "REQ-29214-5.3.34-003"]
theorem satellite_report (d : AccessData) (h : d.satelliteId.isSome = true) :
    requiredInfoAvps d .ueSatInfo = ["Serving-Satellite-Identity"] := by
  simp [requiredInfoAvps, h]

/-! ## Health of the core network functions (clause 4.4.6.10) -/

/-- The answer of the PCEF about the recovery of a session. -/
inductive PcefRecovery where
  | noAnswer
  | unknownSession
  | restoring
  | notRestoring
  deriving DecidableEq, Repr

/-- What the PCRF tells the AF: a RAR with the recovery status, or, with PCEF failure
detection, an abort. -/
inductive HealthReport where
  | rar (status : RecoveryStatus)
  | asr (cause : AbortCause)
  deriving DecidableEq, Repr

-- see AMB-2921403
@[req "REQ-29214-4.4.6.9-009" "REQ-29214-4.4.6.9-010" "REQ-29214-4.4.6.9-011"
  "REQ-29214-4.4.6.9-012"]
def healthReport (failureDetection useAbort : Bool) : PcefRecovery → HealthReport
  | .noAnswer | .unknownSession =>
    if failureDetection && useAbort then .asr .pcefFailure else .rar .sessionNotFound
  | .restoring => .rar .restorationTriggered
  | .notRestoring => .rar .restorationNotTriggered

/-- Without the detection feature an unknown session is always reported with
`SESSION_NOT_FOUND`. -/
theorem healthReport_unknown (u : Bool) :
    healthReport false u .unknownSession = .rar .sessionNotFound := rfl

/-- The AF then releases the Rx session with a Session-Termination-Request. -/
@[req "REQ-29214-4.4.6.9-013"]
def afAfterHealthReport : HealthReport → AfEvent
  | .rar _ => .release
  | .asr _ => .abort

/-- The request of the health information: an initial AAR with the event and the binding
information. -/
@[req "REQ-29214-4.4.6.9-004" "REQ-29214-4.4.6.9-005" "REQ-29214-4.4.6.9-006"]
def healthRequest (address : Option Nat) (apn domain subscriber : Option String) : AaRequest :=
  { specificActions := [.cnHealthMonitor], framedIp := address, calledStationId := apn
    ipDomainId := domain, subscriptionId := subscriber }

theorem healthRequest_subscribes (a : Option Nat) (p d i : Option String) :
    SpecificAction.cnHealthMonitor ∈ (healthRequest a p d i).specificActions := by
  simp [healthRequest]

/-- With `CnHealthMonitor` the PCRF binds the session and asks the PCEF to report and to give
the recovery priority. -/
@[req "REQ-29214-4.4.6.9-003" "REQ-29214-4.4.6.9-007" "REQ-29214-4.4.6.9-008"]
def healthSetup (featureSupported : Bool) (bound : Option Nat) : Result × Bool :=
  match bound with
  | none => (.error .ipCanSessionNotAvailable, false)
  | some _ => (.success, featureSupported)

theorem healthSetup_unbound (f : Bool) :
    healthSetup f none = (.error .ipCanSessionNotAvailable, false) := rfl

end FiveGLean.TS29214
