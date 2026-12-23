/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Accuracy
import FiveGLean.TS23288.Analytics.Abnormal
import FiveGLean.TS23288.Analytics.Experience
import FiveGLean.TS23288.Analytics.Load
import FiveGLean.TS23288.Analytics.Mobility
import FiveGLean.TS23288.Analytics.Radio
import FiveGLean.TS23288.Architecture
import FiveGLean.TS23288.Exposure
import FiveGLean.TS23288.MlModel
import FiveGLean.TS23288.Roaming
import FiveGLean.TS23288.Vfl

/-!
# TS 23.288: contents of the requests and subscriptions

The parameter lists of the analytics requests of clause 6, of the exposure service (6.1.3), of
the roaming exchange (6.1.5), of ML model provisioning and training (6.2A, 6.2F, 6.2H) and the
behaviour that some of these parameters trigger: notification schedules, accuracy thresholds,
pause and resume, and the use of a transferred analytics context.
-/

namespace FiveGLean.TS23288.RequestContents

open FiveGLean.Spec FiveGLean.TS23288

@[req "REQ-23288-4.1-016"]
theorem vertical_federated_learning_listed :
    Functionality.verticalFederatedLearning ∈ allFunctionalities := by decide

/-! ## Notification schedules (clause 5.5) -/

/-- Exact time based notification: one notification every `period`, events or not. -/
@[req "REQ-23288-5.5-096"]
def exactTime (period n : Nat) : Nat := n * period

/-- Increasing time window based notification: the first immediately, then after `step`, then
after `2 * step`, and so on. -/
@[req "REQ-23288-5.5-097"]
def increasingTime (step : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => increasingTime step n + (n + 1) * step

theorem increasing_window_grows (step n : Nat) :
    increasingTime step (n + 1) - increasingTime step n = (n + 1) * step := by
  simp [increasingTime]

/-- The example of the clause: immediately, then after 5, 10 and 15 minutes. -/
example : [0, 1, 2, 3].map (increasingTime 5) = [0, 5, 15, 30] := by decide

/-! ## Accuracy information and pause in analytics exposure (clause 6.1.3) -/

/-- The "Analytics Accuracy Request information" of a subscription. -/
structure AccuracyRequest where
  /-- Time window of the accuracy information the consumer considers. -/
  window : Option (Int × Int) := none
  periodicity : Option Nat := none
  threshold : Option Nat := none
  /-- Minimal number of outputs on which the accuracy is determined. -/
  minOutputs : Option Nat := none
  updatedAnalyticsFlag : Bool := false
  correctionPeriod : Option Nat := none
  deriving DecidableEq, Repr

/-- What the NWDAF may send. -/
inductive AccuracyAction where
  | output
  | accuracyValue
  | stopConsumption
  | updatedAnalytics
  deriving DecidableEq, Repr

/-- Accuracy information is requested: the NWDAF provides it. -/
@[req "REQ-23288-6.1.3-025"]
def accuracyRequested (r : Option AccuracyRequest) : Bool := r.isSome

/-- Only information generated within the time window is considered. -/
@[req "REQ-23288-6.1.3-026"]
def considered (r : AccuracyRequest) (generated : Int) : Bool :=
  r.window.all fun w => w.1 ≤ generated && generated ≤ w.2

/-- Periodic reporting of the accuracy information. -/
@[req "REQ-23288-6.1.3-027"]
def periodicReportDue (r : AccuracyRequest) (sinceLast : Nat) : Bool :=
  r.periodicity.any (· ≤ sinceLast)

/-- The actions allowed for a determined accuracy value. Below the threshold the updated
analytics need the consumer's flag. -/
@[req "REQ-23288-6.1.3-028" "REQ-23288-6.1.3-029"]
def allowedActions (r : AccuracyRequest) (value : Nat) : List AccuracyAction :=
  match r.threshold with
  | none => [.output, .accuracyValue]
  | some t =>
    if t < value then [.output, .accuracyValue]
    else .stopConsumption :: .accuracyValue ::
      (if r.updatedAnalyticsFlag then [.updatedAnalytics] else [])

/-- With an insufficient accuracy no plain output is provided. -/
theorem insufficient_no_output (r : AccuracyRequest) (t v : Nat) (ht : r.threshold = some t)
    (h : ¬ t < v) : AccuracyAction.output ∉ allowedActions r v := by
  cases hf : r.updatedAnalyticsFlag <;> simp [allowedActions, ht, h, hf]

/-- The accuracy is determined only once enough outputs have been provided. -/
@[req "REQ-23288-6.1.3-030"]
def accuracyDeterminable (r : AccuracyRequest) (outputs : Nat) : Bool :=
  r.minOutputs.all (· ≤ outputs)

/-- Updated analytics need the flag and a generation time within the window. -/
@[req "REQ-23288-6.1.3-031"]
def mayUpdate (r : AccuracyRequest) (generated : Int) : Bool :=
  r.updatedAnalyticsFlag && considered r generated

/-- The consumer accepts updated analytics within the correction time period. -/
@[req "REQ-23288-6.1.3-032"]
def acceptsUpdate (r : AccuracyRequest) (delay : Nat) : Bool :=
  r.correctionPeriod.all (delay ≤ ·)

/-- A subscription whose notifications may be paused without unsubscribing. -/
structure PausableSubscription where
  analytics : AnalyticsId
  paused : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-23288-6.1.3-033"]
def pause (s : PausableSubscription) : PausableSubscription := { s with paused := true }

@[req "REQ-23288-6.1.3-034"]
def resume (s : PausableSubscription) : PausableSubscription := { s with paused := false }

/-- Outputs are notified only while the subscription is not paused. -/
def notifies (s : PausableSubscription) : Bool := !s.paused

theorem pause_stops_and_keeps (s : PausableSubscription) :
    notifies (pause s) = false ∧ (pause s).analytics = s.analytics := ⟨rfl, rfl⟩

theorem resume_restores (s : PausableSubscription) : notifies (resume (pause s)) = true := rfl

/-- QoS parameter sets and the requested QoE only go with "QoS and Policy Assistance". -/
@[req "REQ-23288-6.1.3-035"]
def qosAssistanceParametersOk (a : AnalyticsId) (qosSets : List String)
    (requestedQoE : Option Nat) : Bool :=
  (qosSets.isEmpty && requestedQoE.isNone) || a == .qosPolicyAssistance

/-! ## Roaming analytics (clauses 6.1.5.3 and 6.1.5.4) -/

/-- Outcome of the H-RE-NWDAF for an analytics request about outbound roamers. -/
inductive HomeOutcome where
  /-- Rejected towards the consumer with a cause. -/
  | rejected (cause : String)
  /-- Forwarded to the V-RE-NWDAF, naming only the outbound roamers. -/
  | forwarded (vreNwdaf : String) (targets : List String)
  | noVisitedNwdaf
  deriving DecidableEq, Repr

/-- The H-RE-NWDAF checks user consent and the roaming agreement, discovers the V-RE-NWDAF
and forwards the request for the outbound roaming users. -/
@[req "REQ-23288-6.1.5.3-010" "REQ-23288-6.1.5.3-011" "REQ-23288-6.1.5.3-012"
  "REQ-23288-6.1.5.3-013"]
def homeHandle (consent agreement : Bool) (discovered : Option String)
    (targets outbound : List String) : HomeOutcome :=
  if !consent then .rejected "user consent missing"
  else if !agreement then .rejected "roaming agreement does not allow it"
  else match discovered with
    | none => .noVisitedNwdaf
    | some v => .forwarded v (targets.filter outbound.contains)

/-- Only outbound roaming users are named towards the VPLMN. -/
@[req "REQ-23288-6.1.5.3-014"]
theorem forwarded_only_outbound {c a d t o v ts}
    (h : homeHandle c a d t o = .forwarded v ts) : ∀ u ∈ ts, u ∈ o := by
  unfold homeHandle at h
  split at h
  · cases h
  split at h
  · cases h
  cases d with
  | none => cases h
  | some w =>
    cases h
    intro u hu
    simpa using (List.mem_filter.mp hu).2

/-- The V-RE-NWDAF checks the agreement again; the rejection is relayed to the consumer. -/
@[req "REQ-23288-6.1.5.3-015"]
def visitedDecision (agreement : Bool) : Option String :=
  if agreement then none else some "roaming agreement does not allow it"

/-- The filter information of a roaming exchange, besides the analytics ID. -/
structure RoamingFilters where
  mappedSnssai : Option String := none
  areaInHplmn : List String := []
  vplmnId : Option String := none
  areaInVplmn : List String := []
  hplmnSnssai : Option String := none
  otherFilters : List (String × String) := []
  nfIds : List String := []
  otherParameters : List (String × String) := []
  deriving DecidableEq, Repr

/-- The request from the VPLMN side towards the HPLMN: the HPLMN names and areas. -/
@[req "REQ-23288-6.1.5.4-013" "REQ-23288-6.1.5.4-014" "REQ-23288-6.1.5.4-015"
  "REQ-23288-6.1.5.4-016"]
def towardsHplmn (f : RoamingFilters) (vplmn : String) : RoamingFilters :=
  { f with vplmnId := some vplmn }

theorem towardsHplmn_keeps_areas (f : RoamingFilters) (v : String) :
    (towardsHplmn f v).areaInHplmn = f.areaInHplmn ∧
      (towardsHplmn f v).areaInVplmn = f.areaInVplmn ∧
      (towardsHplmn f v).mappedSnssai = f.mappedSnssai := ⟨rfl, rfl, rfl⟩

/-- The request from the HPLMN side towards the VPLMN: HPLMN S-NSSAI, the other filters that
apply in the VPLMN, the NFs serving the roaming UEs and other parameters. -/
@[req "REQ-23288-6.1.5.4-017" "REQ-23288-6.1.5.4-018" "REQ-23288-6.1.5.4-019"
  "REQ-23288-6.1.5.4-020"]
def towardsVplmn (f : RoamingFilters) (snssai : Option String) (nfs : List String)
    (applicable : String → Bool) : RoamingFilters :=
  { f with
    hplmnSnssai := snssai
    nfIds := nfs
    otherFilters := f.otherFilters.filter (applicable ·.1)
    otherParameters := f.otherParameters.filter (applicable ·.1) }

theorem towardsVplmn_applicable (f s n a) :
    ∀ p ∈ (towardsVplmn f s n a).otherFilters, a p.1 = true := by
  intro p hp
  exact (List.mem_filter.mp hp).2

/-! ## Analytics context transfer (clause 6.1B.3) -/

/-- What the analytics context of a transferred subscription indicates. -/
structure TransferredContext where
  modelAccuracy : Bool := false
  dataSources : List String := []
  /-- NWDAFs that collectively serve the subscription, with aggregation metadata. -/
  aggregatedNwdafs : List String := []
  deriving DecidableEq, Repr

/-- What the target NWDAF does with it. -/
inductive ContextAction where
  | registerForAccuracyAtMtlf
  | subscribeData (source : String)
  | subscribeOutput (nwdaf : String)
  deriving DecidableEq, Repr

@[req "REQ-23288-6.1B.3-006" "REQ-23288-6.1B.3-007" "REQ-23288-6.1B.3-008"]
def contextActions (c : TransferredContext) : List ContextAction :=
  (if c.modelAccuracy then [.registerForAccuracyAtMtlf] else []) ++
    c.dataSources.map .subscribeData ++ c.aggregatedNwdafs.map .subscribeOutput

theorem contextActions_subscribes_all (c : TransferredContext) :
    (∀ s ∈ c.dataSources, ContextAction.subscribeData s ∈ contextActions c) ∧
      (∀ n ∈ c.aggregatedNwdafs, ContextAction.subscribeOutput n ∈ contextActions c) := by
  constructor <;> intro x hx <;> simp [contextActions, hx]

/-! ## ML model provisioning (clause 6.2A.2) -/

/-- The rest of the "ML Model Provisioning" input parameters. -/
structure ProvisionParameters where
  interoperability : Option String := none
  modelFilter : List (String × String) := []
  targets : Target := .anyUe
  representativeRatio : Option Nat := none
  targetPeriod : Option Period := none
  inputData : List (String × Option Nat) := []
  dataSources : List String := []
  maxModels : Option Nat := none
  modelId : Option String := none
  reporting : Option Nat := none
  notificationTarget : Option (String × String) := none
  multipleModels : Bool := false
  accuracyLevels : List String := []
  neededBy : Option Int := none
  desiredMetric : Option String := none
  monitoringMode : Option String := none
  accuracyThreshold : Option Nat := none
  datasetTag : Option (String × String) := none
  deriving Repr

/-- The interoperability information is vendor specific: it is passed on unchanged and only
compared between vendors that agreed on it. -/
@[req "REQ-23288-6.2A.2-008" "REQ-23288-6.2A.2-009"]
def interoperable (offered : Option String) (accepted : List String) : Bool :=
  offered.all accepted.contains

/-- The parameter types of the model filter information are those of the analytics filter
information. -/
@[req "REQ-23288-6.2A.2-010" "REQ-23288-6.2A.2-011"]
def modelFilterOk (analyticsFilterTypes : List String) (p : ProvisionParameters) : Bool :=
  p.modelFilter.all fun x => analyticsFilterTypes.contains x.1

/-- The representative ratio only applies to a target group. -/
@[req "REQ-23288-6.2A.2-012" "REQ-23288-6.2A.2-013"]
def targetOk (p : ProvisionParameters) : Bool :=
  p.representativeRatio.isNone ||
    (match p.targets with | .groups _ => true | _ => false)

/-- The target period is an interval of actual times. -/
@[req "REQ-23288-6.2A.2-014" "REQ-23288-6.2A.2-015"]
def periodOk (p : ProvisionParameters) : Bool := p.targetPeriod.all fun t => t.start ≤ t.stop

/-- The inputs expected to be used come with their granularity, and their sources with them. -/
@[req "REQ-23288-6.2A.2-016" "REQ-23288-6.2A.2-017"]
def describeInputs (inputs : List (String × Option Nat)) (sources : List String)
    (p : ProvisionParameters) : ProvisionParameters :=
  { p with inputData := inputs, dataSources := sources }

/-- At most the requested number of models is provided. -/
@[req "REQ-23288-6.2A.2-018" "REQ-23288-6.2A.2-019"]
def selectModels (p : ProvisionParameters) (available : List String) : List String :=
  let wanted := match p.modelId with
    | some m => available.filter (· == m)
    | none => available
  match p.maxModels with
  | none => wanted
  | some n => wanted.take n

theorem selectModels_le (p : ProvisionParameters) (a : List String) (n : Nat)
    (h : p.maxModels = some n) : (selectModels p a).length ≤ n := by
  simp only [selectModels, h, List.length_take]
  exact Nat.min_le_left _ _

/-- A subscription carries the reporting parameters and the notification target with its
correlation identifier. -/
@[req "REQ-23288-6.2A.2-020" "REQ-23288-6.2A.2-021"]
def subscriptionOk (p : ProvisionParameters) : Bool := p.notificationTarget.isSome

/-- Several models, the accuracy levels of interest and the time they are needed. -/
@[req "REQ-23288-6.2A.2-022" "REQ-23288-6.2A.2-023" "REQ-23288-6.2A.2-024"
  "REQ-23288-6.2A.2-025"]
def wantedModel (p : ProvisionParameters) (level : String) (readyAt : Int)
    (metric : String) : Bool :=
  (p.accuracyLevels.isEmpty || p.accuracyLevels.contains level) &&
    p.neededBy.all (readyAt ≤ ·) && p.desiredMetric.all (· == metric)

/-- Accuracy reports are periodic, or due when the accuracy crosses the threshold. -/
@[req "REQ-23288-6.2A.2-026" "REQ-23288-6.2A.2-027" "REQ-23288-6.2A.2-028"]
def modelReportDue (threshold : Option Nat) (periodReached : Bool)
    (previous current : Nat) : Bool :=
  match threshold with
  | none => periodReached
  | some t => decide (previous < t) != decide (current < t)

theorem modelReport_stable (t a : Nat) (b : Bool) : modelReportDue (some t) b a a = false := by
  simp [modelReportDue]

/-- A monitoring mode or threshold also triggers the accuracy monitoring of the model
provisioned to the AnLF. -/
@[req "REQ-23288-6.2A.2-029"]
def monitoringTriggered (p : ProvisionParameters) : Bool :=
  p.monitoringMode.isSome || p.accuracyThreshold.isSome

/-- Stored inference data for retraining: the DataSetTag with its ADRF, and in a
modification the model it belongs to. -/
@[req "REQ-23288-6.2A.2-030" "REQ-23288-6.2A.2-031"]
def retrainingData (modification : Bool) (p : ProvisionParameters) :
    Option (String × String) × Option String :=
  (p.datasetTag, if modification && p.datasetTag.isSome then p.modelId else none)

/-! ## ML model training (clauses 6.2F.2 and 6.2H.3) -/

/-- The federated learning parameters of a training request. -/
structure FederatedTraining where
  modelId : Option String := none
  preparation : Bool := false
  accuracyCheck : Bool := false
  correlationId : Option String := none
  dataAvailability : Option Nat := none
  deriving DecidableEq, Repr

/-- The correlation identifier is present when the service is used for federated
learning. -/
@[req "REQ-23288-6.2F.2-024" "REQ-23288-6.2F.2-027" "REQ-23288-6.2F.2-028"]
def federatedOk (federated : Bool) (t : FederatedTraining) : Bool :=
  !federated || t.correlationId.isSome

/-- Preparation or execution; the accuracy check tests the global model on the local data. -/
@[req "REQ-23288-6.2F.2-025" "REQ-23288-6.2F.2-026"]
def clientStep (t : FederatedTraining) : List String :=
  (if t.preparation then ["prepare"] else ["execute"]) ++
    (if t.accuracyCheck then ["calculate accuracy on local data"] else [])

/-- A client is selected only if it meets the data availability requirement. -/
@[req "REQ-23288-6.2F.2-029" "REQ-23288-6.2F.2-030"]
def selectClients (required : Option Nat) (clients : List (String × Nat)) : List String :=
  (clients.filter fun c => required.all (· ≤ c.2)).map (·.1)

/-- The messages of the vertical federated learning training. -/
structure VflTrainingExtras where
  /-- Time at which training restarts, given when training is terminated. -/
  restartTime : Option Int := none
  /-- External NWDAF identifier or AF identifier of the client, only on `Nnef_VFLTraining`. -/
  externalClientId : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2H.3-023" "REQ-23288-6.2H.3-024"]
def vflExtrasOk (terminating viaNef : Bool) (e : VflTrainingExtras) : Bool :=
  (terminating || e.restartTime.isNone) && (viaNef || e.externalClientId.isNone)

/-! ## Slice load level (clause 6.3.1) -/

/-- The optional parameters of a "Load level information" request. -/
structure SliceLoadParameters extends SliceLoadRequest where
  targetPlmn : Option String := none
  mappedSnssai : Option String := none
  nfTypes : List Nf := []
  loadThreshold : Option Nat := none

/-- The roaming parameters only exist in roaming cases, the mapped S-NSSAI only for a consumer
in the VPLMN, and the maximum number of objects only when no NSI ID is indicated. -/
@[req "REQ-23288-6.3.1-005" "REQ-23288-6.3.1-006" "REQ-23288-6.3.1-007"
  "REQ-23288-6.3.1-011"]
def SliceLoadParameters.ok (roaming consumerInVplmn : Bool) (r : SliceLoadParameters) : Bool :=
  r.toSliceLoadRequest.ok && (roaming || r.targetPlmn.isNone) &&
    ((roaming && consumerInVplmn) || r.mappedSnssai.isNone) &&
    (r.nsiId.isNone || r.maxObjects.isNone)

theorem SliceLoadParameters.no_maximum_with_nsi (a b : Bool) (r : SliceLoadParameters)
    (h : r.ok a b = true) (hn : r.nsiId.isSome = true) : r.maxObjects = none := by
  simp only [SliceLoadParameters.ok, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h2 | h2
  · cases hx : r.nsiId <;> simp_all
  · simpa using h2

/-- The area of interest, the NF types, the load level threshold and the period filter the
slices reported. -/
@[req "REQ-23288-6.3.1-008" "REQ-23288-6.3.1-009" "REQ-23288-6.3.1-010"
  "REQ-23288-6.3.1-012"]
def sliceReported (r : SliceLoadParameters) (area : String) (nf : Nf) (load : Nat)
    (at_ : Int) : Bool :=
  (r.areas.isEmpty || r.areas.contains area) && (r.nfTypes.isEmpty || r.nfTypes.contains nf) &&
    r.loadThreshold.all (· ≤ load) && r.period.start ≤ at_ && at_ ≤ r.period.stop

/-! ## Observed service experience (clause 6.4.1) -/

/-- The mapped S-NSSAI identifies the slice in the HPLMN and is used by a consumer in the
VPLMN. -/
@[req "REQ-23288-6.4.1-028"]
def mappedSnssaiUsable (consumerInVplmn : Bool) (mapped : Option String) : Bool :=
  consumerInVplmn || mapped.isNone

/-- When the NWDAF cannot differentiate, it delivers both the application and the network
slice experience. -/
@[req "REQ-23288-6.4.1-029"]
def deliveredKinds (differentiable : Bool) (r : ExperienceRequest) : List ExperienceOutput :=
  if differentiable then r.outputs else [.application, .slice]

@[req "REQ-23288-6.4.1-030" "REQ-23288-6.4.1-031" "REQ-23288-6.4.1-032"]
theorem path_rat_and_session_experience (r : ExperienceRequest) (h : r.appIds ≠ []) :
    (r.upPaths ≠ [] → ExperienceOutput.edgeAppOverUpPath ∈ deliveredKinds true r) ∧
      (r.ratTypes ≠ [] → ExperienceOutput.overRatOrFrequency ∈ deliveredKinds true r) ∧
      (r.pduSessions ≠ [] → ExperienceOutput.overPduSession ∈ deliveredKinds true r) := by
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩ <;>
    simp [deliveredKinds, ExperienceRequest.outputs, h, hp]

/-! ## Network performance (clause 6.6.1) -/

/-- A request for "Network Performance". -/
structure NetworkPerformanceRequest extends Request where
  /-- Overall, GBR or delay-critical GBR traffic; overall when absent. -/
  trafficType : Option String := none

/-- The criteria by which the output list can be ordered. -/
@[req "REQ-23288-6.6.1-010" "REQ-23288-6.6.1-011"]
def networkPerformanceCriteria : List String :=
  ["number of UEs", "communication performance", "mobility performance"]

/-- The area is mandatory for any UE and the spatial granularity needs an area; accuracy per
subset, ordering, thresholds and notification data follow the common checks. -/
@[req "REQ-23288-6.6.1-012" "REQ-23288-6.6.1-015" "REQ-23288-6.6.1-016"]
def NetworkPerformanceRequest.ok (r : NetworkPerformanceRequest) : Bool :=
  r.toRequest.common networkPerformanceCriteria &&
    (!r.target.isAnyUe || !r.areas.isEmpty) &&
    (r.spatialGranularity.isNone || !r.areas.isEmpty)

theorem NetworkPerformanceRequest.thresholds_only_in_subscription
    (r : NetworkPerformanceRequest) (h : r.ok = true) (hs : r.subscription = false) :
    r.thresholds = [] := by
  simp only [NetworkPerformanceRequest.ok, Bool.and_eq_true] at h
  exact Request.common_thresholds h.1.1 hs

/-- Subsets, preferred accuracy (also per subset), and the maximum number of objects restrict
the output; the period is the one asked. -/
@[req "REQ-23288-6.6.1-007" "REQ-23288-6.6.1-008" "REQ-23288-6.6.1-009"
  "REQ-23288-6.6.1-013"]
def NetworkPerformanceRequest.output {α} (r : NetworkPerformanceRequest)
    (items : List (String × α)) : List (String × α) :=
  items.filter fun i => r.subsets.isEmpty || r.subsets.contains i.1

@[req "REQ-23288-6.6.1-014"]
def NetworkPerformanceRequest.limited {α} (r : NetworkPerformanceRequest) (l : List α) :
    List α := limitObjects r.maxObjects l

/-! ## UE mobility (clause 6.7.2.1) -/

/-- The optional parameters of a "UE Mobility" request beyond `MobilityRequest`. -/
structure MobilityParameters extends MobilityRequest where
  /-- Preferred orientation: "horizontal", "vertical" or "both". -/
  orientation : Option String := none
  /-- Also report the last known location with its time. -/
  lastKnown : Bool := false

/-- With visited areas of interest only UEs that are now in the area and were, in the target
period, in at least one visited area are considered. -/
@[req "REQ-23288-6.7.2.1-010"]
def inScope (aoi visited : List String) (current : String) (history : List String) : Bool :=
  aoi.contains current && (visited.isEmpty || history.any visited.contains)

theorem inScope_visited {aoi v c h} (hv : v ≠ []) (hs : inScope aoi v c h = true) :
    ∃ a ∈ h, a ∈ v := by
  simp only [inScope, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff,
    List.any_eq_true] at hs
  obtain ⟨_, hs | ⟨a, ha, hav⟩⟩ := hs
  · exact absurd hs hv
  · exact ⟨a, ha, by simpa using hav⟩

/-- The thresholds that a movement of straight line distance `distance` exceeds; the consumer
may give several. -/
@[req "REQ-23288-6.7.2.1-011" "REQ-23288-6.7.2.1-012"]
def exceededThresholds (thresholds : List Nat) (distance : Nat) : List Nat :=
  thresholds.filter (· < distance)

theorem exceeded_lt {t d x} (h : x ∈ exceededThresholds t d) : x < d := by
  simpa using (List.mem_filter.mp h).2

/-- The requested subsets, the maximum number of objects, the accuracy and the period. -/
@[req "REQ-23288-6.7.2.1-013" "REQ-23288-6.7.2.1-014" "REQ-23288-6.7.2.1-015"
  "REQ-23288-6.7.2.1-016"]
def MobilityParameters.ok (now : Int) (r : MobilityParameters) : Bool :=
  r.toMobilityRequest.ok now &&
    r.orientation.all ["horizontal", "vertical", "both"].contains

/-- Accuracy per subset is only given for requested subsets. -/
@[req "REQ-23288-6.7.2.1-017"]
theorem MobilityParameters.subset_accuracy (now : Int) (r : MobilityParameters)
    (h : r.ok now = true) : r.toRequest.subsetAccuracyOk = true := by
  simp only [MobilityParameters.ok, MobilityRequest.ok, Request.common,
    Bool.and_eq_true] at h
  exact h.1.1.1.2

/-- The order of the time slot entries is ascending or descending start time. -/
@[req "REQ-23288-6.7.2.1-018"]
def orderSlots (d : Direction) (starts : List Nat) : List Nat := orderBy id d starts

/-- Granularity of location (TA, cell, longitude and latitude), orientation, spatial and
temporal granularity. -/
@[req "REQ-23288-6.7.2.1-019" "REQ-23288-6.7.2.1-020" "REQ-23288-6.7.2.1-021"]
def MobilityParameters.resolution (r : MobilityParameters) :
    LocationGranularity × Option String × Option Nat × Option Nat :=
  (r.granularity.getD .cell, r.orientation, r.spatialGranularity, r.temporalGranularity)

/-- Notification identifiers in a subscription, and the last known location with its time
when asked. -/
@[req "REQ-23288-6.7.2.1-022" "REQ-23288-6.7.2.1-023"]
def MobilityParameters.lastLocation (r : MobilityParameters)
    (history : List (Int × String)) : Option (Int × String) :=
  if r.lastKnown then history.getLast? else none

/-! ## UE communication (clause 6.7.4.1) and abnormal behaviour (clause 6.7.5.1) -/

/-- The filter of a communication behaviour request: area of interest, S-NSSAI, DNN and
application. -/
structure BehaviourFilter where
  areas : List String := []
  snssais : List String := []
  dnns : List String := []
  apps : List String := []
  deriving DecidableEq, Repr

/-- An item matches a filter when every given list contains its value. -/
@[req "REQ-23288-6.7.4.1-007" "REQ-23288-6.7.4.1-008" "REQ-23288-6.7.4.1-009"
  "REQ-23288-6.7.4.1-010"]
def BehaviourFilter.matches (f : BehaviourFilter) (area snssai dnn app : String) : Bool :=
  (f.areas.isEmpty || f.areas.contains area) && (f.snssais.isEmpty || f.snssais.contains snssai) &&
    (f.dnns.isEmpty || f.dnns.contains dnn) && (f.apps.isEmpty || f.apps.contains app)

/-- The target period, the subsets, the maximum number of objects and, in a subscription, the
notification identifiers. -/
@[req "REQ-23288-6.7.4.1-006" "REQ-23288-6.7.4.1-011" "REQ-23288-6.7.4.1-012"
  "REQ-23288-6.7.4.1-013"]
def communicationRequestOk (r : Request) : Bool :=
  r.notificationOk && r.subsetAccuracyOk && r.period.start ≤ r.period.stop

/-- The maximum number of SUPIs limits each object. -/
@[req "REQ-23288-6.7.5.1-017"]
def limitSupis (r : Request) (objects : List (List String)) : List (List String) :=
  (limitObjects r.maxObjects objects).map (limitObjects r.maxSupis)

@[req "REQ-23288-6.7.5.1-018"]
def abnormalNotificationOk (r : AbnormalRequest) : Bool := r.toRequest.notificationOk

/-! ## User data congestion (clause 6.8.1) -/

/-- The ordering criteria of user data congestion: the applicable time window, chronological
or reverse, or the network status indication. -/
@[req "REQ-23288-6.8.1-013" "REQ-23288-6.8.1-014"]
def congestionCriteria : List String :=
  ["applicable time window", "network status indication"]

@[req "REQ-23288-6.8.1-008" "REQ-23288-6.8.1-009" "REQ-23288-6.8.1-010"]
theorem congestion_any_ue_needs_area (r : CongestionRequest) (h : r.ok = true)
    (ht : r.target = .anyUe) : r.areas ≠ [] := by
  simp only [CongestionRequest.ok, ht, Bool.and_eq_true] at h
  simpa [List.isEmpty_iff] using h.2

/-- Reporting threshold on the network status indication, accuracy and maximum number of
objects. -/
@[req "REQ-23288-6.8.1-011" "REQ-23288-6.8.1-012" "REQ-23288-6.8.1-015"]
def congestionReport (r : CongestionRequest) (levels : List (String × Nat)) :
    List (String × Nat) :=
  limitObjects r.maxObjects
    (levels.filter fun l => r.thresholds.isEmpty || r.thresholds.any (· ≤ l.2))

/-- The period may lie in the past or in the future; temporal granularity and notification
identifiers accompany it. -/
@[req "REQ-23288-6.8.1-016" "REQ-23288-6.8.1-017" "REQ-23288-6.8.1-018"]
def congestionPeriodKind (now : Int) (r : CongestionRequest) : Option String :=
  if r.period.isStatistics now then some "statistics"
  else if r.period.isPrediction now then some "predictions"
  else none

end FiveGLean.TS23288.RequestContents
