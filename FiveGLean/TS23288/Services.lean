/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Accuracy
import FiveGLean.TS23288.Collection
import FiveGLean.TS23288.Federated
import FiveGLean.TS23288.Transfer
import FiveGLean.TS23288.Vfl

/-!
# TS 23.288 clauses 7 to 12: service descriptions

The parameters of the Nnwdaf, Ndccf, Nmfaf, Naf and Nnef service operations. The stage 3
encodings of the Nnwdaf services are those of TS 29.520.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## Nnwdaf services (clause 7) -/

/-- Observed service experience covers a slice or an application, for a UE, a group or any
UE; a slice experience may come from one, several or all of its applications. -/
@[req "REQ-23288-7.1-001" "REQ-23288-7.1-002" "REQ-23288-7.1-003"]
def experienceSources (applications all : List String) : List String :=
  if applications.isEmpty then all else applications

/-- A QoS change report: for statistics the place, time and crossed thresholds; for
predictions the place, time and thresholds that may be crossed. -/
@[req "REQ-23288-7.1-004"]
structure QosChange where
  location : String
  time : Int
  crossedThresholds : List Int
  predicted : Bool
  deriving DecidableEq, Repr

/-- An analytics notification. -/
structure AnalyticsNotification where
  outputs : List (AnalyticsId × List (String × String)) := []
  oldCorrelationId : Option Nat := none
  newCorrelationId : Option Nat := none
  deriving DecidableEq, Repr

/-- The analytics tuples are present when output is reported; the change correlation ID and
the new ID are present when the notification announces a new subscription correlation
ID. -/
@[req "REQ-23288-7.2.4-001" "REQ-23288-7.2.4-002" "REQ-23288-7.2.4-003"]
def analyticsNotification (outputs : List (AnalyticsId × List (String × String)))
    (reassigned : Option (Nat × Nat)) : AnalyticsNotification :=
  { outputs := outputs, oldCorrelationId := reassigned.map (·.1),
    newCorrelationId := reassigned.map (·.2) }

theorem analyticsNotification_change (o r) :
    ((analyticsNotification o r).oldCorrelationId.isSome = r.isSome) ∧
      ((analyticsNotification o r).newCorrelationId.isSome = r.isSome) := by
  cases r <;> simp [analyticsNotification]

/-- Kinds of the subscription transfer operation. -/
inductive TransferType where
  | prepare
  | transfer
  | cancel
  deriving DecidableEq, Repr

/-- The parameters of the transfer operation. -/
structure TransferParameters where
  analyticsInputs : Option String := none
  activeSources : List String := []
  mtlfIds : List String := []
  modelAddresses : List String := []
  consumerId : Option String := none
  contextIds : List String := []
  correlationId : Option Nat := none
  deriving DecidableEq, Repr

/-- Preparation provides all the inputs of clause 6.1.3; optional source, model, consumer and
context parameters may be given; an unprepared transfer provides the same; a cancel provides
the subscription correlation ID. -/
@[req "REQ-23288-7.2.5-001" "REQ-23288-7.2.5-002" "REQ-23288-7.2.5-008"]
def TransferParameters.complete (t : TransferType) (prepared : Bool)
    (p : TransferParameters) : Bool :=
  match t with
  | .prepare => p.analyticsInputs.isSome
  | .transfer => prepared || p.analyticsInputs.isSome
  | .cancel => p.correlationId.isSome

@[req "REQ-23288-7.2.5-003" "REQ-23288-7.2.5-004" "REQ-23288-7.2.5-005"
  "REQ-23288-7.2.5-006"]
def TransferParameters.withSources (p : TransferParameters) (sources mtlfs files : List String)
    (consumer : String) : TransferParameters :=
  { p with activeSources := sources, mtlfIds := mtlfs, modelAddresses := files,
           consumerId := some consumer }

@[req "REQ-23288-7.2.5-007" "REQ-23288-7.2.5-009" "REQ-23288-7.2.5-010"]
def TransferParameters.cancelRequest (id : Nat) (contexts : List String) : TransferParameters :=
  { correlationId := some id, contextIds := contexts }

theorem cancelRequest_complete (i c b) :
    TransferParameters.complete .cancel b (.cancelRequest i c) = true := rfl

/-! ### Data management (clauses 7.4, 7.8, 8.2) -/

/-- A data subscription: what to collect, how to deliver it, where the data is stored. -/
structure DataSubscription where
  parameters : List (String × String)
  instructions : Instructions := {}
  bulked : Bool := false
  storeInAdrf : Bool := false
  historyHolder : Option String := none
  source : Option String := none
  deriving Repr

/-- Historical or runtime data; the parameters identify the data and the instructions say how
to deliver it; bulked data may replace individual events. -/
@[req "REQ-23288-7.4.1-001" "REQ-23288-7.4.2-001" "REQ-23288-7.4.2-002"
  "REQ-23288-7.4.2-003"]
def nwdafDataSubscribe (parameters : List (String × String)) (bulked store : Bool) :
    DataSubscription :=
  { parameters := parameters, bulked := bulked, storeInAdrf := store }

@[req "REQ-23288-7.4.2-004" "REQ-23288-8.2.1-001" "REQ-23288-8.2.2-001"
  "REQ-23288-8.2.2-002"]
def dccfDataSubscribe (parameters : List (String × String)) (holder : Option String)
    (store : Bool) : DataSubscription :=
  { parameters := parameters, historyHolder := holder, storeInAdrf := store }

@[req "REQ-23288-8.2.2-003" "REQ-23288-8.2.2-004"]
def withSource (s : DataSubscription) (holder source : String) : DataSubscription :=
  { s with historyHolder := some holder, source := some source }

/-- A data notification: the data or fetch instructions, or a deletion alert. -/
structure DataNotification where
  fetch : Option FetchInstructions := none
  deletionAlert : Bool := false
  retrievalIndication : Bool := false
  deriving DecidableEq, Repr

/-- The consumer is told when data is to be deleted; fetch instructions carry an address,
fetch correlation IDs and a deadline; with a deletion alert the consumer may answer with a
retrieval indication. -/
@[req "REQ-23288-7.4.4-001" "REQ-23288-7.4.4-002" "REQ-23288-7.4.4-003"]
def nwdafDataNotify (f : Option FetchInstructions) (deleting : Bool) : DataNotification :=
  { fetch := f, deletionAlert := deleting }

@[req "REQ-23288-8.2.4-001" "REQ-23288-8.2.4-002" "REQ-23288-8.2.4-003"]
def dccfDataNotify (f : Option FetchInstructions) (deleting : Bool) : DataNotification :=
  nwdafDataNotify f deleting

/-- The retrieval indication is only sent after a deletion alert. -/
def retrievalIndication (n : DataNotification) (wants : Bool) : DataNotification :=
  { n with retrievalIndication := n.deletionAlert && wants }

theorem retrievalIndication_after_alert (n w)
    (h : (retrievalIndication n w).retrievalIndication = true) : n.deletionAlert = true := by
  simp only [retrievalIndication, Bool.and_eq_true] at h
  exact h.1

/-- Roaming data subscriptions carry the same parameters, instructions and bulked data. -/
@[req "REQ-23288-7.8.2-001" "REQ-23288-7.8.2-002"]
def roamingDataSubscribe (parameters : List (String × String)) (bulked : Bool) :
    DataSubscription :=
  { parameters := parameters, bulked := bulked }

@[req "REQ-23288-7.7.4-001"]
def roamingAnalyticsNotify (outputs : List (AnalyticsId × List (String × String))) :
    AnalyticsNotification :=
  { outputs := outputs }

/-! ### ML model services (clauses 7.5, 7.6, 7.9, 7.10) -/

/-- Parameters that may be given per analytics in model provision subscriptions and model
information requests; with LMF-based positioning the parameters of TS 23.273 may be added. -/
def modelParameters (lmfPositioning : Bool) : List String :=
  ["model filter information", "target of model reporting", "requested representative ratio",
    "model target period", "use case context", "inference input data", "model identifier",
    "multiple models support", "multiple model filter information",
    "model interoperability information"] ++
  (if lmfPositioning then ["TS 23.273 clause 5.18.0 parameters"] else [])

@[req "REQ-23288-7.5.2-001" "REQ-23288-7.5.2-002"]
def provisionParameters := modelParameters

@[req "REQ-23288-7.6.2-001" "REQ-23288-7.6.2-002"]
def infoRequestParameters := modelParameters

/-- A monitoring subscription: an optional correlation ID to modify it, the metrics wanted,
the reporting period and threshold, and the analytics, target and filter, which should be
those of the registration received from the AnLF. -/
structure MonitorSubscribe where
  modifies : Option Nat := none
  metrics : List String := []
  period : Option Nat := none
  threshold : Option Nat := none
  request : AccuracyRequest
  deriving Repr

@[req "REQ-23288-7.9.2-001" "REQ-23288-7.9.2-002"]
def monitorSubscribe (registered : AccuracyRequest) (metrics : List String)
    (period threshold : Option Nat) : MonitorSubscribe :=
  { metrics := metrics, period := period, threshold := threshold, request := registered }

theorem monitorSubscribe_reflects_registration (r m p t) :
    (monitorSubscribe r m p t).request = r := rfl

/-- An FL server also uses the training services to check a client's requirements and to
have the accuracy of the global model computed. -/
@[req "REQ-23288-7.10.1-001" "REQ-23288-7.10.1-002"]
def flServerUses : List String := ["requirement check", "global model accuracy"]

/-! ## Ndccf, Nmfaf and Nnwdaf context (clauses 8.3, 9) -/

/-- Contexts in the DCCF or MFAF are updated or deleted with their Transaction Reference
ID. -/
abbrev Contexts (α : Type) := List (Nat × α)

def Contexts.update {α} (c : Contexts α) (id : Nat) (v : α) : Contexts α :=
  c.map fun p => if p.1 == id then (id, v) else p

def Contexts.delete {α} (c : Contexts α) (id : Nat) : Contexts α := c.filter (·.1 != id)

@[req "REQ-23288-8.3.1-001" "REQ-23288-9.2.1-003"]
theorem Contexts.delete_gone {α} (c : Contexts α) (id : Nat) : ∀ p ∈ c.delete id, p.1 ≠ id := by
  intro p hp
  simpa [Contexts.delete] using (List.mem_filter.mp hp).2

/-- The MFAF configuration per endpoint carries the formatting and processing instructions,
for historical or runtime data. -/
@[req "REQ-23288-9.2.1-001" "REQ-23288-9.2.1-002"]
def configureEndpoints (endpoints : List String) (i : Instructions) :
    List (String × Instructions) :=
  endpoints.map (·, i)

/-- A configuration may also move MFAF UE contexts from another MFAF; the MFAF notification
information is used by the DCCF to subscribe at the data source. -/
@[req "REQ-23288-9.2.2-001" "REQ-23288-9.2.2-002"]
def transferContexts {α} (source target : Contexts α) (ids : List Nat) :
    Contexts α × Contexts α :=
  (source.filter fun p => !ids.contains p.1, target ++ source.filter fun p => ids.contains p.1)

theorem transferContexts_conserves {α} (s t : Contexts α) (ids) :
    (transferContexts s t ids).1.length + (transferContexts s t ids).2.length =
      s.length + t.length := by
  have h : ∀ l : Contexts α, (l.filter fun p => !ids.contains p.1).length +
      (l.filter fun p => ids.contains p.1).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      cases hx : ids.contains x.1 <;> simp only [List.filter_cons, hx, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, ite_true, ite_false, List.length_cons] <;> omega
  have := h s
  simp only [transferContexts, List.length_append]
  omega

/-- With a Notification Correlation ID, the MFAF sends to the ADRF using Nmfaf
notifications with that ID. -/
@[req "REQ-23288-9.2.2-003"]
def adrfNotification (correlation : Option Nat) : Option (String × Nat) :=
  correlation.map ("Nmfaf_3caDataManagement_Notify", ·)

/-- Notifications carry data or analytics, or an indication that they are available; to be
fetched data come with an address, fetch IDs and a deadline; they may be triggered by a
configuration request. -/
@[req "REQ-23288-9.3.1-001" "REQ-23288-9.3.2-001" "REQ-23288-9.4.1-001"]
def mfafNotify (configured : Bool) (f : Option FetchInstructions) : Option DataNotification :=
  if configured then some { fetch := f } else none

/-! ## Naf and Nnef inference services (clauses 11 and 12) -/

/-- The inference notification carries the analytics tuples whenever output is reported. -/
@[req "REQ-23288-11.4.4-001" "REQ-23288-12.5.4-001"]
def inferenceNotify (outputs : List (AnalyticsId × List (String × String))) :
    AnalyticsNotification :=
  { outputs := outputs }

/-! ## Contents of the VFL services (clauses 6.2H.2.4.3 to 6.2H.4) -/

/-- The parameters of a VFL or AI/ML inference request. -/
structure InferenceRequest where
  analytics : AnalyticsId
  subscribe : Bool := false
  notificationTarget : Option String := none
  correlationId : Option Nat := none
  target : Target := .anyUe
  subscriptionId : Option Nat := none
  /-- External NWDAF ID or AF ID, for Nnef services. -/
  externalId : Option String := none
  filterSnssai : Option String := none
  filterArea : List String := []
  neededAt : Option Int := none
  statistics : Option String := none
  timeWindow : Option (Int × Int) := none
  metadata : Bool := false
  deriving Repr

/-- A subscription carries a notification target; a new subscription or request names the VFL
correlation ID and a target of UEs. -/
@[req "REQ-23288-6.2H.2.4.3-001" "REQ-23288-6.2H.2.4.3-002" "REQ-23288-6.2H.2.4.3-003"
  "REQ-23288-6.2H.2.4.3-004"]
def InferenceRequest.wellFormed (r : InferenceRequest) : Bool :=
  (!r.subscribe || r.notificationTarget.isSome) && r.correlationId.isSome && !r.target.isAnyUe

@[req "REQ-23288-6.2H.2.4.3-005" "REQ-23288-6.2H.2.4.3-006" "REQ-23288-6.2H.2.4.3-007"
  "REQ-23288-6.2H.2.4.3-008"]
def InferenceRequest.forNef (r : InferenceRequest) (externalId : String) (subscription : Nat) :
    InferenceRequest :=
  { r with externalId := some externalId, subscriptionId := some subscription }

/-- Filter parameters are those of analytics filters; the S-NSSAI is only for the Nnwdaf
service; a time limit and statistics may be given. -/
@[req "REQ-23288-6.2H.2.4.3-009" "REQ-23288-6.2H.2.4.3-010" "REQ-23288-6.2H.2.4.3-011"
  "REQ-23288-6.2H.2.4.3-012"]
def InferenceRequest.filterAllowed (nnwdaf : Bool) (r : InferenceRequest) : Bool :=
  nnwdaf || r.filterSnssai.isNone

@[req "REQ-23288-6.2H.2.4.3-013" "REQ-23288-6.2H.2.4.3-014" "REQ-23288-6.2H.2.4.3-015"]
def InferenceRequest.eventInWindow (r : InferenceRequest) (t : Int) : Bool :=
  r.timeWindow.all fun w => w.1 ≤ t && t ≤ w.2

@[req "REQ-23288-6.2H.2.4.4-001" "REQ-23288-6.2H.2.4.4-002" "REQ-23288-6.2H.2.4.4-003"
  "REQ-23288-6.2H.2.4.4-004"]
def consumerInference (a : AnalyticsId) (target : Target) (notify : Option String) :
    InferenceRequest :=
  { analytics := a, target := target, subscribe := notify.isSome, notificationTarget := notify }

@[req "REQ-23288-6.2H.2.4.4-005" "REQ-23288-6.2H.2.4.4-006" "REQ-23288-6.2H.2.4.4-007"
  "REQ-23288-6.2H.2.4.4-008"]
def InferenceRequest.withFilter (r : InferenceRequest) (area : List String) (needed : Int) :
    InferenceRequest :=
  { r with filterArea := area, neededAt := some needed }

@[req "REQ-23288-6.2H.2.4.4-009" "REQ-23288-6.2H.2.4.4-010" "REQ-23288-6.2H.2.4.4-011"
  "REQ-23288-6.2H.2.4.4-012"]
def InferenceRequest.withOptions (r : InferenceRequest) (correlation : Nat)
    (statistics : String) (window : Int × Int) : InferenceRequest :=
  { r with correlationId := some correlation, statistics := some statistics,
           timeWindow := some window }

@[req "REQ-23288-6.2H.2.4.4-013"]
def InferenceRequest.askMetadata (r : InferenceRequest) : InferenceRequest :=
  { r with metadata := true }

/-- The parameters of the VFL training services. -/
structure VflTrainingRequest where
  analytics : AnalyticsId
  correlationId : Option Nat := none
  indicator : Option String := none
  interoperabilityInfo : Option String := none
  maxResponseTime : Option Nat := none
  filter : List (String × String) := []
  intermediate : Option String := none
  accuracyFlag : Bool := false
  featureIds : List String := []
  useCaseContext : Option String := none
  iteration : Nat := 0
  sampleIds : List String := []
  sampleCriteria : Option String := none
  finalSamples : List String := []
  monitoringSamples : List String := []
  removedSamples : List String := []
  checkpoint : Bool := false
  deriving Repr

/-- The phases of VFL training. -/
inductive VflPhase where
  | preparation
  | start
  | iteration
  deriving DecidableEq, Repr

/-- The VFL correlation ID comes at the start of training, the interoperability indicator and
information at preparation (their content is not standardised). -/
@[req "REQ-23288-6.2H.3-001" "REQ-23288-6.2H.3-002" "REQ-23288-6.2H.3-003"
  "REQ-23288-6.2H.3-004"]
def VflTrainingRequest.wellFormed (phase : VflPhase) (r : VflTrainingRequest) : Bool :=
  match phase with
  | .preparation => r.correlationId.isNone
  | .start | .iteration => r.correlationId.isSome

@[req "REQ-23288-6.2H.3-005" "REQ-23288-6.2H.3-006" "REQ-23288-6.2H.3-007"
  "REQ-23288-6.2H.3-008"]
def VflTrainingRequest.preparation (a : AnalyticsId) (info : String) (response : Nat)
    (filter : List (String × String)) : VflTrainingRequest :=
  { analytics := a, interoperabilityInfo := some info, maxResponseTime := some response,
    filter := filter }

/-- The intermediate training information is what was agreed at preparation. -/
@[req "REQ-23288-6.2H.3-009" "REQ-23288-6.2H.3-010" "REQ-23288-6.2H.3-011"
  "REQ-23288-6.2H.3-012"]
def VflTrainingRequest.intermediateInfo (r : VflTrainingRequest) (agreed : String)
    (flag : Bool) (features : List String) : VflTrainingRequest :=
  { r with intermediate := some agreed, accuracyFlag := flag, featureIds := features }

@[req "REQ-23288-6.2H.3-013" "REQ-23288-6.2H.3-014" "REQ-23288-6.2H.3-015"
  "REQ-23288-6.2H.3-016"]
def VflTrainingRequest.startTraining (r : VflTrainingRequest) (id : Nat) (ctx : String)
    (suggested : List String) : VflTrainingRequest :=
  { r with correlationId := some id, useCaseContext := some ctx, sampleIds := suggested,
           iteration := 1 }

/-- At the start of training the final sample list is supported by all selected clients, and
the monitoring samples are chosen from it. -/
@[req "REQ-23288-6.2H.3-017" "REQ-23288-6.2H.3-018" "REQ-23288-6.2H.3-019"]
def VflTrainingRequest.finalList (r : VflTrainingRequest) (clients : List (List String))
    (monitor : String → Bool) : VflTrainingRequest :=
  let final := alignSamples r.sampleIds clients
  { r with finalSamples := final, monitoringSamples := final.filter monitor }

theorem finalList_monitoring_subset (r : VflTrainingRequest) (cs m) :
    ∀ x ∈ (r.finalList cs m).monitoringSamples, x ∈ (r.finalList cs m).finalSamples := by
  intro x hx
  exact (List.mem_filter.mp hx).1

@[req "REQ-23288-6.2H.3-020" "REQ-23288-6.2H.3-021" "REQ-23288-6.2H.3-022"]
def VflTrainingRequest.delta (r : VflTrainingRequest) (removed : List String)
    (saveCheckpoint : Bool) : VflTrainingRequest :=
  { r with removedSamples := removed, checkpoint := saveCheckpoint,
           finalSamples := r.finalSamples.filter fun x => !removed.contains x }

/-- A removed sample takes no further part in the training. -/
theorem delta_removes (r : VflTrainingRequest) (rm c) :
    ∀ x ∈ (r.delta rm c).finalSamples, x ∉ rm := by
  intro x hx
  simpa [VflTrainingRequest.delta] using (List.mem_filter.mp hx).2

@[req "REQ-23288-6.2H.4-001"]
def modelTrainingServices : List String := ["Naf_Training", "Nnef_Training"]

end FiveGLean.TS23288
