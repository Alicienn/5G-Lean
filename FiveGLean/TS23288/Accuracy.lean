/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.MlModel

/-!
# TS 23.288 clauses 6.2D and 6.2E: analytics and ML model accuracy

The AnLF checks the accuracy of its analytics against the ground truth and may stop a
consumer from using them; the MTLF monitors its models and retrains or re-provisions them.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## Overview (clause 5C) -/

/-- An NWDAF with the accuracy checking capability provides accuracy information to consumers
or uses it internally; consumers are AnLFs, MTLFs or analytics consumers, which may feed
information back. -/
@[req "REQ-23288-5.5-088" "REQ-23288-5.5-089" "REQ-23288-5.5-090" "REQ-23288-5.5-091"]
def accuracyConsumers : List Nf := [.nwdaf, .lmf, .nef, .pcf, .amf, .smf, .af]

/-- Accuracy percentage of predictions against ground truth: the share within `tolerance`. -/
def accuracyPercent (tolerance : Nat) (pairs : List (Int × Int)) : Nat :=
  if pairs.isEmpty then 0
  else 100 * (pairs.filter fun p => (p.1 - p.2).natAbs ≤ tolerance).length / pairs.length

theorem accuracyPercent_le (t ps) : accuracyPercent t ps ≤ 100 := by
  unfold accuracyPercent
  split
  · omega
  · next h =>
    refine Nat.div_le_of_le_mul ?_
    have := List.length_filter_le (fun p : Int × Int => (p.1 - p.2).natAbs ≤ t) ps
    exact Nat.le_trans (Nat.mul_le_mul_left 100 this) (by omega)

/-- When accuracy does not meet the consumer's requirement, it may stop using the analytics
for a time or get new ones; updated analytics may be given within the correction time. -/
@[req "REQ-23288-5.5-092" "REQ-23288-5.5-093"]
def correctedInTime (correctionPeriod neededFor : Nat) : Bool := neededFor ≤ correctionPeriod

/-- An MTLF whose model degrades may select or retrain a model and notify the consumers; it
may take into account the rating of untrusted AFs. -/
@[req "REQ-23288-5.5-094" "REQ-23288-5.5-095"]
def onDegradation (degraded : Bool) : List String :=
  if degraded then ["retrain or reselect model", "notify accuracy degradation"] else []

/-! ## AnLF accuracy monitoring (clause 6.2D) -/

/-- What can be asked: per analytics, with the same target and filter. -/
structure AccuracyRequest where
  analytics : AnalyticsId
  target : Target := .anyUe
  filter : List (String × String) := []
  threshold : Nat
  deriving DecidableEq, Repr

/-- Some NWDAFs may be specialised in accuracy checking; the information is requested per
analytics ID, scoped by target and filter. -/
@[req "REQ-23288-6.2D.1-001" "REQ-23288-6.2D.1-002"]
def accuracyRequest (a : AnalyticsId) (t : Target) (filter : List (String × String))
    (threshold : Nat) : AccuracyRequest :=
  ⟨a, t, filter, threshold⟩

/-- The AnLF state for one analytics ID. -/
structure Monitor where
  active : Bool := false
  /-- (prediction, ground truth, time) kept for a while. -/
  window : List (Int × Int × Int) := []
  retention : Int := 3600
  deriving Repr

/-- When checking is active, the AnLF keeps for some time what is needed to compute the
accuracy. -/
@[req "REQ-23288-6.2D.1-003"]
def Monitor.record (m : Monitor) (p : Int × Int × Int) : Monitor :=
  if m.active then
    { m with window := (p :: m.window).filter fun q => p.2.2 - m.retention ≤ q.2.2 }
  else m

/-- Monitoring starts because a consumer asked, because other consumers asked before, or by
local policy. -/
@[req "REQ-23288-6.2D.2-002" "REQ-23288-6.2D.2-003" "REQ-23288-6.2D.3-001"
  "REQ-23288-6.2D.3-002"]
def Monitor.start (m : Monitor) (requested policy : Bool) : Monitor :=
  { m with active := m.active || requested || policy }

theorem Monitor.start_active (m : Monitor) (p) : (m.start true p).active = true := by
  simp [Monitor.start]

/-- A consumer action that affects the ground truth removes the affected pairs from the
computation; a non initial subscription may carry that feedback. -/
@[req "REQ-23288-6.2D.2-001" "REQ-23288-6.2D.2-004"]
def Monitor.applyFeedback (m : Monitor) (affects : Bool) (actionTimes : List Int) : Monitor :=
  if affects then { m with window := m.window.filter fun q => !actionTimes.contains q.2.2 }
  else m

def Monitor.accuracy (m : Monitor) (tolerance : Nat) : Nat :=
  accuracyPercent tolerance (m.window.map fun q => (q.1, q.2.1))

/-- The stop indication sent to the consumer, with its time window. -/
structure StopIndication where
  window : Int × Int
  deriving DecidableEq, Repr

/-- Accuracy under the threshold (configured or requested): the AnLF may tell the consumer to
stop consuming the output for a time window. -/
@[req "REQ-23288-6.2D.2-005"]
def stopIndication (accuracy threshold : Nat) (now : Int) (duration : Nat) :
    Option StopIndication :=
  if accuracy < threshold then some ⟨(now, now + duration)⟩ else none

theorem stopIndication_iff (a t now d) : (stopIndication a t now d).isSome = true ↔ a < t := by
  unfold stopIndication
  split <;> simp_all

/-- With VFL inference, the AnLF acting as VFL server may include more clients. -/
@[req "REQ-23288-6.2D.2-006"]
def moreClients (accuracy threshold : Nat) (current spare : List String) : List String :=
  if accuracy < threshold then current ++ spare else current

/-- The consumer may stop using the output without unsubscribing. -/
@[req "REQ-23288-6.2D.2-007"]
def stopConsuming (indication : Option StopIndication) (ownLogic : Bool) : Bool :=
  indication.isSome || ownLogic

/-! ## MTLF model monitoring (clause 6.2E.2) -/

/-- Accuracy data that the AnLF sends to the MTLF. -/
structure InferenceData where
  dataSetTag : Option String := none
  adrfId : Option String := none
  threshold : Option Nat := none
  deriving DecidableEq, Repr

/-- The AnLF may give inference data, a threshold that triggers monitoring, and where the data
is stored (a tag with an ADRF ID, or the ADRF ID alone). -/
@[req "REQ-23288-6.2E.2-001" "REQ-23288-6.2E.2-002" "REQ-23288-6.2E.2-003"]
def inferenceData (tag adrf : Option String) (threshold : Option Nat) : InferenceData :=
  ⟨if adrf.isSome then tag else none, adrf, threshold⟩

theorem inferenceData_tag_needs_adrf (tag th) : (inferenceData tag none th).dataSetTag = none :=
  rfl

/-- The MTLF may give the accuracy measured in training, subscribe to feedback and accuracy at
the AnLF, and receive feedback from the analytics consumer through it. -/
@[req "REQ-23288-6.2E.2-004" "REQ-23288-6.2E.2-005" "REQ-23288-6.2E.2-006"
  "REQ-23288-6.2E.2-007"]
def monitorServices (anlfSupports : Bool) : List String :=
  if anlfSupports then ["Nnwdaf_MLModelMonitor_Subscribe", "Nnwdaf_MLModelMonitor_Notify"]
  else []

/-- On feedback or accuracy information the MTLF may enhance the model, collecting new data
from the data sources and the DCCF. -/
@[req "REQ-23288-6.2E.2-008" "REQ-23288-6.2E.2-009"]
def enhancementData (triggered : Bool) : List String :=
  if triggered then ["Nnf_EventExposure_Subscribe", "Ndccf_DataManagement_Subscribe"] else []

/-- Where the MTLF takes historical data: the ADRF named with the tag, else the DCCF or the
AnLF; without a tag the MTLF may ask the ADRF to collect the data of the model. -/
@[req "REQ-23288-6.2E.2-010" "REQ-23288-6.2E.2-011" "REQ-23288-6.2E.2-012"]
def historicalDataSource (d : InferenceData) (dccf : Bool) : String :=
  match d.adrfId, d.dataSetTag with
  | some _, _ => "ADRF (Nadrf_DataManagement retrieval)"
  | none, _ => if dccf then "DCCF" else "AnLF (Nnwdaf_DataManagement)"

/-- The MTLF may watch subscription data changes through UDM and UDR, and data source status
through MDAS, and discard sources of poor quality. -/
@[req "REQ-23288-6.2E.2-013" "REQ-23288-6.2E.2-014" "REQ-23288-6.2E.2-015"]
def goodSources (sources : List String) (faulty : List String) : List String :=
  sources.filter fun s => !faulty.contains s

theorem goodSources_not_faulty {s f x} (h : x ∈ goodSources s f) : x ∉ f := by
  simpa [goodSources] using (List.mem_filter.mp h).2

/-- With only inputs and ground truth, the MTLF computes predictions itself; low accuracy
leads to retraining or re-provisioning, and for VFL the VFL server retrains. -/
@[req "REQ-23288-6.2E.2-016" "REQ-23288-6.2E.2-017" "REQ-23288-6.2E.2-018"
  "REQ-23288-6.2E.2-019"]
def afterAccuracy (accuracy threshold : Nat) (vfl : Bool) : List String :=
  if accuracy < threshold then
    (if vfl then ["VFL re-training (clause 6.2H.2.3.1)"] else ["re-train or re-provision"]) ++
      ["accuracy report to AnLF"]
  else []

/-! ## Registration of monitoring (clause 6.2E.3) -/

/-- The AnLF registers with the MTLF when it starts using a model, and the MTLF subscribes to
its accuracy notifications. -/
structure ModelMonitor where
  anlf : String
  model : Nat
  analytics : AnalyticsId
  subscription : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2E.3.1-001" "REQ-23288-6.2E.3.1-002" "REQ-23288-6.2E.3.2-001"]
def registerMonitor (localPolicy asked : Bool) (m : ModelMonitor) : Option ModelMonitor :=
  if localPolicy || asked then some m else none

/-- The MTLF knows the AnLF's endpoint from the registration or the NRF. -/
@[req "REQ-23288-6.2E.3.3-001"]
def anlfEndpoint (registered discovered : Option String) : Option String :=
  registered.or discovered

/-- When a registration follows a transfer from another AnLF, the MTLF may base the new
subscription on the parameters of the original one. -/
@[req "REQ-23288-6.2E.3.3-002"]
def reusedParameters (previous : List (Nat × AccuracyRequest)) (old : Option Nat)
    (fresh : AccuracyRequest) : AccuracyRequest :=
  (old.bind fun i => (previous.find? (·.1 == i)).map (·.2)).getD fresh

theorem reusedParameters_new (p f) : reusedParameters p none f = f := rfl

/-- Feedback flows to the AnLF, which may then start monitoring; the MTLF judges degradation
from feedback or from enough insufficient reports, and collects data to retrain. -/
@[req "REQ-23288-6.2E.3.3-003" "REQ-23288-6.2E.3.3-004" "REQ-23288-6.2E.3.3-005"
  "REQ-23288-6.2E.3.3-006"]
def degraded (reports : List Nat) (threshold enough : Nat) : Bool :=
  enough ≤ (reports.filter (· < threshold)).length

theorem degraded_needs_enough (r t e) (h : degraded r t e = true) : e ≤ r.length := by
  simp only [degraded, decide_eq_true_eq] at h
  exact Nat.le_trans h (List.length_filter_le _ _)

@[req "REQ-23288-6.2E.3.3-007"]
def retrainingData (included : Bool) : List String :=
  if included then [] else ["AnLF", "ADRF", "other 5GS entities (clause 6.2)"]

/-! ## LMF-based AI/ML positioning (clause 6.2E.4) -/

/-- The MTLF may monitor a model the LMF uses, at the LMF's request, with the model
identifier and an accuracy threshold. -/
@[req "REQ-23288-6.2E.4-001" "REQ-23288-6.2E.4-002" "REQ-23288-6.2E.4-004"
  "REQ-23288-6.2E.4-005"]
def lmfMonitoring (model threshold : Nat) : Nat × Nat := (model, threshold)

/-- When the threshold is not met, the MTLF retrains or sends a degradation indicator, on
which the LMF may change the positioning method. -/
inductive LmfOutcome where
  | retrain
  | degradationIndicator
  | ok
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2E.4-003" "REQ-23288-6.2E.4-006"]
def lmfOutcome (accuracy threshold : Nat) (canRetrain : Bool) : LmfOutcome :=
  if threshold ≤ accuracy then .ok else if canRetrain then .retrain else .degradationIndicator

theorem lmfOutcome_ok_iff (a t c) : lmfOutcome a t c = .ok ↔ t ≤ a := by
  unfold lmfOutcome
  split
  · simpa
  · split <;> simp <;> omega

end FiveGLean.TS23288
