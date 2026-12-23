/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.273 clauses 6.21, 6.22 and 8: analytics and data collection for AI/ML positioning

Assistance of NWDAF analytics, the collection of location measurement data by the LMF for the
training and monitoring of ML models, user consent, and the exposure services.

Main properties: `no_data_without_consent` (no data is collected for a UE whose consent is
required and not granted), `revoked_stops` (after a revocation of consent nothing more is
collected for that UE).
-/

namespace FiveGLean.TS23273.DataCollection

open FiveGLean.Spec

/-! ## Analytics assisted location (6.21) -/

/-- The exchange between AMF, LMF and NWDAF for location assistance. -/
inductive Assist where
  | determineLocation | lmfRequests | amfRequests | positioning | estimateBack
  | accuracyAnalytics | ueMobility
  deriving DecidableEq, Repr

/-- The AMF may ask the LMF for the current location; the LMF or AMF may ask the NWDAF; the
LMF triggers positioning, returns the estimate and may ask for location accuracy analytics. -/
@[req "REQ-23273-6.21.1-001" "REQ-23273-6.21.1-002" "REQ-23273-6.21.1-003"
  "REQ-23273-6.21.1-004"]
def assistanceFlow (askAccuracy : Bool) : List Assist :=
  [.determineLocation, .positioning, .estimateBack] ++
    (if askAccuracy then [.accuracyAnalytics] else [])

/-- The LMF asks the NWDAF for the accuracy analytics. -/
@[req "REQ-23273-6.21.1-005"]
def accuracyAnalyticsId : String := "Location Accuracy"

/-- To verify a location over NR satellite access, the AMF may ask or subscribe for UE
mobility analytics. -/
@[req "REQ-23273-6.21.2-001"]
def mobilityForVerification (satellite : Bool) : Option String :=
  if satellite then some "UE Mobility" else none

/-! ## Data collection by the LMF (6.22.3) -/

/-- The state of the LMF for data collection: the UEs for which data is collected and those
whose consent it watches. -/
structure State where
  collecting : List String := []
  consentWatched : List String := []
  data : List (String × Nat) := []
  deriving Repr

/-- Why the LMF collects. -/
inductive Purpose where
  | training | monitoring
  deriving DecidableEq, Repr

/-- A request to start collecting, on the LMF's own decision or on request of the NWDAF. -/
@[req "REQ-23273-6.22.3-001"]
structure Start where
  purpose : Purpose
  byNwdaf : Bool
  deriving DecidableEq, Repr

/-- The LMF may know the SUPIs (for PRUs it serves); otherwise it discovers PRU serving LMFs
or asks the AMF for the UEs in the area of interest. -/
@[req "REQ-23273-6.22.3-002" "REQ-23273-6.22.3-003"]
def sourceOfSupis (known : List String) (fromPruLmfs fromAmf : List String) : List String :=
  if !known.isEmpty then known else if !fromPruLmfs.isEmpty then fromPruLmfs else fromAmf

/-- The facts about one UE used to choose it: capability, whether it is a PRU, policy. -/
structure Candidate where
  supi : String
  capable : Bool
  userPlaneCapable : Bool := false
  isPru : Bool := false
  deriving DecidableEq, Repr

/-- The LMF may choose among the UEs by capability, PRU information and policy, retrieving
capabilities it has not received. -/
@[req "REQ-23273-6.22.3-005" "REQ-23273-6.22.3-006"]
def chooseUes (policy : Candidate → Bool) (cands : List Candidate) : List Candidate :=
  cands.filter (fun c => c.capable && policy c)

/-- When local rules require it, the LMF checks the consent with the UDM; without the grant
for model training no data is collected for that SUPI. -/
@[req "REQ-23273-6.22.3-004"]
def mayCollect (consentRequired : Bool) (consent : String → Bool) (supi : String) : Bool :=
  !consentRequired || consent supi

/-- Start collecting for one SUPI: subscribe to consent changes, and collect only if
permitted. -/
def start (s : State) (required : Bool) (consent : String → Bool) (supi : String) : State :=
  let watched := supi :: s.consentWatched
  if mayCollect required consent supi then
    { s with collecting := supi :: s.collecting, consentWatched := watched }
  else { s with consentWatched := watched }

/-- A sample of data is stored only for a UE being collected. -/
def sample (s : State) (supi : String) (value : Nat) : State :=
  if s.collecting.contains supi then { s with data := (supi, value) :: s.data } else s

/-- No data is collected for a UE whose consent is needed and not granted. -/
@[req "REQ-23273-6.22.3-004"]
theorem no_data_without_consent (s : State) (c : String → Bool) (u : String) (v : Nat)
    (hc : c u = false) (hn : u ∉ s.collecting) :
    (sample (start s true c u) u v).data = s.data := by
  have hm : mayCollect true c u = false := by simp [mayCollect, hc]
  have hcol : (start s true c u).collecting = s.collecting ∧
      (start s true c u).data = s.data := by
    simp [start, hm]
  have : (start s true c u).collecting.contains u = false := by
    rw [hcol.1]
    simpa using hn
  unfold sample
  rw [ite_eq_right (by rw [this]; decide)]
  exact hcol.2

/-- The UE may refuse the collection, or cancel it later; the LMF determines when the UE
leaves the area of interest and unsubscribes then. -/
@[req "REQ-23273-6.22.3-007" "REQ-23273-6.22.3-008" "REQ-23273-6.22.3-009"]
def stop (s : State) (supi : String) : State :=
  { s with collecting := s.collecting.filter (· != supi),
           consentWatched := s.consentWatched.filter (· != supi) }

/-- The UDM notifies of a change of consent; if the consent is no longer granted, the LMF
stops and unsubscribes, stops the NG-RAN reports and the ground truth retrieval. -/
@[req "REQ-23273-6.22.3-010" "REQ-23273-6.22.3-011"]
def onConsent (s : State) (supi : String) (granted : Bool) : State :=
  if granted then s else stop s supi

/-- The actions that stop the collection for a UE. -/
@[req "REQ-23273-6.22.3-012" "REQ-23273-6.22.3-013"]
def stopActions : List String := ["stop NG-RAN reporting", "stop ground truth retrieval"]

/-- After a revocation of consent nothing more is collected for the UE. -/
@[req "REQ-23273-6.22.3-010"]
theorem revoked_stops (s : State) (u : String) (v : Nat) :
    (sample (onConsent s u false) u v).data = (onConsent s u false).data := by
  unfold sample
  rw [ite_eq_right]
  simp [onConsent, stop]

/-- Data may be collected for many UEs at once. -/
@[req "REQ-23273-6.22.3-014"]
def startAll (s : State) (required : Bool) (consent : String → Bool) (supis : List String) :
    State :=
  supis.foldl (fun st u => start st required consent u) s

/-! ## Data exposure to the NWDAF (6.22.4) and use of models (6.22.5) -/

/-- The subscription of the NWDAF: input data for training or monitoring, PRU indication,
number and window of samples, quality threshold, model and data source. -/
@[req "REQ-23273-6.22.4-001" "REQ-23273-6.22.4-002" "REQ-23273-6.22.4-003"]
structure InputDataSubscription where
  purpose : Purpose
  prus : Bool := false
  samples : Option Nat := none
  timeWindow : Option (Nat × Nat) := none
  qualityThreshold : Option Nat := none
  modelId : Option Nat := none
  dataSource : String := "NG-RAN measurement"
  deriving Repr

/-- The LMF may compute estimates with the data and the identified model, for monitoring,
and may send them. -/
@[req "REQ-23273-6.22.4-004" "REQ-23273-6.22.4-006"]
def monitoringEstimates (s : InputDataSubscription) (estimate : Nat → Int × Int)
    (samples : List Nat) : List (Int × Int) :=
  if s.purpose == .monitoring && s.modelId.isSome then samples.map estimate else []

/-- The LMF sends a cause when the number of samples asked cannot be met. -/
@[req "REQ-23273-6.22.4-005"]
def sampleCause (s : InputDataSubscription) (available : Nat) : Option String :=
  match s.samples with
  | some n => if available < n then some "not enough data samples" else none
  | none => none

/-- With enough samples there is no cause. -/
theorem enough_samples_no_cause (s : InputDataSubscription) (a n : Nat)
    (h : s.samples = some n) (hn : n ≤ a) : sampleCause s a = none := by
  simp [sampleCause, h, Nat.not_lt.mpr hn]

/-- The LMF may get a trained model from the NWDAF, or through the ADRF, and uses it. -/
@[req "REQ-23273-6.22.5-001" "REQ-23273-6.22.5-002"]
structure ModelInfo where
  modelId : Nat
  version : Nat
  adrf : Option String := none
  deriving DecidableEq, Repr

/-- Where the LMF retrieves the model. -/
def ModelInfo.source (m : ModelInfo) : String := m.adrf.getD "NWDAF"

/-- The LMF may replace its model by the newly trained one that the NWDAF provides. -/
@[req "REQ-23273-6.22.5-003"]
def update (current new_ : ModelInfo) : ModelInfo :=
  if current.modelId = new_.modelId ∧ current.version < new_.version then new_ else current

/-- A model is never replaced by an older version. -/
theorem update_version_monotone (c n : ModelInfo) : c.version ≤ (update c n).version := by
  unfold update
  split
  · omega
  · exact Nat.le_refl _

/-! ## Services (8) -/

/-- The optional inputs of the data exposure notification: samples, ground truth with its
quality, model, estimates, a new subscription correlation identifier (mandatory when the
notification informs about its assignment) and a cause. -/
@[req "REQ-23273-8.3.4.3-001"]
structure DataNotification where
  samples : List Nat := []
  groundTruth : List (Int × Int) := []
  quality : Option Nat := none
  modelId : Option Nat := none
  estimates : List (Int × Int) := []
  newCorrelationId : Option Nat := none
  assignsCorrelation : Bool := false
  cause : Option String := none
  deriving Repr

/-- The correlation identifier is present when the notification informs of its assignment. -/
def DataNotification.wellFormed (n : DataNotification) : Bool :=
  !n.assignsCorrelation || n.newCorrelationId.isSome

/-- A well formed assignment notification carries the identifier. -/
theorem assignment_has_id (n : DataNotification) (h : n.wellFormed = true)
    (ha : n.assignsCorrelation = true) : n.newCorrelationId.isSome = true := by
  simp [DataNotification.wellFormed, ha] at h
  exact h

end FiveGLean.TS23273.DataCollection
