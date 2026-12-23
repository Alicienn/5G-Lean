/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.DataFramework

/-!
# TS 23.288 clause 6.1: analytics exposure

Subscriptions and requests (directly or via NEF, DCCF or messaging framework), the contents
of the exposure, and exposure between PLMNs.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## Contents of analytics exposure (clause 6.1.3) -/

/-- How a level is compared with a reporting threshold. -/
inductive MatchingDirection where
  | below
  | above
  | crossed
  deriving DecidableEq, Repr

/-- A reporting threshold, with the deviation accepted in the non-critical direction. -/
structure Threshold where
  level : Int
  direction : MatchingDirection := .crossed
  /-- Acceptable deviation: only changes beyond it are reported in the improving direction. -/
  deviation : Nat := 0
  deriving DecidableEq, Repr

/-- Whether the move of the level from `previous` to `current` is reported. -/
@[req "REQ-23288-6.1.3-001" "REQ-23288-6.1.3-002" "REQ-23288-6.1.3-003"]
def Threshold.reached (t : Threshold) (previous current : Int) : Bool :=
  match t.direction with
  | .above => decide (previous ≤ t.level) && decide (t.level < current)
  | .below => decide (t.level ≤ previous) && decide (current < t.level)
  | .crossed =>
    (decide (previous ≤ t.level) && decide (t.level < current)) ||
      (decide (t.level - t.deviation > current) && decide (previous ≥ t.level - t.deviation))

/-- Nothing is reported while the level does not move. -/
theorem Threshold.reached_still (t : Threshold) (x : Int) : t.reached x x = false := by
  unfold Threshold.reached
  cases t.direction <;> simp <;> omega

/-- Samples at the extremes of the value range are kept or discarded as the consumer asks. -/
@[req "REQ-23288-6.1.3-004"]
def datasetSamples (withOutliers : Bool) (lo hi : Int) (xs : List Int) : List Int :=
  if withOutliers then xs else xs.filter fun x => lo ≤ x && x ≤ hi

theorem datasetSamples_subset (b lo hi xs) : ∀ x ∈ datasetSamples b lo hi xs, x ∈ xs := by
  intro x hx
  unfold datasetSamples at hx
  split at hx
  · exact hx
  · exact (List.mem_filter.mp hx).1

/-- The "time when analytics information is needed" is at least the delay the selected NWDAF
announces. -/
@[req "REQ-23288-6.1.3-005"]
def validDeadline (needed supportedDelay : Option Nat) : Bool :=
  needed.all fun n => supportedDelay.all (· ≤ n)

/-- What the consumer gets when the deadline passes. -/
inductive DeadlineAnswer where
  | analytics
  | errorResponse
  | wait
  deriving DecidableEq, Repr

/-- After the deadline the consumer stops waiting, and the NWDAF may send an error. -/
@[req "REQ-23288-6.1.3-006"]
def atDeadline (ready expired : Bool) : DeadlineAnswer :=
  if ready then .analytics else if expired then .errorResponse else .wait

/-- Analytics are grouped per group of TAs or cells, or per time slot, when the consumer asks. -/
@[req "REQ-23288-6.1.3-007" "REQ-23288-6.1.3-008"]
def groupBy (key : Sample → String) (xs : List Sample) : List (String × List Sample) :=
  (xs.map key).eraseDups.map fun k => (k, xs.filter fun s => key s == k)

/-- Every sample of a group has the key of the group. -/
theorem groupBy_key {key xs g} (h : g ∈ groupBy key xs) : ∀ s ∈ g.2, key s = g.1 := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
  intro s hs
  simpa using (List.mem_filter.mp hs).2

/-- The SUPIs returned for an analytics object, under the maximum number `SUPImax`. -/
@[req "REQ-23288-6.1.3-009" "REQ-23288-6.1.3-010"]
def reportedSupis (supiMax : Option Nat) (concerned : List String) : List String :=
  match supiMax with
  | none => concerned
  | some n => concerned.take n

theorem reportedSupis_none (c) : reportedSupis none c = c := rfl

theorem reportedSupis_zero (c) : reportedSupis (some 0) c = [] := rfl

theorem reportedSupis_length (n c) : (reportedSupis (some n) c).length ≤ n := by
  simp [reportedSupis, Nat.min_le_left]

/-- Binary output: reported only once the preferred accuracy is reached in the cycle.
Gradient output: reported at every period regardless. -/
inductive OutputStrategy where
  | binary
  | gradient
  deriving DecidableEq, Repr

@[req "REQ-23288-6.1.3-011" "REQ-23288-6.1.3-012"]
def reportsInCycle : OutputStrategy → (accuracyReached : Bool) → Bool
  | .binary, r => r
  | .gradient, _ => true

/-- While a subscription transfer is pending, the NWDAF checks whether the consumer may
change; a new subscription may use the context of the previous NWDAF. -/
@[req "REQ-23288-6.1.3-013" "REQ-23288-6.1.3-014"]
def consumerMayChange (transferPending : Bool) (consumerNfType : Nf) : Bool :=
  transferPending && consumerNfType == .amf

/-- Analytics Feedback Information: the consumer acted on the analytics. -/
@[req "REQ-23288-6.1.3-017"]
structure Feedback where
  analytics : List AnalyticsId
  /-- Whether the action affects the ground truth data, when known. -/
  affectsGroundTruth : Option Bool := none
  actionTimes : List Int := []
  deriving DecidableEq, Repr

@[req "REQ-23288-6.1.3-015" "REQ-23288-6.1.3-016" "REQ-23288-6.1.3-018"]
def feedbackFor (actedOn : List AnalyticsId) (affects : Option Bool) (times : List Int) :
    Option Feedback :=
  if actedOn.isEmpty then none else some ⟨actedOn, affects, times⟩

theorem feedbackFor_needs_action (a t) : feedbackFor [] a t = none := rfl

/-- The parts of one analytics output. -/
structure Output where
  subset : String
  value : String
  generatedAt : Int
  metadata : Option String := none
  accuracy : Option Nat := none
  revisedWaitingTime : Option Nat := none
  deriving DecidableEq, Repr

/-- A subscribed or requested analytics subset is provided; metadata and accuracy values are
present exactly when the request asked for them. -/
@[req "REQ-23288-6.1.3-019" "REQ-23288-6.1.3-020" "REQ-23288-6.1.3-021"
  "REQ-23288-6.1.3-023"]
def makeOutput (requested : List String) (metadataAsked accuracyAsked : Bool) (now : Int)
    (value : String → String) (metadata : String) (accuracy : Nat) : List Output :=
  requested.map fun s =>
    { subset := s, value := value s, generatedAt := now,
      metadata := if metadataAsked then some metadata else none,
      accuracy := if accuracyAsked then some accuracy else none }

theorem makeOutput_subsets (r m a n v md acc) :
    (makeOutput r m a n v md acc).map (·.subset) = r := by
  simp [makeOutput, Function.comp_def]

theorem makeOutput_metadata {r m a n v md acc o} (h : o ∈ makeOutput r m a n v md acc) :
    (o.metadata.isSome = m) ∧ (o.accuracy.isSome = a) := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
  cases m <;> cases a <;> simp

/-- Each NWDAF may add to an error response or notification the revised waiting time. -/
@[req "REQ-23288-6.1.3-022"]
def errorWithRevisedTime (waiting : Nat) : Output :=
  { subset := "", value := "error", generatedAt := 0, revisedWaitingTime := some waiting }

/-- A notification of accuracy information: on crossing the threshold, or periodically. -/
@[req "REQ-23288-6.1.3-024"]
def accuracyDue (crossedThreshold periodReached : Bool) : Bool := crossedThreshold || periodReached

/-! ## Subscriptions and requests (clauses 6.1.1 and 6.1.2) -/

/-- A consumer's subscription or request. -/
structure Invocation where
  analytics : AnalyticsId
  target : Target
  /-- Subscription Correlation ID of an existing subscription being modified. -/
  modifies : Option Nat := none
  feedback : Option Feedback := none
  deriving Repr

/-- A modification, sent after the consumer acted on the analytics, may carry Analytics
Feedback Information. -/
@[req "REQ-23288-6.1.1.1-001" "REQ-23288-6.1.1.2-002"]
def mayCarryFeedback (i : Invocation) (f : Feedback) : Option Invocation :=
  if i.modifies.isSome then some { i with feedback := some f } else none

/-- Roaming UEs as seen by an NWDAF. -/
inductive Roaming where
  | none
  | outbound
  | inbound
  deriving DecidableEq, Repr

/-- The other PLMN that an analytics request about roaming users is sent to, and the
procedures for retrieving analytics and input data. -/
@[req "REQ-23288-6.1.1.1-002" "REQ-23288-6.1.1.1-003" "REQ-23288-6.1.2.1-001"
  "REQ-23288-6.1.2.1-002"]
def roamingSource : Roaming → Option (String × String × String)
  | .none => .none
  | .outbound => some ("V-PLMN", "6.1.5.3", "6.2.10")
  | .inbound => some ("H-PLMN", "6.1.5.2", "6.2.11")

/-- The same retrieval applies to requests of AFs via NEF. -/
@[req "REQ-23288-6.1.1.2-004" "REQ-23288-6.1.2.2-003"]
def roamingSourceForAf (r : Roaming) : Option (String × String × String) := roamingSource r

/-- Analytics exposure to an AF goes through NEF, which subscribes to or requests from the
NWDAF. -/
@[req "REQ-23288-6.1.1.2-001" "REQ-23288-6.1.2.2-001"]
def afExposurePath (subscription : Bool) : List Nf × String :=
  ([.af, .nef, .nwdaf],
    if subscription then "Nnwdaf_AnalyticsSubscription_Subscribe"
    else "Nnwdaf_AnalyticsInfo_Request")

/-- NEF's mapping rules towards one AF: allowed parameters and translation of values. -/
structure Exposure where
  allowed : List String
  translate : String → String := id

/-- Restriction and mapping of a request from the AF (also applied to responses and
notifications towards it). -/
@[req "REQ-23288-6.1.1.2-003" "REQ-23288-6.1.1.2-005" "REQ-23288-6.1.2.2-002"
  "REQ-23288-6.1.2.2-004"]
def Exposure.apply (e : Exposure) (params : List (String × String)) : List (String × String) :=
  (params.filter fun p => e.allowed.contains p.1).map fun p => (p.1, e.translate p.2)

/-- Only parameters of the exposure mapping get through. -/
theorem Exposure.apply_allowed {e : Exposure} {ps p} (h : p ∈ e.apply ps) : p.1 ∈ e.allowed := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  exact List.contains_iff_mem.mp (List.mem_filter.mp hq).2

/-- The accuracy monitoring compares predictions with ground truth and may account for the
consumer's (or AF's) action on the ground truth. -/
@[req "REQ-23288-6.1.1.1-004" "REQ-23288-6.1.1.2-006"]
def excludedFromAccuracy (feedback : List Feedback) (a : AnalyticsId) (at_ : Int) : Bool :=
  feedback.any fun f =>
    f.analytics.contains a && f.affectsGroundTruth == some true && f.actionTimes.contains at_

/-! ## Exposure through DCCF and messaging framework (clause 6.1.4) -/

/-- A request for analytics through the DCCF or the MFAF. -/
structure RelayRequest where
  endpoints : List String := []
  nwdaf : Option String := none
  adrf : Option String := none
  storeHolder : Option String := none
  instructions : Instructions := {}
  deriving Repr

/-- The consumer may name endpoints, the NWDAF and archiving information. -/
@[req "REQ-23288-6.1.4.2-001" "REQ-23288-6.1.4.2-002" "REQ-23288-6.1.4.2-003"
  "REQ-23288-6.1.4.3-004"]
def RelayRequest.ofViaDccf (eps : List String) (nwdaf adrf : Option String) : RelayRequest :=
  { endpoints := eps, nwdaf := nwdaf, adrf := adrf }

@[req "REQ-23288-6.1.4.4-001" "REQ-23288-6.1.4.4-002" "REQ-23288-6.1.4.4-003"
  "REQ-23288-6.1.4.5-004"]
def RelayRequest.ofViaMfaf (eps : List String) (nwdaf adrf : Option String) : RelayRequest :=
  { endpoints := eps, nwdaf := nwdaf, adrf := adrf }

/-- The DCCF or the MFAF processes and formats the analytics per endpoint. -/
@[req "REQ-23288-6.1.4.2-004" "REQ-23288-6.1.4.3-007" "REQ-23288-6.1.4.4-004"
  "REQ-23288-6.1.4.5-006"]
def format {α} (perEndpoint : String → α → α) (endpoints : List String) (a : α) :
    List (String × α) :=
  endpoints.map fun e => (e, perEndpoint e a)

theorem format_covers {α} (f : String → α → α) (es a) : (format f es a).map (·.1) = es := by
  simp [format, Function.comp_def]

/-- Analytics are stored in the ADRF when the consumer asks or the configuration requires. -/
@[req "REQ-23288-6.1.4.2-005" "REQ-23288-6.1.4.4-005"]
def mustStore (consumerAsks configured : Bool) : Bool := consumerAsks || configured

/-! ### Historical analytics -/

/-- Previously computed analytics in an NWDAF or ADRF. -/
structure Historical where
  analytics : AnalyticsId
  /-- The period the analytics is about. -/
  target : Period
  /-- When it was computed. -/
  computedAt : Int
  holder : String := ""
  deriving DecidableEq, Repr

/-- Statistics are identified by a target period in the past; predictions computed before
are selected by the time window in which they were computed. -/
@[req "REQ-23288-6.1.4.3-001" "REQ-23288-6.1.4.3-002" "REQ-23288-6.1.4.3-003"]
def selectHistorical (a : AnalyticsId) (target : Option Period) (window : Option Period)
    (all : List Historical) : List Historical :=
  all.filter fun h =>
    h.analytics == a && target.all (fun t => h.target == t) &&
      window.all (fun w => w.start ≤ h.computedAt && h.computedAt ≤ w.stop)

@[req "REQ-23288-6.1.4.5-001" "REQ-23288-6.1.4.5-002" "REQ-23288-6.1.4.5-003"]
def selectHistoricalViaMfaf := selectHistorical

theorem selectHistorical_window {a t w all h} (hh : h ∈ selectHistorical a t (some w) all) :
    w.start ≤ h.computedAt ∧ h.computedAt ≤ w.stop := by
  have := (List.mem_filter.mp hh).2
  simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

/-- The consumer may give the holder of the stored analytics. -/
@[req "REQ-23288-6.1.4.3-005"]
def historicalHolder (named : Option String) (known : List Historical) : Option String :=
  named.or (known.head?.map (·.holder))

/-- Analytics come back in one or several notifications. -/
@[req "REQ-23288-6.1.4.3-006" "REQ-23288-6.1.4.5-005"]
def notificationsOf {α} (size : Nat) (items : List α) : List (List α) :=
  if size = 0 then [items]
  else (List.range ((items.length + size - 1) / size)).map fun k =>
    (items.drop (k * size)).take size

theorem notificationsOf_size {α} (size : Nat) (items : List α) (h : 0 < size) :
    ∀ n ∈ notificationsOf size items, n.length ≤ size := by
  intro n hn
  unfold notificationsOf at hn
  rw [ite_eq_right (by omega)] at hn
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hn
  simp [Nat.min_le_left]

end FiveGLean.TS23288
