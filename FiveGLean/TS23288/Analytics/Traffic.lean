/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Analytics.Mobility

/-!
# TS 23.288 clauses 6.10 to 6.13: dispersion, WLAN performance, session management
congestion control experience and redundant transmission experience
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## Dispersion (clause 6.10) -/

/-- The mobility class that the operator may assign per dispersion characteristic. -/
@[req "REQ-23288-6.10.1-002"]
inductive MobilityClass where
  | fixed
  | camper
  | traveller
  deriving DecidableEq, Repr

/-- The class of a UE from the number of places it used, with operator thresholds. -/
def mobilityClass (fixedMax camperMax places : Nat) : MobilityClass :=
  if places ≤ fixedMax then .fixed else if places ≤ camperMax then .camper else .traveller

/-- A UE whose dispersion percentile rank (per mille) at a location or slice is above the
operator threshold is "Top-Heavy". -/
@[req "REQ-23288-6.10.1-003"]
def topHeavy (threshold rank : Nat) : Bool := decide (threshold < rank)

theorem topHeavy_mono (t r r' : Nat) (h : r ≤ r') (ht : topHeavy t r = true) :
    topHeavy t r' = true := by
  simp only [topHeavy, decide_eq_true_eq] at ht ⊢
  omega

/-- The kind of dispersion analytics. -/
inductive DispersionKind where
  | dataVolume
  | transactions
  deriving DecidableEq, Repr

/-- A request for "Dispersion Analytics". -/
structure DispersionRequest extends Request where
  topHeavyUes : Bool := false
  classes : List MobilityClass := []
  kinds : List DispersionKind := []
  granularity : Option LocationGranularity := none

/-- The filter narrows an "any UE" request. -/
def DispersionRequest.filtered (r : DispersionRequest) : Bool :=
  !r.snssais.isEmpty || !r.areas.isEmpty || r.topHeavyUes || !r.classes.isEmpty

/-- "Any UE" is supported only with a filter (slice, area, Top-Heavy or mobility class)
and data volume and/or transaction dispersion. -/
@[req "REQ-23288-6.10.1-004" "REQ-23288-6.10.1-005" "REQ-23288-6.10.1-006"
  "REQ-23288-6.10.1-007"]
def DispersionRequest.ok (r : DispersionRequest) : Bool :=
  r.toRequest.common ["dispersion"] &&
    (!r.target.isAnyUe || (r.filtered && !r.kinds.isEmpty))

theorem DispersionRequest.anyUe_filtered (r : DispersionRequest) (h : r.ok = true)
    (ht : r.target = .anyUe) : r.filtered = true ∧ r.kinds ≠ [] := by
  simp only [DispersionRequest.ok, ht, Target.isAnyUe, Bool.not_true, Bool.false_or,
    Bool.and_eq_true] at h
  refine ⟨h.2.1, fun hk => ?_⟩
  simp [hk] at h

/-- The filters, subsets, accuracy and order preferences and the period. -/
@[req "REQ-23288-6.10.1-008" "REQ-23288-6.10.1-009" "REQ-23288-6.10.1-010"
  "REQ-23288-6.10.1-011"]
def DispersionRequest.filterMatches (r : DispersionRequest) (area snssai app : String) : Bool :=
  (r.areas.isEmpty || r.areas.contains area) && (r.snssais.isEmpty || r.snssais.contains snssai) &&
    (r.appIds.isEmpty || r.appIds.contains app)

/-- A ranked list of dispersion values, in the requested order and length. -/
@[req "REQ-23288-6.10.1-012" "REQ-23288-6.10.1-013" "REQ-23288-6.10.1-014"
  "REQ-23288-6.10.1-015"]
def dispersionOutput (r : DispersionRequest) (values : List (String × Nat)) :
    List (String × Nat) :=
  let d := (r.order.map (·.2)).getD .descending
  limitObjects r.maxObjects (orderBy (·.2) d values)

theorem dispersionOutput_length (r : DispersionRequest) (n : Nat) (v : List (String × Nat))
    (h : r.maxObjects = some n) : (dispersionOutput r v).length ≤ n := by
  simp only [dispersionOutput, h]
  exact limitObjects_length_le _ _

/-- The granularity sizes and the subscription data. -/
@[req "REQ-23288-6.10.1-016" "REQ-23288-6.10.1-017"]
theorem DispersionRequest.subscription_complete (r : DispersionRequest) (h : r.ok = true)
    (hs : r.subscription = true) :
    r.correlationId.isSome = true ∧ r.notificationAddress.isSome = true := by
  simp only [DispersionRequest.ok, Bool.and_eq_true] at h
  exact Request.common_notification h.1 hs

/-- A state transition or transaction of a UE, stored as a behaviour trend. -/
structure Transaction where
  supi : String
  source : Nf
  volume : Nat := 0

/-- The inputs come from NFs and AFs: individual transactions or SMF and AMF state
transition information, aggregated per UE. -/
@[req "REQ-23288-6.10.1-001" "REQ-23288-6.10.2-001" "REQ-23288-6.10.2-002"
  "REQ-23288-6.10.2-004"]
def aggregateTransactions (supi : String) (ts : List Transaction) : Nat × Nat :=
  let own := ts.filter (·.supi == supi)
  (own.length, (own.map (·.volume)).sum)

theorem aggregateTransactions_le (supi : String) (ts : List Transaction) :
    (aggregateTransactions supi ts).1 ≤ ts.length :=
  List.length_filter_le _ _

/-- The NEF maps the AF service identifier to DNAIs that are statically defined. -/
@[req "REQ-23288-6.10.2-003"]
def dispersionDnais (statics : List (String × List String)) (serviceId : String) : List String :=
  nefDnais statics serviceId

/-- Data may be collected on samples of UEs or of UE location times. -/
@[req "REQ-23288-6.10.2-005"]
def dispersionSample (rate : Nat) (ues : List String) : List String := sampleUes false rate ues

/-- The procedure: subscribe AMFs and SMFs of the UEs (location, slice changes and
trends), unless the analytics is available; a subscriber gets new analytics on each
event. -/
@[req "REQ-23288-6.10.4-001" "REQ-23288-6.10.4-002" "REQ-23288-6.10.4-003"]
def dispersionCollection (authorised available : Bool) : List (Nf × String) :=
  if authorised && !available then
    [(.amf, "location change"), (.amf, "UE access behaviour trends"),
      (.smf, "slice change"), (.smf, "UE session behaviour trends")]
  else []

theorem dispersionCollection_available (a : Bool) : dispersionCollection a true = [] := by
  simp [dispersionCollection]

/-! ## WLAN performance (clause 6.11) -/

/-- The ordering criteria of WLAN performance. -/
@[req "REQ-23288-6.11.1-014"]
def wlanCriteria : List String :=
  ["time slot start", "number of UEs", "RSSI", "RTT", "Traffic information"]

/-- A request for "WLAN performance". -/
structure WlanRequest extends Request where
  ssids : List String := []
  bssids : List String := []

/-- Area, SSIDs or BSSIDs must be given when the target is any UE. -/
@[req "REQ-23288-6.11.1-002" "REQ-23288-6.11.1-003" "REQ-23288-6.11.1-004"
  "REQ-23288-6.11.1-017"]
def WlanRequest.ok (r : WlanRequest) : Bool :=
  r.toRequest.common wlanCriteria &&
    (!r.target.isAnyUe || !(r.areas.isEmpty && r.ssids.isEmpty && r.bssids.isEmpty))

theorem WlanRequest.anyUe_needs_filter (r : WlanRequest) (h : r.ok = true)
    (ht : r.target = .anyUe) : ¬(r.areas = [] ∧ r.ssids = [] ∧ r.bssids = []) := by
  intro ⟨h₁, h₂, h₃⟩
  simp [WlanRequest.ok, ht, Target.isAnyUe, h₁, h₂, h₃] at h

/-- The consumers: a PCF, NEF or AF. -/
@[req "REQ-23288-6.11.1-001"]
def wlanConsumers : List Nf := [.pcf, .nef, .af]

/-- The filters on area, SSID and BSSID. -/
@[req "REQ-23288-6.11.1-005" "REQ-23288-6.11.1-006" "REQ-23288-6.11.1-007"
  "REQ-23288-6.11.1-008"]
def WlanRequest.covers (r : WlanRequest) (area ssid bssid : String) : Bool :=
  (r.areas.isEmpty || r.areas.contains area) && (r.ssids.isEmpty || r.ssids.contains ssid) &&
    (r.bssids.isEmpty || r.bssids.contains bssid)

/-- The WLAN entries in the requested order and length. -/
@[req "REQ-23288-6.11.1-011" "REQ-23288-6.11.1-015"]
def wlanOutput (r : WlanRequest) (values : List (String × Nat)) : List (String × Nat) :=
  let d := (r.order.map (·.2)).getD .ascending
  limitObjects r.maxObjects (orderBy (·.2) d values)

/-- The preferences and subscription data. -/
@[req "REQ-23288-6.11.1-009" "REQ-23288-6.11.1-010" "REQ-23288-6.11.1-012"
  "REQ-23288-6.11.1-013"]
def WlanRequest.preferences (r : WlanRequest) :
    Period × Option Nat × Option Nat × List (String × Nat) :=
  (r.period, r.temporalGranularity, r.accuracy, r.subsetAccuracy)

@[req "REQ-23288-6.11.1-016"]
theorem WlanRequest.subscription_complete (r : WlanRequest) (h : r.ok = true)
    (hs : r.subscription = true) :
    r.correlationId.isSome = true ∧ r.notificationAddress.isSome = true := by
  simp only [WlanRequest.ok, Bool.and_eq_true] at h
  exact Request.common_notification h.1 hs

/-! ## Session management congestion control experience (clause 6.12) -/

/-- The congestion control level a UE experiences: the back-off timer of the NAS SM
reject tells a high level (long timer) from a low one. -/
inductive CongestionLevel where
  | high
  | low
  deriving DecidableEq, Repr

@[req "REQ-23288-6.12.1-001"]
def congestionLevelOf (longFrom backoff : Nat) : CongestionLevel :=
  if longFrom ≤ backoff then .high else .low

theorem congestionLevelOf_mono (t b b' : Nat) (h : b ≤ b')
    (hb : congestionLevelOf t b = .high) : congestionLevelOf t b' = .high := by
  unfold congestionLevelOf at hb ⊢
  split at hb
  · exact ite_eq_left (Nat.le_trans ‹_› h)
  · cases hb

/-- The SMF asks for SMCCE statistics for a DNN and/or slice; the statistics count the
UEs per level. -/
@[req "REQ-23288-6.12.1-002"]
def smcceStatistics (longFrom : Nat) (backoffs : List Nat) : Nat × Nat :=
  (backoffs.countP (fun b => congestionLevelOf longFrom b == .high),
    backoffs.countP (fun b => congestionLevelOf longFrom b == .low))

theorem smcceStatistics_total (t : Nat) (l : List Nat) :
    (smcceStatistics t l).1 + (smcceStatistics t l).2 = l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [smcceStatistics, List.countP_cons, List.length_cons] at ih ⊢
    cases congestionLevelOf t b <;> simp <;> omega

/-! ## Redundant transmission experience (clause 6.13) -/

/-- The analytics subsets. -/
@[req "REQ-23288-6.13.1-011"]
def redundantSubsets : List String :=
  ["UL packet drop rate GTP-U", "DL packet drop rate GTP-U", "UL packet delay GTP-U",
    "DL packet delay GTP-U"]

/-- A request for "Redundant Transmission Experience". -/
structure RedundantRequest extends Request where

/-- The request: target, area, slice, DNN, subsets among those listed, period,
granularity, accuracy, ordering by time slot start, and subscription data. -/
@[req "REQ-23288-6.13.1-005" "REQ-23288-6.13.1-006" "REQ-23288-6.13.1-007"
  "REQ-23288-6.13.1-015"]
def RedundantRequest.ok (r : RedundantRequest) : Bool :=
  r.toRequest.common ["time slot start"] && r.subsets.all redundantSubsets.contains

/-- Who consumes the analytics and how: the SMF decides on redundant transmission on
N3/N9, the PCF computes route selection components of URSP rules. -/
@[req "REQ-23288-6.13.1-001" "REQ-23288-6.13.1-002" "REQ-23288-6.13.1-003"
  "REQ-23288-6.13.1-004"]
def redundantUse : Nf → Option String
  | .smf => some "perform or stop redundant transmission on N3/N9"
  | .pcf => some "route selection components for redundant PDU sessions in URSP"
  | _ => none

/-- The filters and preferences of the request. -/
@[req "REQ-23288-6.13.1-008" "REQ-23288-6.13.1-009" "REQ-23288-6.13.1-010"
  "REQ-23288-6.13.1-012"]
def RedundantRequest.scope (r : RedundantRequest) :
    List String × List String × List String × Period :=
  (r.areas, r.snssais, r.dnns, r.period)

@[req "REQ-23288-6.13.1-013" "REQ-23288-6.13.1-014" "REQ-23288-6.13.1-016"
  "REQ-23288-6.13.1-017"]
theorem RedundantRequest.subscription_complete (r : RedundantRequest) (h : r.ok = true)
    (hs : r.subscription = true) :
    r.correlationId.isSome = true ∧ r.notificationAddress.isSome = true := by
  simp only [RedundantRequest.ok, Bool.and_eq_true] at h
  exact Request.common_notification h.1 hs

/-- The inputs: UE mobility from OAM, MDAF, 5GC and AFs, service data from the AF, the
redundant PDU session information from the SMF and congestion measurements. -/
@[req "REQ-23288-6.13.2-001" "REQ-23288-6.13.2-002" "REQ-23288-6.13.2-003"]
def redundantSources : List (Nf × String) :=
  [(.oam, "UE mobility"), (.mdaf, "UE mobility"), (.amf, "UE mobility"), (.af, "service data"),
    (.smf, "redundant PDU sessions"), (.oam, "congestion measurements (Table 6.8.2-1)")]

/-- The output: the requested area is the spatial validity whenever one was given. -/
@[req "REQ-23288-6.13.3-001" "REQ-23288-6.13.3-002" "REQ-23288-6.13.3-003"]
def redundantValidity (requested computed : List String) : List String :=
  if requested.isEmpty then computed else requested

theorem redundantValidity_requested (r c : List String) (h : r ≠ []) :
    redundantValidity r c = r := by
  simp [redundantValidity, h]

/-- The percentage of UEs that may efficiently use a PDU session with redundant
transmission. -/
@[req "REQ-23288-6.13.3-004"]
def efficientRatio (efficient : List Bool) : Nat :=
  efficient.countP id * 100 / efficient.length

theorem efficientRatio_le (l : List Bool) : efficientRatio l ≤ 100 := by
  refine Nat.div_le_of_le_mul ?_
  exact Nat.mul_le_mul_right _ List.countP_le_length

/-- What an SMF does with redundant transmission, from the predicted drop rate. -/
inductive RedundantDecision where
  | start
  | keep
  | stop
  deriving DecidableEq, Repr

@[req "REQ-23288-6.13.4.1-005"]
def redundantDecision (active : Bool) (threshold dropRate : Nat) : RedundantDecision :=
  if threshold < dropRate then (if active then .keep else .start)
  else (if active then .stop else .keep)

theorem redundant_stop_only_when_active (t d : Nat) (a : Bool)
    (h : redundantDecision a t d = .stop) : a = true := by
  cases a
  · simp only [redundantDecision, Bool.false_eq_true, ite_false] at h
    split at h <;> cases h
  · rfl

/-- The procedure: subscribe AMFs for locations, SMFs for URLLC sessions, AFs for
service data, unless available, and generate new analytics on notifications. -/
@[req "REQ-23288-6.13.4.1-001" "REQ-23288-6.13.4.1-002" "REQ-23288-6.13.4.1-003"
  "REQ-23288-6.13.4.1-004"]
def redundantCollection (authorised available viaNef : Bool) : List (Nf × String) :=
  if authorised && !available then
    [(.amf, "location change"), (.smf, "redundant transmission"),
      (if viaNef then .nef else .af, "service data")]
  else []

end FiveGLean.TS23288
