/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Analytics.Common
import FiveGLean.TS23288.Analytics.Abnormal

/-!
# TS 23.288 clauses 6.8 and 6.9: user data congestion and QoS sustainability
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## User data congestion (clause 6.8) -/

/-- A request for "User Data Congestion": a single UE or any UE. -/
structure CongestionRequest extends Request where
  /-- Report the applications contributing most to the traffic. -/
  topApps : Bool := false
  maxApps : Option Nat := none

@[req "REQ-23288-6.8.1-005" "REQ-23288-6.8.1-006" "REQ-23288-6.8.1-007"]
def CongestionRequest.ok (r : CongestionRequest) : Bool :=
  r.toRequest.common ["applicable time window", "network status indication"] &&
    (match r.target with
     | .anyUe => !r.areas.isEmpty
     | .ues supis => supis.length == 1
     | _ => false)

/-- The consumers of user data congestion analytics. -/
@[req "REQ-23288-6.8.1-004"]
def congestionConsumers : List Nf := [.nef, .af, .pcf]

/-- The applications contributing most to the traffic of the area, as many as asked
for; `traffic` lists (application, volume). -/
@[req "REQ-23288-6.8.1-001" "REQ-23288-6.8.1-002"]
def topApplications (r : CongestionRequest) (traffic : List (String × Nat)) :
    List (String × Nat) :=
  if r.topApps then limitObjects r.maxApps (orderBy (·.2) .descending traffic) else []

/-- No application left out of the list contributes more than one in it. -/
theorem topApplications_dominate (n : Nat) (traffic : List (String × Nat)) (a b : String × Nat)
    (ha : a ∈ (orderBy (·.2) .descending traffic).take n)
    (hb : b ∈ (orderBy (·.2) .descending traffic).drop n) : b.2 ≤ a.2 :=
  dropped_le_kept _ _ _ _ _ ha hb

/-- A subscriber with a threshold is told when the congestion level crosses it. -/
@[req "REQ-23288-6.8.1-003"]
def congestionNotify (threshold : Option Nat) (previous current : Nat) : Bool :=
  match threshold with
  | none => true
  | some t => crosses t previous current

theorem congestionNotify_stable (t l : Nat) : congestionNotify (some t) l l = false := by
  simp [congestionNotify, crosses]

/-- Measurements come from the OAM management services of TS 28.532 and TS 28.550, with
the service experience statistics or predictions as a further input. -/
@[req "REQ-23288-6.8.2-001" "REQ-23288-6.8.2-002" "REQ-23288-6.8.4.1-001"
  "REQ-23288-6.8.4.1-002"]
def congestionSources (useExperience : Bool) : List (Nf × String) :=
  [(.oam, "TS 28.532 and TS 28.550 management services")] ++
    (if useExperience then [(.nwdaf, "service experience analytics")] else [])

/-- The output may hold statistics, predictions or both. -/
@[req "REQ-23288-6.8.3-001"]
def congestionOutputKinds (now : Int) (periods : List Period) : List String :=
  (if periods.any (·.isStatistics now) then ["statistics"] else []) ++
    (if periods.any (·.isPrediction now) then ["predictions"] else [])

/-- For a specific UE the NWDAF may already know the location; otherwise it asks the
AMF, and measurements come from OAM. -/
@[req "REQ-23288-6.8.4.1-003" "REQ-23288-6.8.4.2-001" "REQ-23288-6.8.4.2-002"
  "REQ-23288-6.8.4.2-003"]
def specificUeSources (location : Option String) : List Nf :=
  (if location.isNone then [.amf] else []) ++ [.oam]

theorem specificUeSources_known (l : String) : specificUeSources (some l) = [.oam] := rfl

/-! ## QoS sustainability (clause 6.9) -/

/-- "Matching direction" of a reporting threshold. -/
inductive Matching where
  | crossed
  | below
  | above
  deriving DecidableEq, Repr

/-- The default matching direction. -/
@[req "REQ-23288-6.9.1-010"]
def Matching.default : Matching := .crossed

/-- The UE device and context information of the request. -/
structure DeviceContext where
  speedRange : Option (Nat × Nat) := none
  /-- TAC, IMEI or IMEISV ranges and equipment types of GSMA TS.06. -/
  equipmentTypes : List String := []
  deriving DecidableEq, Repr

/-- A request for "QoS Sustainability". -/
structure QosSustainabilityRequest extends Request where
  context : DeviceContext := {}
  matching : Matching := Matching.default
  /-- Acceptable deviation from the threshold in the direction where QoS improves. -/
  deviation : Nat := 0
  /-- Several (location, period) combinations. -/
  locationPeriods : List (String × Period) := []
  uavUes : List String := []

/-- QoS change statistics for a past period, or the likelihood of a change for a future
one, in a given area. -/
@[req "REQ-23288-6.9.1-001" "REQ-23288-6.9.1-007" "REQ-23288-6.9.1-008"]
def qosKind (now : Int) (p : Period) : Option String :=
  if p.isStatistics now then some "QoS change statistics"
  else if p.isPrediction now then some "QoS change likelihood"
  else none

/-- The consumer is an NF such as an AF; thresholds apply only to subscriptions. -/
@[req "REQ-23288-6.9.1-002" "REQ-23288-6.9.1-009" "REQ-23288-6.9.4.1-002"]
def QosSustainabilityRequest.ok (r : QosSustainabilityRequest) : Bool :=
  r.toRequest.common []

theorem QosSustainabilityRequest.no_thresholds (r : QosSustainabilityRequest)
    (h : r.ok = true) (hs : r.subscription = false) : r.thresholds = [] :=
  Request.common_thresholds h hs

/-- A change of a KPI that must be reported. The KPI is one where a higher value is
worse (a delay or an error rate): degradations are always reported when they reach the
threshold, recoveries only once they pass the acceptable deviation. -/
@[req "REQ-23288-6.9.1-011"]
def qosTrigger (dir : Matching) (threshold deviation previous current : Nat) : Bool :=
  let degraded := decide (previous < threshold ∧ threshold ≤ current)
  let recovered := decide (threshold ≤ previous ∧ current + deviation < threshold)
  match dir with
  | .above => degraded
  | .below => recovered
  | .crossed => degraded || recovered

theorem qosTrigger_degradation (t d p c : Nat) (hp : p < t) (hc : t ≤ c) :
    qosTrigger .crossed t d p c = true := by
  simp [qosTrigger, hp, hc]

/-- A recovery inside the acceptable deviation sends no notification. -/
theorem qosTrigger_small_recovery (t d p c : Nat) (hp : t ≤ p) (h : t ≤ c + d) :
    qosTrigger .crossed t d p c = false := by
  have h₁ : ¬ p < t := by omega
  have h₂ : ¬ c + d < t := by omega
  simp [qosTrigger, h₁, h₂]

/-- The optional device and context information: speed range and equipment types. -/
@[req "REQ-23288-6.9.1-003" "REQ-23288-6.9.1-004" "REQ-23288-6.9.1-005"
  "REQ-23288-6.9.1-006"]
def contextMatches (c : DeviceContext) (speed : Nat) (equipment : String) : Bool :=
  (match c.speedRange with
   | none => true
   | some (lo, hi) => decide (lo ≤ speed ∧ speed ≤ hi)) &&
    (c.equipmentTypes.isEmpty || c.equipmentTypes.contains equipment)

theorem contextMatches_empty (speed : Nat) (e : String) : contextMatches {} speed e = true :=
  rfl

/-- The UEs analysed: those the consumer lists (UAV UEs for instance) or all of them. -/
@[req "REQ-23288-6.9.1-012" "REQ-23288-6.9.4.2-002"]
def qosUes (r : QosSustainabilityRequest) (all : List String) : List String :=
  if r.uavUes.isEmpty then all else r.uavUes

/-- Additional inputs that improve the analytics: GTP metrics and OAM information such
as planned or unplanned outages. -/
@[req "REQ-23288-6.9.1-013" "REQ-23288-6.9.1-014"]
def qosExtraInputs (gtp outages : Bool) : List String :=
  (if gtp then ["GTP metrics (Table 6.9.2-3)"] else []) ++
    (if outages then ["OAM outage detection"] else [])

/-- The feedback: where and when a QoS change may happen and which thresholds may be
crossed. -/
@[req "REQ-23288-6.9.1-015"]
structure QosSustainabilityFeedback where
  location : String
  time : Period
  crossedThresholds : List Nat
  deriving DecidableEq, Repr

/-- The thresholds a predicted value crosses. -/
def crossedBy (thresholds : List Nat) (previous current : Nat) : List Nat :=
  thresholds.filter (fun t => crosses t previous current)

theorem crossedBy_subset (ts : List Nat) (p c : Nat) : ∀ t ∈ crossedBy ts p c, t ∈ ts :=
  fun _ h => (List.mem_filter.mp h).1

/-- Granularity of the fine or coarse area procedure. -/
inductive AreaGranularity where
  | coarse
  | fine
  deriving DecidableEq, Repr

/-- In a coarse granularity area the NWDAF does not activate QoS monitoring
measurements. -/
@[req "REQ-23288-6.9.4.1-001"]
def activatesQosMonitoring (g : AreaGranularity) : Bool := g == .fine

theorem coarse_no_monitoring : activatesQosMonitoring .coarse = false := rfl

/-- In a fine granularity area the QoS information (bandwidth, packet delay, serving
UPF) comes from the UPF, directly or through the SMF, and the UE context (speed, TAC,
equipment type) may be given. -/
@[req "REQ-23288-6.9.4.2-001" "REQ-23288-6.9.4.2-003" "REQ-23288-6.9.4.2-004"]
def fineQosSources (viaSmf : Bool) : List Nf := if viaSmf then [.smf, .upf] else [.upf]

/-- The PEI, from the UDM, lets the GSMA database give the TAC and equipment type, which
filter the measurements that apply to the requested device context. -/
@[req "REQ-23288-6.9.4.2-005" "REQ-23288-6.9.4.2-006" "REQ-23288-6.9.4.2-007"]
def applicableMeasurements (c : DeviceContext) (database : List (String × String))
    (measurements : List (String × Nat × Nat)) : List (String × Nat × Nat) :=
  measurements.filter (fun m => contextMatches c m.2.1 ((database.lookup m.1).getD ""))

theorem applicableMeasurements_sublist (c : DeviceContext) (db : List (String × String))
    (ms : List (String × Nat × Nat)) : (applicableMeasurements c db ms).Sublist ms :=
  List.filter_sublist

end FiveGLean.TS23288
