/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Analytics.Common

/-!
# TS 23.288 clauses 6.4 and 6.14: observed service experience and DN performance
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## Observed service experience (clause 6.4) -/

/-- "Preferred granularity of location information". -/
inductive LocationGranularity where
  | ta
  | cell
  | longitudeLatitude
  deriving DecidableEq, Repr

/-- Finer than cell level: longitude and latitude. -/
def LocationGranularity.isFine (g : LocationGranularity) : Bool := g == .longitudeLatitude

/-- The kinds of observed service experience that can be delivered. -/
@[req "REQ-23288-6.4.1-001" "REQ-23288-6.4.1-002" "REQ-23288-6.4.1-003"
  "REQ-23288-6.4.1-004"]
inductive ExperienceOutput where
  | slice
  | application
  | edgeAppOverUpPath
  | overRatOrFrequency
  | overPduSession
  deriving DecidableEq, Repr

/-- A request for "Service Experience". -/
structure ExperienceRequest extends Request where
  /-- UPF, DNAI or edge computing server of the user plane path. -/
  upPaths : List String := []
  ratTypes : List String := []
  frequencies : List String := []
  /-- PDU session type, SSC mode and optional access type combinations. -/
  pduSessions : List (String × String × Option String) := []
  granularity : Option LocationGranularity := none

/-- The kinds of experience to deliver, from the filter and the target. -/
@[req "REQ-23288-6.4.1-005" "REQ-23288-6.4.1-006" "REQ-23288-6.4.1-007"
  "REQ-23288-6.4.1-024"]
def ExperienceRequest.outputs (r : ExperienceRequest) : List ExperienceOutput :=
  (if !r.snssais.isEmpty && r.appIds.isEmpty then [.slice] else []) ++
    (if !r.appIds.isEmpty then [.application] else []) ++
    (if !r.appIds.isEmpty && !r.upPaths.isEmpty then [.edgeAppOverUpPath] else []) ++
    (if !r.appIds.isEmpty && !(r.ratTypes.isEmpty && r.frequencies.isEmpty) then
      [.overRatOrFrequency] else []) ++
    (if !r.appIds.isEmpty && !r.pduSessions.isEmpty then [.overPduSession] else [])

/-- Application experience is delivered exactly when applications are named. -/
@[req "REQ-23288-6.4.1-025" "REQ-23288-6.4.1-026"]
theorem ExperienceRequest.application_iff (r : ExperienceRequest) :
    .application ∈ r.outputs ↔ r.appIds ≠ [] := by
  simp [ExperienceRequest.outputs]

/-- The request is well formed. -/
@[req "REQ-23288-6.4.1-009" "REQ-23288-6.4.1-010" "REQ-23288-6.4.1-011"
  "REQ-23288-6.4.1-012"]
def ExperienceRequest.ok (r : ExperienceRequest) : Bool :=
  r.toRequest.common ["service experience"] && !r.outputs.isEmpty

/-- The consumers of service experience analytics. -/
@[req "REQ-23288-6.4.1-008"]
def experienceConsumers : List Nf := [.pcf, .nssf, .amf, .nef, .af, .oam]

/-- The limits and preferences given with the request: maximum numbers of objects and
SUPIs, accuracy overall and per subset, order, granularity, period. -/
@[req "REQ-23288-6.4.1-013" "REQ-23288-6.4.1-014" "REQ-23288-6.4.1-015"
  "REQ-23288-6.4.1-016"]
def experienceResults (r : ExperienceRequest) (results : List (String × Nat)) :
    List (String × Nat) :=
  let ordered := match r.order with
    | none => results
    | some (_, d) => orderBy (·.2) d results
  limitObjects r.maxObjects ordered

/-- A subscriber is notified when a threshold on the experience is reached. -/
@[req "REQ-23288-6.4.1-018" "REQ-23288-6.4.1-019" "REQ-23288-6.4.1-020"
  "REQ-23288-6.4.1-021"]
def experienceNotify (r : ExperienceRequest) (mos : Nat) : Bool :=
  r.subscription && (r.thresholds.isEmpty || r.thresholds.any (fun t => decide (t ≤ mos)))

theorem experienceNotify_needs_subscription (r : ExperienceRequest) (mos : Nat)
    (h : r.subscription = false) : experienceNotify r mos = false := by
  simp [experienceNotify, h]

/-- The location granularity of the output: the preferred one, cell level by default. -/
@[req "REQ-23288-6.4.1-017"]
def experienceGranularity (r : ExperienceRequest) : LocationGranularity :=
  r.granularity.getD .cell

/-- The observed experience weighted by the Service Experience Contribution Weights
that the AF provides with each UE value (pairs of weight and value). -/
@[req "REQ-23288-6.4.1-022" "REQ-23288-6.4.1-023"]
def weightedExperience (samples : List (Nat × Nat)) : Nat :=
  (samples.map (fun s => s.1 * s.2)).sum / (samples.map (·.1)).sum

theorem weightedSum_le (samples : List (Nat × Nat)) (b : Nat) (h : ∀ s ∈ samples, s.2 ≤ b) :
    (samples.map (fun s => s.1 * s.2)).sum ≤ (samples.map (·.1)).sum * b := by
  induction samples with
  | nil => simp
  | cons s ss ih =>
    have h₁ := Nat.mul_le_mul_left s.1 (h s List.mem_cons_self)
    have h₂ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    omega

/-- A weighted experience never exceeds the largest sample. -/
theorem weightedExperience_le (samples : List (Nat × Nat)) (b : Nat)
    (h : ∀ s ∈ samples, s.2 ≤ b) : weightedExperience samples ≤ b :=
  Nat.div_le_of_le_mul (weightedSum_le samples b h)

/-- Experience for applications and for slices with different targets or filters needs
separate subscriptions. -/
@[req "REQ-23288-6.4.1-027"]
def subscriptionsNeeded (app slice : Request) : Nat :=
  if app.target = slice.target ∧ app.areas = slice.areas then 1 else 2

/-- The NEF maps an AF service identifier to the DNAIs that the application uses when
they are statically defined. -/
@[req "REQ-23288-6.4.2-001" "REQ-23288-6.4.2-003" "REQ-23288-6.14.2-001"]
def nefDnais (statics : List (String × List String)) (serviceId : String) : List String :=
  (statics.lookup serviceId).getD []

theorem nefDnais_unknown (serviceId : String) : nefDnais [] serviceId = [] := rfl

/-- The QoE metrics that may be used: the media specifications or application
provider metrics agreed in the service level agreement. -/
@[req "REQ-23288-6.4.2-002"]
def qoeSources (aspAgreed : Bool) : List String :=
  ["26.114", "26.247", "26.118", "26.346", "26.512"] ++
    (if aspAgreed then ["ASP metrics"] else [])

/-- A QoS parameter combination configured in the PCF for a service experience window. -/
structure QosWindow where
  minMos : Nat
  maxMos : Nat
  qos : String
  deriving DecidableEq

/-- The PCF picks the parameters of the window of the required experience when the
service level agreement is not met. -/
@[req "REQ-23288-6.4.4-001" "REQ-23288-6.4.4-005"]
def pcfAdjust (windows : List QosWindow) (required observed : Nat) : Option String :=
  if required ≤ observed then none
  else (windows.find? (fun w => decide (w.minMos ≤ required ∧ required < w.maxMos))).map (·.qos)

theorem pcfAdjust_satisfied (ws : List QosWindow) (r o : Nat) (h : r ≤ o) :
    pcfAdjust ws r o = none := by
  simp [pcfAdjust, h]

/-- The request of clause 6.4.4: target any UE, filters on application, slice, DNN,
server address, area, RAT and frequency, and a target period; the NWDAF then collects
the experience from the AF for any UE. -/
@[req "REQ-23288-6.4.4-002" "REQ-23288-6.4.4-003"]
def experienceAfSubscription (r : ExperienceRequest) : String × Target × List String :=
  ("Service Experience information", .anyUe, r.appIds)

/-- For DASH, MTSI and VR applications the NWDAF may also collect QoE measurements from
OAM. -/
@[req "REQ-23288-6.4.4-004"]
def qoeFromOam (service : String) : Bool := ["DASH", "MTSI", "VR"].contains service

/-- How a consumer uses the observed experience: the AF adjusts service parameters when
the user experience is not satisfied. -/
@[req "REQ-23288-6.4.4-006" "REQ-23288-6.4.4-007" "REQ-23288-6.4.4-011"]
def afAdjusts (satisfied : Bool) : List String :=
  if satisfied then []
  else ["bit rate", "frame rate", "codec format", "compression parameter", "screen size",
    "AI/ML operation parameters"]

/-- A user plane path (UPF, DNAI, application server instance) with its observed
experience or performance. -/
structure UpPath where
  id : String
  score : Nat
  deriving DecidableEq, Repr

/-- The SMF (re)selects the best user plane path and may steer traffic to its DNAI; the
PCF, NEF or AF may hand it an updated DNAI list. -/
@[req "REQ-23288-6.4.4-008" "REQ-23288-6.4.4-009" "REQ-23288-6.4.4-010"
  "REQ-23288-6.4.4-012"]
def smfSelectPath (paths : List UpPath) : Option UpPath := bestBy (·.score) paths

theorem smfSelectPath_best (paths : List UpPath) (p : UpPath) (h : smfSelectPath paths = some p) :
    p ∈ paths ∧ ∀ q ∈ paths, q.score ≤ p.score :=
  ⟨bestBy_mem _ _ _ h, bestBy_max _ _ _ h⟩

/-- Where the other consumers send their conclusions: the PCF gives the SMF a new DNAI
list on AF request, a NEF uses the experience to select member UEs. -/
@[req "REQ-23288-6.4.4-013" "REQ-23288-6.4.4-014"]
def experienceUse : Nf → String
  | .pcf => "updated DNAI list for the SMF"
  | .nef => "member UE selection"
  | .smf => "UP path (re)selection"
  | .af => "service parameter adjustment"
  | _ => "none"

/-- A slice experience request may name NSI IDs, subscribes to AMF events for the UEs
in the area when the target is any UE, may ask for immediate reporting, and collects
from several applications. -/
@[req "REQ-23288-6.4.5-001" "REQ-23288-6.4.5-002" "REQ-23288-6.4.5-003"
  "REQ-23288-6.4.5-004"]
def sliceExperienceCollection (target : Target) (areas apps : List String) (immediate : Bool) :
    List (Nf × String) :=
  (if target.isAnyUe && !areas.isEmpty then
      [(Nf.amf, if immediate then "UE in AoI (immediate report)" else "UE in AoI")] else []) ++
    apps.map (fun a => (Nf.af, a))

/-- Fine granularity location comes from the GMLC. -/
@[req "REQ-23288-6.4.6-001"]
def ueLocationSources (g : LocationGranularity) : List Nf :=
  if g.isFine then [.amf, .gmlc] else [.amf]

/-! ## DN performance (clause 6.14) -/

/-- What the DN performance analytics is measured against. -/
@[req "REQ-23288-6.14.1-001" "REQ-23288-6.14.1-002" "REQ-23288-6.14.1-003"
  "REQ-23288-6.14.1-004"]
inductive DnAnchor where
  | servingAnchorUpf (id : String)
  | dnai (id : String)
  | easInstance (id : String)
  deriving DecidableEq, Repr

/-- A request for "DN Performance". -/
structure DnPerfRequest extends Request where
  anchors : List DnAnchor := []
  granularity : Option LocationGranularity := none

/-- The request is well formed: the ordering criterion is a requested subset. -/
@[req "REQ-23288-6.14.1-006" "REQ-23288-6.14.1-007" "REQ-23288-6.14.1-008"
  "REQ-23288-6.14.1-009"]
def DnPerfRequest.ok (r : DnPerfRequest) : Bool := r.toRequest.common r.subsets

/-- The consumers of DN performance analytics. -/
@[req "REQ-23288-6.14.1-005"]
def dnPerfConsumers : List Nf := [.smf, .pcf, .af]

/-- Reporting thresholds apply only to subscriptions; accuracy, order, maximum numbers,
period and granularity sizes may be given. -/
@[req "REQ-23288-6.14.1-010" "REQ-23288-6.14.1-011" "REQ-23288-6.14.1-012"
  "REQ-23288-6.14.1-013"]
def dnPerfOutput (r : DnPerfRequest) (paths : List UpPath) : List UpPath :=
  let ordered := match r.order with
    | none => paths
    | some (_, d) => orderBy (·.score) d paths
  limitObjects r.maxObjects ordered

@[req "REQ-23288-6.14.1-014" "REQ-23288-6.14.1-015" "REQ-23288-6.14.1-016"
  "REQ-23288-6.14.1-017"]
theorem DnPerfRequest.no_thresholds_without_subscription (r : DnPerfRequest) (h : r.ok = true)
    (hs : r.subscription = false) : r.thresholds = [] :=
  Request.common_thresholds h hs

/-- The data: the AF service identifier mapped to DNAIs, and OAM measurements. -/
@[req "REQ-23288-6.14.2-002"]
def dnPerfSources : List (Nf × String) := [(.oam, "6.4.2-3"), (.af, "service data")]

/-- The consumer names the target and filters; an SMF uses the output to choose the UPF
and DNAI with the best user plane performance, an AF to choose the DNAI. -/
@[req "REQ-23288-6.14.4-001" "REQ-23288-6.14.4-002" "REQ-23288-6.14.4-003"]
def bestDnAnchor (consumer : Nf) (candidates : List UpPath) : Option UpPath :=
  if consumer = .smf ∨ consumer = .af then bestBy (·.score) candidates else none

theorem bestDnAnchor_best (c : Nf) (l : List UpPath) (p : UpPath)
    (h : bestDnAnchor c l = some p) : ∀ q ∈ l, q.score ≤ p.score := by
  unfold bestDnAnchor at h
  split at h
  · exact bestBy_max _ _ _ h
  · cases h

end FiveGLean.TS23288
