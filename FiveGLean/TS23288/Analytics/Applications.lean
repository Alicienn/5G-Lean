/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Analytics.Experience

/-!
# TS 23.288 clauses 6.16 to 6.20: PFD determination, location accuracy, end-to-end data
volume transfer time, relative proximity and PDU session traffic
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## PFD determination (clause 6.16) -/

/-- When reports are sent: periodically, or when they differ from the previous one. -/
inductive PfdReporting where
  | periodic (periodicity : Nat)
  | onChange
  deriving DecidableEq, Repr

/-- A subscription to "PFD Determination": only "any UE", for an application. -/
structure PfdRequest extends Request where
  applicationId : String
  reporting : PfdReporting

/-- The target is any UE and an application is named. -/
@[req "REQ-23288-6.16.1-002" "REQ-23288-6.16.1-003" "REQ-23288-6.16.1-004"
  "REQ-23288-6.16.1-005"]
def PfdRequest.ok (r : PfdRequest) : Bool :=
  r.subscription && r.toRequest.common [] && r.target.isAnyUe && !r.applicationId.isEmpty

theorem PfdRequest.anyUe (r : PfdRequest) (h : r.ok = true) : r.target.isAnyUe = true := by
  simp only [PfdRequest.ok, Bool.and_eq_true] at h
  exact h.1.2

/-- The NWDAF analyses existing PFD information and user plane traffic, when the SLA
does not preclude it, and returns new or updated PFD statistics. -/
@[req "REQ-23288-6.16.1-001"]
def pfdAllowed (slaPrecludes : Bool) : Bool := !slaPrecludes

/-- The filters: slice, DNN and the target period. -/
@[req "REQ-23288-6.16.1-006" "REQ-23288-6.16.1-007" "REQ-23288-6.16.1-008"
  "REQ-23288-6.16.4-001"]
def PfdRequest.covers (r : PfdRequest) (snssai dnn : String) : Bool :=
  (r.snssais.isEmpty || r.snssais.contains snssai) && (r.dnns.isEmpty || r.dnns.contains dnn)

/-- Periodic reports are always due at the period; threshold reports only when the
information differs from the previous report. -/
@[req "REQ-23288-6.16.1-009"]
def pfdReportDue (reporting : PfdReporting) (previous current : List String) : Bool :=
  match reporting with
  | .periodic _ => true
  | .onChange => previous != current

theorem pfdReportDue_unchanged (l : List String) : pfdReportDue .onChange l l = false := by
  simp [pfdReportDue]

/-- The maximum number of objects is the maximum number of suggested PFD changes; the
accuracy and subscription data come with it. -/
@[req "REQ-23288-6.16.1-010" "REQ-23288-6.16.1-011" "REQ-23288-6.16.1-012"
  "REQ-23288-6.16.1-013"]
def pfdSuggestions (r : PfdRequest) (suggestions : List (String × Nat)) : List (String × Nat) :=
  limitObjects r.maxObjects suggestions

theorem pfdSuggestions_length (r : PfdRequest) (n : Nat) (s : List (String × Nat))
    (h : r.maxObjects = some n) : (pfdSuggestions r s).length ≤ n := by
  simp only [pfdSuggestions, h]
  exact limitObjects_length_le _ _

/-- A PFD: an identifier and its packet flow descriptions. -/
structure Pfd where
  id : Nat
  content : List String
  deriving DecidableEq, Repr

/-- A suggested PFD information: new, updated or deleted. -/
inductive PfdChange where
  | add (pfd : Pfd)
  | update (pfd : Pfd)
  | delete (id : Nat)
  deriving DecidableEq, Repr

/-- A PFD identifier that no PFD of the application uses. -/
def newPfdId (used : List Nat) : Nat := used.foldr max 0 + 1

theorem le_foldr_max (l : List Nat) : ∀ x ∈ l, x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih x h) (Nat.le_max_right _ _)

@[req "REQ-23288-6.16.4-002"]
theorem newPfdId_fresh (used : List Nat) : newPfdId used ∉ used := by
  intro h
  have := le_foldr_max used _ h
  simp only [newPfdId] at this
  omega

/-- The change suggested for new flows: a fresh identifier; for known ones: the
existing identifier; for obsolete ones: the identifier only. -/
@[req "REQ-23288-6.16.4-003" "REQ-23288-6.16.4-004" "REQ-23288-6.16.3-001"]
def suggestPfd (existing : List Pfd) (target : Option Nat) (content : List String) :
    Option PfdChange :=
  match target with
  | none => some (.add ⟨newPfdId (existing.map (·.id)), content⟩)
  | some i =>
    if existing.any (·.id == i) then
      some (if content.isEmpty then .delete i else .update ⟨i, content⟩)
    else none

theorem suggestPfd_add_fresh (existing : List Pfd) (content : List String) (p : Pfd)
    (h : suggestPfd existing none content = some (.add p)) : p.id ∉ existing.map (·.id) := by
  simp only [suggestPfd, Option.some.injEq, PfdChange.add.injEq] at h
  subst h
  exact newPfdId_fresh _

/-- A confidence in percent may be attached, from the UPF and NEF (PFDF) inputs. -/
@[req "REQ-23288-6.16.3-002"]
def pfdConfidence (agreeing total : Nat) : Nat := min agreeing total * 100 / total

theorem pfdConfidence_le (a t : Nat) : pfdConfidence a t ≤ 100 := by
  refine Nat.div_le_of_le_mul ?_
  exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _)

/-! ## Location accuracy (clause 6.17) -/

/-- A request for "Location Accuracy": any UE, positioning methods, location
information or areas. -/
structure LocationAccuracyRequest extends Request where
  positioningMethods : List String := []
  location : Option (Int × Int × Option Int) := none

/-- The target is any UE; either location information or areas of interest restrict the
scope. -/
@[req "REQ-23288-6.17.1-001" "REQ-23288-6.17.1-002" "REQ-23288-6.17.1-003"
  "REQ-23288-6.17.1-005"]
def LocationAccuracyRequest.ok (r : LocationAccuracyRequest) : Bool :=
  r.toRequest.common [] && r.target.isAnyUe && (r.location.isSome != !r.areas.isEmpty)

/-- The areas (lists of TAs and cells, possibly several) restrict the analytics, as may
the positioning methods. -/
@[req "REQ-23288-6.17.1-004" "REQ-23288-6.17.1-006" "REQ-23288-6.17.1-007"
  "REQ-23288-6.17.1-008"]
def LocationAccuracyRequest.covers (r : LocationAccuracyRequest) (area method : String) : Bool :=
  (r.areas.isEmpty || r.areas.contains area) &&
    (r.positioningMethods.isEmpty || r.positioningMethods.contains method)

/-- The subsets, accuracies, maximum number of objects and period. -/
@[req "REQ-23288-6.17.1-009" "REQ-23288-6.17.1-010" "REQ-23288-6.17.1-011"
  "REQ-23288-6.17.1-013"]
def locationAccuracyOutput (r : LocationAccuracyRequest) (perMethod : List (String × Nat)) :
    List (String × Nat) := limitObjects r.maxObjects perMethod

@[req "REQ-23288-6.17.1-012" "REQ-23288-6.17.1-014"]
theorem LocationAccuracyRequest.no_thresholds (r : LocationAccuracyRequest) (h : r.ok = true)
    (hs : r.subscription = false) : r.thresholds = [] := by
  simp only [LocationAccuracyRequest.ok, Bool.and_eq_true] at h
  exact Request.common_thresholds h.1.1 hs

/-- A training compares the result of a positioning method with a ground truth obtained
by another method: the error is the distance between the two. -/
@[req "REQ-23288-6.17.2-001"]
def positioningError (truth estimate : Int × Int) : Nat :=
  (estimate.1 - truth.1).natAbs + (estimate.2 - truth.2).natAbs

theorem positioningError_self (p : Int × Int) : positioningError p p = 0 := by
  simp [positioningError]

/-- Input data may be collected for an area of interest; the request may be one time or
a subscription. -/
@[req "REQ-23288-6.17.4-001" "REQ-23288-6.17.4-002"]
def trainingSamples (areas : List String) (samples : List (String × Nat)) : List (String × Nat) :=
  samples.filter (fun s => areas.contains s.1)

/-! ## End-to-end data volume transfer time (clause 6.18) -/

/-- The direction of the data. -/
inductive DataDirection where
  | ueToAf
  | afToUe
  deriving DecidableEq, Repr

/-- A request: the data volume, expected or observed, is the reference for collecting
the input data. -/
structure VolumeTimeRequest where
  volume : Nat
  direction : DataDirection
  supis : List String
  thresholds : List Nat := []

/-- One UE or a list of UEs, with the data volume and direction. -/
@[req "REQ-23288-6.18.1-001" "REQ-23288-6.18.1-002" "REQ-23288-6.18.1-004"]
def VolumeTimeRequest.ok (r : VolumeTimeRequest) : Bool := !r.supis.isEmpty && 0 < r.volume

/-- The consumers, an AF or NEF, for instance to select members of federated
learning. -/
@[req "REQ-23288-6.18.1-003" "REQ-23288-6.18.1-005" "REQ-23288-6.18.4-001"]
def volumeTimeConsumers : List Nf := [.af, .nef]

/-- The time to transfer a volume at a rate. -/
def transferTime (volume rate : Nat) : Nat := volume / rate

/-- The ratio (percent) of UEs whose time has reached each reporting threshold. -/
@[req "REQ-23288-6.18.3-001" "REQ-23288-6.18.3-002"]
def reachedRatios (thresholds times : List Nat) : List (Nat × Nat) :=
  thresholds.map (fun t => (t, times.countP (fun x => decide (t ≤ x)) * 100 / times.length))

theorem reachedRatios_le (ths times : List Nat) : ∀ p ∈ reachedRatios ths times, p.2 ≤ 100 := by
  intro p hp
  simp only [reachedRatios, List.mem_map] at hp
  obtain ⟨t, _, rfl⟩ := hp
  refine Nat.div_le_of_le_mul ?_
  exact Nat.mul_le_mul_right _ List.countP_le_length

/-- The input data: from the AF, OAM and NFs, with per-UE parameters when available; UE
locations from the AMF (for a UE or an Internal Group Id) and session data from the
SMF. -/
@[req "REQ-23288-6.18.2-001" "REQ-23288-6.18.2-002" "REQ-23288-6.18.4-002"
  "REQ-23288-6.18.4-003"]
def volumeTimeSources (perUe : Bool) : List (Nf × String) :=
  [(.af, "service data"), (.oam, "OAM data"), (.amf, "UE location"), (.smf, "session data")] ++
    (if perUe then [(.af, "per UE parameters")] else [])

/-- The AF data goes through the NEF for an untrusted AF, else from the AF itself. -/
@[req "REQ-23288-6.18.4-004" "REQ-23288-6.18.4-005" "REQ-23288-6.18.4-006"]
def volumeTimeAfService (trusted : Bool) : String :=
  if trusted then "Naf_EventExposure_Subscribe" else "Nnef_EventExposure_Subscribe"

/-! ## Relative proximity (clause 6.19) -/

/-- Additional attributes that may be reported besides the distance between two UEs. -/
inductive ProximityAttribute where
  | velocity
  | averageSpeed
  | orientation
  | trajectory
  deriving DecidableEq, Repr

/-- A request for "Relative Proximity". -/
structure ProximityRequest extends Request where
  directions : List String := []
  /-- The number of UEs for which one UE may report proximity information. -/
  numberOfUes : Option Nat := none
  attributes : List ProximityAttribute := []
  range : Nat := 0

/-- The request: target, optional slice, DNN and area. -/
@[req "REQ-23288-6.19.1-002" "REQ-23288-6.19.1-003" "REQ-23288-6.19.1-004"
  "REQ-23288-6.19.1-005"]
def ProximityRequest.ok (r : ProximityRequest) : Bool := r.toRequest.common []

/-- The area, directions, number of UEs and attributes of interest. -/
@[req "REQ-23288-6.19.1-006" "REQ-23288-6.19.1-007" "REQ-23288-6.19.1-008"
  "REQ-23288-6.19.1-009"]
def ProximityRequest.scope (r : ProximityRequest) :
    List String × List String × Option Nat × List ProximityAttribute :=
  (r.areas, r.directions, r.numberOfUes, r.attributes)

/-- The UEs within the proximity range, closest first, limited to the number of UEs and
the maximum number of objects. It helps improve location estimation or find nearby
UEs. -/
@[req "REQ-23288-6.19.1-001" "REQ-23288-6.19.1-010" "REQ-23288-6.19.1-013"
  "REQ-23288-6.19.4-001"]
def proximityList (r : ProximityRequest) (distances : List (String × Nat)) : List (String × Nat) :=
  limitObjects r.maxObjects (limitObjects r.numberOfUes
    (orderBy (·.2) .ascending (distances.filter (fun d => decide (d.2 ≤ r.range)))))

theorem proximityList_in_range (r : ProximityRequest) (d : List (String × Nat)) :
    ∀ p ∈ proximityList r d, p.2 ≤ r.range := by
  intro p hp
  have h₁ := (limitObjects_sublist _ _).subset hp
  have h₂ := (limitObjects_sublist _ _).subset h₁
  have h₃ := (orderBy_perm _ _ _).mem_iff.mp h₂
  simpa using (List.mem_filter.mp h₃).2

theorem proximityList_length (r : ProximityRequest) (n : Nat) (d : List (String × Nat))
    (h : r.maxObjects = some n) : (proximityList r d).length ≤ n := by
  simp only [proximityList, h]
  exact limitObjects_length_le _ _

/-- The accuracy preferences and period. -/
@[req "REQ-23288-6.19.1-011" "REQ-23288-6.19.1-012" "REQ-23288-6.19.1-014"]
def ProximityRequest.preferences (r : ProximityRequest) :
    Option Nat × List (String × Nat) × Period := (r.accuracy, r.subsetAccuracy, r.period)

/-- Where the UE application data come from: a trusted DCAF notifies the NWDAF
directly, an untrusted one through the NEF. -/
@[req "REQ-23288-6.19.4-004" "REQ-23288-6.19.4-005" "REQ-23288-6.19.4-006"
  "REQ-23288-6.19.4-007"]
def dcafPath (trusted : Bool) : List Nf := if trusted then [.dcaf, .nwdaf] else [.dcaf, .nef, .nwdaf]

theorem dcafPath_untrusted_via_nef : .nef ∈ dcafPath false ∧ .nef ∉ dcafPath true := by
  decide

/-- The NWDAF subscribes to OAM, collects MDT data per UE and the DCAF data, and may
keep reporting with a validity period. -/
@[req "REQ-23288-6.19.4-002" "REQ-23288-6.19.4-003" "REQ-23288-6.19.4-008"
  "REQ-23288-6.19.4-009"]
def proximitySources (authorised : Bool) : List (Nf × String) :=
  if authorised then [(.oam, "MDT input data (Table 6.19.2-1)"), (.dcaf, "Table 6.19.2-2")] else []

/-! ## PDU session traffic (clause 6.20) -/

/-- The consumer of PDU session traffic analytics may be a PCF. -/
@[req "REQ-23288-6.20.1-001"]
def pduSessionTrafficConsumers : List Nf := [.pcf]

end FiveGLean.TS23288
