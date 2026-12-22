/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: member UE selection assistance (clause 4.15.13)
-/

namespace FiveGLean.TS23502.MemberSelection

open FiveGLean.Spec

/-- A filtering criterion with its value. -/
structure Criterion where
  kind : Nat
  value : Nat
  deriving DecidableEq, Repr

/-- A selection assistance subscription. -/
structure Subscription where
  criteria : List Criterion
  targets : List Nat
  expiry : Option Nat
  timeWindow : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- The AF may update parameters, criteria values, add or remove criteria, and
delete the subscription; it may also use exposure without the NEF. -/
@[req "REQ-23502-4.15.13.0-001" "REQ-23502-4.15.13.0-002"
  "REQ-23502-4.15.13.0-003" "REQ-23502-4.15.13.0-004"]
def update (s : Subscription) (add : List Criterion) (remove : List Nat)
    (expiry : Option Nat) : Subscription :=
  { s with criteria := (s.criteria.filter fun c => !remove.contains c.kind) ++ add,
           expiry := expiry.orElse fun _ => s.expiry }

/-- Updating criteria never changes the target list. -/
@[req "REQ-23502-4.15.13.1-001"]
theorem update_targets (s : Subscription) (a : List Criterion) (r : List Nat)
    (e : Option Nat) : (update s a r e).targets = s.targets := rfl

/-- Selection may bypass the NEF, and the subscription may be deleted. -/
@[req "REQ-23502-4.15.13.0-005" "REQ-23502-4.15.13.0-006"]
def delete (subs : List (Nat × Subscription)) (id : Nat) : List (Nat × Subscription) :=
  subs.filter (·.1 != id)

/-- The NEF may derive recommended time windows within the requested ones from the
analytics validity, with possibly different candidate lists per window. -/
@[req "REQ-23502-4.15.13.1-002" "REQ-23502-4.15.13.1-003"
  "REQ-23502-4.15.13.1-004"]
def recommendedWindows (requested : List (Nat × Nat)) (validUntil : Nat) :
    List (Nat × Nat) :=
  (requested.filter fun w => w.1 < validUntil).map fun w => (w.1, min w.2 validUntil)

/-- A recommended window stays within a requested one. -/
theorem recommendedWindows_within (r : List (Nat × Nat)) (v : Nat) :
    ∀ w ∈ recommendedWindows r v, ∃ q ∈ r, w.1 = q.1 ∧ w.2 ≤ q.2 := by
  intro w hw
  simp only [recommendedWindows, List.mem_map, List.mem_filter] at hw
  obtain ⟨q, ⟨hq, _⟩, rfl⟩ := hw
  exact ⟨q, hq, rfl, Nat.min_le_left _ _⟩

/-- The AF may request criteria such as distinct moving directions and a minimum
separation distance. -/
@[req "REQ-23502-4.15.13.2-001" "REQ-23502-4.15.13.2-002"
  "REQ-23502-4.15.13.2-003"]
def separated (minimum : Nat) (positions : List Nat) : Bool :=
  positions.all fun a => positions.all fun b =>
    a == b || minimum ≤ (max a b - min a b)

/-- With a QoS criterion the UEs meeting or exceeding it are listed; the NEF may
restrict SMF discovery to a slice and DNN, or ask through the UDM, and the SMF may
set up monitoring in the UPF. -/
@[req "REQ-23502-4.15.13.3.1-001" "REQ-23502-4.15.13.3.3-001"
  "REQ-23502-4.15.13.3.3-002" "REQ-23502-4.15.13.3.3-003"]
def qosCandidates (threshold : Nat) (measured : List (Nat × Nat)) : List Nat :=
  (measured.filter fun m => threshold ≤ m.2).map (·.1)

/-- Every listed UE meets the threshold. -/
theorem qosCandidates_meet (t : Nat) (m : List (Nat × Nat)) :
    ∀ u ∈ qosCandidates t m, ∃ q, (u, q) ∈ m ∧ t ≤ q := by
  intro u hu
  simp only [qosCandidates, List.mem_map, List.mem_filter] at hu
  obtain ⟨⟨a, q⟩, ⟨h1, h2⟩, rfl⟩ := hu
  exact ⟨q, h1, by simpa using h2⟩

/-- Selection by location may give sub-areas with a maximum per sub-area. -/
@[req "REQ-23502-4.15.13.4-001"]
def perArea (quota : Nat) (inArea : List Nat) : List Nat := inArea.take quota

/-- The NEF tracks UEs that may leave the coverage area, updating the candidates
and notifying the AF. -/
@[req "REQ-23502-4.15.13.4-002" "REQ-23502-4.15.13.4-003"]
def dropLeaving (candidates leaving : List Nat) : List Nat × Bool :=
  (candidates.filter fun u => !leaving.contains u, candidates.any leaving.contains)

/-- A Service Experience selection request. -/
structure Experience where
  threshold : Nat
  area : Option Nat
  window : Option (Nat × Nat)
  weights : List (Nat × Nat)
  experienceType : Option Nat
  deriving DecidableEq, Repr

/-- Service experience criteria with area, time windows, contribution weights and
experience type. -/
@[req "REQ-23502-4.15.13.5.1-001" "REQ-23502-4.15.13.5.1-002"
  "REQ-23502-4.15.13.5.1-003" "REQ-23502-4.15.13.5.1-004"]
def experienceRequest (threshold : Nat) (area : Option Nat) : Experience :=
  ⟨threshold, area, none, [], none⟩

/-- Optional window, weights and type. -/
@[req "REQ-23502-4.15.13.5.1-005" "REQ-23502-4.15.13.5.1-006"
  "REQ-23502-4.15.13.5.1-007" "REQ-23502-4.15.13.5.1-008"]
def withWeights (e : Experience) (window : Option (Nat × Nat)) (weights : List (Nat × Nat))
    (ty : Option Nat) : Experience := { e with window, weights, experienceType := ty }

/-- The NEF interprets the experience type by operator policy and applies weights
to the measured experience before comparing with the threshold. -/
@[req "REQ-23502-4.15.13.5.2-001" "REQ-23502-4.15.13.5.2-002"]
def experienceCandidates (e : Experience) (weight : Nat → Nat) (measured : List (Nat × Nat)) :
    List Nat :=
  (measured.filter fun m => e.threshold ≤ weight m.1 * m.2).map (·.1)

/-- An end to end data volume transfer time request. -/
structure VolumeTime where
  average : Option Nat
  variance : Option Nat
  area : Option Nat
  window : Option (Nat × Nat)
  dataVolume : Option (Nat × Nat)
  repetitions : Option Nat
  geographic : Bool
  deriving DecidableEq, Repr

/-- The criteria may hold average and variance of the transfer time, area, windows,
volumes, repetitions and a geographic distribution request. -/
@[req "REQ-23502-4.15.13.6.1-001" "REQ-23502-4.15.13.6.1-002"
  "REQ-23502-4.15.13.6.1-003" "REQ-23502-4.15.13.6.1-004"]
def volumeRequest (average variance area : Option Nat) : VolumeTime :=
  ⟨average, variance, area, none, none, none, false⟩

/-- Optional windows, volumes, repetitions and distribution. -/
@[req "REQ-23502-4.15.13.6.1-005" "REQ-23502-4.15.13.6.1-006"
  "REQ-23502-4.15.13.6.1-007" "REQ-23502-4.15.13.6.1-008"]
def withVolume (v : VolumeTime) (window dataVolume : Option (Nat × Nat))
    (repetitions : Option Nat) (geographic : Bool) : VolumeTime :=
  { v with window, dataVolume, repetitions, geographic }

/-- Candidates meet the average and variance bounds. -/
@[req "REQ-23502-4.15.13.6.2-001"]
def volumeCandidates (v : VolumeTime) (measured : List (Nat × Nat × Nat)) : List Nat :=
  (measured.filter fun m =>
    v.average.all (m.2.1 ≤ ·) && v.variance.all (m.2.2 ≤ ·)).map (·.1)

end FiveGLean.TS23502.MemberSelection
