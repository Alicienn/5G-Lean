/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.General

/-!
# TS 38.305 clause 4.3: the standard positioning methods

The methods, the versions (UE-based, UE-assisted, NG-RAN node assisted, sidelink) each one
supports (Tables 4.3.1-1 and 4.3.1-2), which methods must be combined with others, and the
optional use of bandwidth aggregation and receive frequency hopping.

Main properties: `uplink_never_ue_based`, `aiml_only_ue_based`, `alone_no_3d` (a barometric or
motion sensor method alone does not give a 3D fix) and `hopping_only_on_request`.
-/

namespace FiveGLean.TS38305.Methods

open FiveGLean.Spec

/-- The standard positioning methods of clause 4.3.1. -/
inductive Method where
  | agnss
  | otdoa
  | ecid
  | wlan
  | bluetooth
  | tbs
  | barometer
  | motion
  | nrEcid
  | multiRtt
  | dlAod
  | dlTdoa
  | ulTdoa
  | ulAoa
  | slRtt
  | slAoa
  | slTdoa
  | slToa
  | dlAiml
  deriving DecidableEq, Repr

/-- The methods that use sidelink signals. -/
def Method.isSidelink : Method → Bool
  | .slRtt | .slAoa | .slTdoa | .slToa => true
  | _ => false

/-- The version of a method: where measurements are made and the position computed. -/
inductive Version where
  | ueBased
  | ueAssisted
  | ranAssisted
  | slTargetBased
  | slTargetAssisted
  deriving DecidableEq, Repr

/-- Tables 4.3.1-1 and 4.3.1-2: the versions supported in this release. The NG-RAN node
assisted versions, and SL versions, follow the tables; the SL methods have their own two
versions, the server being a SL Server UE or the LMF. -/
@[req "REQ-38305-4.3.1-001" "REQ-38305-4.3.1-002"]
def supports : Method → Version → Bool
  | .agnss, v | .barometer, v | .motion, v | .wlan, v | .bluetooth, v | .tbs, v
  | .dlTdoa, v | .dlAod, v => v = .ueBased || v = .ueAssisted
  | .otdoa, v => v = .ueAssisted
  | .ecid, v | .nrEcid, v | .multiRtt, v => v = .ueAssisted || v = .ranAssisted
  | .ulTdoa, v | .ulAoa, v => v = .ranAssisted
  | .dlAiml, v => v = .ueBased
  | .slRtt, v | .slAoa, v | .slTdoa, v | .slToa, v => v = .slTargetBased || v = .slTargetAssisted

/-- Uplink methods are only NG-RAN node assisted. -/
theorem uplink_never_ue_based (v : Version) (h : supports .ulTdoa v = true ∨ supports .ulAoa v = true) :
    v = .ranAssisted := by
  rcases h with h | h <;> simpa [supports] using h

/-- The downlink AI/ML method is only UE-based. -/
theorem aiml_only_ue_based (v : Version) (h : supports .dlAiml v = true) : v = .ueBased := by
  simpa [supports] using h

/-- Only the sidelink methods have SL-target versions. -/
theorem sl_versions_only_for_sl (m : Method) (v : Version)
    (hv : v = .slTargetBased ∨ v = .slTargetAssisted) (h : supports m v = true) :
    m.isSidelink = true := by
  rcases hv with rfl | rfl <;> cases m <;> simp_all [supports, Method.isSidelink]

/-- Every method has at least one supported version. -/
theorem every_method_supported (m : Method) :
    ∃ v, supports m v = true := by
  cases m
  case ulTdoa | ulAoa => exact ⟨.ranAssisted, by decide⟩
  case slRtt | slAoa | slTdoa | slToa => exact ⟨.slTargetBased, by decide⟩
  case dlAiml => exact ⟨.ueBased, by decide⟩
  all_goals exact ⟨.ueAssisted, by decide⟩

/-! ## Methods that are combined (4.3.4 to 4.3.10) -/

/-- A method that alone cannot give a 3D position of the UE: the barometric method only gives
the vertical component, the motion sensors only a relative displacement. -/
def Method.partialOnly : Method → Bool
  | .barometer | .motion => true
  | _ => false

/-- A 3D position needs, besides a partial method, a method that fixes the rest; partial
methods are used with other methods for hybrid positioning. -/
@[req "REQ-38305-4.3.5-001" "REQ-38305-4.3.9-001"]
def gives3D (ms : List Method) : Bool := ms.any (fun m => !m.partialOnly)

/-- Barometric and motion sensors alone give no 3D position. -/
theorem alone_no_3d (ms : List Method) (h : ∀ m ∈ ms, m.partialOnly = true) :
    gives3D ms = false := by
  simp only [gives3D, List.any_eq_false, Bool.not_eq_true']
  intro m hm
  simp [h m hm]

/-- The Bluetooth method may be combined with others (e.g. WLAN) to improve accuracy: a
combination is at least as accurate as its best member, the uncertainty of a combination
being the smallest of the uncertainties. -/
@[req "REQ-38305-4.3.7-001"]
def combinedUncertainty (first : Nat) (others : List Nat) : Nat := others.foldl min first

/-- Combining never makes the uncertainty worse. -/
theorem combined_le (a : Nat) (l : List Nat) : combinedUncertainty a l ≤ a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have := ih (min a x)
    exact Nat.le_trans this (Nat.min_le_left _ _)

/-! ## E-CID: no extra measurements for positioning alone (4.3.4, 4.3.10) -/

/-- How the measurements of an (NR) E-CID request are obtained: the UE reports what it has
available; the node configures RRC measurements only when close time coupling is needed. -/
@[req "REQ-38305-4.3.4-003" "REQ-38305-4.3.10-001"]
def ecidReport (requested available : List String) : List String :=
  requested.filter (fun r => r ∈ available)

/-- Nothing is reported that was not already available. -/
theorem ecid_no_extra_measurement (r a : List String) (x : String) (h : x ∈ ecidReport r a) :
    x ∈ a := by
  simp [ecidReport] at h
  exact h.2

/-- The serving node and cell of a UE are learnt by paging, registration or other methods. -/
@[req "REQ-38305-4.3.4-001"]
inductive CellKnowledge where
  | paging
  | registration
  | other
  deriving DecidableEq, Repr

/-- The signals on which uplink E-CID of a serving ng-eNB may be based. -/
@[req "REQ-38305-4.3.4-002"]
inductive UplinkEcidRat where
  | nr
  | geran
  | utra
  | wlan
  deriving DecidableEq, Repr

/-! ## Bandwidth aggregation and receive frequency hopping (4.3.11 to 4.3.15) -/

/-- Options a node may use to widen the effective signal bandwidth of a measurement. -/
structure MeasurementOptions where
  bandwidthAggregation : Bool := false
  rxFrequencyHopping : Bool := false
  deriving DecidableEq, Repr

/-- What a measuring side supports. -/
structure MeasurerCapabilities where
  aggregation : Bool := false
  hopping : Bool := false
  deriving DecidableEq, Repr

/-- A node aggregates bandwidth when it supports it and chooses to: the option is optional.
Receive frequency hopping is used when the capabilities allow it and the positioning server
asks for it. -/
@[req "REQ-38305-4.3.11-001" "REQ-38305-4.3.12-001" "REQ-38305-4.3.13-001" "REQ-38305-4.3.14-001"]
def chooseOptions (cap : MeasurerCapabilities) (wantAggregation requestHopping : Bool) :
    MeasurementOptions :=
  { bandwidthAggregation := cap.aggregation && wantAggregation
    rxFrequencyHopping := cap.hopping && requestHopping }

/-- Frequency hopping is used only on the request of the positioning server. -/
@[req "REQ-38305-4.3.11-002" "REQ-38305-4.3.12-002" "REQ-38305-4.3.13-002"]
theorem hopping_only_on_request (c : MeasurerCapabilities) (w r : Bool)
    (h : (chooseOptions c w r).rxFrequencyHopping = true) : r = true ∧ c.hopping = true := by
  simp [chooseOptions] at h
  exact ⟨h.2, h.1⟩

/-- Aggregation is used only when the measuring side supports it. -/
@[req "REQ-38305-4.3.15-001"]
theorem aggregation_needs_capability (c : MeasurerCapabilities) (w r : Bool)
    (h : (chooseOptions c w r).bandwidthAggregation = true) : c.aggregation = true := by
  simp [chooseOptions] at h
  exact h.1

end FiveGLean.TS38305.Methods
