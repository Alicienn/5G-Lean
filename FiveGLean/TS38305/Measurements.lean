/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.AssistanceTransfer

/-!
# TS 38.305 clause 8, location information transfer over LPP

LMF-initiated requests with a required response time, the response or partial response of the
UE, the unsolicited delivery of information the UE already has, and the measurement options of
the request (time windows, joint measurement, frequency hopping).

Main properties: `answer_before_deadline`, `partial_when_late` and `hopping_needs_gap`.
-/

namespace FiveGLean.TS38305.Measurements

open FiveGLean.Spec
open FiveGLean.TS38305.Methods

/-! ## LMF-initiated transfer -/

/-- A measurement request: the measurements asked and the response time, with the options of
the NR methods: time windows, joint measurement across DL-PRS frequency layers and receive
frequency hopping. -/
structure Request where
  items : List String
  responseTime : Nat
  timeWindows : List (Nat × Nat) := []
  jointLayers : Nat := 1
  rxHopping : Bool := false
  /-- A measurement gap is configured. -/
  gapConfigured : Bool := false
  deriving DecidableEq, Repr

/-- A request is consistent: joint measurements span one to three layers, and frequency
hopping is asked only inside a configured measurement gap. -/
def Request.ok (r : Request) : Bool :=
  decide (1 ≤ r.jointLayers) && decide (r.jointLayers ≤ 3) && (!r.rxHopping || r.gapConfigured)

/-- The request may include time windows in which to perform the measurements on the indicated
DL-PRS resource sets. -/
@[req "REQ-38305-8.10.3.1.3.1-001" "REQ-38305-8.11.3.1.3.1-001"
  "REQ-38305-8.12.3.1.3.1-001"]
def inWindow (r : Request) (t : Nat) : Bool :=
  r.timeWindows.isEmpty || r.timeWindows.any (fun w => decide (w.1 ≤ t) && decide (t ≤ w.2))

/-- Without windows any instant will do. -/
theorem no_window_any_time (r : Request) (t : Nat) (h : r.timeWindows = []) :
    inWindow r t = true := by
  simp [inWindow, h]

/-- The request may ask for joint measurements across two or three DL-PRS positioning
frequency layers: two or three layers are accepted, four are not. -/
@[req "REQ-38305-8.10.3.1.3.1-002" "REQ-38305-8.12.3.1.3.1-002"]
def joint (items : List String) (time layers : Nat) : Request :=
  { items, responseTime := time, jointLayers := layers }

/-- A joint request of two or three layers is consistent. -/
theorem joint_ok (i : List String) (t l : Nat) (h : l = 2 ∨ l = 3) : (joint i t l).ok = true := by
  rcases h with rfl | rfl <;> rfl

/-- The request may ask for receive frequency hopping, within a configured measurement gap. -/
@[req "REQ-38305-8.10.3.1.3.1-003" "REQ-38305-8.11.3.1.3.1-002"
  "REQ-38305-8.12.3.1.3.1-003"]
def hopping (items : List String) (time : Nat) (gap : Bool) : Request :=
  { items, responseTime := time, rxHopping := true, gapConfigured := gap }

/-- Hopping is consistent only with a measurement gap. -/
theorem hopping_needs_gap (i : List String) (t : Nat) (g : Bool)
    (h : (hopping i t g).ok = true) : g = true := by
  cases g
  · simp [hopping, Request.ok] at h
  · rfl

/-- What the UE got: the items it measured, each with the time it was obtained. -/
structure Obtained where
  values : List (String × Nat) := []
  deriving Repr

/-- The answer: the requested measurements obtained before the response time, and a cause for
those not provided. -/
structure Response where
  values : List String
  cause : Option String := none
  sentAt : Nat
  deriving DecidableEq, Repr

/-- The UE answers before the response time elapses, with what it obtained in time; otherwise
with what it can, and a cause for the rest. -/
def respond (r : Request) (o : Obtained) : Response :=
  let got := (o.values.filter (fun v => decide (v.2 < r.responseTime) && r.items.contains v.1)).map
    Prod.fst
  { values := got
    cause := if r.items.all got.contains then none else some "not provided"
    sentAt := r.responseTime }

/-- The answer is sent no later than the response time, and holds only requested items
measured in time. -/
theorem answer_before_deadline (r : Request) (o : Obtained) :
    (respond r o).sentAt ≤ r.responseTime ∧ ∀ x ∈ (respond r o).values, x ∈ r.items := by
  refine ⟨Nat.le_refl _, fun x hx => ?_⟩
  simp only [respond, List.mem_map, List.mem_filter, Bool.and_eq_true,
    List.contains_iff_mem] at hx
  obtain ⟨v, ⟨_, _, h⟩, rfl⟩ := hx
  exact h

/-- When something requested is missing a cause is given. -/
theorem partial_when_late (r : Request) (o : Obtained) (x : String) (hx : x ∈ r.items)
    (h : x ∉ (respond r o).values) : (respond r o).cause = some "not provided" := by
  have : r.items.all (respond r o).values.contains = false := by
    rw [List.all_eq_false]
    exact ⟨x, hx, by simpa using h⟩
  change (if r.items.all (respond r o).values.contains then none else some "not provided") = _
  rw [this]
  rfl

/-- The UE of the GNSS, DL-AoD and DL-TDOA methods may also determine the integrity results of
the location it computed. -/
@[req "REQ-38305-8.1.3.3.1-001" "REQ-38305-8.11.3.1.3.1-003" "REQ-38305-8.12.3.1.3.1-004"]
def integrityResult (supported : Bool) (bound alertLimit : Nat) : Option Bool :=
  if supported then some (decide (bound ≤ alertLimit)) else none

/-- A UE without integrity support gives no result. -/
theorem no_integrity_without_support (b a : Nat) : integrityResult false b a = none := rfl

/-! ## UE-initiated delivery -/

/-- A Provide Location Information message of its own carries what the UE already has: it takes
no extra measurement. -/
def volunteer (m : Method) (available : List String) : Method × List String := (m, available)

/-- The GNSS delivery may include pseudo-ranges, carrier phases and other measurements already
available; the other legacy methods theirs. -/
@[req "REQ-38305-8.1.3.3.2-001" "REQ-38305-8.2.3.3.2-001" "REQ-38305-8.3.3.3.2-001"
  "REQ-38305-8.4.3.3.2-001"]
theorem volunteer_is_available (m : Method) (a : List String) : (volunteer m a).2 = a := rfl

/-- WLAN, Bluetooth, TBS and motion sensor deliveries: information or a location estimate
already available. -/
@[req "REQ-38305-8.5.3.3.2-001" "REQ-38305-8.6.3.3.2-001" "REQ-38305-8.7.3.3.2-001"
  "REQ-38305-8.8.3.3-001"]
def volunteerFor (sensorData : List String) (estimate : Option Nat) : List String × Option Nat :=
  (sensorData, estimate)

/-- NR E-CID, Multi-RTT and DL-AoD deliveries: measurements already available. -/
@[req "REQ-38305-8.9.3.3.2-001" "REQ-38305-8.10.3.1.3.2-001" "REQ-38305-8.11.3.1.3.2-001"]
def volunteerNr (measurements : List String) : List String := measurements

/-- DL-TDOA delivery: the measurements and, optionally, the DL-PRS-RSRP measurements already
available. -/
@[req "REQ-38305-8.12.3.1.3.2-001"]
def volunteerTdoa (measurements rsrp : List String) (includeRsrp : Bool) : List String :=
  measurements ++ (if includeRsrp then rsrp else [])

/-! ## NG-RAN initiated measurement configuration (8.3.4) -/

/-- When the LMF asks for UE measurements in an uplink E-CID procedure, the node may configure
the UE to report them through RRC. -/
@[req "REQ-38305-8.3.4.3.1-001"]
def configureUe (requestedUeMeasurements : List String) (configures : Bool) : List String :=
  if configures then requestedUeMeasurements else []

/-- A node that does not configure the UE asks it for nothing. -/
theorem not_configured_nothing (l : List String) : configureUe l false = [] := rfl

end FiveGLean.TS38305.Measurements
