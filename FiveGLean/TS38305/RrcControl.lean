/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.Broadcast

/-!
# TS 38.305 clauses 7.4.1.2 and 7.7 to 7.10: RRC support, gaps, windows and RRC states

The UE Tx TEG reporting, the pre-configured measurement gaps and PRS processing windows that
the serving gNB activates and deactivates, and positioning in RRC_INACTIVE and RRC_IDLE with
the SRS validity area.

Main properties: `active_subset_configured` (only pre-configured gaps and windows are ever
activated), `u2n_remote_not_supported`, `transmits_only_in_area` and
`idle_reported_when_connected`.
-/

namespace FiveGLean.TS38305.RrcControl

open FiveGLean.Spec

/-! ## UE Positioning Assistance Information for UL-TDOA (7.4.1.2) -/

/-- The kind of report asked for. -/
inductive TegReporting where
  | single
  | periodic
  deriving DecidableEq, Repr

/-- The gNB asks a UE that supports UE Tx TEG reporting for the association of its UL SRS
resources with the Tx TEGs, once or periodically, as the LMF requested. -/
@[req "REQ-38305-7.4.1.2-001" "REQ-38305-7.4.1.2-002"]
def tegRequest (ueSupports : Bool) (lmfWants : TegReporting) : Option TegReporting :=
  if ueSupports then some lmfWants else none

/-- No request goes to a UE that does not support the report. -/
theorem teg_needs_support (w : TegReporting) : tegRequest false w = none := rfl

/-! ## Pre-configured measurement gaps and PRS processing windows (7.7, 7.8) -/

/-- What is pre-configured. -/
inductive Kind where
  | measurementGap
  | prsWindow
  deriving DecidableEq, Repr

/-- Who asks the gNB to activate or deactivate. -/
inductive Requester where
  | ue
  | lmf
  deriving DecidableEq, Repr

/-- Gap activation is asked by the UE or the LMF; a processing window only by the LMF. -/
@[req "REQ-38305-7.7.1-001" "REQ-38305-7.8.1-001"]
def mayAsk : Kind → Requester → Bool
  | .measurementGap, _ => true
  | .prsWindow, r => r = .lmf

/-- A serving gNB: the pre-configured identifiers and the active ones, per kind. -/
structure ServingGnb where
  configured : List (Kind × Nat) := []
  active : List (Kind × Nat) := []
  /-- The UE is a U2N Remote UE. -/
  remoteUe : Bool := false
  deriving Repr

/-- Pre-configuration by the gNB after the LMF asked for it. A U2N Remote UE is not
supported. -/
def ServingGnb.preconfigure (g : ServingGnb) (k : Kind) (ids : List Nat) : Option ServingGnb :=
  if g.remoteUe then none
  else some { g with configured := ids.map (fun i => (k, i)) ++ g.configured }

/-- Neither procedure is supported for a U2N Remote UE. -/
theorem u2n_remote_not_supported (g : ServingGnb) (k : Kind) (ids : List Nat)
    (h : g.remoteUe = true) : g.preconfigure k ids = none := by
  simp [ServingGnb.preconfigure, h]

/-- The gNB activates an identifier on a request it accepts, only a pre-configured one. -/
@[req "REQ-38305-7.7.2-001" "REQ-38305-7.7.2-002"]
def ServingGnb.activate (g : ServingGnb) (k : Kind) (r : Requester) (id : Nat) :
    Option ServingGnb :=
  if mayAsk k r && g.configured.contains (k, id) then
    some { g with active := (k, id) :: g.active }
  else none

/-- The gNB deactivates on the request of the UE (gaps) or of the LMF. -/
@[req "REQ-38305-7.7.2-003" "REQ-38305-7.7.2-004"]
def ServingGnb.deactivate (g : ServingGnb) (k : Kind) (r : Requester) (id : Nat) :
    Option ServingGnb :=
  if mayAsk k r then some { g with active := g.active.filter (· != (k, id)) } else none

/-- One operation of the procedure. -/
inductive Op where
  | preconfigure (k : Kind) (ids : List Nat)
  | activate (k : Kind) (r : Requester) (id : Nat)
  | deactivate (k : Kind) (r : Requester) (id : Nat)

/-- A refused operation leaves the state unchanged. -/
def ServingGnb.step (g : ServingGnb) : Op → ServingGnb
  | .preconfigure k ids => (g.preconfigure k ids).getD g
  | .activate k r i => (g.activate k r i).getD g
  | .deactivate k r i => (g.deactivate k r i).getD g

/-- Only pre-configured gaps and windows are active. -/
def ServingGnb.ok (g : ServingGnb) : Prop := ∀ x ∈ g.active, x ∈ g.configured

/-- The invariant holds after any sequence of operations. -/
theorem active_subset_configured (ops : List Op) (g : ServingGnb) (h : g.ok) :
    (ops.foldl ServingGnb.step g).ok := by
  induction ops generalizing g with
  | nil => exact h
  | cons o t ih =>
    refine ih _ ?_
    cases o with
    | preconfigure k ids =>
      simp only [ServingGnb.step, ServingGnb.preconfigure]
      split
      · exact h
      · intro x hx
        exact List.mem_append_right _ (h x hx)
    | activate k r i =>
      simp only [ServingGnb.step, ServingGnb.activate]
      split <;> rename_i hc
      · simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hc.2
        · exact h x hx
      · exact h
    | deactivate k r i =>
      simp only [ServingGnb.step, ServingGnb.deactivate]
      split
      · intro x hx
        exact h x (List.mem_filter.1 hx).1
      · exact h

/-! ## RRC_INACTIVE (7.9) -/

/-- The SRS for positioning configuration of an inactive UE, valid in a list of cells. -/
structure InactiveSrs where
  validityArea : List Nat
  transmitting : Bool := true
  preconfigured : Bool := false
  deriving DecidableEq, Repr

/-- What the UE does when it reselects a cell or detects a location event. -/
inductive InactiveAction where
  | continueTransmission
  | resumeRequest
  | nothing
  deriving DecidableEq, Repr

/-- On reselection: continue inside the validity area, ask for a new configuration with an RRC
Resume Request outside of it. Positioning may be done while RRC_INACTIVE, with the SRS
configuration associated with a validity area. -/
@[req "REQ-38305-7.9-001" "REQ-38305-7.9-002" "REQ-38305-7.9-003"]
def reselect (s : InactiveSrs) (cell : Nat) : InactiveAction :=
  if !s.transmitting then .nothing
  else if cell ∈ s.validityArea then .continueTransmission else .resumeRequest

/-- The SRS transmission continues only inside the validity area. -/
theorem transmits_only_in_area (s : InactiveSrs) (c : Nat)
    (h : reselect s c = .continueTransmission) : c ∈ s.validityArea := by
  simp only [reselect] at h
  split at h
  · simp at h
  · split at h
    · assumption
    · simp at h

/-- A pre-configured SRS: when a configured periodic or triggered event is detected, the UE may
ask to activate it with an RRC Resume Request. -/
@[req "REQ-38305-7.9-004" "REQ-38305-7.9-005"]
def onLocationEvent (s : InactiveSrs) : InactiveAction :=
  if s.preconfigured then .resumeRequest else .nothing

/-! ## RRC_IDLE (7.10) -/

/-- Measurements made in RRC_IDLE are kept and reported when RRC_CONNECTED. -/
structure IdleMeasurements where
  connected : Bool := false
  stored : List Int := []
  reported : List Int := []
  deriving DecidableEq, Repr

/-- Measure (kept), or connect and report. -/
@[req "REQ-38305-7.10-001"]
def IdleMeasurements.step (s : IdleMeasurements) (e : Option Int) : IdleMeasurements :=
  match e with
  | some v => if s.connected then s else { s with stored := s.stored ++ [v] }
  | none => { connected := true, stored := [], reported := s.reported ++ s.stored }

/-- Connecting reports everything measured in RRC_IDLE. -/
theorem idle_reported_when_connected (s : IdleMeasurements) (v : Int) (h : s.connected = false) :
    v ∈ ((s.step (some v)).step none).reported := by
  simp [IdleMeasurements.step, h]

/-- Assistance data received by broadcast, or while connected, serves the measurements in
RRC_IDLE. -/
@[req "REQ-38305-7.10-002"]
def idleAssistance (broadcast connected : Option (List String)) : List String :=
  broadcast.getD [] ++ connected.getD []

end FiveGLean.TS38305.RrcControl
