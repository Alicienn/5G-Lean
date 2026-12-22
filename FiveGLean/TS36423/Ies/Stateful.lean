/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# IE rules that depend on history (TS 36.423 clause 9.2)

Lower layer presence status, user plane activity reports, the UE differentiation schedule and
the extended eNB UE X2AP ID.
-/

namespace FiveGLean.TS36423.Ies

/-! ## Lower Layer presence status change -/

/-- The values of *Lower Layer presence status change*. -/
inductive LowerLayerChange where
  | release
  | reestablish
  | suspend
  | resume
  deriving DecidableEq, Repr

/-- The state kept for one bearer set: whether lower layers are released or suspended, whether
the SCG is configured, and the parts that survive. -/
structure LowerLayers where
  released : Bool := false
  suspended : Bool := false
  scg : Bool := true
  pdcp : Bool := true
  x2Bearers : Bool := true
  s1Bearers : Bool := true
  ueContext : Bool := true
  deriving DecidableEq, Repr

/-- Applying a change. "re-establish" is allowed only after "release", "resume" only after
"suspend"; "release" and "suspend" keep PDCP, the X2-U and S1-U bearers and the UE context;
"resume" restores the SCG. -/
@[req "REQ-36423-9.2.145-001" "REQ-36423-9.2.145-002" "REQ-36423-9.2.145-003"
  "REQ-36423-9.2.145-005"]
def LowerLayers.apply (s : LowerLayers) : LowerLayerChange → Option LowerLayers
  | .release => some { s with released := true, scg := false }
  | .suspend => some { s with suspended := true, scg := false }
  | .reestablish => if s.released then some { s with released := false, scg := true } else none
  | .resume => if s.suspended then some { s with suspended := false, scg := true } else none

/-- "resume lower layers" restores the SCG. -/
@[req "REQ-36423-9.2.145-004"]
theorem resume_restores_scg (s t : LowerLayers) (h : s.apply .resume = some t) : t.scg = true := by
  simp only [LowerLayers.apply] at h
  split at h
  · cases h
    rfl
  · cases h

theorem apply_keeps_context (s t : LowerLayers) (c : LowerLayerChange) (h : s.apply c = some t) :
    t.pdcp = s.pdcp ∧ t.x2Bearers = s.x2Bearers ∧ t.s1Bearers = s.s1Bearers ∧
      t.ueContext = s.ueContext := by
  cases c <;> simp only [LowerLayers.apply] at h
  all_goals
    try split at h
    all_goals first
      | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
      | cases h

/-! ## User plane traffic activity report -/

/-- The values of the report. -/
inductive Activity where
  | inactive
  | reactivated
  deriving DecidableEq, Repr

/-- The next report for a reporting object: "re-activated" only after "inactive". `last` is the
previous report. -/
@[req "REQ-36423-9.2.130-001"]
def activityReportOk (last : Option Activity) (next : Activity) : Bool :=
  next != .reactivated || last == some .inactive

theorem first_report_not_reactivated : activityReportOk none .reactivated = false := rfl

/-! ## Subscription Based UE Differentiation Information -/

/-- The scheduled communication: days of the week (1 to 7) and start and end, in seconds since
midnight. -/
structure Schedule where
  days : Option (List Nat) := none
  start : Option Nat := none
  stop : Option Nat := none
  deriving DecidableEq, Repr

/-- Without *Day-Of-Week* every day is meant. -/
@[req "REQ-36423-9.2.136-001"]
def Schedule.onDay (s : Schedule) (day : Nat) : Bool := (s.days.map (·.contains day)).getD true

/-- Without *Time-Of-Day-Start* the schedule starts at the start of the day. -/
@[req "REQ-36423-9.2.136-002"]
def Schedule.startTime (s : Schedule) : Nat := s.start.getD 0

/-- The end time should be later than the start time. -/
@[req "REQ-36423-9.2.136-003"]
def Schedule.wellFormed (s : Schedule) : Bool := (s.stop.map fun t => decide (s.startTime < t)).getD true

theorem no_days_every_day (s : Schedule) (h : s.days = none) (d : Nat) : s.onDay d = true := by
  simp [Schedule.onDay, h]

/-! ## eNB UE X2AP ID Extension -/

/-- The two identifiers of an eNB side of a UE-associated signalling connection. -/
structure EnbUeId where
  id : Nat
  extension : Option Nat := none
  deriving DecidableEq, Repr

/-- When the connection was set up with the extension, both peers use it for its lifetime:
a message belongs to it only with both values. -/
@[req "REQ-36423-9.2.86-001"]
def EnbUeId.matches (connection message : EnbUeId) : Bool := connection == message

theorem extension_required (c m : EnbUeId) (x : Nat) (hc : c.extension = some x)
    (hm : m.extension = none) : c.matches m = false := by
  unfold EnbUeId.matches
  rw [beq_eq_false_iff_ne]
  intro h
  rw [h, hm] at hc
  cases hc

end FiveGLean.TS36423.Ies
