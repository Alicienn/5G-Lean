/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.12 and 5.3.5.9.6: leaving RRC_CONNECTED

Removal of the measurement configuration used only by conditional
reconfiguration, and what is kept or discarded on suspension and release.

Not modelled: the timers and the lower layer releases (see `UE.lean`).
-/

namespace FiveGLean.TS36331.Leaving

/-- A measurement identity links a report configuration and an object. -/
structure MeasId where
  id : Nat
  report : Nat
  object : Nat
  deriving Repr, DecidableEq

/-- The parts of `VarMeasConfig` concerned. `condReports` are the report
configurations with a conditional reconfiguration trigger. -/
structure Meas where
  reports : List Nat
  condReports : List Nat
  objects : List Nat
  ids : List MeasId
  deriving Repr, DecidableEq

/-- An object used by conditional reconfiguration triggers only. -/
def onlyCond (m : Meas) (o : Nat) : Bool :=
  (m.ids.any fun i => i.object == o) &&
    m.ids.all fun i => i.object != o || m.condReports.contains i.report

/-- Remove the conditional trigger configurations: their report configurations,
the objects only they use, and their measurement identities. -/
@[req "REQ-36331-5.3.12-014" "REQ-36331-5.3.12-015" "REQ-36331-5.3.12-016"]
def removeCondMeas (m : Meas) : Meas :=
  { reports := m.reports.filter fun r => !m.condReports.contains r,
    condReports := [],
    objects := m.objects.filter fun o => !onlyCond m o,
    ids := m.ids.filter fun i => !m.condReports.contains i.report }

/-- After the clean up of clause 5.3.5.9.6 no identity uses a conditional
trigger. -/
@[req "REQ-36331-5.3.5.9.6-003" "REQ-36331-5.3.5.9.6-004" "REQ-36331-5.3.5.9.6-005"]
theorem no_cond_identity (m : Meas) :
    ∀ i ∈ (removeCondMeas m).ids, i.report ∉ m.condReports := by
  intro i hi h
  have h2 := (List.mem_filter.mp hi).2
  rw [List.contains_iff_mem.mpr h] at h2
  cases h2

/-- The UE AS context and the information stored with it on suspension. -/
structure Context where
  resumeIdentity : Option Nat := none
  ncc : Option Nat := none
  continueRohc : Bool := false
  deriving Repr, DecidableEq

/-- On suspension the received resume identity, `nextHopChainingCount` and
`drb-ContinueROHC` are stored; an absent `drb-ContinueROHC` discards the old
one. -/
@[req "REQ-36331-5.3.12-020" "REQ-36331-5.3.12-021" "REQ-36331-5.3.12-022"]
def store (old : Context) (resumeIdentity : Nat) (ncc : Option Nat) (rohc : Bool) : Context :=
  { resumeIdentity := some resumeIdentity,
    ncc := ncc.orElse fun _ => old.ncc,
    continueRohc := rohc }

/-- What the UE holds in RRC_INACTIVE. -/
structure Inactive where
  asContext : Option Nat := none
  keys : Option Nat := none
  inactiveConfig : Option Nat := none
  serviceType : Option Nat := none
  appLayerConfig : Bool := false
  deriving Repr, DecidableEq

/-- Release: discard the inactive context and keys, release
`rrc-InactiveConfig`, the service type and the application layer measurement
configuration. -/
@[req "REQ-36331-5.3.12-027" "REQ-36331-5.3.12-028" "REQ-36331-5.3.12-029"
  "REQ-36331-5.3.12-036"]
def discard (_s : Inactive) : Inactive := {}

/-- Nothing sensitive stays after a release. -/
theorem discard_clears (s : Inactive) :
    (discard s).keys = none ∧ (discard s).asContext = none := ⟨rfl, rfl⟩

end FiveGLean.TS36331.Leaving
