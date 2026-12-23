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

/-- A report configuration with a conditional trigger that a measurement
identity of the current configuration uses. -/
def condUsed (m : Meas) (r : Nat) : Bool :=
  m.condReports.contains r && m.ids.any fun i => i.report == r

/-- Remove the conditional trigger configurations that measurement identities
use: their report configurations, the objects only they use, and the identities.
A report configuration no identity uses stays. -/
@[req "REQ-36331-5.3.12-014" "REQ-36331-5.3.12-015" "REQ-36331-5.3.12-016"]
def removeCondMeas (m : Meas) : Meas :=
  { reports := m.reports.filter fun r => !condUsed m r,
    condReports := m.condReports.filter fun r => !condUsed m r,
    objects := m.objects.filter fun o => !onlyCond m o,
    ids := m.ids.filter fun i => !m.condReports.contains i.report }

/-- After the clean up of clause 5.3.5.9.6 no identity uses a conditional
trigger. -/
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

/-- On suspension the received resume identity (not for a BL UE or UE in CE
connected to 5GC, which stores the I-RNTIs), `nextHopChainingCount` and
`drb-ContinueROHC` are stored. Without `nextHopChainingCount` the stored one
is kept only if it corresponds to the stored KRRCint (`nccMatchesKey`); an
absent `drb-ContinueROHC` discards the old one. -/
@[req "REQ-36331-5.3.12-020" "REQ-36331-5.3.12-021" "REQ-36331-5.3.12-022"]
def store (old : Context) (bl5gc nccMatchesKey : Bool) (resumeIdentity : Nat)
    (ncc : Option Nat) (rohc : Bool) : Context :=
  { resumeIdentity := if bl5gc then none else some resumeIdentity,
    ncc := ncc.orElse fun _ => if nccMatchesKey then old.ncc else none,
    continueRohc := rohc }

end FiveGLean.TS36331.Leaving
