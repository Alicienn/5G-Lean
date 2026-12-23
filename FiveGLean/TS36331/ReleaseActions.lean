/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.EstablishmentStart

/-!
# TS 36.331 clauses 5.3.7.2, 5.3.7.3 and 5.3.8.3: re-establishment and release

The dedicated features released at re-establishment, the timers stopped there
and on `RRCConnectionRelease`, the release cause given to upper layers and the
idle measurement configuration received in the release.

Not modelled: MAC reset, SCell release, DAPS, PUR, ANR and redirection.
-/

namespace FiveGLean.TS36331.ReleaseActions

open Establishment (Feature)

/-- Reporting and assistance configurations released at re-establishment. -/
@[req "REQ-36331-5.3.7.2-018" "REQ-36331-5.3.7.2-019" "REQ-36331-5.3.7.2-020"
  "REQ-36331-5.3.7.2-021"]
def reestReporting : List Feature :=
  [.powerPrefIndication, .reportProximity, .obtainLocation, .idcConfig]

/-- SPS assistance, SCG deactivation preference, PCell pattern and the SCG. -/
@[req "REQ-36331-5.3.7.2-022" "REQ-36331-5.3.7.2-023" "REQ-36331-5.3.7.2-024"
  "REQ-36331-5.3.7.2-025"]
def reestScg : List Feature :=
  [.spsAssistanceInfoReport, .scgDeactivationPreference, .measSubframePatternPCell,
    .scgConfiguration]

/-- Power limits, TDM pattern and NAICS. -/
@[req "REQ-36331-5.3.7.2-027" "REQ-36331-5.3.7.2-028" "REQ-36331-5.3.7.2-029"
  "REQ-36331-5.3.7.2-030"]
def reestPower : List Feature := [.pMaxEutra, .pMaxUeFr1, .tdmPattern, .naicsPCell]

/-- Delay budget, bandwidth preference, overheating and AILC. -/
@[req "REQ-36331-5.3.7.2-034" "REQ-36331-5.3.7.2-035" "REQ-36331-5.3.7.2-036"
  "REQ-36331-5.3.7.2-037"]
def reestOthers : List Feature :=
  [.delayBudgetReporting, .bwPreference, .overheatingAssistance, .ailcBit]

/-- Everything released at re-establishment, including UDC. -/
@[req "REQ-36331-5.3.7.2-011"]
def reestReleased : List Feature :=
  reestReporting ++ reestScg ++ reestPower ++ reestOthers ++ [.uplinkDataCompression]

/-- Radio link and mobility timers stopped when re-establishment starts. -/
@[req "REQ-36331-5.3.7.2-004" "REQ-36331-5.3.7.2-005" "REQ-36331-5.3.7.2-007"
  "REQ-36331-5.3.7.2-009"]
def reestStopped : List Nat := [310, 312, 313, 316, 307, 370, 390]

/-- Re-establishment: release the features, stop their timers and the radio
link timers, start T311. -/
@[req "REQ-36331-5.3.7.2-010"]
def reestablish (s : Establishment.State) : Establishment.State :=
  let gone := s.configured.filter reestReleased.contains
  { configured := s.configured.filter fun f => !reestReleased.contains f,
    timers := (s.timers.filter fun t =>
      !(reestStopped ++ gone.filterMap Establishment.timerOf).contains t) ++ [311] }

/-- T311 runs after the start of re-establishment. -/
theorem t311_running (s : Establishment.State) : 311 ∈ (reestablish s).timers := by
  simp [reestablish]

/-- No listed feature survives. -/
theorem nothing_listed_left (s : Establishment.State) :
    ∀ f ∈ (reestablish s).configured, f ∉ reestReleased := by
  intro f hf h
  have h2 := (List.mem_filter.mp hf).2
  rw [List.contains_iff_mem.mpr h] at h2
  cases h2

/-- Timers of the procedures stopped on `RRCConnectionRelease`. -/
@[req "REQ-36331-5.3.8.3-003" "REQ-36331-5.3.8.3-004" "REQ-36331-5.3.8.3-008"
  "REQ-36331-5.3.8.3-009"]
def releaseProcedureTimers : List Nat := [380, 316, 300, 302]

/-- Barring timers stopped on release. -/
@[req "REQ-36331-5.3.8.3-010" "REQ-36331-5.3.8.3-011" "REQ-36331-5.3.8.3-012"
  "REQ-36331-5.3.8.3-013"]
def releaseBarringTimers : List Nat := [303, 305, 306, 308]

/-- Reselection priority timers stopped on release. -/
@[req "REQ-36331-5.3.8.3-015" "REQ-36331-5.3.8.3-016" "REQ-36331-5.3.8.3-017"]
def releasePriorityTimers : List Nat := [320, 322, 323]

/-- `releaseCause` of the message. -/
inductive Cause
  | loadBalancingTauRequired
  | csFallbackHighPriority
  | rrcSuspend
  | other
  deriving Repr, DecidableEq

/-- The cause given when leaving RRC_CONNECTED. -/
inductive LeaveCause
  | loadBalancingTauRequired
  | csFallbackHighPriority
  | rrcSuspension
  | other
  deriving Repr, DecidableEq

/-- The release cause passed to clause 5.3.12. -/
@[req "REQ-36331-5.3.8.3-054" "REQ-36331-5.3.8.3-055" "REQ-36331-5.3.8.3-058"
  "REQ-36331-5.3.8.3-060"]
def leaveCause : Cause → LeaveCause
  | .loadBalancingTauRequired => .loadBalancingTauRequired
  | .csFallbackHighPriority => .csFallbackHighPriority
  | .rrcSuspend => .rrcSuspension
  | .other => .other

/-- `VarMeasIdleConfig`, `VarMeasIdleReport` and T331. -/
structure Idle where
  duration : Option Nat := none
  carriersEutra : List Nat := []
  carriersNr : List Nat := []
  report : List Nat := []
  t331 : Option Nat := none
  deriving Repr, DecidableEq

/-- `measIdleConfig` in the release: clear, store and start T331. -/
@[req "REQ-36331-5.3.8.3-034" "REQ-36331-5.3.8.3-035" "REQ-36331-5.3.8.3-036"
  "REQ-36331-5.3.8.3-037"]
def configureIdle (_s : Idle) (duration : Nat) (eutra nr : List Nat) : Idle :=
  { duration := some duration, carriersEutra := eutra, carriersNr := nr, report := [],
    t331 := some duration }

/-- Old idle results are not kept. -/
theorem report_cleared (s : Idle) (d : Nat) (e n : List Nat) :
    (configureIdle s d e n).report = [] := rfl

end FiveGLean.TS36331.ReleaseActions
