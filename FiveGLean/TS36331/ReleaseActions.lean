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
def reestReporting : List Feature :=
  [.powerPrefIndication, .reportProximity, .obtainLocation, .idcConfig]

/-- SPS assistance, SCG deactivation preference, PCell pattern and the SCG. -/
def reestScg : List Feature :=
  [.spsAssistanceInfoReport, .scgDeactivationPreference, .measSubframePatternPCell,
    .scgConfiguration]

/-- Power limits and TDM pattern, with (NG)EN-DC, and NAICS. -/
def reestPower (enDc : Bool) : List Feature :=
  (if enDc then [.pMaxEutra, .pMaxUeFr1, .tdmPattern] else []) ++ [.naicsPCell]

/-- Delay budget, bandwidth preference, overheating and AILC. -/
def reestOthers : List Feature :=
  [.delayBudgetReporting, .bwPreference, .overheatingAssistance, .ailcBit]

/-- Release the configured features among `fs` and stop their timers. -/
def drop (fs : List Feature) (s : Establishment.State) : Establishment.State :=
  let gone := s.configured.filter fs.contains
  { configured := s.configured.filter fun f => !fs.contains f,
    timers := s.timers.filter fun t => !(gone.filterMap Establishment.timerOf).contains t }

/-- When the releases apply: at initiation without `attemptCondReconf`, or
after cell selection with it when no candidate is applied. -/
def due (attemptCondReconf applying afterSelection : Bool) : Bool :=
  if afterSelection then attemptCondReconf && !applying else !attemptCondReconf

@[req "REQ-36331-5.3.7.2-011" "REQ-36331-5.3.7.3-007"]
def releaseUdc (due : Bool) (s : Establishment.State) : Establishment.State :=
  if due then drop [.uplinkDataCompression] s else s

@[req "REQ-36331-5.3.7.2-018" "REQ-36331-5.3.7.2-019" "REQ-36331-5.3.7.2-020"
  "REQ-36331-5.3.7.2-021" "REQ-36331-5.3.7.3-013" "REQ-36331-5.3.7.3-014" "REQ-36331-5.3.7.3-015"
  "REQ-36331-5.3.7.3-016"]
def releaseReporting (due : Bool) (s : Establishment.State) : Establishment.State :=
  if due then drop reestReporting s else s

@[req "REQ-36331-5.3.7.2-022" "REQ-36331-5.3.7.2-023" "REQ-36331-5.3.7.2-024"
  "REQ-36331-5.3.7.2-025" "REQ-36331-5.3.7.3-017" "REQ-36331-5.3.7.3-018" "REQ-36331-5.3.7.3-019"
  "REQ-36331-5.3.7.3-020"]
def releaseScg (due : Bool) (s : Establishment.State) : Establishment.State :=
  if due then drop reestScg s else s

@[req "REQ-36331-5.3.7.2-027" "REQ-36331-5.3.7.2-028" "REQ-36331-5.3.7.2-029"
  "REQ-36331-5.3.7.2-030" "REQ-36331-5.3.7.3-022" "REQ-36331-5.3.7.3-023" "REQ-36331-5.3.7.3-024"
  "REQ-36331-5.3.7.3-025"]
def releasePower (due enDc : Bool) (s : Establishment.State) : Establishment.State :=
  if due then drop (reestPower enDc) s else s

@[req "REQ-36331-5.3.7.2-034" "REQ-36331-5.3.7.2-035" "REQ-36331-5.3.7.2-036"
  "REQ-36331-5.3.7.2-037" "REQ-36331-5.3.7.3-029" "REQ-36331-5.3.7.3-030" "REQ-36331-5.3.7.3-031"
  "REQ-36331-5.3.7.3-032"]
def releaseOthers (due : Bool) (s : Establishment.State) : Establishment.State :=
  if due then drop reestOthers s else s

/-- All the feature releases. -/
def releaseFeatures (due enDc : Bool) (s : Establishment.State) : Establishment.State :=
  releaseOthers due (releasePower due enDc (releaseScg due (releaseReporting due
    (releaseUdc due s))))

/-- Radio link and mobility timers stopped when re-establishment starts. -/
@[req "REQ-36331-5.3.7.2-004" "REQ-36331-5.3.7.2-005" "REQ-36331-5.3.7.2-007"
  "REQ-36331-5.3.7.2-009" "REQ-36331-5.3.7.2-010"]
def stopMobilityTimers (running : List Nat) : List Nat :=
  running.filter fun t => !([310, 312, 313, 316, 307, 370, 390] : List Nat).contains t

/-- Initiation of re-establishment: stop the radio link timers, start T311 and,
without `attemptCondReconf`, release the features. -/
def reestablish (attemptCondReconf enDc : Bool) (s : Establishment.State) :
    Establishment.State :=
  let r := releaseFeatures (due attemptCondReconf false false) enDc s
  { r with timers := stopMobilityTimers r.timers ++ [311] }

/-- T311 runs after the start of re-establishment. -/
theorem t311_running (a e : Bool) (s : Establishment.State) :
    311 ∈ (reestablish a e s).timers := by
  simp [reestablish]

/-- With `attemptCondReconf` nothing is released at initiation. -/
theorem postponed (e : Bool) (s : Establishment.State) :
    (reestablish true e s).configured = s.configured := by
  simp [reestablish, releaseFeatures, releaseUdc, releaseReporting, releaseScg, releasePower,
    releaseOthers, due]

/-- Timers stopped on every `RRCConnectionRelease`. -/
@[req "REQ-36331-5.3.8.3-003" "REQ-36331-5.3.8.3-004"]
def stopOnRelease (running : List Nat) : List Nat :=
  running.filter fun t => !([380, 316] : List Nat).contains t

/-- A release that answers a resume request for EDT or UP transmission using PUR
stops the establishment, barring and reselection priority timers. -/
@[req "REQ-36331-5.3.8.3-008" "REQ-36331-5.3.8.3-009" "REQ-36331-5.3.8.3-010"
  "REQ-36331-5.3.8.3-011" "REQ-36331-5.3.8.3-012" "REQ-36331-5.3.8.3-013" "REQ-36331-5.3.8.3-015"
  "REQ-36331-5.3.8.3-016" "REQ-36331-5.3.8.3-017"]
def stopOnEarlyRelease (edtOrPur : Bool) (running : List Nat) : List Nat :=
  if edtOrPur then
    running.filter fun t => !([300, 302, 303, 305, 306, 308, 320, 322, 323] : List Nat).contains t
  else running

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
