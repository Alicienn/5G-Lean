/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Leaving
import FiveGLean.TS36331.ReleaseActions

/-!
# TS 36.331 clause 5.3.7.3: actions after cell selection during T311

What the UE does once a suitable cell, or an inter-RAT cell, is selected:
leave RRC_CONNECTED, apply a stored conditional reconfiguration, or send
`RRCConnectionReestablishmentRequest`.
-/

namespace FiveGLean.TS36331.ReestablishmentCell

open Establishment (Feature)

/-- The facts the choice depends on. -/
structure Selection where
  /-- The selected cell is E-UTRA. -/
  eutra : Bool
  /-- The selected cell is connected to the same core network type. -/
  sameCore : Bool
  /-- The failure was an MCG radio link or handover failure. -/
  rlfOrHandoverFailure : Bool
  attemptCondReconf : Bool
  /-- The cell is a candidate whose time condition has not expired. -/
  usableCandidate : Bool
  /-- NB-IoT control plane CIoT without security and without
  `cp-reestablishment`. -/
  cpWithoutReestablishment : Bool
  deriving Repr, DecidableEq

/-- The outcome. -/
inductive Outcome
  /-- Leave RRC_CONNECTED with cause `RRC connection failure`. -/
  | leave
  /-- Apply the stored `condReconfigurationToApply`. -/
  | applyCondReconf
  /-- Start T301 and send the request. -/
  | request
  deriving Repr, DecidableEq

/-- The decision. -/
@[req "REQ-36331-5.3.7.3-004" "REQ-36331-5.3.7.3-006" "REQ-36331-5.3.7.3-040"
  "REQ-36331-5.3.7.3-041"]
def decideCell (s : Selection) : Outcome :=
  if !s.eutra || !s.sameCore then .leave
  else if s.rlfOrHandoverFailure && s.attemptCondReconf && s.usableCandidate then
    .applyCondReconf
  else if s.cpWithoutReestablishment then .leave
  else .request

/-- An inter-RAT cell always ends in RRC_IDLE. -/
@[req "REQ-36331-5.3.7.3-043"]
theorem inter_rat_leaves (s : Selection) (h : s.eutra = false) : decideCell s = .leave := by
  simp [decideCell, h]

/-- Timers after the selection: T309 and T311 stop; T301 starts with the
request. -/
@[req "REQ-36331-5.3.7.3-002" "REQ-36331-5.3.7.3-005" "REQ-36331-5.3.7.3-037"]
def timersAfter (o : Outcome) (running : List Nat) : List Nat :=
  let left := running.filter fun t => t != 309 && t != 311
  if o = .request then left ++ [301] else left

theorem t301_iff_request (o : Outcome) (r : List Nat) (h : 301 ∉ r) :
    301 ∈ timersAfter o r ↔ o = .request := by
  unfold timersAfter
  cases o <;> simp [h]

/-- With `attemptCondReconf` the releases postponed at initiation are those of
clause 5.3.7.2: the assistance and reporting configurations are among them. -/
@[req "REQ-36331-5.3.7.3-007" "REQ-36331-5.3.7.3-013" "REQ-36331-5.3.7.3-014"
  "REQ-36331-5.3.7.3-015"]
theorem postponed_reporting :
    ∀ f ∈ [Feature.uplinkDataCompression, .powerPrefIndication, .reportProximity,
      .obtainLocation], f ∈ ReleaseActions.reestReleased := by
  decide

/-- The same for IDC, SPS assistance, SCG deactivation preference and the
PCell subframe pattern. -/
@[req "REQ-36331-5.3.7.3-016" "REQ-36331-5.3.7.3-017" "REQ-36331-5.3.7.3-018"
  "REQ-36331-5.3.7.3-019"]
theorem postponed_assistance :
    ∀ f ∈ [Feature.idcConfig, .spsAssistanceInfoReport, .scgDeactivationPreference,
      .measSubframePatternPCell], f ∈ ReleaseActions.reestReleased := by
  decide

/-- The same for the SCG, the EN-DC power limits and TDM pattern. -/
@[req "REQ-36331-5.3.7.3-020" "REQ-36331-5.3.7.3-022" "REQ-36331-5.3.7.3-023"
  "REQ-36331-5.3.7.3-024"]
theorem postponed_scg :
    ∀ f ∈ [Feature.scgConfiguration, .pMaxEutra, .pMaxUeFr1, .tdmPattern],
      f ∈ ReleaseActions.reestReleased := by
  decide

/-- The same for NAICS, delay budget, bandwidth preference and overheating. -/
@[req "REQ-36331-5.3.7.3-025" "REQ-36331-5.3.7.3-029" "REQ-36331-5.3.7.3-030"
  "REQ-36331-5.3.7.3-031"]
theorem postponed_others :
    ∀ f ∈ [Feature.naicsPCell, .delayBudgetReporting, .bwPreference, .overheatingAssistance],
      f ∈ ReleaseActions.reestReleased := by
  decide

/-- The releases, when the UE was configured with `attemptCondReconf` and does
not apply a candidate. -/
@[req "REQ-36331-5.3.7.3-032"]
def postponedReleases (attemptCondReconf : Bool) (o : Outcome) (s : Establishment.State) :
    Establishment.State :=
  if attemptCondReconf && o != .applyCondReconf then ReleaseActions.reestablish s else s

/-- Conditional reconfiguration measurements are removed unless a candidate is
applied. -/
@[req "REQ-36331-5.3.7.3-034" "REQ-36331-5.3.7.3-035" "REQ-36331-5.3.7.3-036"]
def measAfter (o : Outcome) (m : Leaving.Meas) : Leaving.Meas :=
  if o = .applyCondReconf then m else Leaving.removeCondMeas m

end FiveGLean.TS36331.ReestablishmentCell
