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
  /-- An NB-IoT UE connected to EPC. -/
  nbIotEpc : Bool
  /-- It supports re-establishment for control plane CIoT EPS optimisation. -/
  supportsCpReestablishment : Bool
  securityActivated : Bool
  /-- `cp-reestablishment` is in SIB2-NB. -/
  cpReestablishmentBroadcast : Bool

/-- The outcome. -/
inductive Outcome
  /-- Leave RRC_CONNECTED with cause `RRC connection failure`. -/
  | leave
  /-- Apply the stored `condReconfigurationToApply`. -/
  | applyCondReconf
  /-- Start T301 and send the request. -/
  | request
  deriving Repr, DecidableEq

/-- On a suitable cell: an NB-IoT UE that needs control plane re-establishment
where it is not broadcast leaves, else the request is sent. -/
@[req "REQ-36331-5.3.7.3-040" "REQ-36331-5.3.7.3-041"]
def requestOrLeave (s : Selection) : Outcome :=
  if s.nbIotEpc && s.supportsCpReestablishment && !s.securityActivated &&
      !s.cpReestablishmentBroadcast then .leave
  else .request

/-- The decision. An inter-RAT cell always ends in RRC_IDLE. -/
@[req "REQ-36331-5.3.7.3-004" "REQ-36331-5.3.7.3-006" "REQ-36331-5.3.7.3-043"]
def decideCell (s : Selection) : Outcome :=
  if !s.eutra || !s.sameCore then .leave
  else if s.rlfOrHandoverFailure && s.attemptCondReconf && s.usableCandidate then
    .applyCondReconf
  else requestOrLeave s

/-- An inter-RAT cell always ends in RRC_IDLE. -/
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

/-- The releases, when the UE was configured with `attemptCondReconf` and does
not apply a candidate. -/
def postponedReleases (attemptCondReconf enDc : Bool) (o : Outcome) (s : Establishment.State) :
    Establishment.State :=
  ReleaseActions.postponedFeatures attemptCondReconf (o == .applyCondReconf) enDc s

/-- Conditional reconfiguration measurements are removed unless a candidate is
applied. -/
@[req "REQ-36331-5.3.7.3-034" "REQ-36331-5.3.7.3-035" "REQ-36331-5.3.7.3-036"]
def measAfter (o : Outcome) (m : Leaving.Meas) : Leaving.Meas :=
  if o = .applyCondReconf then m else Leaving.removeCondMeas m

end FiveGLean.TS36331.ReestablishmentCell
