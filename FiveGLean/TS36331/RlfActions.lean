/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.11.3: actions on detection of radio link failure

What follows an MCG, SCG, duplication or DAPS source failure. The counting of
out-of-sync indications and the timers are in `LinkFailure.lean`.
-/

namespace FiveGLean.TS36331.RlfActions

/-- The facts after an MCG failure. -/
structure Mcg where
  /-- (NG)EN-DC with T316, an active and not suspended SCG and no PSCell
  change ongoing. -/
  mcgFailureReportPossible : Bool
  securityActivated : Bool
  nbIot : Bool
  /-- NB-IoT re-establishment for control plane CIoT is available. -/
  cpReestablishment : Bool
  deriving Repr, DecidableEq

/-- What the UE does. -/
inductive Action
  /-- MCG failure information procedure (5.6.26). -/
  | reportMcgFailure
  | reestablish
  | leaveConnectionFailure
  | leaveOther
  deriving Repr, DecidableEq

/-- The action for an MCG failure. -/
@[req "REQ-36331-5.3.11.3-042" "REQ-36331-5.3.11.3-043" "REQ-36331-5.3.11.3-044"
  "REQ-36331-5.3.11.3-045"]
def onMcg (f : Mcg) : Action :=
  if f.mcgFailureReportPossible then .reportMcgFailure
  else if !f.securityActivated then
    if f.nbIot then
      if f.cpReestablishment then .reestablish else .leaveConnectionFailure
    else .leaveOther
  else .reestablish

/-- With security and no MCG failure report the UE re-establishes. -/
@[req "REQ-36331-5.3.11.3-046"]
theorem secured_reestablishes (f : Mcg) (h1 : f.mcgFailureReportPossible = false)
    (h2 : f.securityActivated = true) : onMcg f = .reestablish := by
  simp [onMcg, h1, h2]

/-- What an SCG failure leads to. -/
inductive ScgAction
  /-- SCG failure information (5.6.13). -/
  | reportScgFailure
  /-- Re-establishment of TS 38.331 (NE-DC with the MCG suspended). -/
  | reestablishNr
  deriving Repr, DecidableEq

/-- DC reports the SCG failure; NE-DC with a suspended MCG re-establishes. -/
@[req "REQ-36331-5.3.11.3-010" "REQ-36331-5.3.11.3-011" "REQ-36331-5.3.11.3-012"]
def onScg (neDc mcgSuspended : Bool) : ScgAction :=
  if neDc && mcgSuspended then .reestablishNr else .reportScgFailure

/-- RLC reached the maximum on an entity restricted to SCells: duplication
failure, not radio link failure. -/
@[req "REQ-36331-5.3.11.3-014"]
def onScellOnlyRlc (caDuplication : Bool) : Bool := caDuplication

/-- The effects on the source cell group of a DAPS handover. -/
structure Source where
  drbSuspended : Bool := false
  macReset : Bool := false
  released : Bool := false
  deriving Repr, DecidableEq

/-- A source failure while T304 runs only drops the source connection. -/
@[req "REQ-36331-5.3.11.3-016" "REQ-36331-5.3.11.3-017" "REQ-36331-5.3.11.3-018"
  "REQ-36331-5.3.11.3-019"]
def onDapsSource (daps t304Running : Bool) : Option Source :=
  if daps && t304Running then some ⟨true, true, true⟩ else none

/-- The early synchronisation events reported with `UEAssistanceInformation`. -/
inductive SyncEvent
  | earlyOutOfSync
  | earlyInSync
  deriving Repr, DecidableEq

/-- T314 and T315 expiry. -/
@[req "REQ-36331-5.3.11.3-022" "REQ-36331-5.3.11.3-024"]
def onTimer (t : Nat) : Option SyncEvent :=
  if t = 314 then some .earlyOutOfSync
  else if t = 315 then some .earlyInSync else none

/-- A neighbour measurement: cell and result. -/
abbrev Result := Nat × Int

/-- Best first. -/
def ordered (l : List Result) : List Result := l.mergeSort (fun a b => decide (b.2 ≤ a.2))

/-- The neighbour results of the report: without the PCell, best first. -/
@[req "REQ-36331-5.3.11.3-008"]
def neighbours (pcell : Nat) (l : List Result) : List Result :=
  ordered (l.filter fun r => r.1 != pcell)

theorem pcell_excluded (p : Nat) (l : List Result) : ∀ r ∈ neighbours p l, r.1 ≠ p := by
  intro r hr
  have := (List.mergeSort_perm _ _).mem_iff.mp hr
  simpa using (List.mem_filter.mp this).2

end FiveGLean.TS36331.RlfActions
