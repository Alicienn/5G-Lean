/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.11.3 to 5.3.11.3b: actions on detection of radio link failure

What follows an MCG, SCG, duplication or DAPS source failure. The counting of
out-of-sync indications and the timers are in `LinkFailure.lean`.
-/

namespace FiveGLean.TS36331.RlfActions

/-- The facts after an MCG failure. -/
structure Mcg where
  /-- The UE is configured with (NG)EN-DC. -/
  endc : Bool := false
  t316Configured : Bool := false
  scgSuspended : Bool := false
  scgDeactivated : Bool := false
  /-- An NR PSCell change or addition is ongoing (T304 of the NR PSCell). -/
  pscellChangeOngoing : Bool := false
  securityActivated : Bool := false
  nbIot : Bool := false
  connectedTo5gc : Bool := false
  /-- Supports re-establishment for the Control Plane CIoT EPS optimisation. -/
  cpReestablishmentEps : Bool := false
  /-- Supports re-establishment for the Control Plane CIoT 5GS optimisation. -/
  cpReestablishment5gs : Bool := false
  truncatedTmsiConfigured : Bool := false

/-- The MCG failure can be reported through the SCG. -/
def Mcg.reportPossible (f : Mcg) : Bool :=
  f.endc && f.t316Configured && !f.scgSuspended && !f.scgDeactivated && !f.pscellChangeOngoing

/-- NB-IoT re-establishment for the control plane optimisation is possible
without AS security. -/
def Mcg.cpReestablishment (f : Mcg) : Bool :=
  if f.connectedTo5gc then f.cpReestablishment5gs && f.truncatedTmsiConfigured
  else f.cpReestablishmentEps

/-- What the UE does. -/
inductive Action
  /-- MCG failure information procedure (5.6.26). -/
  | reportMcgFailure
  | reestablish
  | leaveConnectionFailure
  | leaveOther
  deriving Repr, DecidableEq

/-- Without AS security: an NB-IoT UE re-establishes over the control plane or
leaves with a connection failure; another UE leaves with cause `other`. -/
@[req "REQ-36331-5.3.11.3-043" "REQ-36331-5.3.11.3-044" "REQ-36331-5.3.11.3-045"]
def onMcgUnsecured (nbIot cpReestablishment : Bool) : Action :=
  if nbIot then
    if cpReestablishment then .reestablish else .leaveConnectionFailure
  else .leaveOther

/-- Radio link failure of the MCG: report it where possible, else
re-establish. -/
@[req "REQ-36331-5.3.11.3-042" "REQ-36331-5.3.11.3-046"]
def onMcg (f : Mcg) : Action :=
  if f.reportPossible then .reportMcgFailure
  else if !f.securityActivated then onMcgUnsecured f.nbIot f.cpReestablishment
  else .reestablish

/-- With security and no MCG failure report the UE re-establishes. -/
theorem secured_reestablishes (f : Mcg) (h1 : f.reportPossible = false)
    (h2 : f.securityActivated = true) : onMcg f = .reestablish := by
  simp [onMcg, h1, h2]

/-- What can reveal a problem of the SCG radio link. -/
inductive ScgProblem
  | t313Expiry
  /-- Random access problem indication from SCG MAC. -/
  | randomAccess
  /-- SCG RLC of an SCG bearer, split DRB or split SRB reached the maximum
  retransmissions; `onPSCell` says that it is allowed to send on the PSCell. -/
  | maxRetransmissions (onPSCell : Bool)
  deriving Repr, DecidableEq

/-- Whether radio link failure is detected for the SCG (DC or NE-DC). -/
@[req "REQ-36331-5.3.11.3-010"]
def scgRlf : ScgProblem → Bool
  | .t313Expiry => true
  | .randomAccess => true
  | .maxRetransmissions onPSCell => onPSCell

/-- What an SCG failure leads to. -/
inductive ScgAction
  /-- SCG failure information (5.6.13). -/
  | reportScgFailure
  /-- Re-establishment of TS 38.331 (NE-DC with the MCG suspended). -/
  | reestablishNr
  deriving Repr, DecidableEq

/-- DC reports the SCG failure, as does NE-DC unless the MCG is suspended, in
which case it re-establishes. -/
@[req "REQ-36331-5.3.11.3-011" "REQ-36331-5.3.11.3-012"]
def onScg (neDc mcgSuspended : Bool) : ScgAction :=
  if neDc && mcgSuspended then .reestablishNr else .reportScgFailure

/-- The effects on the source cell group of a DAPS handover. -/
structure Source where
  drbSuspended : Bool := false
  macReset : Bool := false
  released : Bool := false
  deriving Repr, DecidableEq

/-- What can reveal a problem of the source cell during a DAPS handover. -/
inductive SourceProblem
  | t310Expiry
  | randomAccess
  /-- Source RLC of a DRB reached the maximum retransmissions; `onSourcePCell`
  says that it is allowed to send on the source PCell. -/
  | maxRetransmissions (onSourcePCell : Bool)
  deriving Repr, DecidableEq

/-- A source failure while T304 runs only drops the source connection. `none`:
no radio link failure of the source MCG is detected. -/
@[req "REQ-36331-5.3.11.3-016" "REQ-36331-5.3.11.3-017" "REQ-36331-5.3.11.3-018"
  "REQ-36331-5.3.11.3-019"]
def onDapsSource (daps t304Running : Bool) (p : SourceProblem) : Option Source :=
  if daps && t304Running && p != .maxRetransmissions false then some ⟨true, true, true⟩
  else none

/-- Events that are reported while the connection goes on. -/
inductive Event
  /-- An RLC entity restricted to SCells reached the maximum
  retransmissions. -/
  | scellOnlyRlcMaxRetransmissions (caDuplication : Bool)
  | t314Expiry
  | t315Expiry
  deriving Repr, DecidableEq

/-- What the UE initiates for them. -/
inductive Report
  /-- Failure information (5.6.21), RLC failure of type duplication. -/
  | duplicationFailure
  /-- `UEAssistanceInformation` with "early-out-of-sync" (5.6.10). -/
  | earlyOutOfSync
  /-- `UEAssistanceInformation` with "early-in-sync" (5.6.10). -/
  | earlyInSync
  deriving Repr, DecidableEq

/-- Duplication failure and the early synchronisation events. -/
@[req "REQ-36331-5.3.11.3-014" "REQ-36331-5.3.11.3-022" "REQ-36331-5.3.11.3-024"]
def report : Event → Option Report
  | .scellOnlyRlcMaxRetransmissions caDuplication =>
    if caDuplication then some .duplicationFailure else none
  | .t314Expiry => some .earlyOutOfSync
  | .t315Expiry => some .earlyInSync

end FiveGLean.TS36331.RlfActions
