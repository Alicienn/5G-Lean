/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.10: detection of radio link failure and what follows

Which detection a trigger leads to (the source cell of a DAPS handover, an RLC
failure that is only reported, or radio link failure of the MCG), the `rlf-Cause`
of each trigger (5.3.10.4), what is told to other parts, and the radio link
failure of the SCG. The choice of the recovery after MCG failure is
`McgRlf.action`; `Dedicated` runs the MCG case on the UE machine; the timers
N310, N311 and T310 are in `UE`.
-/

namespace FiveGLean.TS38331.RlfReport

/-! ## Cell identities in the reports -/

structure CellId where
  global : Option Nat := none
  tac : Option Nat := none
  pci : Nat
  frequency : Nat
  deriving Repr, DecidableEq

inductive Identity where
  | cgi (global : Nat) (tac : Option Nat)
  | physical (pci frequency : Nat)
  deriving Repr, DecidableEq

/-- The global identity where known, else the physical one. -/
def identify (c : CellId) : Identity :=
  match c.global with
  | some g => .cgi g c.tac
  | none => .physical c.pci c.frequency

end FiveGLean.TS38331.RlfReport

namespace FiveGLean.TS38331.LinkFail

open FiveGLean.Spec

/-! ## Triggers and their `rlf-Cause` (5.3.10.3, 5.3.10.4) -/

inductive Trigger where
  | t310
  | t312
  /-- Random access problem indication from MAC; whether the random access was
  initiated for beam failure recovery. -/
  | randomAccess (beamFailureRecovery : Bool)
  | rlcMaxRetx
  /-- Consistent uplink LBT failure indication. -/
  | lbt
  /-- BH RLF indication received on the BAP entity. -/
  | bhRlf
  deriving Repr, DecidableEq

/-- The values of `rlf-Cause`. -/
inductive Cause where
  | t310Expiry
  | beamFailureRecoveryFailure
  | randomAccessProblem
  | rlcMaxNumRetx
  | lbtFailure
  | bhRlfRecoveryFailure
  | t312Expiry
  deriving Repr, DecidableEq

/-- The causes of the T310 expiry (`none`) and of the random access problem,
with or without beam failure recovery (`some`). -/
@[req "REQ-38331-5.3.10.4-002" "REQ-38331-5.3.10.4-003" "REQ-38331-5.3.10.4-004"]
def accessCause : Option Bool → Cause
  | none => .t310Expiry
  | some true => .beamFailureRecoveryFailure
  | some false => .randomAccessProblem

@[req "REQ-38331-5.3.10.4-005" "REQ-38331-5.3.10.4-006" "REQ-38331-5.3.10.4-007"
  "REQ-38331-5.3.10.4-008"]
def rlfCause : Trigger → Cause
  | .t310 => accessCause none
  | .randomAccess bfr => accessCause (some bfr)
  | .rlcMaxRetx => .rlcMaxNumRetx
  | .lbt => .lbtFailure
  | .bhRlf => .bhRlfRecoveryFailure
  | .t312 => .t312Expiry

/-! ## Which detection (5.3.10.1, 5.3.10.3) -/

/-- The two links of a DAPS handover. -/
structure Daps where
  dapsBearer : Bool := true
  /-- T304 of the handover to the target cell runs. -/
  targetT304 : Bool := true
  sourceT310 : Bool := false
  sourceConnected : Bool := true
  sourceDrbsSuspended : Bool := false
  sourceRlf : Bool := false
  sourceMacResets : Nat := 0
  deriving Repr, DecidableEq

/-- N310 consecutive out-of-sync indications for the source SpCell during a
DAPS handover start the source T310. -/
@[req "REQ-38331-5.3.10.1-002"]
def onSourceOutOfSync (reachedN310 : Bool) (d : Daps) : Daps :=
  if d.dapsBearer && d.targetT304 && reachedN310 then { d with sourceT310 := true } else d

/-- Radio link failure of the source cell during a DAPS handover only drops
the source. -/
@[req "REQ-38331-5.3.10.3-002" "REQ-38331-5.3.10.3-003" "REQ-38331-5.3.10.3-004"
  "REQ-38331-5.3.10.3-005"]
def onSourceRlf (d : Daps) : Daps :=
  { d with sourceRlf := true, sourceDrbsSuspended := true,
           sourceMacResets := d.sourceMacResets + 1, sourceConnected := false }

/-- The handover towards the target goes on. -/
theorem handover_survives_source_rlf (d : Daps) :
    (onSourceRlf d).targetT304 = d.targetT304 := rfl

structure DetectCtx where
  /-- A DAPS bearer is configured and T304 is running. -/
  dapsHandover : Bool := false
  /-- For an RLC indication: CA duplication is configured and activated and the
  logical channel may only use SCells. -/
  scellDuplication : Bool := false
  /-- One of T300, T301, T304, T311 or T319 is running. -/
  procedureTimer : Bool := false
  sdtOngoing : Bool := false
  t304 : Bool := false
  iabNode : Bool := false
  deriving Repr, DecidableEq

/-- Whether an indication counts for the PCell in the current state. -/
def counts (c : DetectCtx) : Trigger → Bool
  | .t310 | .t312 => true
  | .randomAccess _ => !c.procedureTimer && !c.sdtOngoing
  | .rlcMaxRetx => !c.sdtOngoing
  | .bhRlf => c.iabNode
  | .lbt => !c.t304

inductive Detection where
  | sourceRlf
  | reportRlcFailure
  | mcgRlf
  /-- The indication does not count. -/
  | ignored
  deriving Repr, DecidableEq

/-- What a trigger of the MCG leads to; `source` says that it concerns the
source cell of a DAPS handover. -/
@[req "REQ-38331-5.3.10.3-006" "REQ-38331-5.3.10.3-007" "REQ-38331-5.3.10.3-008"]
def detect (c : DetectCtx) (source : Bool) (t : Trigger) : Detection :=
  if c.dapsHandover && source then
    match t with
    | .t312 | .bhRlf => .ignored
    | _ => .sourceRlf
  else if !counts c t then .ignored
  else if t = .rlcMaxRetx && c.scellDuplication then .reportRlcFailure
  else .mcgRlf

/-- An RLC failure on a duplication leg restricted to SCells never declares
radio link failure of the MCG. -/
theorem scell_duplication_only_reports (c : DetectCtx) (h : c.scellDuplication = true) :
    detect c false .rlcMaxRetx ≠ .mcgRlf := by
  cases hs : c.sdtOngoing <;> simp [detect, counts, h, hs]

/-! ## What is told to other parts at MCG failure -/

inductive Notice where
  | discardSegments
  /-- PC5 unicast link release or `NotificationMessageSidelink` towards the
  remote and child UEs. -/
  | notifySidelinkRemotes
  /-- Indication over the non-3GPP connection to the N3C remote UE. -/
  | notifyN3cRemote
  deriving Repr, DecidableEq

/-- The stored segments are discarded; relay UEs tell the UEs behind them. -/
@[req "REQ-38331-5.3.10.3-009" "REQ-38331-5.3.10.3-011" "REQ-38331-5.3.10.3-013"]
def notices (sidelinkRelay n3cRelay : Bool) : List Notice :=
  .discardSegments :: (if sidelinkRelay then [.notifySidelinkRemotes] else [])
    ++ (if n3cRelay then [.notifyN3cRemote] else [])

/-! ## SCG radio link failure -/

structure ScgCtx where
  duplicationReportOnly : Bool := false
  deactivated : Bool := false
  mcgSuspended : Bool := false
  nrDc : Bool := true
  deriving Repr, DecidableEq

inductive ScgFollow where
  | rlcFailureReport
  | stopRlm
  | stopBfd
  | scgFailureInformation
  | reestablishNr
  | reestablishEutra
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.10.3-015" "REQ-38331-5.3.10.3-016"]
def afterScgRlf (c : ScgCtx) : List ScgFollow :=
  if c.duplicationReportOnly then [.rlcFailureReport]
  else (if c.deactivated then [.stopRlm, .stopBfd] else []) ++ [scgPath c]
where
  scgPath (c : ScgCtx) : ScgFollow :=
    if !c.mcgSuspended then .scgFailureInformation
    else if c.nrDc then .reestablishNr else .reestablishEutra

/-- A deactivated SCG also stops its link and beam failure monitoring. -/
@[req "REQ-38331-5.3.10.3-017" "REQ-38331-5.3.10.3-018"]
theorem deactivated_scg_stops_monitoring (c : ScgCtx) (h : c.duplicationReportOnly = false)
    (hd : c.deactivated = true) : .stopRlm ∈ afterScgRlf c ∧ .stopBfd ∈ afterScgRlf c := by
  simp [afterScgRlf, h, hd]

/-- While the MCG transmits, the SCG failure is reported. -/
@[req "REQ-38331-5.3.10.3-019"]
theorem scg_failure_reported (c : ScgCtx) (h : c.duplicationReportOnly = false)
    (hs : c.mcgSuspended = false) : .scgFailureInformation ∈ afterScgRlf c := by
  simp [afterScgRlf, afterScgRlf.scgPath, h, hs]

/-- With the MCG suspended too, the UE re-establishes in NR or in E-UTRA. -/
@[req "REQ-38331-5.3.10.3-024" "REQ-38331-5.3.10.3-025"]
theorem suspended_mcg_reestablishes (c : ScgCtx) (h : c.duplicationReportOnly = false)
    (hs : c.mcgSuspended = true) :
    (if c.nrDc then .reestablishNr else .reestablishEutra) ∈ afterScgRlf c := by
  simp [afterScgRlf, afterScgRlf.scgPath, h, hs]

/-- What `VarRLF-Report` gets about an SCG failure that follows the MCG failure. -/
structure ScgAfterMcg where
  pSCellId : RlfReport.Identity
  scgFailureCause : Nat
  elapsed : Nat
  scgFailedAfterMcg : Bool := true
  deriving Repr, DecidableEq

/-- In NR-DC with the MCG suspended, a UE that supports the report and detects
the SCG failure while T316 runs records it. -/
@[req "REQ-38331-5.3.10.3-020" "REQ-38331-5.3.10.3-021" "REQ-38331-5.3.10.3-022"
  "REQ-38331-5.3.10.3-023"]
def scgAfterMcg (c : ScgCtx) (supported t316Running : Bool) (pscell : RlfReport.CellId)
    (cause mcgAt scgAt : Nat) :
    Option ScgAfterMcg :=
  if !c.duplicationReportOnly && c.mcgSuspended && c.nrDc && supported && t316Running then
    some { pSCellId := RlfReport.identify pscell, scgFailureCause := cause,
           elapsed := scgAt - mcgAt }
  else none

theorem scgAfterMcg_needs_t316 (c : ScgCtx) (s : Bool) (p : RlfReport.CellId) (k a b : Nat) :
    scgAfterMcg c s false p k a b = none := by
  simp [scgAfterMcg]

/-! ## Examples -/

#guard detect { dapsHandover := true } true .rlcMaxRetx = .sourceRlf
#guard detect { dapsHandover := true } false .t310 = .mcgRlf
#guard detect { procedureTimer := true } false (.randomAccess false) = .ignored
#guard detect {} false .bhRlf = .ignored
#guard detect { scellDuplication := true } false .rlcMaxRetx = .reportRlcFailure
#guard rlfCause (.randomAccess true) = .beamFailureRecoveryFailure
#guard (onSourceOutOfSync true {}).sourceT310
#guard scgAfterMcg { mcgSuspended := true } true true { pci := 4, frequency := 9 } 2 10 15
  = some ⟨.physical 4 9, 2, 5, true⟩

end FiveGLean.TS38331.LinkFail
