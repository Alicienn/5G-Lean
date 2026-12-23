/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.3.4, 5.3.3.4a and 5.3.3.4b: Msg4 reception

The remaining actions on `RRCConnectionSetup`, `RRCConnectionResume` and
`RRCEarlyDataComplete`: stopping the access timers, the reconnection time of
the failure report, the resume procedures, the complete message and the early
data redirection.
-/

namespace FiveGLean.TS36331.ConnectionReception

/-- The timers stopped by the three procedures. -/
inductive Timer
  | t300
  | t302
  | t303
  | t305
  | t306
  | t308
  | t320
  | t322
  | t323
  | t350
  | t360
  deriving Repr, DecidableEq

/-- The procedures of other clauses run by name. -/
inductive Sub
  | barringAlleviation
  | t350Actions
  | rclwiRelease
  | idleMeasStop
  | barringStop
  | scellRelease
  | scellAddMod
  | scellGroupRelease
  | scellGroupAddMod
  | nrReconfiguration
  | keyUpdate
  | radioBearer1
  | radioBearer2
  | resumeBearers
  | measConfig
  | otherConfig
  deriving Repr, DecidableEq

/-- What a resume message and the timers carry. -/
structure Resume where
  scellRelease : Bool
  scellAddMod : Bool
  groupRelease : Bool
  groupAddMod : Bool
  nrSecondary : Bool
  skCounter : Bool
  bearer1 : Bool
  bearer2 : Bool
  measConfig : Bool
  otherConfig : Bool
  earlyOrPur : Bool
  deriving Repr, DecidableEq

private def when_ (b : Bool) (s : Sub) : List Sub := if b then [s] else []

/-- SCells are released before they are added, and the NR configuration and the
bearers follow. -/
@[req "REQ-36331-5.3.3.4-152" "REQ-36331-5.3.3.4-153" "REQ-36331-5.3.3.4-154"
  "REQ-36331-5.3.3.4-155"]
def cellPart (r : Resume) : List Sub :=
  when_ r.scellRelease .scellRelease ++ when_ r.scellAddMod .scellAddMod ++
  when_ r.groupRelease .scellGroupRelease ++ when_ r.groupAddMod .scellGroupAddMod

@[req "REQ-36331-5.3.3.4-156" "REQ-36331-5.3.3.4-157" "REQ-36331-5.3.3.4-158"
  "REQ-36331-5.3.3.4-159"]
def bearerPart (r : Resume) : List Sub :=
  when_ r.nrSecondary .nrReconfiguration ++ when_ r.skCounter .keyUpdate ++
  when_ r.bearer1 .radioBearer1 ++ when_ r.bearer2 .radioBearer2 ++
  when_ (!r.earlyOrPur) .resumeBearers

@[req "REQ-36331-5.3.3.4-160" "REQ-36331-5.3.3.4-161" "REQ-36331-5.3.3.4-162"]
def resumeSubs (r : Resume) : List Sub :=
  cellPart r ++ bearerPart r ++ when_ r.measConfig .measConfig ++
  when_ r.otherConfig .otherConfig

/-- The barring and offloading procedures of the clause. -/
@[req "REQ-36331-5.3.3.4-169" "REQ-36331-5.3.3.4-172" "REQ-36331-5.3.3.4-177"]
def resumeCleanup (rclwi idleRunning : Bool) : List Sub :=
  [.barringAlleviation, .t350Actions] ++ when_ rclwi .rclwiRelease ++
  when_ idleRunning .idleMeasStop

@[req "REQ-36331-5.3.3.4-020" "REQ-36331-5.3.3.4-025" "REQ-36331-5.3.3.4-028"
  "REQ-36331-5.3.3.4-029"]
def setupCleanup (t302 fiveGc rclwi : Bool) : List Sub :=
  when_ (t302 && fiveGc) .barringStop ++ [.barringAlleviation, .t350Actions] ++
  when_ rclwi .rclwiRelease

/-- A release before addition never adds a cell group first. -/
theorem release_first (r : Resume) (h : r.scellRelease = true) :
    (cellPart r).head? = some .scellRelease := by
  simp [cellPart, when_, h]

/-- Early data and PUR do not resume the bearers. -/
theorem no_resume_early (r : Resume) (h : r.earlyOrPur = true) :
    .resumeBearers ∉ resumeSubs r := by
  simp only [resumeSubs, cellPart, bearerPart, when_, h]
  simp [List.mem_append, List.mem_ite_nil_right]

/-- What the UE does when the resume completes. -/
inductive Step
  | enterConnected
  | indicateResumed
  | stopReselection
  | considerPcell
  | indicateEstablished
  | releaseMac
  | forwardNas
  | submit
  | measure
  | attemptLocation
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.3.4-149" "REQ-36331-5.3.3.4-150" "REQ-36331-5.3.3.4-211"]
def submitThenMeasure (nbIot supportsConnMeas connMeasConfig obtainLocation : Bool) :
    List Step :=
  [.submit] ++ (if nbIot && supportsConnMeas && connMeasConfig then [.measure] else []) ++
  (if obtainLocation then [.attemptLocation] else [])

/-- Fields of the resume complete message. -/
structure Complete where
  rlf : Bool
  mbsfn : Bool
  log : Bool
  logBt : Bool
  logWlan : Bool
  connEstFail : Bool
  flightPath : Bool
  mobilityHistory : Bool
  idleAvailable : Bool
  scgResponse : Bool
  deriving Repr, DecidableEq

structure Stored where
  suspended : Bool
  nbIot : Bool := false
  /-- Radio link or handover failure information is in `VarRLF-Report`. -/
  rlf : Bool
  /-- The RPLMN is in the `plmn-IdentityList` of `VarRLF-Report`. -/
  rlfListed : Bool := true
  /-- The RPLMN is in the `plmn-IdentityList` of `VarLogMeasReport`. -/
  logListed : Bool := true
  mbsfn : Bool
  logged : Bool
  loggedBt : Bool
  loggedWlan : Bool
  connEstFail : Bool
  flightPath : Bool
  history : Bool
  idleMeas : Bool
  idleRequested : Bool
  nrSecondary : Bool
  deriving Repr, DecidableEq

/-- The failure and logged measurement indications only for a suspended
connection other than NB-IoT and with the report of the registered PLMN, and
the idle measurement indication unless the measurements are requested. -/
@[req "REQ-36331-5.3.3.4-191" "REQ-36331-5.3.3.4-192" "REQ-36331-5.3.3.4-193"
  "REQ-36331-5.3.3.4-194"]
def complete (s : Stored) : Complete :=
  let resumed := s.suspended && !s.nbIot
  let mbsfn := resumed && s.logListed && s.mbsfn
  let log := resumed && s.logListed && !s.mbsfn && s.logged
  { rlf := resumed && s.rlf && s.rlfListed, mbsfn, log, logBt := log && s.loggedBt,
    logWlan := log && s.loggedWlan, connEstFail := s.suspended && s.connEstFail,
    flightPath := s.suspended && s.flightPath, mobilityHistory := s.history,
    idleAvailable := !s.idleRequested && s.idleMeas, scgResponse := s.nrSecondary }

/-- The NB-IoT fields of the complete message. -/
structure NbFields where
  measResultServCell : Bool
  rlfInfoAvailable : Bool
  anrInfoAvailable : Bool
  deriving Repr, DecidableEq

/-- The NB-IoT fields: failure and ANR information in EPC, with the report of
the registered PLMN. -/
@[req "REQ-36331-5.3.3.4-068" "REQ-36331-5.3.3.4-207" "REQ-36331-5.3.3.4-208"]
def nbFields (servingCellMeasInfo nbIot epc rlf rlfListed anr anrListed : Bool) : NbFields :=
  { measResultServCell := servingCellMeasInfo
    rlfInfoAvailable := nbIot && epc && rlf && rlfListed
    anrInfoAvailable := nbIot && epc && anr && anrListed }

/-- What a setup from RRC_INACTIVE or from a suspended connection releases. -/
def releaseConfig (keep : List Nat) (config : List Nat) : List Nat :=
  config.filter keep.contains

theorem releaseConfig_subset (k c : List Nat) : ∀ x ∈ releaseConfig k c, x ∈ k := by
  intro x hx
  simpa using (List.mem_filter.mp hx).2

/-! ## Reconnection time of the failure report -/

/-- The situations in which the reconnect fields are set. -/
inductive Reconnect
  | mobilityFromNr
  | ltmRecovery
  | lastFailure
  | eutraFailure
  deriving Repr, DecidableEq

structure NrReport where
  nbIot : Bool := false
  /-- The UE supports the RLF report for inter-RAT MRO. -/
  supported : Bool
  /-- `VarRLF-Report` of TS 38.331 holds failure information. -/
  info : Bool
  /-- The RPLMN is in its `plmn-IdentityList`. -/
  plmnListed : Bool
  /-- `reconnectCellId` is set. -/
  reconnectSet : Bool
  /-- First `RRCConnectionSetup` after failing to re-establish. -/
  firstSetupAfterFailedReestablishment : Bool
  /-- The PCell was selected right after a `MobilityFromNRCommand` failure. -/
  selectedAfterMobilityFailure : Bool
  acceptable : Bool
  suitable : Bool
  ltmSupportedAndSet : Bool

/-- Whether the reconnection fields of the NR report are to be set. -/
def NrReport.due (r : NrReport) : Bool :=
  !r.nbIot && r.supported && r.info && r.plmnListed && !r.reconnectSet &&
    (r.firstSetupAfterFailedReestablishment || r.selectedAfterMobilityFailure)

/-- Which failure the time is measured from. -/
@[req "REQ-36331-5.3.3.4-041" "REQ-36331-5.3.3.4-042" "REQ-36331-5.3.3.4-043"]
def nrReconnect (r : NrReport) : List Reconnect :=
  if !r.due then []
  else
    (if r.acceptable then [.mobilityFromNr] else []) ++
    (if r.suitable then [if r.ltmSupportedAndSet then .ltmRecovery else .lastFailure] else [])

@[req "REQ-36331-5.3.3.4-045"]
def eutraReconnect (nbIot info plmnListed cellIdUnset reestablishFailed : Bool) :
    List Reconnect :=
  if !nbIot && info && plmnListed && cellIdUnset && reestablishFailed then [.eutraFailure]
  else []

/-- The global cell identity and tracking area code of a cell. -/
structure CellGlobal where
  cellIdentity : Nat
  trackingAreaCode : Nat
  deriving Repr, DecidableEq

/-- `eutraReconnectCellId` of `reconnectCellId` after the same setup: the PCell,
and `none` when nothing is to be set. -/
@[req "REQ-36331-5.3.3.4-046"]
def eutraReconnectCell (nbIot info plmnListed cellIdUnset reestablishFailed : Bool)
    (pcell : CellGlobal) : Option CellGlobal :=
  if !nbIot && info && plmnListed && cellIdUnset && reestablishFailed then some pcell
  else none

theorem nr_nothing_if_not_due (r : NrReport) (h : r.due = false) : nrReconnect r = [] := by
  simp [nrReconnect, h]

/-! ## Early data completion -/

/-- What the message leaves behind. -/
inductive Effect
  | forwardNas
  | storePriorities
  | startT320 (value : Nat)
  | broadcastPriorities
  | storeOffset (offset : Nat)
  | startT322 (value : Nat)
  | forwardExtendedWait
  /-- The release is indicated with cause `other`. -/
  | indicateReleaseOther
  deriving Repr, DecidableEq

structure Early where
  nas : Bool
  idleControl : Option (Option Nat)
  nbIot : Bool
  /-- `redirectedCarrierOffsetDedicated` and `T322` of `redirectedCarrierInfo`. -/
  redirectOffset : Option (Nat × Nat)
  extendedWait : Bool
  delayTolerant : Bool
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.3.4-138" "REQ-36331-5.3.3.4-139" "REQ-36331-5.3.3.4-140"]
def priorityEffects (e : Early) : List Effect :=
  match e.idleControl with
  | some (some t) => [.storePriorities, .startT320 t]
  | some none => [.storePriorities]
  | none => [.broadcastPriorities]

@[req "REQ-36331-5.3.3.4-141" "REQ-36331-5.3.3.4-142" "REQ-36331-5.3.3.4-143"
  "REQ-36331-5.3.3.4-144"]
def earlyEffects (e : Early) : List Effect :=
  (if e.nas then [.forwardNas] else []) ++ priorityEffects e ++
  (match e.nbIot, e.redirectOffset with
    | true, some (offset, t322) => [.storeOffset offset, .startT322 t322]
    | _, _ => []) ++
  (if e.extendedWait && (e.delayTolerant || e.nbIot) then [.forwardExtendedWait] else []) ++
  [.indicateReleaseOther]

theorem release_last (e : Early) : (earlyEffects e).getLast? = some .indicateReleaseOther := by
  simp [earlyEffects]

end FiveGLean.TS36331.ConnectionReception
