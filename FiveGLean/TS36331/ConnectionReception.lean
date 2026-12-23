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
def submitThenMeasure (nbConnMeas obtainLocation : Bool) : List Step :=
  [.submit] ++ (if nbConnMeas then [.measure] else []) ++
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
  rlf : Bool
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

/-- The failure report indications only for a suspended connection, and the
idle measurement indication unless they are requested. -/
@[req "REQ-36331-5.3.3.4-191" "REQ-36331-5.3.3.4-192" "REQ-36331-5.3.3.4-193"
  "REQ-36331-5.3.3.4-194"]
def complete (s : Stored) : Complete :=
  let mbsfn := s.suspended && s.mbsfn
  let log := s.suspended && !s.mbsfn && s.logged
  { rlf := s.suspended && s.rlf, mbsfn, log, logBt := log && s.loggedBt,
    logWlan := log && s.loggedWlan, connEstFail := s.suspended && s.connEstFail,
    flightPath := s.suspended && s.flightPath, mobilityHistory := s.history,
    idleAvailable := !s.idleRequested && s.idleMeas, scgResponse := s.nrSecondary }

/-- The NB-IoT fields. -/
@[req "REQ-36331-5.3.3.4-207" "REQ-36331-5.3.3.4-208"]
def nbFields (servingCellMeasInfo epc rlf anr : Bool) : Bool × Bool × Bool :=
  (servingCellMeasInfo, epc && rlf, epc && anr)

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
  /-- `reconnectCellId` not set, the UE failed re-establishment and this is the
  first setup, or it selected this cell right after a `MobilityFromNRCommand`
  failure. -/
  due : Bool
  acceptable : Bool
  suitable : Bool
  ltmSupportedAndSet : Bool
  deriving Repr, DecidableEq

/-- Which failure the time is measured from. -/
@[req "REQ-36331-5.3.3.4-041" "REQ-36331-5.3.3.4-042" "REQ-36331-5.3.3.4-043"]
def nrReconnect (r : NrReport) : List Reconnect :=
  if !r.due then []
  else
    (if r.acceptable then [.mobilityFromNr] else []) ++
    (if r.suitable then [if r.ltmSupportedAndSet then .ltmRecovery else .lastFailure] else [])

@[req "REQ-36331-5.3.3.4-045" "REQ-36331-5.3.3.4-046"]
def eutraReconnect (reportThere cellIdUnset reestablishFailed : Bool) : List Reconnect :=
  if reportThere && cellIdUnset && reestablishFailed then [.eutraFailure] else []

theorem nr_nothing_if_not_due (r : NrReport) (h : r.due = false) : nrReconnect r = [] := by
  simp [nrReconnect, h]

/-! ## Early data completion -/

/-- What the message leaves behind. -/
inductive Effect
  | forwardNas
  | storePriorities
  | startT320 (value : Nat)
  | broadcastPriorities
  | storeOffset
  | startT322 (value : Nat)
  | forwardExtendedWait
  | indicateRelease
  deriving Repr, DecidableEq

structure Early where
  nas : Bool
  idleControl : Option (Option Nat)
  nbIot : Bool
  redirectOffset : Option Nat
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
    | true, some t => [.storeOffset, .startT322 t]
    | _, _ => []) ++
  (if e.extendedWait && (e.delayTolerant || e.nbIot) then [.forwardExtendedWait] else []) ++
  [.indicateRelease]

theorem release_last (e : Early) : (earlyEffects e).getLast? = some .indicateRelease := by
  simp [earlyEffects]

end FiveGLean.TS36331.ConnectionReception
