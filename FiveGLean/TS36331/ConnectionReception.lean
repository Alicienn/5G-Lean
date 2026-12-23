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

/-- Early data completion stops the access and priority timers. -/
@[req "REQ-36331-5.3.3.4-124" "REQ-36331-5.3.3.4-125" "REQ-36331-5.3.3.4-126"
  "REQ-36331-5.3.3.4-127"]
def earlyStops : List Timer :=
  [.t300, .t302, .t303, .t305, .t306, .t308, .t320, .t322, .t323]

/-- Resumption also stops T350 and T360. -/
@[req "REQ-36331-5.3.3.4-167" "REQ-36331-5.3.3.4-168" "REQ-36331-5.3.3.4-170"
  "REQ-36331-5.3.3.4-171"]
def resumeStops : List Timer :=
  [.t300, .t302, .t303, .t305, .t306, .t308, .t320, .t350, .t360, .t322, .t323]

@[req "REQ-36331-5.3.3.4-128" "REQ-36331-5.3.3.4-129" "REQ-36331-5.3.3.4-131"
  "REQ-36331-5.3.3.4-132"]
theorem early_subset : ∀ t ∈ earlyStops, t ∈ resumeStops := by decide

@[req "REQ-36331-5.3.3.4-133" "REQ-36331-5.3.3.4-173" "REQ-36331-5.3.3.4-174"
  "REQ-36331-5.3.3.4-175"]
theorem stops_nodup : earlyStops.Nodup ∧ resumeStops.Nodup := by decide

/-- The procedures of other clauses run by name. -/
inductive Sub
  | barringAlleviation
  | wlanAssociation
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
  [.barringAlleviation, .wlanAssociation] ++ when_ rclwi .rclwiRelease ++
  when_ idleRunning .idleMeasStop

@[req "REQ-36331-5.3.3.4-020" "REQ-36331-5.3.3.4-025" "REQ-36331-5.3.3.4-028"
  "REQ-36331-5.3.3.4-029"]
def setupCleanup (t302 fiveGc rclwi : Bool) : List Sub :=
  when_ (t302 && fiveGc) .barringStop ++ [.barringAlleviation, .wlanAssociation] ++
  when_ rclwi .rclwiRelease

@[req "REQ-36331-5.3.3.4-037" "REQ-36331-5.3.3.4-088" "REQ-36331-5.3.3.4-130"]
theorem alleviation_always (a b c : Bool) :
    .barringAlleviation ∈ setupCleanup a b c ∧ .barringAlleviation ∈ resumeCleanup a b := by
  simp [setupCleanup, resumeCleanup]

/-- The idle measurement timer is handled and the NAS information forwarded. -/
@[req "REQ-36331-5.3.3.4-033" "REQ-36331-5.3.3.4-035"]
def setupRest (idleRunning nas : Bool) : List Sub × Bool := (when_ idleRunning .idleMeasStop, nas)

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

@[req "REQ-36331-5.3.3.4-185" "REQ-36331-5.3.3.4-186" "REQ-36331-5.3.3.4-187"
  "REQ-36331-5.3.3.4-188"]
def resumed : List Step :=
  [.enterConnected, .indicateResumed, .stopReselection, .considerPcell]

@[req "REQ-36331-5.3.3.4-039" "REQ-36331-5.3.3.4-040"]
def setupArrival : List Step := [.stopReselection, .considerPcell]

@[req "REQ-36331-5.3.3.4-123" "REQ-36331-5.3.3.4-134"]
def earlyDone : List Step := [.indicateEstablished, .releaseMac, .forwardNas]

@[req "REQ-36331-5.3.3.4-149" "REQ-36331-5.3.3.4-150" "REQ-36331-5.3.3.4-151"
  "REQ-36331-5.3.3.4-211"]
def submitThenMeasure (nbConnMeas obtainLocation : Bool) : List Step :=
  [.submit] ++ (if nbConnMeas then [.measure] else []) ++
  (if obtainLocation then [.attemptLocation] else [])

@[req "REQ-36331-5.3.3.4-212" "REQ-36331-5.3.3.4-213" "REQ-36331-5.3.3.4-214"]
theorem submit_first (a b : Bool) : (submitThenMeasure a b).head? = some .submit := rfl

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

@[req "REQ-36331-5.3.3.4-195" "REQ-36331-5.3.3.4-196" "REQ-36331-5.3.3.4-198"]
theorem inactive_hides (s : Stored) (h : s.suspended = false) :
    (complete s).rlf = false ∧ (complete s).log = false ∧ (complete s).connEstFail = false ∧
      (complete s).flightPath = false := by
  simp [complete, h]

@[req "REQ-36331-5.3.3.4-204"]
theorem idle_or_report (s : Stored) (h : s.idleRequested = true) :
    (complete s).idleAvailable = false := by
  simp [complete, h]

@[req "REQ-36331-5.3.3.4-199" "REQ-36331-5.3.3.4-205"]
theorem kept_fields (s : Stored) :
    (complete s).mobilityHistory = s.history ∧ (complete s).scgResponse = s.nrSecondary :=
  ⟨rfl, rfl⟩

/-- The NB-IoT fields. -/
@[req "REQ-36331-5.3.3.4-206" "REQ-36331-5.3.3.4-207" "REQ-36331-5.3.3.4-208"]
def nbFields (servingCellMeasInfo epc rlf anr : Bool) : Bool × Bool × Bool :=
  (servingCellMeasInfo, epc && rlf, epc && anr)

/-- Fields of the setup complete message that are not elsewhere. -/
@[req "REQ-36331-5.3.3.4-048" "REQ-36331-5.3.3.4-069" "REQ-36331-5.3.3.4-072"
  "REQ-36331-5.3.3.4-080"]
def setupFields (nbIot rlf anr idle : Bool) (fiveGTmsi : Option Nat) :
    Option Nat × Bool × Bool × Bool :=
  (if nbIot then fiveGTmsi else none, nbIot && anr, rlf, idle)

/-- What a setup from RRC_INACTIVE or from a suspended connection releases. -/
@[req "REQ-36331-5.3.3.4-012" "REQ-36331-5.3.3.4-116"]
def releaseConfig (keep : List Nat) (config : List Nat) : List Nat :=
  config.filter keep.contains

theorem releaseConfig_subset (k c : List Nat) : ∀ x ∈ releaseConfig k c, x ∈ k := by
  intro x hx
  simpa using (List.mem_filter.mp hx).2

/-- Ciphering and integrity resume only when the check passed. -/
@[req "REQ-36331-5.3.3.4-120" "REQ-36331-5.3.3.4-121"]
def resumeSecurity (checkPasses : Bool) : List Bool := if checkPasses then [true, true] else []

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
@[req "REQ-36331-5.3.3.4-041" "REQ-36331-5.3.3.4-042" "REQ-36331-5.3.3.4-043"
  "REQ-36331-5.3.3.4-044"]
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

/-- The redirection or priority content that upper layers may forbid. -/
@[req "REQ-36331-5.3.3.4-135" "REQ-36331-5.3.3.4-136"]
def earlyIgnored (redirectOrPriorityGeranUtra forbidden : Bool) : Bool :=
  redirectOrPriorityGeranUtra && forbidden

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
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.3.4-137" "REQ-36331-5.3.3.4-138" "REQ-36331-5.3.3.4-139"
  "REQ-36331-5.3.3.4-140"]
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
  (if e.extendedWait then [.forwardExtendedWait] else []) ++ [.indicateRelease]

theorem release_last (e : Early) : (earlyEffects e).getLast? = some .indicateRelease := by
  simp [earlyEffects]

end FiveGLean.TS36331.ConnectionReception
