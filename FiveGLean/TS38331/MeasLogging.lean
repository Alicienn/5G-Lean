/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.5.7, 5.5a and 5.5c: speed scaling and logged measurements

The clauses that the converted text files under 5.5.7: the scaling of
`timeToTrigger` with the UE speed, the logged measurement configuration of
idle and inactive UEs (MDT) with its timer T330, the application layer report
containers, and the CSI logged measurements for network-side data collection.
-/

namespace FiveGLean.TS38331.MeasLog

open FiveGLean.Spec

/-! ## Speed dependent scaling of `timeToTrigger` -/

/-- The result of mobility state detection, with handovers counted instead of
cell reselections. -/
inductive MobilityState where
  | normal
  | medium
  | high
  deriving Repr, DecidableEq

/-- The counting rule of the connected mode: the thresholds of
`speedStatePars` compared with the number of handovers. -/
@[req "REQ-38331-5.5.7.1-004" "REQ-38331-5.5.7.1-005"]
def detectState (handovers medium high : Nat) : MobilityState :=
  if high < handovers then .high else if medium < handovers then .medium else .normal

/-- A scale factor, in quarters: `sf-Medium` and `sf-High` take 0.25, 0.5,
0.75 and 1. -/
abbrev Quarters := Fin 5

/-- The `timeToTrigger` in use. -/
@[req "REQ-38331-5.5.7.1-001" "REQ-38331-5.5.7.1-006"
  "REQ-38331-5.5.7.1-007" "REQ-38331-5.5.7.1-008"]
def scaledTimeToTrigger (state : MobilityState) (sfMedium sfHigh : Quarters) (ttt : Nat) : Nat :=
  match state with
  | .normal => ttt
  | .medium => ttt * sfMedium.val / 4
  | .high => ttt * sfHigh.val / 4

/-- Scaling never lengthens `timeToTrigger`. -/
theorem scaled_le (state : MobilityState) (m h : Quarters) (ttt : Nat) :
    scaledTimeToTrigger state m h ttt ≤ ttt := by
  have key : ∀ q : Quarters, ttt * q.val / 4 ≤ ttt := by
    intro q
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm 4]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ q.isLt)
  cases state
  · exact Nat.le_refl _
  · exact key m
  · exact key h

/-! ## Logged measurement configuration (5.5a.1, 5.5a.2) -/

structure LogNames where
  bt : Option (List Nat) := none
  wlan : Option (List Nat) := none
  sensor : Option (List Nat) := none
  deriving Repr, DecidableEq

structure LogOptions where
  earlyMeasIndication : Bool := false
  areaNtn : Option (List Nat) := none
  deriving Repr, DecidableEq

structure LogReportInfo where
  trace : Option Nat := none
  sigLoggedMeasType : Option Nat := none
  deriving Repr, DecidableEq

/-- The variables of logged MDT. -/
structure LogState where
  /-- `VarLogMeasConfig`. -/
  config : Option Nat := none
  /-- What `VarLogMeasConfig` and `VarLogMeasReport` keep of the fields. -/
  names : LogNames := {}
  options : LogOptions := {}
  reportInfo : LogReportInfo := {}
  /-- `VarLogMeasReport`: the number of entries. -/
  entries : Nat := 0
  /-- T330, in seconds left. -/
  t330 : Option Nat := none
  deriving Repr, DecidableEq

/-- The fields of `LoggedMeasurementConfiguration` that matter here. -/
structure LogConfig where
  reference : Nat
  durationSeconds : Nat
  plmns : Option (List Nat) := none
  snpns : Option (List Nat) := none
  /-- `absoluteTimeInfo`, `traceReference`, `traceRecordingSessionRef` and
  `tce-Id`. -/
  trace : Nat := 0
  sigLoggedMeasType : Option Nat := none
  btNames : Option (List Nat) := none
  wlanNames : Option (List Nat) := none
  sensorNames : Option (List Nat) := none
  earlyMeasIndication : Bool := false
  areaNtn : Option (List Nat) := none
  deriving Repr

/-- The list of networks in which logging is allowed. -/
structure AllowedNetworks where
  plmns : List Nat := []
  snpns : List Nat := []
  deriving Repr, DecidableEq

/-- The registered network (and those listed) in `VarLogMeasReport`. -/
@[req "REQ-38331-5.5.7.1-012" "REQ-38331-5.5.7.1-013" "REQ-38331-5.5.7.1-014"
  "REQ-38331-5.5.7.1-015"]
def allowedNetworks (snpnMode : Bool) (registered : Nat) (c : LogConfig) : AllowedNetworks :=
  if snpnMode then { snpns := registered :: c.snpns.getD [] }
  else { plmns := registered :: c.plmns.getD [] }

/-- The registered network is always allowed. -/
theorem registered_allowed (snpn : Bool) (r : Nat) (c : LogConfig) :
    r ∈ (allowedNetworks snpn r c).plmns ∨ r ∈ (allowedNetworks snpn r c).snpns := by
  cases snpn <;> simp [allowedNetworks]

/-- Events that may release the logged measurement configuration. -/
inductive LogEvent where
  /-- A logged measurement configuration received, in the same or another RAT. -/
  | newConfiguration
  | powerOff
  | deregistration
  | other
  deriving Repr, DecidableEq

/-- T330 is stopped and the configuration and logged information are
discarded. -/
@[req "REQ-38331-5.5.7.1-026" "REQ-38331-5.5.7.1-027" "REQ-38331-5.5.7.1-029"]
def releaseLogging (e : LogEvent) (s : LogState) : LogState :=
  if e = .other then s else {}

/-- The name lists, kept in `VarLogMeasConfig` when included. -/
@[req "REQ-38331-5.5.7.1-017" "REQ-38331-5.5.7.1-018" "REQ-38331-5.5.7.1-019"]
def storedNames (c : LogConfig) : LogNames := ⟨c.btNames, c.wlanNames, c.sensorNames⟩

/-- The options kept in `VarLogMeasConfig` when included. -/
@[req "REQ-38331-5.5.7.1-022" "REQ-38331-5.5.7.1-023"]
def storedOptions (c : LogConfig) : LogOptions := ⟨c.earlyMeasIndication, c.areaNtn⟩

/-- The trace references and `sigLoggedMeasType` go to `VarLogMeasReport`. -/
@[req "REQ-38331-5.5.7.1-016" "REQ-38331-5.5.7.1-021"]
def storedInReport (c : LogConfig) : LogReportInfo := ⟨some c.trace, c.sigLoggedMeasType⟩

/-- A new `LoggedMeasurementConfiguration` replaces whatever was there, is
stored and starts T330. -/
@[req "REQ-38331-5.5.7.1-010" "REQ-38331-5.5.7.1-011" "REQ-38331-5.5.7.1-020"]
def receiveLogConfig (s : LogState) (c : LogConfig) : LogState :=
  { releaseLogging .newConfiguration s with
    config := some c.reference, t330 := some c.durationSeconds, names := storedNames c,
    options := storedOptions c, reportInfo := storedInReport c }

/-- On expiry of T330 the configuration is released; the results stay. -/
@[req "REQ-38331-5.5.7.1-025"]
def t330Expiry (s : LogState) : LogState :=
  { s with config := none, t330 := none, names := {}, options := {} }

theorem expiry_keeps_results (s : LogState) : (t330Expiry s).entries = s.entries := rfl

theorem new_config_drops_results (s : LogState) (c : LogConfig) :
    (receiveLogConfig s c).entries = 0 := rfl

/-! ## Performing the logging (5.5a.3) -/

/-- The `reportType` of the logged configuration. -/
inductive LogType where
  | periodical
  | outOfCoverage
  | eventL1
  deriving Repr, DecidableEq

/-- What logging depends on in one interval. -/
structure LogCtx where
  anyCellSelection : Bool := false
  campedNormally : Bool := false
  networkAllowed : Bool := false
  inArea : Bool := true
  eventFulfilled : Bool := false
  /-- An NTN area list is configured and the UE is outside it, or does not know
  where it is. -/
  outsideNtnArea : Bool := false
  suspended : Bool := false
  t330Running : Bool := true
  sdtOngoing : Bool := false
  deriving Repr

/-- Camped normally on a cell of an allowed network, inside the area. -/
def LogCtx.camped (c : LogCtx) : Bool := c.campedNormally && c.networkAllowed && c.inArea

/-- `periodical` logging: in any cell selection state, or camped. -/
@[req "REQ-38331-5.5.7.1-032" "REQ-38331-5.5.7.1-033"]
def periodicalLogs (c : LogCtx) : Bool := c.anyCellSelection || c.camped

/-- `outOfCoverage` logs only in any cell selection, `eventL1` only while the
event is met on an allowed cell. -/
@[req "REQ-38331-5.5.7.1-034" "REQ-38331-5.5.7.1-036"]
def eventLogs (type : LogType) (c : LogCtx) : Bool :=
  match type with
  | .periodical => false
  | .outOfCoverage => c.anyCellSelection
  | .eventL1 => c.camped && c.eventFulfilled

/-- Whether to log at this interval: only while T330 runs without SDT, and not
outside a supported NTN area. -/
@[req "REQ-38331-5.5.7.1-030" "REQ-38331-5.5.7.1-031"]
def logsNow (type : LogType) (c : LogCtx) : Bool :=
  if !c.t330Running || c.sdtOngoing || c.suspended || c.outsideNtnArea then false
  else if type = .periodical then periodicalLogs c else eventLogs type c

/-- `outOfCoverage` logging once when the UE camps after cell selection. -/
@[req "REQ-38331-5.5.7.1-035"]
def logsOnRecovery (type : LogType) (leftCellSelection : Bool) (c : LogCtx) : Bool :=
  type == .outOfCoverage && leftCellSelection && c.networkAllowed && c.inArea

/-- In-device coexistence problems: mark the entry and suspend. -/
inductive IdcAction where
  | includeCoexDetected
  | suspendFromNextInterval
  | suspendNow
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.7.1-037" "REQ-38331-5.5.7.1-038" "REQ-38331-5.5.7.1-039"]
def idcActions (idcDetected servingResultPresent : Bool) : List IdcAction :=
  if !idcDetected then []
  else if servingResultPresent then [.includeCoexDetected, .suspendFromNextInterval]
  else [.suspendNow]

/-- Nothing is logged outside the NTN area. -/
theorem no_log_outside_ntn_area (t : LogType) (c : LogCtx) (h : c.outsideNtnArea = true) :
    logsNow t c = false := by
  simp [logsNow, h]

/-! ## Application layer report containers in idle and inactive (5.5b) -/

/-- Keep the containers whose transmission is not yet confirmed. -/
@[req "REQ-38331-5.5.7.1-040" "REQ-38331-5.5.7.1-041"]
def storeContainers (camping : Bool) (unconfirmed stored : List Nat) : List Nat :=
  if camping then stored ++ unconfirmed.filter (fun c => !stored.contains c) else stored

/-! ## CSI logged measurements for network-side data collection (5.5c) -/

/-- A CSI logged measurement configuration of a serving cell, with the
progress of its `timeToTrigger`. -/
structure CsiConfig where
  id : Nat
  content : Nat
  eventTriggered : Bool := false
  timeToTrigger : Nat := 0
  deriving Repr, DecidableEq

abbrev CsiConfigs := List CsiConfig

/-- Modify the configuration with this identity, or add it; an event triggered
one starts its `timeToTrigger` again. The second result is the identity for
which logging is performed. -/
@[req "REQ-38331-5.5.7.1-043" "REQ-38331-5.5.7.1-044" "REQ-38331-5.5.7.1-084"
  "REQ-38331-5.5.7.1-085"]
def addModCsiConfig (l : CsiConfigs) (received : CsiConfig) : CsiConfigs × Nat :=
  ({ received with timeToTrigger := 0 } :: l.filter (·.id != received.id), received.id)

@[req "REQ-38331-5.5.7.1-046"]
def releaseCsiConfigs (l : CsiConfigs) (ids : List Nat) : CsiConfigs :=
  l.filter fun c => !ids.contains c.id

theorem released_is_gone (l : CsiConfigs) (ids : List Nat) :
    ∀ c ∈ releaseCsiConfigs l ids, c.id ∉ ids := by
  intro c hc
  simpa [releaseCsiConfigs] using (List.mem_filter.mp hc).2

/-- The event that gates CSI logging, with the current status of its entering
and leaving conditions over `timeToTrigger`. -/
structure CsiTrigger where
  entering : Bool
  leaving : Bool
  deriving Repr

/-- Whether logging runs after this evaluation; without an event it runs while
there is memory. -/
@[req "REQ-38331-5.5.7.1-048" "REQ-38331-5.5.7.1-049" "REQ-38331-5.5.7.1-050"]
def csiLogging (trigger : Option CsiTrigger) (memoryFull running : Bool) : Bool :=
  if memoryFull then false
  else
    match trigger with
    | none => true
    | some t => if t.entering then true else if t.leaving then false else running

theorem csi_logging_needs_memory (t : Option CsiTrigger) (r : Bool) :
    csiLogging t true r = false := rfl

/-- One entry of `csi-LogMeasInfoList`. -/
structure CsiInstance where
  time : Nat
  timeGap : Bool
  deriving Repr, DecidableEq

/-- `VarCSI-LogMeasReport`: the cells and the instances. -/
structure CsiReport where
  cells : List Nat := []
  instances : List CsiInstance := []
  deriving Repr

/-- The serving cell gets an entry the first time it is logged. -/
@[req "REQ-38331-5.5.7.1-051" "REQ-38331-5.5.7.1-052" "REQ-38331-5.5.7.1-053"]
def noteCell (r : CsiReport) (cell : Nat) : CsiReport :=
  if r.cells.contains cell then r else { r with cells := r.cells ++ [cell] }

/-- A new logging instance; `timeGap` marks a hole in the periodic series. -/
@[req "REQ-38331-5.5.7.1-054" "REQ-38331-5.5.7.1-055"]
def logInstance (r : CsiReport) (time periodicity : Nat) : CsiReport :=
  let gap := match r.instances.getLast? with
    | some p => decide (periodicity < time - p.time)
    | none => false
  { r with instances := r.instances ++ [⟨time, gap⟩] }

theorem noteCell_listed (r : CsiReport) (c : Nat) : c ∈ (noteCell r c).cells := by
  unfold noteCell
  split
  · rename_i h
    simpa using h
  · simp

/-! ## Examples -/

#guard scaledTimeToTrigger .high 3 2 640 = 320
#guard logsNow .outOfCoverage { anyCellSelection := true }
#guard !logsNow .eventL1 { campedNormally := true, networkAllowed := true }
#guard (logInstance (logInstance {} 10 5) 30 5).instances = [⟨10, false⟩, ⟨30, true⟩]

end FiveGLean.TS38331.MeasLog
