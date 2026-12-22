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
@[req "REQ-38331-5.5.7.1-001" "REQ-38331-5.5.7.1-003" "REQ-38331-5.5.7.1-004"
  "REQ-38331-5.5.7.1-005"]
def detectState (handovers medium high : Nat) : MobilityState :=
  if high < handovers then .high else if medium < handovers then .medium else .normal

/-- A scale factor, in quarters: `sf-Medium` and `sf-High` take 0.25, 0.5,
0.75 and 1. -/
abbrev Quarters := Fin 5

/-- The `timeToTrigger` in use. -/
@[req "REQ-38331-5.5.7.1-002" "REQ-38331-5.5.7.1-006" "REQ-38331-5.5.7.1-007"
  "REQ-38331-5.5.7.1-008"]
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

/-- The variables of logged MDT. -/
structure LogState where
  /-- `VarLogMeasConfig`. -/
  config : Option Nat := none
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

/-- Release T330, the configuration and the logged information. -/
@[req "REQ-38331-5.5.7.1-026" "REQ-38331-5.5.7.1-027" "REQ-38331-5.5.7.1-028"
  "REQ-38331-5.5.7.1-029"]
def releaseLogging (_s : LogState) : LogState := {}

/-- A new `LoggedMeasurementConfiguration` replaces whatever was there. -/
@[req "REQ-38331-5.5.7.1-009" "REQ-38331-5.5.7.1-010" "REQ-38331-5.5.7.1-011"
  "REQ-38331-5.5.7.1-020"]
def receiveLogConfig (s : LogState) (c : LogConfig) : LogState :=
  { releaseLogging s with config := some c.reference, t330 := some c.durationSeconds }

/-- The optional fields stored with the configuration. -/
inductive StoredField where
  | absoluteTimeAndTrace
  | btNames
  | wlanNames
  | sensorNames
  | signallingBasedType
  | earlyMeasIndication
  | areaNtn
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.7.1-016" "REQ-38331-5.5.7.1-017" "REQ-38331-5.5.7.1-018"
  "REQ-38331-5.5.7.1-019"]
def storedReferences (included : StoredField → Bool) : List StoredField :=
  [.absoluteTimeAndTrace, .btNames, .wlanNames, .sensorNames].filter included

@[req "REQ-38331-5.5.7.1-021" "REQ-38331-5.5.7.1-022" "REQ-38331-5.5.7.1-023"]
def storedOptions (included : StoredField → Bool) : List StoredField :=
  [.signallingBasedType, .earlyMeasIndication, .areaNtn].filter included

/-- On expiry of T330 the configuration is released; the results stay. -/
@[req "REQ-38331-5.5.7.1-024" "REQ-38331-5.5.7.1-025"]
def t330Expiry (s : LogState) : LogState := { s with config := none, t330 := none }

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
  deriving Repr

/-- Whether to log at this interval. -/
@[req "REQ-38331-5.5.7.1-030" "REQ-38331-5.5.7.1-031" "REQ-38331-5.5.7.1-032"
  "REQ-38331-5.5.7.1-033"]
def logsNow (type : LogType) (c : LogCtx) : Bool :=
  if c.suspended || c.outsideNtnArea then false
  else
    let camped := c.campedNormally && c.networkAllowed && c.inArea
    match type with
    | .periodical => c.anyCellSelection || camped
    | .outOfCoverage => c.anyCellSelection
    | .eventL1 => camped && c.eventFulfilled

/-- `outOfCoverage` and `eventL1` logging, and the entry when the UE leaves cell
selection. -/
@[req "REQ-38331-5.5.7.1-034" "REQ-38331-5.5.7.1-035" "REQ-38331-5.5.7.1-036"]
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

/-- The CSI logged measurement configurations of a serving cell: an identity
and its content. -/
abbrev CsiConfigs := List (Nat × Nat)

/-- Modify the configuration with this identity, or add it. -/
@[req "REQ-38331-5.5.7.1-042" "REQ-38331-5.5.7.1-043" "REQ-38331-5.5.7.1-044"]
def addModCsiConfig (l : CsiConfigs) (id content : Nat) : CsiConfigs :=
  (id, content) :: l.filter (·.1 != id)

@[req "REQ-38331-5.5.7.1-045" "REQ-38331-5.5.7.1-046"]
def releaseCsiConfigs (l : CsiConfigs) (ids : List Nat) : CsiConfigs :=
  l.filter fun c => !ids.contains c.1

theorem released_is_gone (l : CsiConfigs) (ids : List Nat) :
    ∀ c ∈ releaseCsiConfigs l ids, c.1 ∉ ids := by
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
@[req "REQ-38331-5.5.7.1-047" "REQ-38331-5.5.7.1-048" "REQ-38331-5.5.7.1-049"
  "REQ-38331-5.5.7.1-050"]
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
