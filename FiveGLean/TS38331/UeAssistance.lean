/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38331.UaiPreferences

/-!
# TS 38.331 clause 5.7.4: UE assistance information

When the UE initiates the procedure for each indication, what some of the
indications carry, and on which signalling radio bearer the message goes. Each
initiation function returns the initiation, with the prohibit timer it starts,
or `none` when the clause gives no ground to send. Where the clause says "may",
`some` means that the UE is allowed to send. `last` is what the UE last
transmitted for the indication since it was configured to provide it.
-/

namespace FiveGLean.TS38331.UeAssist

open FiveGLean.Spec

/-! ## Initiation (5.7.4.2) -/

/-- What every indication depends on. -/
structure Setup where
  capable : Bool := true
  configured : Bool := true
  /-- The prohibit timer of the indication runs. -/
  running : Bool := false
  /-- The configured value of the prohibit timer. -/
  prohibit : Nat := 0
  deriving Repr, DecidableEq

def Setup.on (c : Setup) : Bool := c.capable && c.configured

/-- One initiation of the procedure, with the timer started and its value. -/
structure Initiation where
  timer : Option (String × Nat) := none
  deriving Repr, DecidableEq

def initiate (due : Bool) : Option Initiation := if due then some {} else none

def initiateStarting (due : Bool) (timer : String) (c : Setup) : Option Initiation :=
  if due then some { timer := some (timer, c.prohibit) } else none

/-- Nothing was transmitted since configuration, or something else was. -/
def fresh {α : Type} [BEq α] (last : Option α) (current : α) : Bool :=
  match last with
  | none => true
  | some x => x != current

/-- Something was transmitted since configuration, and it differs. -/
def changed {α : Type} [BEq α] (last : Option α) (current : α) : Bool :=
  last.any (· != current)

/-- A first report of an existing preference goes at once; a change waits for
the prohibit timer. -/
def powerSaving {α : Type} [BEq α] (timer : String) (c : Setup) (last : Option (Option α))
    (current : Option α) : Option Initiation :=
  initiateStarting
    (c.on && ((current.isSome && last.isNone) || (changed last current && !c.running))) timer c

/-- Both the first report and a change wait for the prohibit timer. -/
def gated {α : Type} [BEq α] (timer : String) (c : Setup) (has : Bool) (last : Option α)
    (current : α) : Option Initiation :=
  initiateStarting
    (c.on && !c.running && ((has && last.isNone) || changed last current)) timer c

@[req "REQ-38331-5.7.4.2-001" "REQ-38331-5.7.4.2-036" "REQ-38331-5.7.4.2-037"]
def delayBudget (c : Setup) (last : Option Int) (current : Int) : Option Initiation :=
  initiateStarting
    (c.on && (last.isNone || (changed last current && !c.running))) "T342" c

@[req "REQ-38331-5.7.4.2-002" "REQ-38331-5.7.4.2-038" "REQ-38331-5.7.4.2-039"]
def overheating {α : Type} [BEq α] (c : Setup) (detected : Bool) (last : Option α)
    (current : α) : Option Initiation :=
  initiateStarting (c.on && !c.running && (detected || changed last current)) "T345" c

/-- One kind of IDC assistance: a first report needs a problem, a later one a
change. `problem` says whether some listed frequency, range or combination is
affected. -/
def idc {α : Type} [BEq α] (c : Setup) (problem : Bool) (last : Option α) (current : α) :
    Option Initiation :=
  initiate (c.on && match last with
    | none => problem
    | some x => x != current)

@[req "REQ-38331-5.7.4.2-003" "REQ-38331-5.7.4.2-040" "REQ-38331-5.7.4.2-041"]
def idcFdm (c : Setup) (frequencies : List Nat) (combinations : List (List Nat))
    (last : Option (List Nat × List (List Nat))) : Option Initiation :=
  idc c (!frequencies.isEmpty || !combinations.isEmpty) last (frequencies, combinations)

@[req "REQ-38331-5.7.4.2-042" "REQ-38331-5.7.4.2-043"]
def idcEnhancedFdm (c : Setup) (ranges : List (Nat × Nat)) (combinations : List (List (Nat × Nat)))
    (last : Option (List (Nat × Nat) × List (List (Nat × Nat)))) : Option Initiation :=
  idc c (!ranges.isEmpty || !combinations.isEmpty) last (ranges, combinations)

/-- `problem` is over the candidate frequencies, ranges and their
combinations. -/
@[req "REQ-38331-5.7.4.2-044" "REQ-38331-5.7.4.2-045"]
def idcTdm (c : Setup) (problem : Bool) (last : Option (Option Nat)) (current : Option Nat) :
    Option Initiation :=
  idc c problem last current

@[req "REQ-38331-5.7.4.2-004"]
def drxPreference (c : Setup) (last : Option (Option UaiPrefs.Drx))
    (current : Option UaiPrefs.Drx) : Option Initiation :=
  powerSaving "T346a" c last current

@[req "REQ-38331-5.7.4.2-005"]
def maxBandwidth (c : Setup) (last : Option (Option UaiPrefs.MaxBw))
    (current : Option UaiPrefs.MaxBw) : Option Initiation :=
  powerSaving "T346b" c last current

@[req "REQ-38331-5.7.4.2-006"]
def maxSCells (c : Setup) (last : Option (Option UaiPrefs.Pair)) (current : Option UaiPrefs.Pair) :
    Option Initiation :=
  powerSaving "T346c" c last current

@[req "REQ-38331-5.7.4.2-007"]
def maxMimoLayers (c : Setup) (last : Option (Option UaiPrefs.Mimo))
    (current : Option UaiPrefs.Mimo) : Option Initiation :=
  powerSaving "T346d" c last current

@[req "REQ-38331-5.7.4.2-008"]
def minSchedulingOffset (c : Setup) (last : Option (Option (List UaiPrefs.OffsetPref)))
    (current : Option (List UaiPrefs.OffsetPref)) : Option Initiation :=
  powerSaving "T346e" c last current

@[req "REQ-38331-5.7.4.2-027"]
def lpwusOffset (c : Setup) (last : Option (Option Nat)) (current : Option Nat) :
    Option Initiation :=
  powerSaving "T346p" c last current

/-- Leaving connected state is preferred, or an earlier such indication is to
be reverted where `connectedReporting` allows it. -/
@[req "REQ-38331-5.7.4.2-009"]
def releasePreference (c : Setup) (prefersOut connectedReporting prefersRevert : Bool) :
    Option Initiation :=
  initiateStarting
    (c.on && !c.running && (prefersOut || (connectedReporting && prefersRevert))) "T346f" c

/-- Sidelink communication traffic patterns. -/
@[req "REQ-38331-5.7.4.2-010"]
def sidelinkGrantAssistance (c : Setup) (last : Option Nat) (patterns : Nat) : Option Initiation :=
  initiate (c.on && fresh last patterns)

@[req "REQ-38331-5.7.4.2-026"]
def sidelinkPositioningAssistance (c : Setup) : Option Initiation := initiate c.on

@[req "REQ-38331-5.7.4.2-011"]
def referenceTimePreference (c : Setup) (last : Option Bool) (wanted : Bool) : Option Initiation :=
  initiate (c.on && fresh last wanted)

@[req "REQ-38331-5.7.4.2-012"]
def ulGapFr2 (c : Setup) (last : Option (Option Nat)) (pattern : Option Nat) : Option Initiation :=
  initiate (c.on && match last with
    | none => pattern.isSome
    | some x => x != pattern)

/-- With a priority or keep preference configured too, T346h holds back the
first report as well. -/
@[req "REQ-38331-5.7.4.2-013" "REQ-38331-5.7.4.2-014"]
def musimGapPreference {α : Type} [BEq α] (c : Setup) (priorityConfigured : Bool)
    (last : Option (Option α)) (current : Option α) : Option Initiation :=
  if priorityConfigured then gated "T346h" c current.isSome last current
  else powerSaving "T346h" c last current

@[req "REQ-38331-5.7.4.2-015"]
def musimLeave (c : Setup) (needsToLeave : Bool) : Option Initiation :=
  initiateStarting (c.on && needsToLeave && !c.running) "T346g" c

/-- Release or restriction of serving cells, held back by T348. -/
def musimCellRestriction (c : Setup) (restricted : Bool) : Option Initiation :=
  initiateStarting (c.on && restricted && !c.running) "T348" c

/-- Restrictions on candidate bands or on the number of carriers. A removed
restriction is a change. -/
@[req "REQ-38331-5.7.4.2-016"]
def musimCapabilityRestriction {α : Type} [BEq α] (c : Setup) (restricted : Bool)
    (last : Option α) (current : α) : Option Initiation :=
  gated "T346n" c restricted last current

/-- Changed measurement gap requirements, `last` being what was last given in
this message or in a reconfiguration or resume complete message. -/
def musimNeedForGaps {α : Type} [BEq α] (c : Setup) (last : Option α) (current : α) :
    Option Initiation :=
  initiate (c.on && changed last current)

/-- A restriction announced at connection setup that no longer applies. -/
def musimRestrictionGone (c : Setup) (announced applicable : Bool) : Option Initiation :=
  initiate (c.on && announced && !applicable)

/-- The RLM relaxation state is reported while RLM measurement goes on. -/
@[req "REQ-38331-5.7.4.2-017"]
def rlmRelaxationState (c : Setup) (stopped : Bool) (last : Option Bool) (relaxing : Bool) :
    Option Initiation :=
  initiateStarting
    (c.on && !stopped && (last.isNone || (changed last relaxing && !c.running))) "T346j" c

/-- `relaxing` is the bit string over the serving cells of the group. -/
@[req "REQ-38331-5.7.4.2-018"]
def bfdRelaxationState (c : Setup) (stopped : Bool) (last : Option Nat) (relaxing : Nat) :
    Option Initiation :=
  initiateStarting
    (c.on && !stopped && (last.isNone || (changed last relaxing && !c.running))) "T346k" c

/-- Data of bearers not configured for SDT arriving during SDT, once per
resume procedure. -/
def nonSdtData (duringSdt available sentSinceResume : Bool) : Option Initiation :=
  initiate (duringSdt && available && !sentSinceResume)

@[req "REQ-38331-5.7.4.2-019"]
def scgDeactivation (c : Setup) (last : Option Bool) (prefersDeactivated : Bool) :
    Option Initiation :=
  gated "T346i" c prefersDeactivated last prefersDeactivated

/-- Uplink data appearing for a deactivated SCG. -/
@[req "REQ-38331-5.7.4.2-020"]
def scgUplinkDue (scgDeactivated hadData hasData : Bool) : Option Initiation :=
  initiate (scgDeactivated && !hadData && hasData)

/-- The fulfilment of the relaxation criterion to report, if any. `met` says
that the criterion held for TSearchDeltaP-StationaryConnected. -/
@[req "REQ-38331-5.7.4.2-021"]
def rrmReport (c : Setup) (met : Bool) (last : Option Bool) : Option Bool :=
  if !c.on then none
  else if met then (if last = some true then none else some true)
  else (if last = some true then some false else none)

/-- Successive relaxation reports always differ. -/
theorem rrm_reports_alternate (c : Setup) (met : Bool) (last : Option Bool) (v : Bool)
    (h : rrmReport c met last = some v) : last ≠ some v := by
  unfold rrmReport at h
  split at h
  · cases h
  · cases met <;> cases last with
    | none => simp_all
    | some b => cases b <;> cases v <;> simp_all

/-- Each neighbour of `neighCellInfoList` is given by its current difference
and the one last reported. -/
@[req "REQ-38331-5.7.4.2-022"]
def propagationDelayDue (c : Setup) (sentSinceConfigured : Bool) (threshold : Nat)
    (neighbours : List (Int × Int)) : Option Initiation :=
  initiate (c.on &&
    (!sentSinceConfigured || neighbours.any fun n => threshold < (n.1 - n.2).natAbs))

/-- After a report, unchanged differences trigger nothing. -/
theorem unchanged_delays_not_reported (c : Setup) (threshold : Nat) (l : List Int) :
    propagationDelayDue c true threshold (l.map fun x => (x, x)) = none := by
  simp [propagationDelayDue, initiate]

@[req "REQ-38331-5.7.4.2-023"]
def multiRx (c : Setup) (last : Option UaiPrefs.MultiRx) (preference : Option UaiPrefs.MultiRx) :
    Option Initiation :=
  match preference with
  | some p => gated "T346m" c true last p
  | none => none

/-- What is new in the flight path since the UE last entered connected state. -/
structure FlightPath where
  available : Bool := false
  everIndicated : Bool := false
  newWaypoint : Bool := false
  removedWaypoint : Bool := false
  distanceThreshold : Option Nat := none
  timeThreshold : Option Nat := none
  /-- The largest move and time shift of a waypoint already provided. -/
  moved : Nat := 0
  shifted : Nat := 0
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.2-024"]
def flightPathDue (c : Setup) (f : FlightPath) : Option Initiation :=
  initiate (c.on && f.available &&
    (!f.everIndicated || f.newWaypoint || f.removedWaypoint
      || f.distanceThreshold.any (· < f.moved) || f.timeThreshold.any (· < f.shifted)))

/-- A first report, or a change for a QoS flow whose T346l does not run. -/
@[req "REQ-38331-5.7.4.2-025"]
def ulTrafficInfo (c : Setup) (sentSinceConfigured : Bool) (flows : List UaiPrefs.Flow) :
    Option Initiation :=
  initiate (c.on && (!sentSinceConfigured
    || flows.any fun f => !f.t346l && UaiPrefs.changedValues true f != {}))

/-- Relay UE information on non-3GPP connections. -/
def n3cRelay (c : Setup) (sentSinceConfigured newConnection reportedGone : Bool) :
    Option Initiation :=
  initiate (c.on && (!sentSinceConfigured || newConnection || reportedGone))

/-- `firstFor` says that there is a preference for a gap configuration not yet
reported, `changedFor` that one already reported changed. -/
def gapOccasionCancellation (c : Setup) (firstFor changedFor : Bool) : Option Initiation :=
  initiateStarting (c.on && (firstFor || (changedFor && !c.running))) "T346o" c

inductive Applicability where
  | mayReport
  | shallReport
  | nothing
  deriving Repr, DecidableEq

/-- Since the last message with `applicabilityReportList`: a configuration
becoming applicable may be reported, one becoming inapplicable shall be. -/
@[req "REQ-38331-5.7.4.2-028" "REQ-38331-5.7.4.2-029"]
def applicabilityDue (c : Setup) (wasApplicable isApplicable : Bool) : Applicability :=
  match c.on, wasApplicable, isApplicable with
  | true, false, true => .mayReport
  | true, true, false => .shallReport
  | _, _, _ => .nothing

/-- `current` is the data collection preference, `none` when the UE has
none. -/
@[req "REQ-38331-5.7.4.2-030"]
def dataCollection (c : Setup) (last : Option (Option UaiPrefs.DataCollection))
    (current : Option UaiPrefs.DataCollection) : Option Initiation :=
  initiate (c.on && ((current.isSome && last.isNone) || changed last current))

@[req "REQ-38331-5.7.4.2-031" "REQ-38331-5.7.4.2-032"]
def loggedDataDue (c : Setup) (memoryFull lowPower : Bool) (amount : Nat)
    (threshold : Option Nat) : Option Initiation :=
  initiate (c.on && (memoryFull || lowPower || threshold.any (· ≤ amount)))

/-- `last` is what was last given in this message or in a reconfiguration or
resume complete message. -/
@[req "REQ-38331-5.7.4.2-033"]
def closestReferenceLocation (c : Setup) (last : Option (List Nat)) (current : List Nat) :
    Option Initiation :=
  initiate (c.on && fresh last current)

@[req "REQ-38331-5.7.4.2-034"]
def fastBeamSweeping (c : Setup) (last : Option UaiPrefs.Fbs) (preference : Option UaiPrefs.Fbs) :
    Option Initiation :=
  match preference with
  | some p => gated "T346q" c (p == .notPreferred) last p
  | none => none

/-- A change reported under a running timer waits. -/
theorem change_waits (c : Setup) (h : c.running = true) (last current : Int) :
    delayBudget c (some last) current = none := by
  simp [delayBudget, initiateStarting, h]

/-! ## The stationary criterion (5.7.4.4) -/

def stationaryCriterion (reference rsrp delta : Int) : Bool := reference - rsrp < delta

inductive ReferenceEvent where
  /-- The end of an RRC reconfiguration, with or without
  `rrm-MeasRelaxationReportingConfig`. -/
  | reconfigured (withRelaxationConfig : Bool)
  /-- A random access after a reconfiguration with sync succeeded. -/
  | randomAccess (criterionConfigured : Bool)
  /-- A RACH-less handover or an LTM cell switch was completed. -/
  | switched (criterionConfigured : Bool)
  | measured
  | notMetForPeriod
  deriving Repr, DecidableEq

def ReferenceEvent.restarts : ReferenceEvent → Bool
  | .reconfigured w => w
  | .randomAccess c => c
  | .switched c => c
  | .measured => false
  | .notMetForPeriod => true

/-- The reference restarts from the current value on a restart event or when
the signal rises above it. -/
@[req "REQ-38331-5.7.4.4-001"]
def updateReference (e : ReferenceEvent) (reference rsrp : Int) : Int :=
  if e.restarts || decide (reference < rsrp) then rsrp else reference

/-- The reference never stays below the current signal. -/
theorem reference_not_below (e : ReferenceEvent) (ref rsrp : Int) :
    rsrp ≤ updateReference e ref rsrp := by
  unfold updateReference
  split
  · exact Int.le_refl _
  · rename_i h
    simp at h
    exact h.2

/-! ## Overheating assistance contents (5.7.4.3) -/

/-- Downlink and uplink values of each reduced capability. -/
structure Overheating where
  maxCcs : Option (Nat × Nat) := none
  maxBwFr1 : Option (Nat × Nat) := none
  maxBwFr21 : Option (Nat × Nat) := none
  maxBwFr22 : Option (Nat × Nat) := none
  mimoFr1 : Option (Nat × Nat) := none
  mimoFr21 : Option (Nat × Nat) := none
  mimoFr22 : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

/-- The message is initiated to provide overheating assistance, and whether the
UE still experiences overheating. -/
structure OverheatingCase where
  initiated : Bool := true
  overheated : Bool := true
  deriving Repr, DecidableEq

def OverheatingCase.active (c : OverheatingCase) : Bool := c.initiated && c.overheated

/- Each value is included only while the UE is overheated and prefers that
reduction. -/

@[req "REQ-38331-5.7.4.3-003" "REQ-38331-5.7.4.3-004" "REQ-38331-5.7.4.3-005"]
def ccPart (c : OverheatingCase) (p : Overheating) : Option (Nat × Nat) :=
  if c.active then p.maxCcs else none

@[req "REQ-38331-5.7.4.3-006" "REQ-38331-5.7.4.3-007" "REQ-38331-5.7.4.3-008"]
def bwFr1Part (c : OverheatingCase) (p : Overheating) : Option (Nat × Nat) :=
  if c.active then p.maxBwFr1 else none

@[req "REQ-38331-5.7.4.3-009" "REQ-38331-5.7.4.3-010" "REQ-38331-5.7.4.3-011"]
def bwFr21Part (c : OverheatingCase) (p : Overheating) : Option (Nat × Nat) :=
  if c.active then p.maxBwFr21 else none

@[req "REQ-38331-5.7.4.3-012" "REQ-38331-5.7.4.3-013" "REQ-38331-5.7.4.3-014"]
def bwFr22Part (c : OverheatingCase) (p : Overheating) : Option (Nat × Nat) :=
  if c.active then p.maxBwFr22 else none

@[req "REQ-38331-5.7.4.3-015" "REQ-38331-5.7.4.3-016" "REQ-38331-5.7.4.3-017"]
def mimoFr1Part (c : OverheatingCase) (p : Overheating) : Option (Nat × Nat) :=
  if c.active then p.mimoFr1 else none

@[req "REQ-38331-5.7.4.3-018" "REQ-38331-5.7.4.3-019" "REQ-38331-5.7.4.3-020"]
def mimoFr21Part (c : OverheatingCase) (p : Overheating) : Option (Nat × Nat) :=
  if c.active then p.mimoFr21 else none

@[req "REQ-38331-5.7.4.3-021" "REQ-38331-5.7.4.3-022" "REQ-38331-5.7.4.3-023"]
def mimoFr22Part (c : OverheatingCase) (p : Overheating) : Option (Nat × Nat) :=
  if c.active then p.mimoFr22 else none

/-- The IE, put together from the parts; it is empty once the overheating is
over. -/
@[req "REQ-38331-5.7.4.3-024"]
def overheatingIe (c : OverheatingCase) (p : Overheating) : Option Overheating :=
  if c.initiated then
    some
      { maxCcs := ccPart c p, maxBwFr1 := bwFr1Part c p, maxBwFr21 := bwFr21Part c p,
        maxBwFr22 := bwFr22Part c p, mimoFr1 := mimoFr1Part c p, mimoFr21 := mimoFr21Part c p,
        mimoFr22 := mimoFr22Part c p }
  else none

/-- The IE reports exactly the preferences while overheating. -/
theorem overheating_ie_complete (p : Overheating) : overheatingIe {} p = some p := rfl

theorem no_overheating_empty (p : Overheating) :
    overheatingIe { overheated := false } p = some {} := rfl

/-! For the SCG in (NG)EN-DC the same fields are set from the preferences for
the SCG, the PSCell counting as one of its cells. -/

/-- The UE has one set of preferences for each cell group. -/
structure Preferences where
  mcg : Overheating := {}
  scg : Overheating := {}

@[req "REQ-38331-5.7.4.3-045" "REQ-38331-5.7.4.3-046"
  "REQ-38331-5.7.4.3-047"]
def scgOverheatingCcs (initiated : Bool) (sCells : Option (Nat × Nat)) : Option (Nat × Nat) :=
  if initiated then sCells.map fun c => (c.1 + 1, c.2 + 1) else none

@[req "REQ-38331-5.7.4.3-048" "REQ-38331-5.7.4.3-049" "REQ-38331-5.7.4.3-050"]
def scgBwFr1 (initiated : Bool) (p : Preferences) : Option (Nat × Nat) :=
  if initiated then p.scg.maxBwFr1 else none

@[req "REQ-38331-5.7.4.3-051" "REQ-38331-5.7.4.3-052" "REQ-38331-5.7.4.3-053"]
def scgBwFr21 (initiated : Bool) (p : Preferences) : Option (Nat × Nat) :=
  if initiated then p.scg.maxBwFr21 else none

@[req "REQ-38331-5.7.4.3-054" "REQ-38331-5.7.4.3-055" "REQ-38331-5.7.4.3-056"]
def scgBwFr22 (initiated : Bool) (p : Preferences) : Option (Nat × Nat) :=
  if initiated then p.scg.maxBwFr22 else none

@[req "REQ-38331-5.7.4.3-057" "REQ-38331-5.7.4.3-058" "REQ-38331-5.7.4.3-059"]
def scgMimoFr1 (initiated : Bool) (p : Preferences) : Option (Nat × Nat) :=
  if initiated then p.scg.mimoFr1 else none

@[req "REQ-38331-5.7.4.3-060" "REQ-38331-5.7.4.3-061" "REQ-38331-5.7.4.3-062"]
def scgMimoFr21 (initiated : Bool) (p : Preferences) : Option (Nat × Nat) :=
  if initiated then p.scg.mimoFr21 else none

/-- The MCG preferences do not enter the SCG report. -/
theorem scg_report_ignores_mcg (v : Bool) (a b c : Overheating) :
    scgBwFr1 v { mcg := a, scg := c } = scgBwFr1 v { mcg := b, scg := c } := rfl

/-! ## Other contents -/

inductive DelayBudgetReport where
  | type1 (milliseconds : Int)
  deriving Repr, DecidableEq

/-- A delay budget report is of type 1 and carries the desired value. -/
@[req "REQ-38331-5.7.4.3-002"]
def delayBudgetContents (initiated : Bool) (desired : Int) : Option DelayBudgetReport :=
  if initiated then some (.type1 desired) else none

/-- Affected carriers are candidate frequencies with an IDC problem. -/
@[req "REQ-38331-5.7.4.3-025"]
def affectedCarriers (initiated : Bool) (candidates problems : List Nat) : List Nat :=
  if initiated then candidates.filter problems.contains else []

theorem affected_are_candidates (i : Bool) (c p : List Nat) :
    ∀ f ∈ affectedCarriers i c p, f ∈ c ∧ f ∈ p := by
  intro f hf
  cases i <;> simp [affectedCarriers] at hf
  exact hf

inductive Victim where
  | wlan
  | bluetooth
  | other
  deriving Repr, DecidableEq

structure Combination where
  carriers : List Nat
  nrDc : Bool := false
  victim : Victim := .other
  /-- The combination suffers an IDC problem the UE cannot solve. -/
  affected : Bool := true
  deriving Repr, DecidableEq

/-- Affected combinations of candidate frequencies, each with its victim system
type. For WLAN or Bluetooth victims the uplink CA ones must be listed; others,
NR-DC ones included, are optional. -/
@[req "REQ-38331-5.7.4.3-026" "REQ-38331-5.7.4.3-027" "REQ-38331-5.7.4.3-028"]
def combinationsToList (initiated includeOptional : Bool) (candidates : List Nat)
    (supported : List Combination) : List (List Nat × Victim) :=
  if initiated then
    (supported.filter fun k => k.affected && k.carriers.all candidates.contains &&
      (if k.victim = .wlan ∨ k.victim = .bluetooth then !k.nrDc else includeOptional)).map
        fun k => (k.carriers, k.victim)
  else []

/-- A frequency range, by its limits. -/
abbrev Range := Nat × Nat

/-- The affected range overlaps a candidate range that holds its centre. -/
def relevantRange (candidates : List Range) (r : Range) : Bool :=
  candidates.any fun c =>
    decide (r.1 < c.2) && decide (c.1 < r.2) &&
      decide (2 * c.1 ≤ r.1 + r.2) && decide (r.1 + r.2 ≤ 2 * c.2)

structure IdcRanges where
  rangeList : List Range
  combinationList : List (List Range)
  deriving Repr, DecidableEq

/-- Each affected range gets an entry, as does each supported combination of
affected ranges. `affected` lists the ranges with a problem the UE cannot
solve, `combinations` the affected ranges of each supported combination. -/
@[req "REQ-38331-5.7.4.3-029" "REQ-38331-5.7.4.3-030"]
def idcRangeContents (initiated : Bool) (candidates affected : List Range)
    (combinations : List (List Range)) : IdcRanges :=
  if initiated then
    { rangeList := affected.filter (relevantRange candidates),
      combinationList :=
        combinations.filter fun k => !k.isEmpty && k.all (relevantRange candidates) }
  else ⟨[], []⟩

theorem listed_ranges_are_relevant (i : Bool) (c a : List Range) (k : List (List Range)) :
    ∀ x ∈ (idcRangeContents i c a k).rangeList, relevantRange c x = true := by
  intro x hx
  cases i <;> simp [idcRangeContents] at hx
  exact hx.2

/-- The TDM assistance goes with some FDM list, when TDM assistance is set
up. -/
@[req "REQ-38331-5.7.4.3-031"]
def idcTdmContents (initiated tdmSetUp listIncluded : Bool) (proposal : Option Nat) : Option Nat :=
  if initiated && tdmSetUp && listIncluded then proposal else none

structure SidelinkAssistance where
  /-- `sl-UE-AssistanceInformationNR`. -/
  communication : Option Nat
  /-- `sl-PRS-UE-AssistanceInformationNR`. -/
  positioning : Option Nat
  deriving Repr, DecidableEq

/-- Each part is included when the report is for that service. -/
@[req "REQ-38331-5.7.4.3-033" "REQ-38331-5.7.4.3-034"]
def sidelinkContents (forCommunication forPositioning : Bool) (trafficPatterns prsPattern : Nat) :
    SidelinkAssistance :=
  { communication := if forCommunication then some trafficPatterns else none,
    positioning := if forPositioning then some prsPattern else none }

/-! ## Submission (5.7.4.3) -/

inductive Dc where
  | none
  | enDc
  | nrDc
  deriving Repr, DecidableEq

structure SubmitCtx where
  /-- Sidelink assistance asked for by an NR reconfiguration received in an
  E-UTRA one. -/
  interRatSidelink : Bool := false
  /-- SCG deactivation preference, or uplink data for a deactivated SCG. -/
  scgActivationReason : Bool := false
  dc : Dc := .none
  /-- The assistance configuration that triggered the message belongs to the
  SCG. -/
  ofScg : Bool := false
  srb3 : Bool := false
  scgDeactivated : Bool := false
  deriving Repr, DecidableEq

inductive Path where
  | srb1EutraIrat
  | srb1
  | srb3
  | eutraMcgMrdc
  | nrMcgMrdc
  | default_
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.3-036" "REQ-38331-5.7.4.3-037" "REQ-38331-5.7.4.3-043"]
def submit (c : SubmitCtx) : Path :=
  if c.interRatSidelink then .srb1EutraIrat
  else if c.scgActivationReason then .srb1
  else match c.dc with
    | .enDc => enDcPath c
    | .nrDc => nrDcPath c
    | .none => .default_
where
  enDcPath (c : SubmitCtx) : Path := if c.srb3 && !c.scgDeactivated then .srb3 else .eutraMcgMrdc
  nrDcPath (c : SubmitCtx) : Path :=
    if c.ofScg then (if c.srb3 && !c.scgDeactivated then .srb3 else .nrMcgMrdc) else .srb1

/-- In (NG)EN-DC an activated SCG with SRB3 carries the message on it. -/
@[req "REQ-38331-5.7.4.3-038"]
theorem en_dc_on_srb3 (c : SubmitCtx) (h₁ : c.interRatSidelink = false)
    (h₂ : c.scgActivationReason = false) (h₃ : c.dc = .enDc) (h₄ : c.srb3 = true)
    (h₅ : c.scgDeactivated = false) : submit c = .srb3 := by
  simp [submit, submit.enDcPath, h₁, h₂, h₃, h₄, h₅]

/-- In NR-DC a message about the SCG goes on SRB3 of an activated SCG. -/
@[req "REQ-38331-5.7.4.3-040"]
theorem nr_dc_on_srb3 (c : SubmitCtx) (h₁ : c.interRatSidelink = false)
    (h₂ : c.scgActivationReason = false) (h₃ : c.dc = .nrDc) (h₄ : c.ofScg = true)
    (h₅ : c.srb3 = true) (h₆ : c.scgDeactivated = false) : submit c = .srb3 := by
  simp [submit, submit.nrDcPath, h₁, h₂, h₃, h₄, h₅, h₆]

/-- In (NG)EN-DC without a usable SRB3 the message is embedded for the E-UTRA
MCG. -/
@[req "REQ-38331-5.7.4.3-039"]
theorem en_dc_without_srb3 (c : SubmitCtx) (h₁ : c.interRatSidelink = false)
    (h₂ : c.scgActivationReason = false) (h₃ : c.dc = .enDc)
    (h₄ : (c.srb3 && !c.scgDeactivated) = false) : submit c = .eutraMcgMrdc := by
  unfold submit
  simp [h₁, h₂, h₃, submit.enDcPath, h₄]

/-- In NR-DC without a usable SRB3 the message about the SCG is embedded for
the NR MCG. -/
@[req "REQ-38331-5.7.4.3-041"]
theorem nr_dc_without_srb3 (c : SubmitCtx) (h₁ : c.interRatSidelink = false)
    (h₂ : c.scgActivationReason = false) (h₃ : c.dc = .nrDc) (h₄ : c.ofScg = true)
    (h₅ : (c.srb3 && !c.scgDeactivated) = false) : submit c = .nrMcgMrdc := by
  unfold submit
  simp [h₁, h₂, h₃, h₄, submit.nrDcPath, h₅]

/-- In NR-DC an indication that concerns the MCG goes on SRB1. -/
@[req "REQ-38331-5.7.4.3-042"]
theorem mcg_indication_on_srb1 (c : SubmitCtx) (h₁ : c.interRatSidelink = false)
    (h₂ : c.scgActivationReason = false) (h₃ : c.dc = .nrDc) (h₄ : c.ofScg = false) :
    submit c = .srb1 := by
  simp [submit, submit.nrDcPath, h₁, h₂, h₃, h₄]

/-! ## Examples -/

#guard overheating { running := true } true (none : Option Nat) 1 = none
#guard delayBudget { running := true } none 0 = some { timer := some ("T342", 0) }
#guard drxPreference {} (some (some {})) none = some { timer := some ("T346a", 0) }
#guard rrmReport {} false (some true) = some false
#guard propagationDelayDue {} true 5 [(20, 14)] = some {}
#guard propagationDelayDue {} true 5 [(20, 15)] = none
#guard submit { dc := .enDc, srb3 := true, scgDeactivated := true } = .eutraMcgMrdc

end FiveGLean.TS38331.UeAssist
