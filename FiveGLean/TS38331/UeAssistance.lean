/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.7.4: UE assistance information

When the UE sends `UEAssistanceInformation`, what each indication carries and
on which signalling radio bearer it goes. Most indications follow one pattern:
a first report after being configured, then a report on each change unless a
prohibit timer runs. `Rule` captures that pattern once, and each indication is
an instance of it. Preferences are coded as numbers, `0` meaning "no
preference".
-/

namespace FiveGLean.TS38331.UeAssist

open FiveGLean.Spec

/-! ## The reporting pattern -/

structure Rule where
  /-- The prohibit timer started on each report. -/
  timer : Option String := none
  /-- The timer also holds back the first report. -/
  gateFirst : Bool := false
  /-- The first report needs an actual preference or condition. -/
  firstNeedsPreference : Bool := true
  /-- The clause says "shall initiate" rather than "may initiate". -/
  mandatory : Bool := false
  /-- A preference still held is reported again, changed or not, once the
  prohibit timer has stopped. -/
  repeats : Bool := false
  deriving Repr, DecidableEq

structure Slot where
  /-- The value in the last report since the UE was configured. -/
  last : Option Nat := none
  timerRunning : Bool := false
  deriving Repr, DecidableEq

/-- Whether a report with value `v` is due. -/
def due (r : Rule) (s : Slot) (v : Nat) : Bool :=
  match s.last with
  | none => !(r.gateFirst && s.timerRunning) && (!r.firstNeedsPreference || v != 0)
  | some x => (x != v || (r.repeats && v != 0)) && !s.timerRunning

def send (r : Rule) (v : Nat) : Slot := { last := some v, timerRunning := r.timer.isSome }

/-- Unless the indication repeats, the same value is never reported twice in a
row. -/
theorem not_repeated (r : Rule) (v : Nat) (h : r.repeats = false) :
    due r (send r v) v = false := by
  simp [due, send, h]

/-- While the prohibit timer started by a report runs, nothing further goes,
whatever changes. -/
theorem quiet_while_prohibited (r : Rule) (v w : Nat) (h : r.timer.isSome = true) :
    due r (send r v) w = false := by
  simp [due, send, h]

/-- Without a timer every change is reported. -/
theorem change_reported_without_timer (r : Rule) (v w : Nat) (h : r.timer = none)
    (hw : v ≠ w) : due r (send r v) w = true := by
  simp [due, send, h, hw]

/-! ## The indications -/

@[req "REQ-38331-5.7.4.2-001" "REQ-38331-5.7.4.2-036" "REQ-38331-5.7.4.2-037"]
def delayBudget : Rule := { timer := some "T342", firstNeedsPreference := false }

@[req "REQ-38331-5.7.4.2-002" "REQ-38331-5.7.4.2-038" "REQ-38331-5.7.4.2-039"]
def overheating : Rule := { timer := some "T345", gateFirst := true }

@[req "REQ-38331-5.7.4.2-003" "REQ-38331-5.7.4.2-040" "REQ-38331-5.7.4.2-041"]
def idcFdm : Rule := {}

@[req "REQ-38331-5.7.4.2-042" "REQ-38331-5.7.4.2-043"]
def idcEnhancedFdm : Rule := {}

@[req "REQ-38331-5.7.4.2-044" "REQ-38331-5.7.4.2-045"]
def idcTdm : Rule := {}

@[req "REQ-38331-5.7.4.2-004"]
def drxPreference : Rule := { timer := some "T346a" }

@[req "REQ-38331-5.7.4.2-005"]
def maxBandwidth : Rule := { timer := some "T346b" }

@[req "REQ-38331-5.7.4.2-006"]
def maxSCells : Rule := { timer := some "T346c" }

@[req "REQ-38331-5.7.4.2-007"]
def maxMimoLayers : Rule := { timer := some "T346d" }

@[req "REQ-38331-5.7.4.2-008"]
def minSchedulingOffset : Rule := { timer := some "T346e" }

@[req "REQ-38331-5.7.4.2-009"]
def releasePreference : Rule := { timer := some "T346f", gateFirst := true, repeats := true }

@[req "REQ-38331-5.7.4.2-010" "REQ-38331-5.7.4.2-026"]
def sidelinkGrantAssistance : Rule := { firstNeedsPreference := false }

@[req "REQ-38331-5.7.4.2-011"]
def referenceTimePreference : Rule := { firstNeedsPreference := false }

@[req "REQ-38331-5.7.4.2-012"]
def ulGapFr2 : Rule := {}

/-- Gap preference alone. -/
@[req "REQ-38331-5.7.4.2-013"]
def musimGapPreference : Rule := { timer := some "T346h" }

/-- Gap preference with a priority or keep preference: T346h holds back the
first report too. -/
@[req "REQ-38331-5.7.4.2-014"]
def musimGapPriorityPreference : Rule := { timer := some "T346h", gateFirst := true }

@[req "REQ-38331-5.7.4.2-015"]
def musimLeave : Rule := { timer := some "T346g", gateFirst := true, repeats := true }

@[req "REQ-38331-5.7.4.2-016"]
def musimCapabilityRestriction : Rule := { timer := some "T346n", gateFirst := true }

/-- A UE that still needs to leave asks again once T346g has stopped. -/
theorem leave_asked_again (v : Nat) (h : v ≠ 0) :
    due musimLeave { last := some v, timerRunning := false } v = true := by
  simp [due, musimLeave, h]

@[req "REQ-38331-5.7.4.2-017"]
def rlmRelaxationState : Rule :=
  { timer := some "T346j", firstNeedsPreference := false, mandatory := true }

@[req "REQ-38331-5.7.4.2-018"]
def bfdRelaxationState : Rule :=
  { timer := some "T346k", firstNeedsPreference := false, mandatory := true }

@[req "REQ-38331-5.7.4.2-019"]
def scgDeactivation : Rule := { timer := some "T346i", gateFirst := true }

def propagationDelayDifference : Rule := { firstNeedsPreference := false, mandatory := true }

/-- The report is due once configured if none was sent since, or when the
difference to a neighbour cell moved by more than `threshPropDelayDiff`. Each
neighbour is given as current and last reported difference. -/
@[req "REQ-38331-5.7.4.2-022"]
def propagationDelayDue (configured sentSinceConfigured : Bool) (threshold : Nat)
    (neighbours : List (Int × Int)) : Bool :=
  configured &&
    (!sentSinceConfigured || neighbours.any fun n => threshold < (n.1 - n.2).natAbs)

/-- After a report, unchanged differences trigger nothing. -/
theorem unchanged_delays_not_reported (threshold : Nat) (l : List Int) :
    propagationDelayDue true true threshold (l.map fun x => (x, x)) = false := by
  simp [propagationDelayDue]

#guard propagationDelayDue true true 5 [(20, 14)]
#guard !propagationDelayDue true true 5 [(20, 15)]

@[req "REQ-38331-5.7.4.2-023"]
def multiRx : Rule := { timer := some "T346m", gateFirst := true }

@[req "REQ-38331-5.7.4.2-025"]
def ulTrafficInfo : Rule :=
  { timer := some "T346l", firstNeedsPreference := false, mandatory := true }

@[req "REQ-38331-5.7.4.2-027"]
def lpwusOffset : Rule := { timer := some "T346p" }

@[req "REQ-38331-5.7.4.2-030"]
def dataCollection : Rule := {}

@[req "REQ-38331-5.7.4.2-033"]
def closestReferenceLocation : Rule := { firstNeedsPreference := false, mandatory := true }

@[req "REQ-38331-5.7.4.2-034"]
def fastBeamSweeping : Rule := { timer := some "T346q", gateFirst := true }

/-! ## Indications with their own triggers -/

/-- Uplink data appearing for a deactivated SCG. -/
@[req "REQ-38331-5.7.4.2-020"]
def scgUplinkDue (scgDeactivated hadData hasData : Bool) : Bool :=
  scgDeactivated && !hadData && hasData

/-- The fulfilment of the relaxation criterion to report, if any. -/
@[req "REQ-38331-5.7.4.2-021"]
def rrmReport (met : Bool) (last : Option Bool) : Option Bool :=
  if met then (if last = some true then none else some true)
  else (if last = some true then some false else none)

/-- Successive relaxation reports always differ. -/
theorem rrm_reports_alternate (met : Bool) (last : Option Bool) (v : Bool)
    (h : rrmReport met last = some v) : last ≠ some v := by
  cases met <;> cases last with
  | none => simp_all [rrmReport]
  | some b => cases b <;> cases v <;> simp_all [rrmReport]

@[req "REQ-38331-5.7.4.2-024"]
def flightPathDue (neverReported newWaypoint removedWaypoint movedFar shifted : Bool) : Bool :=
  neverReported || newWaypoint || removedWaypoint || movedFar || shifted

inductive Applicability where
  | mayReport
  | shallReport
  | nothing
  deriving Repr, DecidableEq

/-- A configuration becoming applicable may be reported, one becoming
inapplicable shall be. -/
@[req "REQ-38331-5.7.4.2-028" "REQ-38331-5.7.4.2-029"]
def applicabilityDue (wasApplicable isApplicable : Bool) : Applicability :=
  match wasApplicable, isApplicable with
  | false, true => .mayReport
  | true, false => .shallReport
  | _, _ => .nothing

@[req "REQ-38331-5.7.4.2-031" "REQ-38331-5.7.4.2-032"]
def loggedDataDue (memoryFull lowPower : Bool) (amount : Nat) (threshold : Option Nat) : Bool :=
  memoryFull || lowPower || threshold.any (· ≤ amount)

/-- Initiating the procedure looks at each configured indication. -/
def dueIndications (slots : List (Rule × Slot × Nat)) : List Rule :=
  (slots.filter fun x => due x.1 x.2.1 x.2.2).map (·.1)

/-! ## The stationary criterion (5.7.4.4) -/

def stationaryCriterion (reference rsrp delta : Int) : Bool := reference - rsrp < delta

/-- The reference restarts from the current value on a restart event or when
the signal rises above it. -/
@[req "REQ-38331-5.7.4.4-001"]
def updateReference (restart : Bool) (reference rsrp : Int) : Int :=
  if restart || decide (reference < rsrp) then rsrp else reference

/-- The reference never stays below the current signal. -/
theorem reference_not_below (restart : Bool) (ref rsrp : Int) :
    rsrp ≤ updateReference restart ref rsrp := by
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

/- Each value is included only while the UE is overheated and prefers that
reduction. -/

@[req "REQ-38331-5.7.4.3-003" "REQ-38331-5.7.4.3-004" "REQ-38331-5.7.4.3-005"]
def ccPart (overheated : Bool) (p : Overheating) : Option (Nat × Nat) :=
  if overheated then p.maxCcs else none

@[req "REQ-38331-5.7.4.3-006" "REQ-38331-5.7.4.3-007" "REQ-38331-5.7.4.3-008"]
def bwFr1Part (overheated : Bool) (p : Overheating) : Option (Nat × Nat) :=
  if overheated then p.maxBwFr1 else none

@[req "REQ-38331-5.7.4.3-009" "REQ-38331-5.7.4.3-010" "REQ-38331-5.7.4.3-011"]
def bwFr21Part (overheated : Bool) (p : Overheating) : Option (Nat × Nat) :=
  if overheated then p.maxBwFr21 else none

@[req "REQ-38331-5.7.4.3-012" "REQ-38331-5.7.4.3-013" "REQ-38331-5.7.4.3-014"]
def bwFr22Part (overheated : Bool) (p : Overheating) : Option (Nat × Nat) :=
  if overheated then p.maxBwFr22 else none

@[req "REQ-38331-5.7.4.3-015" "REQ-38331-5.7.4.3-016" "REQ-38331-5.7.4.3-017"]
def mimoFr1Part (overheated : Bool) (p : Overheating) : Option (Nat × Nat) :=
  if overheated then p.mimoFr1 else none

@[req "REQ-38331-5.7.4.3-018" "REQ-38331-5.7.4.3-019" "REQ-38331-5.7.4.3-020"]
def mimoFr21Part (overheated : Bool) (p : Overheating) : Option (Nat × Nat) :=
  if overheated then p.mimoFr21 else none

@[req "REQ-38331-5.7.4.3-021" "REQ-38331-5.7.4.3-022" "REQ-38331-5.7.4.3-023"]
def mimoFr22Part (overheated : Bool) (p : Overheating) : Option (Nat × Nat) :=
  if overheated then p.mimoFr22 else none

/-- The IE, put together from the parts; it is empty once the overheating is
over. -/
@[req "REQ-38331-5.7.4.3-024"]
def overheatingIe (overheated : Bool) (p : Overheating) : Overheating :=
  { maxCcs := ccPart overheated p, maxBwFr1 := bwFr1Part overheated p,
    maxBwFr21 := bwFr21Part overheated p, maxBwFr22 := bwFr22Part overheated p,
    mimoFr1 := mimoFr1Part overheated p, mimoFr21 := mimoFr21Part overheated p,
    mimoFr22 := mimoFr22Part overheated p }

/-- The IE reports exactly the preferences while overheating. -/
theorem overheating_ie_complete (p : Overheating) : overheatingIe true p = p := rfl

theorem no_overheating_empty (p : Overheating) : overheatingIe false p = {} := rfl

/-! For the SCG in (NG)EN-DC the same fields are set from the preferences for
the SCG, the PSCell counting as one of its cells. -/

/-- The UE has one set of preferences for each cell group. -/
structure Preferences where
  mcg : Overheating := {}
  scg : Overheating := {}

@[req "REQ-38331-5.7.4.3-044" "REQ-38331-5.7.4.3-045" "REQ-38331-5.7.4.3-046"
  "REQ-38331-5.7.4.3-047"]
def scgOverheatingCcs (overheated : Bool) (sCells : Option (Nat × Nat)) : Option (Nat × Nat) :=
  if overheated then sCells.map fun c => (c.1 + 1, c.2 + 1) else none

@[req "REQ-38331-5.7.4.3-048" "REQ-38331-5.7.4.3-049" "REQ-38331-5.7.4.3-050"]
def scgBwFr1 (overheated : Bool) (p : Preferences) : Option (Nat × Nat) :=
  bwFr1Part overheated p.scg

@[req "REQ-38331-5.7.4.3-051" "REQ-38331-5.7.4.3-052" "REQ-38331-5.7.4.3-053"]
def scgBwFr21 (overheated : Bool) (p : Preferences) : Option (Nat × Nat) :=
  bwFr21Part overheated p.scg

@[req "REQ-38331-5.7.4.3-054" "REQ-38331-5.7.4.3-055" "REQ-38331-5.7.4.3-056"]
def scgBwFr22 (overheated : Bool) (p : Preferences) : Option (Nat × Nat) :=
  bwFr22Part overheated p.scg

@[req "REQ-38331-5.7.4.3-057" "REQ-38331-5.7.4.3-058" "REQ-38331-5.7.4.3-059"]
def scgMimoFr1 (overheated : Bool) (p : Preferences) : Option (Nat × Nat) :=
  mimoFr1Part overheated p.scg

@[req "REQ-38331-5.7.4.3-060" "REQ-38331-5.7.4.3-061" "REQ-38331-5.7.4.3-062"]
def scgMimoFr21 (overheated : Bool) (p : Preferences) : Option (Nat × Nat) :=
  mimoFr21Part overheated p.scg

/-- The MCG preferences do not enter the SCG report. -/
theorem scg_report_ignores_mcg (v : Bool) (a b c : Overheating) :
    scgBwFr1 v { mcg := a, scg := c } = scgBwFr1 v { mcg := b, scg := c } := rfl

/-! ## Other contents -/

inductive DelayBudgetReport where
  | type1 (milliseconds : Int)
  deriving Repr, DecidableEq

/-- A delay budget report is of type 1 and carries the desired value. -/
@[req "REQ-38331-5.7.4.3-002"]
def delayBudgetContents (desired : Int) : DelayBudgetReport := .type1 desired

/-- Affected carriers are candidate frequencies with an IDC problem. -/
@[req "REQ-38331-5.7.4.3-025"]
def affectedCarriers (candidates problems : List Nat) : List Nat :=
  candidates.filter problems.contains

theorem affected_are_candidates (c p : List Nat) : ∀ f ∈ affectedCarriers c p, f ∈ c ∧ f ∈ p := by
  intro f hf
  simpa [affectedCarriers] using hf

structure Combination where
  carriers : List Nat
  nrDc : Bool := false
  deriving Repr, DecidableEq

/-- For WLAN or Bluetooth victims the affected uplink CA combinations must be
listed; else the list, which may include NR-DC ones, is optional. -/
@[req "REQ-38331-5.7.4.3-026" "REQ-38331-5.7.4.3-027" "REQ-38331-5.7.4.3-028"]
def combinationsToList (wlanOrBluetooth includeOptional : Bool) (affected : List Combination) :
    List Combination :=
  if wlanOrBluetooth then affected.filter (!·.nrDc)
  else if includeOptional then affected else []

/-- A frequency range, by its limits. -/
abbrev Range := Nat × Nat

structure IdcRanges where
  rangeList : List Range
  combinationList : List (List Range)
  tdm : Option Nat
  deriving Repr, DecidableEq

/-- Each affected range gets an entry, as does each supported combination with
an affected range; TDM assistance is added when the UE has some to propose. -/
@[req "REQ-38331-5.7.4.3-029" "REQ-38331-5.7.4.3-030" "REQ-38331-5.7.4.3-031"]
def idcRangeContents (ranges : List Range) (supported : List (List Range))
    (affected : Range → Bool) (tdm : Option Nat) : IdcRanges :=
  { rangeList := ranges.filter affected,
    combinationList := supported.filter (·.any affected), tdm }

theorem listed_ranges_are_affected (r : List Range) (c : List (List Range)) (f : Range → Bool)
    (t : Option Nat) : ∀ x ∈ (idcRangeContents r c f t).rangeList, f x = true := fun _ h =>
  (List.mem_filter.mp h).2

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
  scgConfigured : Bool := false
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
    if c.scgConfigured then (if c.srb3 && !c.scgDeactivated then .srb3 else .nrMcgMrdc) else .srb1

/-- SRB3 carries the message only for an activated SCG that has it. -/
@[req "REQ-38331-5.7.4.3-038" "REQ-38331-5.7.4.3-040"]
theorem srb3_only_when_active (c : SubmitCtx) (h : submit c = .srb3) :
    c.srb3 = true ∧ c.scgDeactivated = false ∧ c.dc ≠ .none := by
  obtain ⟨a, b, d, e, f, g⟩ := c
  cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> cases g <;>
    simp_all [submit, submit.enDcPath, submit.nrDcPath]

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
    (h₂ : c.scgActivationReason = false) (h₃ : c.dc = .nrDc) (h₄ : c.scgConfigured = true)
    (h₅ : (c.srb3 && !c.scgDeactivated) = false) : submit c = .nrMcgMrdc := by
  unfold submit
  simp [h₁, h₂, h₃, h₄, submit.nrDcPath, h₅]

/-- In NR-DC an indication that concerns the MCG goes on SRB1. -/
@[req "REQ-38331-5.7.4.3-042"]
theorem mcg_indication_on_srb1 (c : SubmitCtx) (h₁ : c.interRatSidelink = false)
    (h₂ : c.scgActivationReason = false) (h₃ : c.dc = .nrDc) (h₄ : c.scgConfigured = false) :
    submit c = .srb1 := by
  simp [submit, submit.nrDcPath, h₁, h₂, h₃, h₄]

/-! ## Examples -/

#guard due overheating { timerRunning := true } 1 = false
#guard due delayBudget { timerRunning := true } 0 = true
#guard due drxPreference { last := some 2 } 0 = true
#guard rrmReport false (some true) = some false
#guard submit { dc := .enDc, srb3 := true, scgDeactivated := true } = .eutraMcgMrdc

end FiveGLean.TS38331.UeAssist
