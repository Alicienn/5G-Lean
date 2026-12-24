/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.9: other configuration

`otherConfig` switches UE assistance functions on and off. Each function is one
`Feature`: with `setup` the UE considers itself configured to report, with
`release` it does not, and it stops the prohibit timers of that function.
-/

namespace FiveGLean.TS38331.OtherConfig

open FiveGLean.Spec

/-- The assistance functions that `otherConfig` configures. -/
inductive Feature where
  | delayBudget
  | overheating
  | idc
  | drxPreference
  | cellDtxDrxPreference
  | maxBandwidth
  | maxBandwidthFr22
  | maxCc
  | maxMimo
  | maxMimoFr22
  | minSchedulingOffset
  | minSchedulingOffsetExt
  | releasePreference
  | lpwusOffset
  | rlmRelaxation
  | bfdRelaxation
  | scgDeactivation
  | musimGapAssistance
  | musimLeave
  | musimCapability
  | multiRx
  | ulTraffic
  | fastBeamSweeping
  | btNameList
  | wlanNameList
  | sensorNameList
  | onDemandSibRequest
  | referenceTimePreference
  | slAssistance
  | obtainCommonLocation
  | musimGapPriority
  | ulGapFr2Preference
  | propDelayDiffReport
  | rrmMeasRelaxation
  | flightPathAvailability
  | gapOccasionCancelRatio
  | loggedDataCollection
  | applicabilityReport
  | dataCollectionPreference
  | assistedSsbMtcMg
  | successHo
  | successPsCell
  | n3cRelayInfo
  deriving Repr, DecidableEq

/-- The prohibit timers of the functions. -/
inductive Timer where
  | t342
  | t345
  | t346a
  | t346b
  | t346c
  | t346d
  | t346e
  | t346f
  | t346g
  | t346h
  | t346i
  | t346j
  | t346k
  | t346l
  | t346m
  | t346n
  | t346o
  | t346p
  | t346q
  | t348
  | t350
  deriving Repr, DecidableEq

/-- The timers stopped when a function is released. -/
def Feature.timers : Feature → List Timer
  | .delayBudget => [.t342]
  | .overheating => [.t345]
  | .idc => []
  | .drxPreference | .cellDtxDrxPreference => [.t346a]
  | .maxBandwidth | .maxBandwidthFr22 => [.t346b]
  | .maxCc => [.t346c]
  | .maxMimo | .maxMimoFr22 => [.t346d]
  | .minSchedulingOffset | .minSchedulingOffsetExt => [.t346e]
  | .releasePreference => [.t346f]
  | .lpwusOffset => [.t346p]
  | .rlmRelaxation => [.t346j]
  | .bfdRelaxation => [.t346k]
  | .scgDeactivation => [.t346i]
  | .musimGapAssistance => [.t346h]
  | .musimLeave => [.t346g]
  | .musimCapability => [.t348, .t346n]
  | .multiRx => [.t346m]
  | .ulTraffic => [.t346l]
  | .fastBeamSweeping => [.t346q]
  | .onDemandSibRequest => [.t350]
  | .gapOccasionCancelRatio => [.t346o]
  | .btNameList | .wlanNameList | .sensorNameList | .referenceTimePreference | .slAssistance
  | .obtainCommonLocation | .musimGapPriority | .ulGapFr2Preference | .propDelayDiffReport
  | .rrmMeasRelaxation | .flightPathAvailability | .loggedDataCollection
  | .applicabilityReport | .dataCollectionPreference | .assistedSsbMtcMg | .successHo
  | .successPsCell | .n3cRelayInfo => []

/-- Who configured the UE to report successful PSCell changes. -/
inductive Configurer where
  | cellGroup
  | sourcePSCell
  | targetPSCell
  deriving Repr, DecidableEq

/-- The functions the UE is configured to report. -/
structure State where
  configured : List Feature := []
  running : List Timer := []
  psConfigurers : List Configurer := []
  deriving Repr, DecidableEq

/-- `setup` or `release` of one function. -/
def set (f : Feature) (setup : Bool) (s : State) : State :=
  if setup then { s with configured := f :: s.configured.filter (· ≠ f) }
  else
    { s with
      configured := s.configured.filter (· ≠ f),
      running := s.running.filter (fun t => t ∉ f.timers) }

/-- A released function is not configured and none of its timers runs. -/
theorem set_release (f : Feature) (s : State) :
    f ∉ (set f false s).configured ∧ ∀ t ∈ f.timers, t ∉ (set f false s).running := by
  constructor
  · simp [set, List.mem_filter]
  · intro t ht h
    simp only [set, Bool.false_eq_true, ite_false, List.mem_filter, decide_eq_true_eq] at h
    exact h.2 ht

/-- A function that is set up is configured. -/
theorem set_setup (f : Feature) (s : State) : f ∈ (set f true s).configured := by
  simp [set]

/-- Setting a function does not change the others. -/
theorem set_other (f g : Feature) (setup : Bool) (s : State) (h : g ≠ f) :
    g ∈ (set f setup s).configured ↔ g ∈ s.configured := by
  cases setup <;> simp [set, List.mem_filter, h]

/-- A setup (`true`) or release (`false`) field; absent leaves the function. -/
def switched (f : Feature) (field : Option Bool) (s : State) : State :=
  (field.map fun b => set f b s).getD s

theorem absent_keeps (f : Feature) (s : State) : switched f none s = s := rfl

theorem release_stops (f : Feature) (s : State) :
    ∀ t ∈ f.timers, t ∉ (switched f (some false) s).running :=
  (set_release f s).2

/-- Delay budget reporting (`delayBudgetReportingConfig`). -/
@[req "REQ-38331-5.3.5.9-002" "REQ-38331-5.3.5.9-003"]
def delayBudget (field : Option Bool) (s : State) : State := switched .delayBudget field s

/-- Overheating and in-device coexistence assistance. -/
@[req "REQ-38331-5.3.5.9-004" "REQ-38331-5.3.5.9-005" "REQ-38331-5.3.5.9-006"
  "REQ-38331-5.3.5.9-007"]
def overheatingOrIdc (overheating idc : Option Bool) (s : State) : State :=
  switched .idc idc (switched .overheating overheating s)

/-- `drx-PreferenceConfig`: the DRX preference, and with cell DTX/DRX the
related preference for the PCell. The release covers both. -/
@[req "REQ-38331-5.3.5.9-008" "REQ-38331-5.3.5.9-009"]
def drxPreference (field : Option Bool) (cellDtxDrx : Bool) (s : State) : State :=
  match field with
  | none => s
  | some setup =>
    set .cellDtxDrxPreference (setup && cellDtxDrx) (set .drxPreference setup s)

/-- `maxBW-PreferenceConfig`, with `true` in the second component when
`maxBW-PreferenceConfigFR2-2` is included. The release ends both. -/
@[req "REQ-38331-5.3.5.9-010" "REQ-38331-5.3.5.9-011" "REQ-38331-5.3.5.9-012"]
def maxBandwidth (field : Option (Bool × Bool)) (s : State) : State :=
  match field with
  | none => s
  | some (true, fr22) =>
    let s1 := set .maxBandwidth true s
    if fr22 then set .maxBandwidthFr22 true s1 else s1
  | some (false, _) => set .maxBandwidthFr22 false (set .maxBandwidth false s)

/-- `maxCC-PreferenceConfig`. -/
@[req "REQ-38331-5.3.5.9-013" "REQ-38331-5.3.5.9-014"]
def maxCc (field : Option Bool) (s : State) : State := switched .maxCc field s

/-- `maxMIMO-LayerPreferenceConfig`, with the FR2-2 field. -/
@[req "REQ-38331-5.3.5.9-015" "REQ-38331-5.3.5.9-016" "REQ-38331-5.3.5.9-017"]
def mimoLayers (field : Option (Bool × Bool)) (s : State) : State :=
  match field with
  | none => s
  | some (true, fr22) =>
    let s1 := set .maxMimo true s
    if fr22 then set .maxMimoFr22 true s1 else s1
  | some (false, _) => set .maxMimoFr22 false (set .maxMimo false s)

/-- `minSchedulingOffsetPreferenceConfig`, with the 480/960 kHz field. -/
@[req "REQ-38331-5.3.5.9-018" "REQ-38331-5.3.5.9-019" "REQ-38331-5.3.5.9-020"]
def schedulingOffset (field : Option (Bool × Bool)) (s : State) : State :=
  match field with
  | none => s
  | some (true, ext) =>
    let s1 := set .minSchedulingOffset true s
    if ext then set .minSchedulingOffsetExt true s1 else s1
  | some (false, _) =>
    set .minSchedulingOffsetExt false (set .minSchedulingOffset false s)

/-- Release preference and LP-WUS time offset preference. -/
@[req "REQ-38331-5.3.5.9-021" "REQ-38331-5.3.5.9-022" "REQ-38331-5.3.5.9-023"
  "REQ-38331-5.3.5.9-024"]
def releaseAndLpwus (release lpwus : Option Bool) (s : State) : State :=
  switched .lpwusOffset lpwus (switched .releasePreference release s)

/-- The later reports that carry detailed location information. -/
inductive LocationReport where
  | measurement
  | rlf
  | scgFailureInformation
  | successfulHandover
  | successfulPsCell
  deriving Repr, DecidableEq

/-- With `obtainCommonLocation`, the available detailed location goes into each
of these later reports; into the successful PSCell change or addition report
only if the field was received for the associated cell group. -/
@[req "REQ-38331-5.3.5.9-025"]
def reportedLocation (report : LocationReport) (forThisCellGroup : Bool) (available : Option Nat)
    (s : State) : Option Nat :=
  if .obtainCommonLocation ∈ s.configured ∧ (report = .successfulPsCell → forThisCellGroup = true)
  then available else none

/-! ## MUSIM gaps -/

/-- The periodic MUSIM gaps (identities) and whether an aperiodic gap is set
up. -/
structure MusimGaps where
  periodic : List Nat := []
  aperiodic : Bool := false
  deriving Repr, DecidableEq

/-- `musim-GapConfig`: `setup` releases then adds the listed periodic gaps,
`release` removes every MUSIM gap. -/
@[req "REQ-38331-5.3.5.9-027"]
def musimGapConfig (setup : Bool) (release addMod : List Nat) (aperiodic : Bool)
    (g : MusimGaps) : MusimGaps :=
  if setup then
    let kept := g.periodic.filter (· ∉ release)
    { periodic := kept ++ (addMod.filter (· ∉ kept)).eraseDups,
      aperiodic := g.aperiodic || aperiodic }
  else {}

#guard reportedLocation .rlf false (some 7) { configured := [.obtainCommonLocation] } = some 7
#guard reportedLocation .successfulPsCell false (some 7)
  { configured := [.obtainCommonLocation] } = none
#guard (musimGapConfig true [1] [2] false { periodic := [1] }).periodic = [2]
#guard (delayBudget (some false) { configured := [.delayBudget], running := [.t342] }).running = []

end FiveGLean.TS38331.OtherConfig
