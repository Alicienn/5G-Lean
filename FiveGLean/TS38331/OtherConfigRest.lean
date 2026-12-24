/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.OtherConfig

/-!
# TS 38.331 clause 5.3.5.9: further assistance functions of `otherConfig`

Each function is configured, released with its timers, or left as it was, on the
state of `OtherConfig`. Three shapes exist: setup or release fields (absent
keeps), fields whose absence releases, and fields whose presence alone sets.
-/

namespace FiveGLean.TS38331.OtherConfigRest

open FiveGLean.Spec FiveGLean.TS38331.OtherConfig

/-- A field whose absence releases the function. -/
def clearedByAbsence (f : Feature) (present : Bool) (s : State) : State := set f present s

/-- The fields whose presence alone configures: sidelink grant assistance,
flight path availability and relay information of an N3C path. -/
@[req "REQ-38331-5.3.5.9-028" "REQ-38331-5.3.5.9-061" "REQ-38331-5.3.5.9-064"]
def presenceSets (slAssistanceIncluded flightPathIncluded n3cIncluded : Bool) (s : State) :
    State :=
  let s1 := if slAssistanceIncluded then set .slAssistance true s else s
  let s2 := if flightPathIncluded then set .flightPathAvailability true s1 else s1
  if n3cIncluded then set .n3cRelayInfo true s2 else s2

@[req "REQ-38331-5.3.5.9-031" "REQ-38331-5.3.5.9-032" "REQ-38331-5.3.5.9-033"
  "REQ-38331-5.3.5.9-034"]
def referenceTimeAndSuccessHo (referenceTimeIncluded successHoSetup : Bool) (s : State) : State :=
  clearedByAbsence .successHo successHoSetup
    (clearedByAbsence .referenceTimePreference referenceTimeIncluded s)

@[req "REQ-38331-5.3.5.9-039" "REQ-38331-5.3.5.9-040" "REQ-38331-5.3.5.9-045"
  "REQ-38331-5.3.5.9-046"]
def ulGapAndGapPriority (ulGapIncluded priorityIncluded : Bool) (s : State) : State :=
  clearedByAbsence .musimGapPriority priorityIncluded
    (clearedByAbsence .ulGapFr2Preference ulGapIncluded s)

@[req "REQ-38331-5.3.5.9-029" "REQ-38331-5.3.5.9-030" "REQ-38331-5.3.5.9-055"
  "REQ-38331-5.3.5.9-056"]
def assistedSmtcAndPropagation (smtc propagation : Option Bool) (s : State) : State :=
  switched .propDelayDiffReport propagation (switched .assistedSsbMtcMg smtc s)

/-- MUSIM gap preference (T346h) and leaving `RRC_CONNECTED` (T346g). -/
@[req "REQ-38331-5.3.5.9-041" "REQ-38331-5.3.5.9-042" "REQ-38331-5.3.5.9-043"
  "REQ-38331-5.3.5.9-044"]
def musimGapAndLeave (gap leave : Option Bool) (s : State) : State :=
  switched .musimLeave leave (switched .musimGapAssistance gap s)

/-- MUSIM capability restriction (T348, T346n) and SCG deactivation preference
(T346i). -/
@[req "REQ-38331-5.3.5.9-047" "REQ-38331-5.3.5.9-048" "REQ-38331-5.3.5.9-053"
  "REQ-38331-5.3.5.9-054"]
def musimCapabilityAndScg (capability scg : Option Bool) (s : State) : State :=
  switched .scgDeactivation scg (switched .musimCapability capability s)

@[req "REQ-38331-5.3.5.9-049" "REQ-38331-5.3.5.9-050" "REQ-38331-5.3.5.9-051"
  "REQ-38331-5.3.5.9-052"]
def linkRelaxation (rlm bfd : Option Bool) (s : State) : State :=
  switched .bfdRelaxation bfd (switched .rlmRelaxation rlm s)

@[req "REQ-38331-5.3.5.9-057" "REQ-38331-5.3.5.9-058" "REQ-38331-5.3.5.9-059"
  "REQ-38331-5.3.5.9-060"]
def rrmRelaxationAndMultiRx (rrm multiRx : Option Bool) (s : State) : State :=
  switched .multiRx multiRx (switched .rrmMeasRelaxation rrm s)

@[req "REQ-38331-5.3.5.9-062" "REQ-38331-5.3.5.9-063" "REQ-38331-5.3.5.9-072"
  "REQ-38331-5.3.5.9-073"]
def ulTrafficAndBeamSweeping (traffic sweeping : Option Bool) (s : State) : State :=
  switched .fastBeamSweeping sweeping (switched .ulTraffic traffic s)

@[req "REQ-38331-5.3.5.9-065" "REQ-38331-5.3.5.9-066" "REQ-38331-5.3.5.9-067"]
def gapCancellation (field : Option Bool) (s : State) : State :=
  switched .gapOccasionCancelRatio field s

@[req "REQ-38331-5.3.5.9-068" "REQ-38331-5.3.5.9-069" "REQ-38331-5.3.5.9-070"
  "REQ-38331-5.3.5.9-071"]
def dataCollection (preference logged : Option Bool) (s : State) : State :=
  switched .loggedDataCollection logged (switched .dataCollectionPreference preference s)

/-! ## Successful PSCell change configuration -/

structure PSCellConfig where
  /-- `sn-initiatedPSCellChange` is included. -/
  snInitiated : Bool := false
  /-- `successPSCell-Config`: setup (`true`) or release. -/
  successConfig : Option Bool := none
  t304Threshold : Bool := false
  alreadyForScg : Bool := false
  deriving Repr, DecidableEq

/-- The cells a received `otherConfig` makes configurers of the report. -/
@[req "REQ-38331-5.3.5.9-035" "REQ-38331-5.3.5.9-036" "REQ-38331-5.3.5.9-037"]
def newConfigurers (c : PSCellConfig) : List Configurer :=
  let setup := c.successConfig == some true
  (if !c.snInitiated && setup then [.cellGroup] else [])
    ++ (if c.snInitiated && ((setup && !c.t304Threshold) || c.alreadyForScg)
      then [.sourcePSCell] else [])
    ++ (if setup && c.t304Threshold then [.targetPSCell] else [])

/-- The configurers after the message; a release ends the configuration by the
corresponding cell group. -/
@[req "REQ-38331-5.3.5.9-038"]
def configurersAfter (before : List Configurer) (c : PSCellConfig) : List Configurer :=
  (if c.successConfig == some false then before.filter (· != .cellGroup) else before)
    ++ newConfigurers c

theorem cell_group_only_when_not_sn_initiated (c : PSCellConfig)
    (h : .cellGroup ∈ newConfigurers c) : c.snInitiated = false := by
  unfold newConfigurers at h
  cases hs : c.snInitiated
  · rfl
  · simp [hs] at h

theorem release_removes_cell_group (before : List Configurer) (c : PSCellConfig)
    (h : c.successConfig = some false) : .cellGroup ∉ configurersAfter before c := by
  simp [configurersAfter, newConfigurers, h]

/-! ## The received `otherConfig` -/

/-- The fields of a received `otherConfig`. A `none` or `false` field is
absent; `some true` is `setup` and `some false` is `release`. The pairs carry a
second flag for the extension field of the same function. -/
structure Ie where
  delayBudget : Option Bool := none
  overheating : Option Bool := none
  idc : Option Bool := none
  drx : Option Bool := none
  /-- Cell DTX/DRX is configured. -/
  cellDtxDrx : Bool := false
  maxBw : Option (Bool × Bool) := none
  maxCc : Option Bool := none
  maxMimo : Option (Bool × Bool) := none
  minSchedulingOffset : Option (Bool × Bool) := none
  releasePreference : Option Bool := none
  lpwusOffset : Option Bool := none
  obtainCommonLocation : Bool := false
  btNameList : Option Bool := none
  wlanNameList : Option Bool := none
  sensorNameList : Option Bool := none
  slAssistance : Bool := false
  assistedSsbMtcMg : Option Bool := none
  referenceTime : Bool := false
  successHoSetup : Bool := false
  psCell : PSCellConfig := {}
  ulGapFr2 : Bool := false
  musimGapAssistance : Option Bool := none
  musimLeave : Option Bool := none
  musimGapPriority : Bool := false
  musimCapability : Option Bool := none
  rlmRelaxation : Option Bool := none
  bfdRelaxation : Option Bool := none
  scgDeactivation : Option Bool := none
  propDelayDiff : Option Bool := none
  rrmRelaxation : Option Bool := none
  multiRx : Option Bool := none
  flightPath : Bool := false
  ulTraffic : Option Bool := none
  n3cRelayInfo : Bool := false
  gapCancellation : Option Bool := none
  dataCollection : Option Bool := none
  loggedDataCollection : Option Bool := none
  fastBeamSweeping : Option Bool := none
  onDemandSib : Option Bool := none
  applicability : Option Bool := none
  deriving Repr, DecidableEq

/-- The effect of the successful PSCell change configuration on the state. -/
def successPsCell (c : PSCellConfig) (s : State) : State :=
  let after := configurersAfter s.psConfigurers c
  { set .successPsCell (!after.isEmpty) s with psConfigurers := after }

/-- Process a received `otherConfig` field by field. -/
def apply (ie : Ie) (s : State) : State :=
  let s := delayBudget ie.delayBudget s
  let s := overheatingOrIdc ie.overheating ie.idc s
  let s := drxPreference ie.drx ie.cellDtxDrx s
  let s := maxBandwidth ie.maxBw s
  let s := maxCc ie.maxCc s
  let s := mimoLayers ie.maxMimo s
  let s := schedulingOffset ie.minSchedulingOffset s
  let s := releaseAndLpwus ie.releasePreference ie.lpwusOffset s
  let s := if ie.obtainCommonLocation then set .obtainCommonLocation true s else s
  let s := switched .btNameList ie.btNameList s
  let s := switched .wlanNameList ie.wlanNameList s
  let s := switched .sensorNameList ie.sensorNameList s
  let s := presenceSets ie.slAssistance ie.flightPath ie.n3cRelayInfo s
  let s := referenceTimeAndSuccessHo ie.referenceTime ie.successHoSetup s
  let s := successPsCell ie.psCell s
  let s := ulGapAndGapPriority ie.ulGapFr2 ie.musimGapPriority s
  let s := assistedSmtcAndPropagation ie.assistedSsbMtcMg ie.propDelayDiff s
  let s := musimGapAndLeave ie.musimGapAssistance ie.musimLeave s
  let s := musimCapabilityAndScg ie.musimCapability ie.scgDeactivation s
  let s := linkRelaxation ie.rlmRelaxation ie.bfdRelaxation s
  let s := rrmRelaxationAndMultiRx ie.rrmRelaxation ie.multiRx s
  let s := ulTrafficAndBeamSweeping ie.ulTraffic ie.fastBeamSweeping s
  let s := gapCancellation ie.gapCancellation s
  let s := dataCollection ie.dataCollection ie.loggedDataCollection s
  let s := switched .onDemandSibRequest ie.onDemandSib s
  switched .applicabilityReport ie.applicability s

/-! ## Examples -/

-- A received configuration without the field ends the reference time preference.
#guard (apply {} { configured := [.referenceTimePreference] }).configured = []
#guard (apply { delayBudget := some true } {}).configured = [.delayBudget]

#guard (musimCapabilityAndScg (some false) none
  { configured := [.musimCapability], running := [.t348, .t346n] }).running = []
#guard Feature.gapOccasionCancelRatio ∈ (gapCancellation (some true) {}).configured
#guard newConfigurers { successConfig := some true, t304Threshold := true } =
  [.cellGroup, .targetPSCell]

end FiveGLean.TS38331.OtherConfigRest
