/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.CsiBeam

/-!
# TS 38.214 clause 5.2.1.4.3: L1-RSRP reporting and beam prediction

Resource limits of L1-RSRP reporting, the measurement window, the time instances of predicted
L1-RSRP reports and the prediction accuracy indication RS-PAI.
-/

namespace FiveGLean.TS38214.CsiPrediction

/-! ### Resources of L1-RSRP reporting -/

/-- Up to 16 CSI-RS resource sets of up to 64 resources, at most 128 different resources. -/
@[req "REQ-38214-5.2.1.4.3-003" "REQ-38214-5.2.1.4.3-004"]
def resourceSetsValid (sets : List (List Nat)) : Bool :=
  decide (sets.length ≤ 16) && sets.all (fun s => decide (s.length ≤ 64)) &&
    decide (sets.flatten.eraseDups.length ≤ 128)

/-- The occasions used for a report in slot `n`: with `timeRestrictionForChannelMeasurements`
only the most recent one no later than the CSI reference resource, otherwise all of them. -/
@[req "REQ-38214-5.2.1.4.3-009" "REQ-38214-5.2.1.4.3-011"]
def measurementOccasions (restricted : Bool) (referenceResource : Nat)
    (occasions : List Nat) : List Nat :=
  let past := occasions.filter fun o => decide (o ≤ referenceResource)
  if restricted then past.max?.toList else past

theorem measurementOccasions_restricted_length (r : Nat) (l : List Nat) :
    (measurementOccasions true r l).length ≤ 1 := by
  simp only [measurementOccasions, ite_true]
  cases (l.filter fun o => decide (o ≤ r)).max? <;> simp

/-- With `eventTypeUE-Initiated` the measurements include the reference signals of the TCI state
that triggered the report. -/
@[req "REQ-38214-5.2.1.4.3-010" "REQ-38214-5.2.1.4.3-012"]
def channelResources (eventInitiated : Bool) (configured triggeringTci : List Nat) : List Nat :=
  if eventInitiated then configured ++ triggeringTci else configured

/-! ### Predicted reports -/

/-- A predicted beam report measures the resources of the first resource setting and predicts
those of the second one (`resourcesForChannelPrediction`). -/
structure Prediction where
  measured : List Nat
  predicted : List Nat
  deriving Repr

/-- Reported P-CRIs or P-SSBRIs name resources of the prediction set, in order of their rank
when no P-L1-RSRP is reported. -/
def reportedValid (p : Prediction) (n : Nat) (reported : List Nat) : Bool :=
  decide (reported.length = n) && reported.all p.predicted.contains

/-- The slot of time instance `i = 0, 1, …` of a predicted report: the reference time plus `i + 1`
time gaps (`timeGap` to the earliest instance, then the same gap between consecutive ones). The
reference time is the latest, over the measured resources, of the latest occasion of each no
later than the CSI reference resource. -/
@[req "REQ-38214-5.2.1.4.3-018" "REQ-38214-5.2.1.4.3-019" "REQ-38214-5.2.1.4.3-020"]
def instanceSlot (occasionsPerResource : List (List Nat)) (referenceResource gap i : Nat) : Nat :=
  (occasionsPerResource.filterMap fun os =>
    (os.filter fun o => decide (o ≤ referenceResource)).max?).foldl max 0 + (i + 1) * gap

theorem instanceSlot_gap (l : List (List Nat)) (r gap i : Nat) :
    instanceSlot l r gap (i + 1) = instanceSlot l r gap i + gap := by
  simp only [instanceSlot, Nat.add_mul, Nat.one_mul]
  omega

/-- The predicted L1-RSRP of each resource of the prediction set, computed by the UE's predictor
from the L1-RSRP measured on the resources of the first setting. -/
@[req "REQ-38214-5.2.1.4.3-016" "REQ-38214-5.2.1.4.3-017"]
def predictedRsrps (predictor : List (Nat × Int) → Nat → Int) (measure : Nat → Int)
    (p : Prediction) : List (Nat × Int) :=
  p.predicted.map fun r => (r, predictor (p.measured.map fun m => (m, measure m)) r)

/-- The `n` predicted resources reported without P-L1-RSRP, strongest first: the order conveys the
ranking. -/
@[req "REQ-38214-5.2.1.4.3-021"]
def rankedReport (p : Prediction) (n : Nat) (predicted : Nat → Int) : List Nat :=
  (p.predicted.mergeSort fun a b => decide (predicted b ≤ predicted a)).take n

/-- A P-L1-RSRP report of the values per time instance (in 0.1 dBm; one list when
`nrofTimeInstance` is not configured or 1): the largest of all instances as a 7-bit index
(1 dB steps in [-140, -44] dBm), every other one as a 4-bit differential index (2 dB steps)
relative to it. -/
@[req "REQ-38214-5.2.1.4.3-023" "REQ-38214-5.2.1.4.3-024" "REQ-38214-5.2.1.4.3-027"]
def predictedRsrpReport (values : List (List Int)) : Option (Nat × List Nat) :=
  match values.flatten.max? with
  | none => none
  | some best =>
    some (Csi.rsrpIndex best, (values.flatten.erase best).map (Csi.rsrpDiffIndex best))

/-- The time instance indicator: its width `⌈log2 N⌉` and the index (0 for the earliest) of the
instance with the largest predicted value of all. -/
@[req "REQ-38214-5.2.1.4.3-028"]
def timeInstanceIndicator (values : List (List Int)) : Nat × Nat :=
  (Csi.timeInstanceBits values.length,
    values.findIdx fun v => v.contains (values.flatten.max?.getD 0))

/-- Quantisation of predicted L1-RSRP: a single value in one field of 7 bits (1 dB steps); with
several beams or time instances the largest one keeps 7 bits and the others are differential
(2 dB steps). The result is the number of 7-bit and differential fields. -/
def predictedFields (beams instances : Nat) : Nat × Nat :=
  if beams * instances = 0 then (0, 0) else (1, beams * instances - 1)

theorem predictedFields_total (b i : Nat) :
    (predictedFields b i).1 + (predictedFields b i).2 = b * i := by
  unfold predictedFields
  split <;> simp <;> omega

/-! ### RS-PAI: prediction accuracy -/

/-- The report of the prediction setting linked to a monitoring occasion: the one whose CSI
reference resource has the smallest slot offset, at most 64 slots, to the occasion. -/
@[req "REQ-38214-5.2.1.4.3-036"]
def linkedReport (occasionFirstSlot : Nat) (reportReferenceSlots : List Nat) : Option Nat :=
  (reportReferenceSlots.filter fun r =>
    decide (r ≤ occasionFirstSlot ∧ occasionFirstSlot ≤ r + 64)).max?

/-- An occasion counts as accurate when it has a linked report and one of the best measured
resources is mapped, by `mappingToResourcesForChannelPrediction`, to one of the predicted
resources of that report (of the indicated time instance, if several). -/
@[req "REQ-38214-5.2.1.4.3-035" "REQ-38214-5.2.1.4.3-038"]
def accurate (mapping : Nat → Nat) (bestMeasured : List Nat) (linked : Option (List Nat)) :
    Bool :=
  match linked with
  | some predicted => bestMeasured.any fun b => predicted.contains (mapping b)
  | none => false

/-- RS-PAI counts the accurate occasions among the `M` latest ones. -/
def rsPai (mapping : Nat → Nat) (occasions : List (List Nat × Option (List Nat))) : Nat :=
  occasions.countP fun o => accurate mapping o.1 o.2

theorem rsPai_le (f : Nat → Nat) (l : List (List Nat × Option (List Nat))) :
    rsPai f l ≤ l.length :=
  List.countP_le_length

/-- With `⌈log2 (M + 1)⌉` bits every count up to `M` can be sent. -/
def paiBits (m : Nat) : Nat := if m = 0 then 0 else Nat.log2 m + 1

theorem rsPai_fits (f : Nat → Nat) (l : List (List Nat × Option (List Nat))) :
    rsPai f l < 2 ^ paiBits l.length := by
  have h := rsPai_le f l
  unfold paiBits
  split
  · rename_i e
    have : rsPai f l = 0 := by omega
    simp [this]
  · exact Nat.lt_of_le_of_lt h Nat.lt_log2_self

/-- The RS-PAI field of `⌈log2 (M + 1)⌉` bits: the number of accurate prediction instances. -/
@[req "REQ-38214-5.2.1.4.3-039" "REQ-38214-5.2.1.4.3-040"]
def rsPaiField (nrofTransmissionOccasion : Nat) (mapping : Nat → Nat)
    (occasions : List (List Nat × Option (List Nat))) : Nat × Nat :=
  (paiBits nrofTransmissionOccasion, rsPai mapping occasions)

/-- What RS-PAI looks at for a report with CSI reference resource `referenceResource`: the `M`
latest transmission occasions and the reports of the first setting, both no later than it. -/
@[req "REQ-38214-5.2.1.4.3-031"]
def monitored (occasions reports : List Nat) (referenceResource m : Nat) : List Nat × List Nat :=
  (((occasions.filter fun o => decide (o ≤ referenceResource)).mergeSort
      fun a b => decide (b ≤ a)).take m,
    reports.filter fun r => decide (r ≤ referenceResource))

/-! ### Tests -/

example : measurementOccasions true 10 [2, 6, 12] = [6] := by decide
example : instanceSlot [[4, 12], [9], [7]] 10 5 1 = 19 := by decide
example : linkedReport 100 [20, 40, 90, 101] = some 90 := by decide
example : rsPai id [([1], some [1, 2]), ([3], some [1, 2]), ([1], none)] = 1 := by decide
example : paiBits 8 = 4 := by decide

end FiveGLean.TS38214.CsiPrediction
