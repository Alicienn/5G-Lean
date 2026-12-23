/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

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
@[req "REQ-38214-5.2.1.4.3-015" "REQ-38214-5.2.1.4.3-016" "REQ-38214-5.2.1.4.3-017"
  "REQ-38214-5.2.1.4.3-021"]
def reportedValid (p : Prediction) (n : Nat) (reported : List Nat) : Bool :=
  decide (reported.length = n) && reported.all p.predicted.contains

/-- The reference time of instance `i ≥ 1`: the latest measured occasion plus `i` time gaps, the
same gap between consecutive instances. -/
@[req "REQ-38214-5.2.1.4.3-018" "REQ-38214-5.2.1.4.3-019" "REQ-38214-5.2.1.4.3-020"]
def instanceSlot (latestOccasions : List Nat) (gap i : Nat) : Nat :=
  latestOccasions.foldl max 0 + i * gap

theorem instanceSlot_gap (l : List Nat) (gap i : Nat) :
    instanceSlot l gap (i + 1) = instanceSlot l gap i + gap := by
  simp only [instanceSlot, Nat.add_mul, Nat.one_mul]
  omega

/-- Quantisation of predicted L1-RSRP: a single value in one field of 7 bits (1 dB steps); with
several beams or time instances the largest one keeps 7 bits and the others are differential
(2 dB steps). The result is the number of 7-bit and differential fields. -/
@[req "REQ-38214-5.2.1.4.3-023" "REQ-38214-5.2.1.4.3-024" "REQ-38214-5.2.1.4.3-026"
  "REQ-38214-5.2.1.4.3-027"]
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
beams is among the reported predicted beams. -/
@[req "REQ-38214-5.2.1.4.3-034" "REQ-38214-5.2.1.4.3-035" "REQ-38214-5.2.1.4.3-038"
  "REQ-38214-5.2.1.4.3-039"]
def accurate (bestMeasured : List Nat) (linked : Option (List Nat)) : Bool :=
  match linked with
  | some predicted => bestMeasured.any predicted.contains
  | none => false

/-- RS-PAI counts the accurate occasions among the `M` latest ones. -/
@[req "REQ-38214-5.2.1.4.3-031" "REQ-38214-5.2.1.4.3-040"]
def rsPai (occasions : List (List Nat × Option (List Nat))) : Nat :=
  occasions.countP fun o => accurate o.1 o.2

theorem rsPai_le (l : List (List Nat × Option (List Nat))) : rsPai l ≤ l.length :=
  List.countP_le_length

/-- With `⌈log2 (M + 1)⌉` bits every count up to `M` can be sent. -/
def paiBits (m : Nat) : Nat := if m = 0 then 0 else Nat.log2 m + 1

theorem rsPai_fits (l : List (List Nat × Option (List Nat))) :
    rsPai l < 2 ^ paiBits l.length := by
  have h := rsPai_le l
  unfold paiBits
  split
  · rename_i e
    have : rsPai l = 0 := by omega
    simp [this]
  · exact Nat.lt_of_le_of_lt h Nat.lt_log2_self

/-! ### Tests -/

example : measurementOccasions true 10 [2, 6, 12] = [6] := by decide
example : instanceSlot [4, 9, 7] 5 2 = 19 := by decide
example : linkedReport 100 [20, 40, 90, 101] = some 90 := by decide
example : rsPai [([1], some [1, 2]), ([3], some [1, 2]), ([1], none)] = 1 := by decide
example : paiBits 8 = 4 := by decide

end FiveGLean.TS38214.CsiPrediction
