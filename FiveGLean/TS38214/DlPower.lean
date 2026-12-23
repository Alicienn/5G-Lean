/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 4.1: downlink power allocation

EPRE assumptions of the UE for measurements and demodulation: PDSCH to DM-RS (Table 4.1-1) and
PT-RS to PDSCH (Tables 4.1-2 and 4.1-2A). Ratios are in hundredths of a dB.
-/

namespace FiveGLean.TS38214.DlPower

/-! ### Measurement assumptions -/

/-- For SS measurements the SSS EPRE is the same over SS/PBCH blocks and equal to the PBCH DM-RS
EPRE (0 dB). -/
@[req "REQ-38214-4.1-002" "REQ-38214-4.1-003" "REQ-38214-4.1-004"]
def ssEpreAssumed (sssPerBlock pbchDmrs : List Int) : Bool :=
  (sssPerBlock ++ pbchDmrs).all fun a => (sssPerBlock ++ pbchDmrs).all (a == ·)

theorem ssEpreAssumed_eq (s p : List Int) (h : ssEpreAssumed s p = true) (a b : Int)
    (ha : a ∈ s) (hb : b ∈ p) : a = b := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_append_left _ ha)) b
    (List.mem_append_right _ hb)
  simpa using this

/-- SS and CSI-RS EPRE follow from `ss-PBCH-BlockPower` (the on demand value for on demand
blocks) and `powerControlOffsetSS`. -/
@[req "REQ-38214-4.1-006" "REQ-38214-4.1-008"]
def csiRsEpre (blockPower onDemandPower : Int) (onDemand : Bool) (powerOffsetSs : Int) : Int :=
  (if onDemand then onDemandPower else blockPower) + powerOffsetSs

/-! ### PDSCH and DM-RS -/

/-- Table 4.1-1: PDSCH EPRE to DM-RS EPRE by the number of DM-RS CDM groups without data;
`type2` is DM-RS configuration type 2 (or enhanced type 2). -/
@[req "REQ-38214-4.1-010"]
def pdschDmrsRatio (type2 : Bool) (cdmGroups : Nat) : Option Int :=
  match cdmGroups with
  | 1 => some 0
  | 2 => some (-300)
  | 3 => if type2 then some (-477) else none
  | _ => none

/-- With more groups without data, the DM-RS is boosted more. -/
theorem pdschDmrsRatio_antitone (t : Bool) (g : Nat) (a b : Int)
    (h1 : pdschDmrsRatio t g = some a) (h2 : pdschDmrsRatio t (g + 1) = some b) : b < a := by
  unfold pdschDmrsRatio at h1 h2
  match g with
  | 0 => cases h1
  | 1 => cases h1; cases h2; decide
  | 2 =>
    cases h1
    cases t with
    | false => cases h2
    | true => cases h2; decide
  | 3 => cases h2
  | n + 4 => cases h1

/-! ### PT-RS and PDSCH -/

/-- The values of `epre-Ratio` state 0 for 1 to 8 PDSCH layers of the PT-RS port's DM-RS. -/
def ptrsState0 : List Int := [0, 300, 477, 600, 700, 778, 845, 900]

/-- Tables 4.1-2 and 4.1-2A: PT-RS EPRE to PDSCH EPRE per layer. States 2 and 3 are reserved;
more than 6 layers need `dmrs-TypeEnh`. An unconfigured `epre-Ratio` is state 0. -/
@[req "REQ-38214-4.1-018" "REQ-38214-4.1-019"]
def ptrsRatio (epreRatio : Option Nat) (typeEnh : Bool) (layers : Nat) : Option Int :=
  if layers = 0 ∨ (if typeEnh then 8 else 6) < layers then none
  else
    match epreRatio.getD 0 with
    | 0 => ptrsState0[layers - 1]?
    | 1 => some 0
    | _ => none

theorem ptrsRatio_default (t : Bool) (l : Nat) : ptrsRatio none t l = ptrsRatio (some 0) t l := rfl

/-- One layer needs no PT-RS boost in either defined state. -/
theorem ptrsRatio_one_layer (t : Bool) :
    ptrsRatio (some 0) t 1 = some 0 ∧ ptrsRatio (some 1) t 1 = some 0 := by
  cases t <;> decide

/-- For link recovery the PDCCH EPRE to NZP CSI-RS EPRE is 0 dB. -/
@[req "REQ-38214-4.1-030"]
def linkRecoveryPdcchEpre (csiRs : Int) : Int := csiRs

/-! ### Tests -/

example : pdschDmrsRatio false 2 = some (-300) := by decide
example : pdschDmrsRatio false 3 = none := by decide
example : ptrsRatio none false 4 = some 600 := by decide
example : ptrsRatio none false 7 = none := by decide
example : ptrsRatio (some 0) true 8 = some 900 := by decide

end FiveGLean.TS38214.DlPower
