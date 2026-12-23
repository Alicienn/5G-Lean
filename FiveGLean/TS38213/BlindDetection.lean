/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 10: PDCCH blind detection capability

The number of cells `N_cells^cap` a UE uses for its monitoring limits, and how it is split
between the MCG and the SCG in NR-DC, for each release of `monitoringCapabilityConfig`.
-/

namespace FiveGLean.TS38213.BlindDetection

/-! ### Number of cells -/

/-- The configured number of cells unless the UE reports a capability. -/
def nCap (reported : Option Nat) (configured : Nat) : Nat := reported.getD configured

/-- The reported combination: the only one, or the one selected by
`pdcch-BlindDetectionCA-CombIndicator`. -/
def chosen {α : Type} (combinations : List α) (indicator : Nat) : Option α :=
  if combinations.length = 1 then combinations.head? else combinations[indicator]?

theorem chosen_single {α : Type} (a : α) (i : Nat) : chosen [a] i = some a := rfl

/-- Rel-15 cells with Rel-16 cells configured: `N_cells,r15^cap-r16` -/
@[req "REQ-38213-10-118" "REQ-38213-10-119"]
def r15OfR16 (reported : Option Nat) (configured : Nat) : Nat := nCap reported configured

/-- The combination value of `N_cells,r15^cap-r16` -/
@[req "REQ-38213-10-120" "REQ-38213-10-121"]
def r15OfR16Combination (combinations : List Nat) (indicator : Nat) : Option Nat :=
  chosen combinations indicator

/-- Rel-16 cells with Rel-15 cells configured: `N_cells,r16^cap-r16` -/
@[req "REQ-38213-10-122" "REQ-38213-10-123" "REQ-38213-10-124"]
def r16OfR15 (reported : Option Nat) (configured : Nat) : Nat := nCap reported configured

/-- The combination value of `N_cells,r16^cap-r16` -/
@[req "REQ-38213-10-125" "REQ-38213-10-126"]
def r16OfR15Combination (combinations : List Nat) (indicator : Nat) : Option Nat :=
  chosen combinations indicator

/-- Rel-15 cells with Rel-17 cells: the default counts `R` for two-pool cells -/
@[req "REQ-38213-10-129" "REQ-38213-10-130"]
def r15OfR17 (reported : Option Nat) (configured : Nat) : Nat := nCap reported configured

/-- The combination value of `N_cells,r15/r17^cap-r17` -/
@[req "REQ-38213-10-131" "REQ-38213-10-132"]
def r15OfR17Combination (combinations : List Nat) (indicator : Nat) : Option Nat :=
  chosen combinations indicator

/-- Rel-17 cells with Rel-15 cells: `N_cells,r17/r15^cap-r17` -/
@[req "REQ-38213-10-133" "REQ-38213-10-134" "REQ-38213-10-135"]
def r17OfR15 (reported : Option Nat) (configured : Nat) : Nat := nCap reported configured

/-- The combination value of `N_cells,r17/r15^cap-r17` -/
@[req "REQ-38213-10-136" "REQ-38213-10-137"]
def r17OfR15Combination (combinations : List Nat) (indicator : Nat) : Option Nat :=
  chosen combinations indicator

/-- Rel-16 cells with Rel-17 cells: `N_cells,r16/r17^cap-r17` -/
@[req "REQ-38213-10-140" "REQ-38213-10-141"]
def r16OfR17 (reported : Option Nat) (configured : Nat) : Nat := nCap reported configured

/-- The combination value of `N_cells,r16/r17^cap-r17` -/
@[req "REQ-38213-10-142" "REQ-38213-10-143"]
def r16OfR17Combination (combinations : List Nat) (indicator : Nat) : Option Nat :=
  chosen combinations indicator

/-- Rel-17 cells with Rel-16 cells: `N_cells,r17/r16^cap-r17` -/
@[req "REQ-38213-10-144" "REQ-38213-10-145" "REQ-38213-10-146"]
def r17OfR16 (reported : Option Nat) (configured : Nat) : Nat := nCap reported configured

/-- The combination value of `N_cells,r17/r16^cap-r17` -/
@[req "REQ-38213-10-147" "REQ-38213-10-148"]
def r17OfR16Combination (combinations : List Nat) (indicator : Nat) : Option Nat :=
  chosen combinations indicator

/-- Rel-15 cells with both Rel-16 and Rel-17 cells -/
@[req "REQ-38213-10-151" "REQ-38213-10-152"]
def r15OfMixed (reported : Option Nat) (configured : Nat) : Nat := nCap reported configured

/-- The combination value of Rel-15 cells with three releases -/
@[req "REQ-38213-10-153" "REQ-38213-10-154"]
def r15OfMixedCombination (combinations : List Nat) (indicator : Nat) : Option Nat :=
  chosen combinations indicator

/-- Rel-16 cells with both Rel-15 and Rel-17 cells -/
@[req "REQ-38213-10-155" "REQ-38213-10-156"]
def r16OfMixed (reported : Option Nat) (configured : Nat) : Nat := nCap reported configured

/-- The combination value of Rel-16 cells with three releases -/
@[req "REQ-38213-10-157" "REQ-38213-10-158"]
def r16OfMixedCombination (combinations : List Nat) (indicator : Nat) : Option Nat :=
  chosen combinations indicator

/-- Rel-17 cells with both Rel-15 and Rel-16 cells -/
@[req "REQ-38213-10-159" "REQ-38213-10-160" "REQ-38213-10-161"]
def r17OfMixed (reported : Option Nat) (configured : Nat) : Nat := nCap reported configured

/-- The combination value of Rel-17 cells with three releases -/
@[req "REQ-38213-10-162" "REQ-38213-10-163"]
def r17OfMixedCombination (combinations : List Nat) (indicator : Nat) : Option Nat :=
  chosen combinations indicator

/-- `N_cells^cap-r17`: two-pool cells count `R` unless the UE reports `pdcch-MonitoringCA-r17` -/
@[req "REQ-38213-10-100" "REQ-38213-10-101"]
def capR17 (reported : Option Nat) (n0 n1 r : Nat) : Nat := reported.getD (n0 + r * n1)

/-- In NR-DC each cell group takes the value of `pdcch-BlindDetection4` for it -/
@[req "REQ-38213-10-104" "REQ-38213-10-105"]
def capR17Dc (mcg scg : Nat) (secondaryGroup : Bool) : Nat := if secondaryGroup then scg else mcg

/-- In NR-DC with two releases each group takes `pdcch-BlindDetection3` and `pdcch-BlindDetection2` -/
@[req "REQ-38213-10-165" "REQ-38213-10-166" "REQ-38213-10-167" "REQ-38213-10-168"]
def capMixedDc (r15 r16 : Nat × Nat) (secondaryGroup : Bool) : Nat × Nat :=
  if secondaryGroup then (r15.2, r16.2) else (r15.1, r16.1)

/-- In NR-DC each group takes `pdcch-BlindDetection2` -/
@[req "REQ-38213-10-085" "REQ-38213-10-086"]
def capR16Dc (mcg scg : Nat) (secondaryGroup : Bool) : Nat := if secondaryGroup then scg else mcg

/-! ### NR-DC: the configured split -/

/-- The MCG and SCG values sum to at most the capability, or to the number of downlink cells
when it is not reported. -/
def splitOk (mcg scg : Nat) (reported : Option Nat) (cells : Nat) : Bool :=
  mcg + scg ≤ reported.getD cells

theorem splitOk_each (mcg scg cells : Nat) (r : Option Nat) (h : splitOk mcg scg r cells = true) :
    mcg ≤ r.getD cells ∧ scg ≤ r.getD cells := by
  simp only [splitOk, decide_eq_true_eq] at h
  omega

/-- `pdcch-BlindDetection` for MCG and SCG -/
@[req "REQ-38213-10-070"]
def splitR15 (mcg scg : Nat) (reported : Option Nat) (cells : Nat) : Bool :=
  splitOk mcg scg reported cells

/-- `pdcch-BlindDetection4` against `pdcch-MonitoringCA-r17` -/
@[req "REQ-38213-10-106" "REQ-38213-10-107" "REQ-38213-10-108"]
def splitR17 (mcg scg : Nat) (reported : Option Nat) (cells : Nat) : Bool :=
  splitOk mcg scg reported cells

/-- Rel-15 part of the Rel-15/16 split: `pdcch-BlindDetection3` -/
@[req "REQ-38213-10-182" "REQ-38213-10-183" "REQ-38213-10-184"]
def splitMixed1617 (mcg scg : Nat) (reported : Option Nat) (cells : Nat) : Bool :=
  splitOk mcg scg reported cells

/-- Rel-16 part of the Rel-15/16 split: `pdcch-BlindDetection2` -/
@[req "REQ-38213-10-186" "REQ-38213-10-187"]
def splitMixed1617b (mcg scg : Nat) (reported : Option Nat) (cells : Nat) : Bool :=
  splitOk mcg scg reported cells

/-- Rel-15 part with `pdcch-BlindDetectionMixedList1` -/
@[req "REQ-38213-10-201" "REQ-38213-10-202" "REQ-38213-10-203"]
def splitMixedL1 (mcg scg : Nat) (reported : Option Nat) (cells : Nat) : Bool :=
  splitOk mcg scg reported cells

/-- Rel-17 part with `pdcch-BlindDetectionMixedList1` -/
@[req "REQ-38213-10-205" "REQ-38213-10-206"]
def splitMixedL1b (mcg scg : Nat) (reported : Option Nat) (cells : Nat) : Bool :=
  splitOk mcg scg reported cells

/-- Rel-16 part with `pdcch-BlindDetectionMixedList2` -/
@[req "REQ-38213-10-220" "REQ-38213-10-221" "REQ-38213-10-222"]
def splitMixedL2 (mcg scg : Nat) (reported : Option Nat) (cells : Nat) : Bool :=
  splitOk mcg scg reported cells

/-- Rel-17 part with `pdcch-BlindDetectionMixedList2` -/
@[req "REQ-38213-10-224" "REQ-38213-10-225"]
def splitMixedL2b (mcg scg : Nat) (reported : Option Nat) (cells : Nat) : Bool :=
  splitOk mcg scg reported cells

/-- Rel-15 part with `pdcch-BlindDetectionMixedList3` -/
@[req "REQ-38213-10-239" "REQ-38213-10-240" "REQ-38213-10-241"]
def splitMixedL3 (mcg scg : Nat) (reported : Option Nat) (cells : Nat) : Bool :=
  splitOk mcg scg reported cells

/-- Rel-16 part with `pdcch-BlindDetectionMixedList3` -/
@[req "REQ-38213-10-243" "REQ-38213-10-244"]
def splitMixedL3b (mcg scg : Nat) (reported : Option Nat) (cells : Nat) : Bool :=
  splitOk mcg scg reported cells

/-- Rel-17 part with `pdcch-BlindDetectionMixedList3` -/
@[req "REQ-38213-10-246" "REQ-38213-10-247"]
def splitMixedL3c (mcg scg : Nat) (reported : Option Nat) (cells : Nat) : Bool :=
  splitOk mcg scg reported cells

/-! ### NR-DC: the maximum values the UE reports -/

/-- The UE's maximum for each group is in `[0, upper]` and the two together reach `target`: the
reported capability, or the maximum number of cells. -/
def ueMaxOk (upper mcg scg target : Nat) : Bool :=
  mcg ≤ upper && scg ≤ upper && target ≤ mcg + scg

theorem ueMaxOk_target (u m s t : Nat) (h : ueMaxOk u m s t = true) : t ≤ 2 * u := by
  simp only [ueMaxOk, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Rel-15 maxima, with and without `pdcch-BlindDetectionCA` -/
@[req "REQ-38213-10-073" "REQ-38213-10-074" "REQ-38213-10-077"]
def ueMaxR15 (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Rel-16 maxima (`pdcch-BlindDetectionMCG-UE-r16`) -/
@[req "REQ-38213-10-092" "REQ-38213-10-094" "REQ-38213-10-095" "REQ-38213-10-097"]
def ueMaxR16 (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Rel-17 maxima (`pdcch-BlindDetectionMCG-UE-r17`) -/
@[req "REQ-38213-10-110" "REQ-38213-10-112" "REQ-38213-10-113" "REQ-38213-10-115"]
def ueMaxR17 (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Rel-15 maxima with Rel-15/16 cells -/
@[req "REQ-38213-10-189" "REQ-38213-10-192"]
def ueMaxMixed1617a (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Rel-16 maxima (`UE2`) with a reported capability -/
@[req "REQ-38213-10-195" "REQ-38213-10-196" "REQ-38213-10-197" "REQ-38213-10-198"]
def ueMaxMixed1617b (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Rel-16 maxima (`UE2`) from the maximum number of cells -/
@[req "REQ-38213-10-199" "REQ-38213-10-200"]
def ueMaxMixed1617c (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Mixed list 1, Rel-15 maxima (`UE1`) -/
@[req "REQ-38213-10-208" "REQ-38213-10-209" "REQ-38213-10-210" "REQ-38213-10-211"]
def ueMaxL1a (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Mixed list 1, Rel-15 maxima from the maximum number of cells -/
@[req "REQ-38213-10-212" "REQ-38213-10-213"]
def ueMaxL1b (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Mixed list 1, Rel-17 maxima (`UE2`) -/
@[req "REQ-38213-10-214" "REQ-38213-10-215" "REQ-38213-10-216" "REQ-38213-10-217"]
def ueMaxL1c (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Mixed list 1, Rel-17 maxima from the maximum number of cells -/
@[req "REQ-38213-10-218" "REQ-38213-10-219"]
def ueMaxL1d (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Mixed list 2, Rel-16 maxima (`UE1`) -/
@[req "REQ-38213-10-227" "REQ-38213-10-228" "REQ-38213-10-229" "REQ-38213-10-230"]
def ueMaxL2a (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Mixed list 2, Rel-16 maxima from the maximum number of cells -/
@[req "REQ-38213-10-231" "REQ-38213-10-232"]
def ueMaxL2b (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Mixed list 2, Rel-17 maxima (`UE2`) -/
@[req "REQ-38213-10-233" "REQ-38213-10-234" "REQ-38213-10-235" "REQ-38213-10-236"]
def ueMaxL2c (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Mixed list 2, Rel-17 maxima from the maximum number of cells -/
@[req "REQ-38213-10-237" "REQ-38213-10-238"]
def ueMaxL2d (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Mixed list 3, Rel-15 maxima (`UE1`) -/
@[req "REQ-38213-10-249" "REQ-38213-10-250" "REQ-38213-10-251" "REQ-38213-10-252"]
def ueMaxL3a (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Mixed list 3, Rel-15 maxima from the maximum number of cells -/
@[req "REQ-38213-10-253" "REQ-38213-10-254"]
def ueMaxL3b (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Mixed list 3, Rel-16 maxima (`UE2`) -/
@[req "REQ-38213-10-255" "REQ-38213-10-256" "REQ-38213-10-257" "REQ-38213-10-258"]
def ueMaxL3c (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Mixed list 3, Rel-16 maxima from the maximum number of cells -/
@[req "REQ-38213-10-259" "REQ-38213-10-260"]
def ueMaxL3d (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Mixed list 3, Rel-17 maxima (`UE3`) -/
@[req "REQ-38213-10-261" "REQ-38213-10-262" "REQ-38213-10-263" "REQ-38213-10-264"]
def ueMaxL3e (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-- Mixed list 3, Rel-17 maxima from the maximum number of cells -/
@[req "REQ-38213-10-265" "REQ-38213-10-266"]
def ueMaxL3f (upper mcg scg target : Nat) : Bool := ueMaxOk upper mcg scg target

/-! ### Limits over more cells than the capability -/

/-- With carrier aggregation over more cells than `limit`, per slot (span or slot group) the
UE is not expected to monitor beyond the maximum derived from `N_cells^cap`. -/
def overCapOk (monitored maxFromCap : Nat) : Bool := monitored ≤ maxFromCap

/-- Rel-15: per slot -/
@[req "REQ-38213-10-069"]
def overCapR15 (monitored maxFromCap : Nat) : Bool := overCapOk monitored maxFromCap

/-- Rel-16: per span -/
@[req "REQ-38213-10-087"]
def overCapR16 (monitored maxFromCap : Nat) : Bool := overCapOk monitored maxFromCap

/-- Rel-17: per group of slots -/
@[req "REQ-38213-10-102"]
def overCapR17 (monitored maxFromCap : Nat) : Bool := overCapOk monitored maxFromCap

/-- Rel-15 and Rel-16 cells: per slot and per span -/
@[req "REQ-38213-10-169" "REQ-38213-10-170" "REQ-38213-10-171"]
def overCapR15R16 (monitored maxFromCap : Nat) : Bool := overCapOk monitored maxFromCap

/-- Rel-15 and Rel-17 cells: per slot and per slot group -/
@[req "REQ-38213-10-172" "REQ-38213-10-173" "REQ-38213-10-174"]
def overCapR15R17 (monitored maxFromCap : Nat) : Bool := overCapOk monitored maxFromCap

/-- Rel-16 and Rel-17 cells: per span and per slot group -/
@[req "REQ-38213-10-175" "REQ-38213-10-176" "REQ-38213-10-177"]
def overCapR16R17 (monitored maxFromCap : Nat) : Bool := overCapOk monitored maxFromCap

/-- Rel-15, Rel-16 and Rel-17 cells -/
@[req "REQ-38213-10-178" "REQ-38213-10-179" "REQ-38213-10-180" "REQ-38213-10-181"]
def overCapAll (monitored maxFromCap : Nat) : Bool := overCapOk monitored maxFromCap

end FiveGLean.TS38213.BlindDetection
