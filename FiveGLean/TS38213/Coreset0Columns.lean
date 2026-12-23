/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Type0Pdcch

/-!
# TS 38.213 clause 13: the columns of the CORESET 0 tables

Each table has the columns Index, multiplexing pattern, number of RBs, number of symbols and
offset. The theorems check the values of every column over all rows.
-/

namespace FiveGLean.TS38213.Coreset0Columns

open FiveGLean.TS38213.Type0Pdcch

/-- The defined rows of a table. -/
def rows (t : Coreset0Table) : List Coreset0Row := (List.range 16).filterMap (coreset0Row t)

/-- Column of the multiplexing pattern: 1, 2 or 3. -/
def patternColumn (t : Coreset0Table) : Bool := (rows t).all fun r => 1 ≤ r.pattern && r.pattern ≤ 3

/-- Columns of the number of RBs and symbols: a multiple of 12 RBs and 1 to 3 symbols. -/
def sizeColumns (t : Coreset0Table) : Bool :=
  (rows t).all fun r => r.nRb % 12 == 0 && 1 ≤ r.nSymb && r.nSymb ≤ 3

/-- Column of the offset: the offset for `k_SSB > 0` is that for 0 or one less. -/
def offsetColumn (t : Coreset0Table) : Bool :=
  (rows t).all fun r => r.offsetKpos == r.offsetK0 || r.offsetKpos == r.offsetK0 - 1

@[req "REQ-38213-13-034" "REQ-38213-13-035"]
theorem t0_pattern : patternColumn .t0 = true := by decide

@[req "REQ-38213-13-036" "REQ-38213-13-037"]
theorem t0_size : sizeColumns .t0 = true := by decide

@[req "REQ-38213-13-038"]
theorem t0_offset : offsetColumn .t0 = true := by decide

@[req "REQ-38213-13-044" "REQ-38213-13-045"]
theorem t1_pattern : patternColumn .t1 = true := by decide

@[req "REQ-38213-13-046" "REQ-38213-13-047"]
theorem t1_size : sizeColumns .t1 = true := by decide

@[req "REQ-38213-13-048"]
theorem t1_offset : offsetColumn .t1 = true := by decide

@[req "REQ-38213-13-051" "REQ-38213-13-052"]
theorem t1A_pattern : patternColumn .t1A = true := by decide

@[req "REQ-38213-13-053" "REQ-38213-13-054"]
theorem t1A_size : sizeColumns .t1A = true := by decide

@[req "REQ-38213-13-055"]
theorem t1A_offset : offsetColumn .t1A = true := by decide

@[req "REQ-38213-13-065" "REQ-38213-13-066"]
theorem t2_pattern : patternColumn .t2 = true := by decide

@[req "REQ-38213-13-067" "REQ-38213-13-068"]
theorem t2_size : sizeColumns .t2 = true := by decide

@[req "REQ-38213-13-069"]
theorem t2_offset : offsetColumn .t2 = true := by decide

@[req "REQ-38213-13-073" "REQ-38213-13-074"]
theorem t3_pattern : patternColumn .t3 = true := by decide

@[req "REQ-38213-13-075" "REQ-38213-13-076"]
theorem t3_size : sizeColumns .t3 = true := by decide

@[req "REQ-38213-13-077"]
theorem t3_offset : offsetColumn .t3 = true := by decide

@[req "REQ-38213-13-104" "REQ-38213-13-105"]
theorem t4A_pattern : patternColumn .t4A = true := by decide

@[req "REQ-38213-13-106" "REQ-38213-13-107"]
theorem t4A_size : sizeColumns .t4A = true := by decide

@[req "REQ-38213-13-108"]
theorem t4A_offset : offsetColumn .t4A = true := by decide

@[req "REQ-38213-13-118" "REQ-38213-13-119"]
theorem t5_pattern : patternColumn .t5 = true := by decide

@[req "REQ-38213-13-120" "REQ-38213-13-121"]
theorem t5_size : sizeColumns .t5 = true := by decide

@[req "REQ-38213-13-122"]
theorem t5_offset : offsetColumn .t5 = true := by decide

@[req "REQ-38213-13-131" "REQ-38213-13-132"]
theorem t6_pattern : patternColumn .t6 = true := by decide

@[req "REQ-38213-13-133" "REQ-38213-13-134"]
theorem t6_size : sizeColumns .t6 = true := by decide

@[req "REQ-38213-13-135"]
theorem t6_offset : offsetColumn .t6 = true := by decide

@[req "REQ-38213-13-143" "REQ-38213-13-144"]
theorem t7_pattern : patternColumn .t7 = true := by decide

@[req "REQ-38213-13-145" "REQ-38213-13-146"]
theorem t7_size : sizeColumns .t7 = true := by decide

@[req "REQ-38213-13-147"]
theorem t7_offset : offsetColumn .t7 = true := by decide

@[req "REQ-38213-13-157" "REQ-38213-13-158"]
theorem t8_pattern : patternColumn .t8 = true := by decide

@[req "REQ-38213-13-159" "REQ-38213-13-160"]
theorem t8_size : sizeColumns .t8 = true := by decide

@[req "REQ-38213-13-161"]
theorem t8_offset : offsetColumn .t8 = true := by decide

@[req "REQ-38213-13-175" "REQ-38213-13-176"]
theorem t9_pattern : patternColumn .t9 = true := by decide

@[req "REQ-38213-13-177" "REQ-38213-13-178"]
theorem t9_size : sizeColumns .t9 = true := by decide

@[req "REQ-38213-13-179"]
theorem t9_offset : offsetColumn .t9 = true := by decide

@[req "REQ-38213-13-193" "REQ-38213-13-194"]
theorem t10_pattern : patternColumn .t10 = true := by decide

@[req "REQ-38213-13-195" "REQ-38213-13-196"]
theorem t10_size : sizeColumns .t10 = true := by decide

@[req "REQ-38213-13-197"]
theorem t10_offset : offsetColumn .t10 = true := by decide

@[req "REQ-38213-13-211" "REQ-38213-13-212"]
theorem t10A_pattern : patternColumn .t10A = true := by decide

@[req "REQ-38213-13-213" "REQ-38213-13-214"]
theorem t10A_size : sizeColumns .t10A = true := by decide

@[req "REQ-38213-13-215"]
theorem t10A_offset : offsetColumn .t10A = true := by decide

@[req "REQ-38213-13-086"]
theorem t4_columns : patternColumn .t4 = true ∧ sizeColumns .t4 = true ∧ offsetColumn .t4 = true := by
  decide

/-- `k_SSB` of Tables 13-7, 13-8 and 13-10 is that of TS 38.211; it selects the offset. -/
@[req "REQ-38213-13-007"]
def offsetFor (r : Coreset0Row) (kSsb : Nat) : Int := r.offset (decide (0 < kSsb))

end FiveGLean.TS38213.Coreset0Columns
