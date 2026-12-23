/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.FallbackDci
import FiveGLean.TS38212.PrecodingTables
import FiveGLean.TS38212.UlAntennaPorts

/-!
# TS 38.212 clause 7.3.1.1.2: field widths of DCI format 0_1 against its tables

The field descriptions of format 0_1 give the number of bits of the precoding information and
antenna port fields; the tables give the values. This file proves that the two agree: for every
precoding table the widths of its columns are exactly the stated ones, and every uplink antenna
port table needs the stated width. The two disagreements are stated as theorems:
Table 7.3.1.1.2-5L has a column with 1025 values where 10 bits are stated (F38212-3), and
Table 7.3.1.1.2-18A has 18 values where 4 bits are stated (F38212-1).
-/

namespace FiveGLean.TS38212.Dci01

open FiveGLean.TS38212.Fallback (clog)

/-! ## Precoding information and number of layers -/

/-- Number of values of column `c`: one more than the largest value of a row or reserved range. -/
def columnSize (t : PmiTable) (c : Nat) : Nat :=
  (((t.blocks c).getD []).flatMap fun b =>
    (b.runs.map fun r => r.hi + 1) ++ (b.reserved.map fun r => r.2 + 1)).foldl max 0

/-- The field widths that the columns of a table need. -/
def columnWidths (t : PmiTable) : List Nat :=
  (List.range t.columns).map fun c => clog (columnSize t c)

/-- The columns need exactly the stated widths. -/
def hasWidths (t : PmiTable) (stated : List Nat) : Bool :=
  (columnWidths t).all stated.contains && stated.all (columnWidths t).contains

/-- Table 7.3.1.1.2-2: 4, 5, 6 bits. -/
@[req "REQ-38212-7.3.1.1.2-127" "REQ-38212-7.3.1.1.2-177"]
theorem widths_2 : hasWidths pmi2 [4, 5, 6] = true := by decide +kernel

/-- Table 7.3.1.1.2-2A: 4, 5 bits. -/
@[req "REQ-38212-7.3.1.1.2-128" "REQ-38212-7.3.1.1.2-178"]
theorem widths_2A : hasWidths pmi2A [4, 5] = true := by decide +kernel

/-- Table 7.3.1.1.2-2B: 4, 6 bits. -/
@[req "REQ-38212-7.3.1.1.2-129"]
theorem widths_2B : hasWidths pmi2B [4, 6] = true := by decide +kernel

/-- Table 7.3.1.1.2-2C: 3, 4, 5 bits. -/
@[req "REQ-38212-7.3.1.1.2-166"]
theorem widths_2C : hasWidths pmi2C [3, 4, 5] = true := by decide +kernel

/-- Table 7.3.1.1.2-2D: 3, 4 bits. -/
@[req "REQ-38212-7.3.1.1.2-167"]
theorem widths_2D : hasWidths pmi2D [3, 4] = true := by decide +kernel

/-- Table 7.3.1.1.2-2E: 3, 4 bits. -/
@[req "REQ-38212-7.3.1.1.2-168"]
theorem widths_2E : hasWidths pmi2E [3, 4] = true := by decide +kernel

/-- Table 7.3.1.1.2-3: 2, 4, 5 bits. -/
@[req "REQ-38212-7.3.1.1.2-130" "REQ-38212-7.3.1.1.2-169" "REQ-38212-7.3.1.1.2-179"]
theorem widths_3 : hasWidths pmi3 [2, 4, 5] = true := by decide +kernel

/-- Table 7.3.1.1.2-3A: 3, 4 bits. -/
@[req "REQ-38212-7.3.1.1.2-131" "REQ-38212-7.3.1.1.2-170" "REQ-38212-7.3.1.1.2-180"]
theorem widths_3A : hasWidths pmi3A [3, 4] = true := by decide +kernel

/-- Table 7.3.1.1.2-4: 2, 4 bits. -/
@[req "REQ-38212-7.3.1.1.2-132" "REQ-38212-7.3.1.1.2-181"]
theorem widths_4 : hasWidths pmi4 [2, 4] = true := by decide +kernel

/-- Table 7.3.1.1.2-4A: 2 bits. -/
@[req "REQ-38212-7.3.1.1.2-133" "REQ-38212-7.3.1.1.2-182"]
theorem widths_4A : hasWidths pmi4A [2] = true := by decide +kernel

/-- Table 7.3.1.1.2-4B: 1, 3 bits. -/
@[req "REQ-38212-7.3.1.1.2-171"]
theorem widths_4B : hasWidths pmi4B [1, 3] = true := by decide +kernel

/-- Table 7.3.1.1.2-4C: 2 bits. -/
@[req "REQ-38212-7.3.1.1.2-172"]
theorem widths_4C : hasWidths pmi4C [2] = true := by decide +kernel

/-- Table 7.3.1.1.2-5: 1, 3 bits. -/
@[req "REQ-38212-7.3.1.1.2-134" "REQ-38212-7.3.1.1.2-173" "REQ-38212-7.3.1.1.2-183"]
theorem widths_5 : hasWidths pmi5 [1, 3] = true := by decide +kernel

/-- Table 7.3.1.1.2-5A: 2 bits. -/
@[req "REQ-38212-7.3.1.1.2-135" "REQ-38212-7.3.1.1.2-174" "REQ-38212-7.3.1.1.2-184"]
theorem widths_5A : hasWidths pmi5A [2] = true := by decide +kernel

/-- Table 7.3.1.1.2-5B: 7 bits. -/
@[req "REQ-38212-7.3.1.1.2-136"]
theorem widths_5B : hasWidths pmi5B [7] = true := by decide +kernel

/-- Table 7.3.1.1.2-5C: 7 bits. -/
@[req "REQ-38212-7.3.1.1.2-137"]
theorem widths_5C : hasWidths pmi5C [7] = true := by decide +kernel

/-- Table 7.3.1.1.2-5D: 7 bits. -/
@[req "REQ-38212-7.3.1.1.2-138"]
theorem widths_5D : hasWidths pmi5D [7] = true := by decide +kernel

/-- Table 7.3.1.1.2-5E: 4, 6, 7 bits. -/
@[req "REQ-38212-7.3.1.1.2-139"]
theorem widths_5E : hasWidths pmi5E [4, 6, 7] = true := by decide +kernel

/-- Table 7.3.1.1.2-5F: 8 bits. -/
@[req "REQ-38212-7.3.1.1.2-140"]
theorem widths_5F : hasWidths pmi5F [8] = true := by decide +kernel

/-- Table 7.3.1.1.2-5G: 6, 7, 8 bits. -/
@[req "REQ-38212-7.3.1.1.2-141"]
theorem widths_5G : hasWidths pmi5G [6, 7, 8] = true := by decide +kernel

/-- Table 7.3.1.1.2-5H: 3 bits. -/
@[req "REQ-38212-7.3.1.1.2-142"]
theorem widths_5H : hasWidths pmi5H [3] = true := by decide +kernel

/-- Table 7.3.1.1.2-5I: 10 bits. -/
@[req "REQ-38212-7.3.1.1.2-143"]
theorem widths_5I : hasWidths pmi5I [10] = true := by decide +kernel

/-- Table 7.3.1.1.2-5J: 5, 9, 10 bits. -/
@[req "REQ-38212-7.3.1.1.2-144"]
theorem widths_5J : hasWidths pmi5J [5, 9, 10] = true := by decide +kernel

/-- Table 7.3.1.1.2-5K: 10 bits. -/
@[req "REQ-38212-7.3.1.1.2-145"]
theorem widths_5K : hasWidths pmi5K [10] = true := by decide +kernel

/-- Table 7.3.1.1.2-5L is stated to need 4, 7, 9 or 10 bits; one column has 1025 values and
needs 11. -/
@[req "REQ-38212-7.3.1.1.2-146"]
theorem widths_5L : columnWidths pmi5L = [4, 7, 9, 11] := by decide +kernel

/-- Table 7.3.1.1.2-5M: 6, 7, 8 bits. -/
@[req "REQ-38212-7.3.1.1.2-147"]
theorem widths_5M : hasWidths pmi5M [6, 7, 8] = true := by decide +kernel

/-- Table 7.3.1.1.2-5N: 4 bits. -/
@[req "REQ-38212-7.3.1.1.2-148"]
theorem widths_5N : hasWidths pmi5N [4] = true := by decide +kernel

/-- Table 7.3.1.1.2-5O: 6, 9, 10 bits. -/
@[req "REQ-38212-7.3.1.1.2-149"]
theorem widths_5O : hasWidths pmi5O [6, 9, 10] = true := by decide +kernel

/-- Table 7.3.1.1.2-5P: 5, 7, 9, 10 bits. -/
@[req "REQ-38212-7.3.1.1.2-150"]
theorem widths_5P : hasWidths pmi5P [5, 7, 9, 10] = true := by decide +kernel

/-- Table 7.3.1.1.2-5Q: 8, 9 bits. -/
@[req "REQ-38212-7.3.1.1.2-151"]
theorem widths_5Q : hasWidths pmi5Q [8, 9] = true := by decide +kernel

/-- Table 7.3.1.1.2-5R: 10 bits. -/
@[req "REQ-38212-7.3.1.1.2-152"]
theorem widths_5R : hasWidths pmi5R [10] = true := by decide +kernel

/-- Table 7.3.1.1.2-5S: 10 bits. -/
@[req "REQ-38212-7.3.1.1.2-153"]
theorem widths_5S : hasWidths pmi5S [10] = true := by decide +kernel

/-- Table 7.3.1.1.2-5T: 3 bits. -/
@[req "REQ-38212-7.3.1.1.2-154"]
theorem widths_5T : hasWidths pmi5T [3] = true := by decide +kernel

/-- Table 7.3.1.1.2-5U: 2 bits. -/
@[req "REQ-38212-7.3.1.1.2-155" "REQ-38212-7.3.1.1.2-176"]
theorem widths_5U : hasWidths pmi5U [2] = true := by decide +kernel

/-- Table 7.3.1.1.2-5V: 2 bits. -/
@[req "REQ-38212-7.3.1.1.2-175"]
theorem widths_5V : hasWidths pmi5V [2] = true := by decide +kernel

/-! ## Antenna ports -/

/-- The tables of one configuration need `bits` bits. -/
def apWidth (transformPrecoding : Bool) (dmrsType maxLength : Nat) (enhanced : Bool)
    (bits : Nat) : Bool :=
  (ulApTables.filter fun t => t.transformPrecoding == transformPrecoding &&
    t.dmrsType == dmrsType && t.maxLength == maxLength && t.enhanced == enhanced).all
      fun t => clog t.size == bits

@[req "REQ-38212-7.3.1.1.2-190" "REQ-38212-7.3.1.1.2-191"]
theorem antennaPorts_tp1 : apWidth true 1 1 false 2 = true := by decide +kernel

@[req "REQ-38212-7.3.1.1.2-192" "REQ-38212-7.3.1.1.2-193"]
theorem antennaPorts_tp2 : apWidth true 1 2 false 4 = true := by decide +kernel

@[req "REQ-38212-7.3.1.1.2-194"]
theorem antennaPorts_type1_len1 : apWidth false 1 1 false 3 = true := by decide +kernel

@[req "REQ-38212-7.3.1.1.2-195"]
theorem antennaPorts_type1_len2 : apWidth false 1 2 false 4 = true := by decide +kernel

@[req "REQ-38212-7.3.1.1.2-197"]
theorem antennaPorts_type2_len2 : apWidth false 2 2 false 5 = true := by decide +kernel

@[req "REQ-38212-7.3.1.1.2-198"]
theorem antennaPorts_enh_type1_len1 : apWidth false 1 1 true 4 = true := by decide +kernel

@[req "REQ-38212-7.3.1.1.2-199"]
theorem antennaPorts_enh_type1_len2 : apWidth false 1 2 true 5 = true := by decide +kernel

@[req "REQ-38212-7.3.1.1.2-200"]
theorem antennaPorts_enh_type2_len1 : apWidth false 2 1 true 5 = true := by decide +kernel

@[req "REQ-38212-7.3.1.1.2-201"]
theorem antennaPorts_enh_type2_len2 : apWidth false 2 2 true 6 = true := by decide +kernel

/-- `dmrs-Type=2`, `maxLength=1`: every table needs the stated 4 bits except Table -18A. -/
@[req "REQ-38212-7.3.1.1.2-196"]
theorem antennaPorts_type2_len1 :
    ((ulApTables.filter fun t => !t.transformPrecoding && t.dmrsType == 2 && t.maxLength == 1 &&
      !t.enhanced).filter fun t => clog t.size != 4) = [ulAp18A] := by decide +kernel

end FiveGLean.TS38212.Dci01
