/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Type2SubCodebooks

/-!
# TS 38.213 clause 9.1.3.1: CORESET pools and the sub-codebook membership

The counting with two `coresetPoolIndex` values, which receptions go into the transport block
sub-codebook, and the sub-codebooks of CBG and multi-PDSCH feedback.
-/

namespace FiveGLean.TS38213.Type2Groups

/-- With two CORESET pools and joint feedback a serving cell is visited twice, first for the
first CORESETs, and the total DAI counts the pairs of both. -/
@[req "REQ-38213-9.1.3.1-017" "REQ-38213-9.1.3.1-019" "REQ-38213-9.1.3.1-032"]
def poolVisits (twoPools : Bool) (cell : Nat) : List (Nat × Nat) :=
  if twoPools then [(cell, 0), (cell, 1)] else [(cell, 0)]

@[req "REQ-38213-9.1.3.1-129"]
theorem poolVisits_two (cell : Nat) : (poolVisits true cell).length = 2 := rfl

/-- The pairs of a multi-cell DCI count the smallest cell index, by the start of the first
PDSCH within one occasion. -/
@[req "REQ-38213-9.1.3.1-014"]
def byStart (starts : List Nat) : List Nat := starts.mergeSort (· ≤ ·)

theorem byStart_length (l : List Nat) : (byStart l).length = l.length :=
  List.length_mergeSort l

/-- Receptions of the transport block sub-codebook in a UE that also has CBG or grouped
feedback: SPS, releases, updates, and DCI formats without CBG support that schedule one PDSCH
or use bundling group size 1. -/
inductive Reception
  | sps
  | noPdsch
  | dci (supportsCbg : Bool) (pdschs tbgMax : Nat)
  deriving Repr, DecidableEq

@[req "REQ-38213-9.1.3.1-087" "REQ-38213-9.1.3.1-088" "REQ-38213-9.1.3.1-089"
  "REQ-38213-9.1.3.1-090"]
def inTbCodebook (cbgConfigured : Bool) : Reception → Bool
  | .sps => true
  | .noPdsch => true
  | .dci supportsCbg pdschs tbgMax =>
    (!supportsCbg || !cbgConfigured) && (pdschs == 1 || tbgMax == 1)

@[req "REQ-38213-9.1.3.1-091" "REQ-38213-9.1.3.1-092" "REQ-38213-9.1.3.1-093"
  "REQ-38213-9.1.3.1-094"]
theorem inTbCodebook_cases (c : Bool) :
    inTbCodebook c .sps = true ∧ inTbCodebook c .noPdsch = true ∧
      inTbCodebook c (.dci false 1 4) = true ∧ inTbCodebook c (.dci false 4 1) = true := by
  cases c <;> decide

/-- With CBG feedback the first sub-codebook is for SPS, releases, TCI updates and transport
block receptions; the second for CBG receptions. -/
@[req "REQ-38213-9.1.3.1-124" "REQ-38213-9.1.3.1-125" "REQ-38213-9.1.3.1-126"
  "REQ-38213-9.1.3.1-127"]
def firstSubCbg (cbgConfigured : Bool) (r : Reception) : Bool := inTbCodebook cbgConfigured r

/-- What is not in the first sub-codebook is in the second one. -/
def secondSubCbg (cbgConfigured : Bool) (r : Reception) : Bool := !firstSubCbg cbgConfigured r

theorem sub_partition (c : Bool) (r : Reception) : secondSubCbg c r = !firstSubCbg c r := rfl

/-- The number of CBG-scheduling DCI formats of a cell, and the last DAI value: the counter with
one cell, the total with more, 0 without any detection. -/
@[req "REQ-38213-9.1.3.1-137" "REQ-38213-9.1.3.1-138" "REQ-38213-9.1.3.1-139"
  "REQ-38213-9.1.3.1-140"]
def lastDai (oneCell : Bool) (lastCounter lastTotal : Option Nat) : Nat :=
  ((if oneCell then lastCounter else lastTotal)).getD 0

@[req "REQ-38213-9.1.3.1-141" "REQ-38213-9.1.3.1-182"]
def uDai (detections : List Bool) : Nat := (detections.filter id).length

@[req "REQ-38213-9.1.3.1-142"]
def received (bits : List Bool) : Nat := bits.length

/-- With `nrofHARQ-BundlingGroups` feedback is per transport block group, with spatial
bundling per PDSCH group, and with a multi-PDSCH list alone per PDSCH. -/
@[req "REQ-38213-9.1.3.1-143" "REQ-38213-9.1.3.1-147" "REQ-38213-9.1.3.1-151"]
def feedbackUnit (grouping spatialBundling : Bool) : Nat :=
  if grouping then (if spatialBundling then 1 else 0) else 2

/-- With TBG feedback the two codebooks use `N_cells^DL,TB` and `N_cells^DL,TBG` cells, which
partition the serving cells. -/
@[req "REQ-38213-9.1.3.1-159" "REQ-38213-9.1.3.1-160" "REQ-38213-9.1.3.1-161"
  "REQ-38213-9.1.3.1-162"]
def splitTbg (tbgMax : List (Nat × Bool)) : List Nat × List Nat :=
  ((tbgMax.filter fun c => !(c.2 && 1 < c.1)).map (·.1),
    (tbgMax.filter fun c => c.2 && 1 < c.1).map (·.1))

@[req "REQ-38213-9.1.3.1-163" "REQ-38213-9.1.3.1-164" "REQ-38213-9.1.3.1-165"
  "REQ-38213-9.1.3.1-166"]
theorem splitTbg_length (l : List (Nat × Bool)) :
    (splitTbg l).1.length + (splitTbg l).2.length = l.length := by
  unfold splitTbg
  simp only [List.length_map]
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.filter_cons, List.filter_cons]
    cases h : (a.2 && decide (1 < a.1)) <;>
      simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
        List.length_cons] <;> omega

/-- The TB sub-codebook takes the serving cells with group size 1 and the TBG one the others. -/
@[req "REQ-38213-9.1.3.1-167" "REQ-38213-9.1.3.1-168" "REQ-38213-9.1.3.1-169"
  "REQ-38213-9.1.3.1-170"]
def cellsOfSub (second : Bool) (l : List (Nat × Bool)) : Nat :=
  if second then (splitTbg l).2.length else (splitTbg l).1.length

/-- `n_HARQ-ACK` for TB and TBG sub-codebooks is their sum. -/
@[req "REQ-38213-9.1.3.1-176" "REQ-38213-9.1.3.1-177"]
def nHarqTbTbg (tb tbg : Nat) : Nat := tb + tbg

@[req "REQ-38213-9.1.3.1-179" "REQ-38213-9.1.3.1-180" "REQ-38213-9.1.3.1-181"]
def lastDaiTbg (oneCell : Bool) (lastCounter lastTotal : Option Nat) : Nat :=
  lastDai oneCell lastCounter lastTotal

/-- `N_m,c^received,TBG`: PDSCH groups with a PDSCH outside UL symbols, or PDSCHs without
grouping, with spatial bundling; TBGs or transport blocks without it. -/
@[req "REQ-38213-9.1.3.1-183" "REQ-38213-9.1.3.1-184" "REQ-38213-9.1.3.1-185"
  "REQ-38213-9.1.3.1-186"]
def receivedTbg (bundling grouped : Bool) (groups pdschs tbgs tbs : Nat) : Nat :=
  if bundling then (if grouped then groups else pdschs)
  else (if grouped then tbgs else tbs)

@[req "REQ-38213-9.1.3.1-187" "REQ-38213-9.1.3.1-188"]
theorem receivedTbg_noBundling (g p t b : Nat) : receivedTbg false true g p t b = t ∧
    receivedTbg false false g p t b = b := ⟨rfl, rfl⟩

/-- For an SCell dormancy indication the UE assumes a PDSCH on the cell of the fields. -/
@[req "REQ-38213-9.1.3.1-192"]
def dormancyCell (dormancy : Bool) (cell : Nat) : Option Nat :=
  if dormancy then some cell else none

/-- `T_D` for a counter DAI field of `bits` bits in DCI format 1_3. -/
@[req "REQ-38213-9.1.3.1-195"]
def tD13 (bits : Nat) : Nat := 2 ^ bits

/-- The counter and total DAI values of DCI format 1_3 are those of Table 9.1.3-1. -/
@[req "REQ-38213-9.1.3.1-196" "REQ-38213-9.1.3.1-197"]
def dai13 (field : Fin 4) : Nat := FiveGLean.TS38213.HarqAck.daiValue field

@[req "REQ-38213-9.1.3.1-198"]
def totalDai13Consistent (values : List Nat) : Bool := values.eraseDups.length ≤ 1

end FiveGLean.TS38213.Type2Groups
