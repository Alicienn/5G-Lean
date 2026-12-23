/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Type2MultiCell

/-!
# TS 38.213 clause 9.1.3.1: the loop for DCI format 1_3

The sets of serving cells, the order of the cells and monitoring occasions, the inner loop over
the cells a DCI schedules, the end of the codebook and the number of bits for PUCCH power.
-/

namespace FiveGLean.TS38213.Type2McLoop

open FiveGLean.TS38213.Type2Mc

/-- `N_sets` sets of serving cells of `MC-DCI-SetofCells` in a PUCCH group, the number of their
serving cells, and the cells in ascending order of the RRC index. -/
@[req "REQ-38213-9.1.3.1-202" "REQ-38213-9.1.3.1-203" "REQ-38213-9.1.3.1-204"]
def cellsOfSets (sets : List (List Nat)) : List Nat := (sets.flatten).mergeSort (· ≤ ·)

theorem cellsOfSets_length (s : List (List Nat)) :
    (cellsOfSets s).length = (s.map List.length).sum := by
  simp [cellsOfSets, List.length_mergeSort, List.length_flatten]

/-- With several DCI formats 1_3 in one occasion each on several cells with the same smallest
cell, that cell is counted once per DCI, in the order of the first PDSCH start. -/
@[req "REQ-38213-9.1.3.1-205" "REQ-38213-9.1.3.1-206" "REQ-38213-9.1.3.1-207"
  "REQ-38213-9.1.3.1-208"]
def repeatedCell (cell : Nat) (starts : List Nat) : List (Nat × Nat) :=
  (starts.mergeSort (· ≤ ·)).map fun s => (cell, s)

@[req "REQ-38213-9.1.3.1-209"]
theorem repeatedCell_length (c : Nat) (s : List Nat) : (repeatedCell c s).length = s.length := by
  simp [repeatedCell, List.length_mergeSort]

/-- `mc` runs over the cells of a set in ascending order, up to `N_cells,set^max`. -/
@[req "REQ-38213-9.1.3.1-210" "REQ-38213-9.1.3.1-236" "REQ-38213-9.1.3.1-258"
  "REQ-38213-9.1.3.1-259"]
def setCells (max : Nat) (set : List Nat) : List Nat := (set.mergeSort (· ≤ ·)).take max

/-- State before the loop: `V_temp = V_temp2 = 0`, `V_s = ∅`, with `M` the number of
monitoring occasions. -/
@[req "REQ-38213-9.1.3.1-211" "REQ-38213-9.1.3.1-213" "REQ-38213-9.1.3.1-214"
  "REQ-38213-9.1.3.1-215"]
def initial : FiveGLean.TS38213.HarqAck.T2State := {}

@[req "REQ-38213-9.1.3.1-216" "REQ-38213-9.1.3.1-315" "REQ-38213-9.1.3.1-316"]
def occasionCount {α : Type} (occasions : List α) : Nat := occasions.length

/-- The position of the bit `cnt` of the DCI with counter value `V` in round `j`. -/
@[req "REQ-38213-9.1.3.1-234" "REQ-38213-9.1.3.1-235" "REQ-38213-9.1.3.1-243"
  "REQ-38213-9.1.3.1-244"]
def position (width tD j v cnt : Nat) : Nat := width * tD * j + width * (v - 1) + cnt

/-- Positions of different rounds or DAI values do not collide. -/
theorem position_injective (w tD j v c j' v' c' : Nat) (hc : c < w) (hc' : c' < w)
    (hv : 1 ≤ v ∧ v ≤ tD) (hv' : 1 ≤ v' ∧ v' ≤ tD)
    (h : position w tD j v c = position w tD j' v' c') : j = j' ∧ v = v' ∧ c = c' := by
  unfold position at h
  have e1 : w * tD * j + w * (v - 1) + c = w * (tD * j + (v - 1)) + c := by
    rw [Nat.mul_add, Nat.mul_assoc]
  have e2 : w * tD * j' + w * (v' - 1) + c' = w * (tD * j' + (v' - 1)) + c' := by
    rw [Nat.mul_add, Nat.mul_assoc]
  rw [e1, e2] at h
  have hw : 0 < w := by omega
  have hq := congrArg (· / w) h
  have hr := congrArg (· % w) h
  simp only [Nat.mul_add_div hw, Nat.div_eq_of_lt hc, Nat.div_eq_of_lt hc', Nat.add_zero] at hq
  simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at hr
  have htd : 0 < tD := by omega
  have hq1 := congrArg (· / tD) hq
  have hr1 := congrArg (· % tD) hq
  have l1 : v - 1 < tD := by omega
  have l2 : v' - 1 < tD := by omega
  simp only [Nat.mul_add_div htd, Nat.div_eq_of_lt l1, Nat.div_eq_of_lt l2, Nat.add_zero] at hq1
  simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] at hr1
  exact ⟨hq1, by omega, hr⟩

/-- With bundling or without, the inner loop visits `mc` and `cnt` once per bit of a cell. -/
@[req "REQ-38213-9.1.3.1-247" "REQ-38213-9.1.3.1-248" "REQ-38213-9.1.3.1-251"
  "REQ-38213-9.1.3.1-252"]
def innerBits (bundling : Bool) (cells : List McCell) : List Bool :=
  cells.flatMap (cellBits bundling)

@[req "REQ-38213-9.1.3.1-254" "REQ-38213-9.1.3.1-262" "REQ-38213-9.1.3.1-263"
  "REQ-38213-9.1.3.1-265"]
theorem innerBits_append (b : Bool) (x y : List McCell) :
    innerBits b (x ++ y) = innerBits b x ++ innerBits b y := by
  simp [innerBits, List.flatMap_append]

/-- A bundled cell with an enabled transport block gives the AND of the blocks, NACK when the
UE is not scheduled on it. -/
@[req "REQ-38213-9.1.3.1-287" "REQ-38213-9.1.3.1-289" "REQ-38213-9.1.3.1-291"
  "REQ-38213-9.1.3.1-292"]
def bundledCell (scheduled : Bool) (tbs : List Bool) : Bool := scheduled && tbs.all id

@[req "REQ-38213-9.1.3.1-293" "REQ-38213-9.1.3.1-295" "REQ-38213-9.1.3.1-298"
  "REQ-38213-9.1.3.1-300"]
def cellValue (twoCodeWords : Bool) (tbs : List Bool) : Bool :=
  if twoCodeWords && tbs.length == 2 then tbs.all id else tbs.head?.getD false

/-- After all occasions: the adjustment of `V_temp`, `V_temp2` for a one bit counter DAI, the
rounds `j`, and NACK at every position not set. -/
@[req "REQ-38213-9.1.3.1-317" "REQ-38213-9.1.3.1-318" "REQ-38213-9.1.3.1-319"
  "REQ-38213-9.1.3.1-321"]
def finalValues (usesUlTotal : Bool) (tD j vTemp vTemp2 : Nat) : Nat × Nat × Nat :=
  let v := j % (4 / tD) * (4 / tD) + vTemp
  let v2 := if !usesUlTotal && tD == 2 then v else vTemp2
  (j * tD / 4, v, v2)

@[req "REQ-38213-9.1.3.1-322" "REQ-38213-9.1.3.1-323" "REQ-38213-9.1.3.1-326"
  "REQ-38213-9.1.3.1-328"]
def codebookSize (width j v v2 : Nat) : Nat := width * (4 * (if v2 < v then j + 1 else j) + v2)

@[req "REQ-38213-9.1.3.1-325" "REQ-38213-9.1.3.1-327" "REQ-38213-9.1.3.1-330"]
def nackAt (set : List (Nat × Bool)) (i : Nat) : Bool := (set.lookup i).getD false

theorem nackAt_unset (i : Nat) : nackAt [] i = false := rfl

/-! ### Number of bits for PUCCH power -/

/-- `n_HARQ-ACK` for the two groups of DCI formats 1_3 is the sum of the two. -/
@[req "REQ-38213-9.1.3.1-331" "REQ-38213-9.1.3.1-332" "REQ-38213-9.1.3.1-336"
  "REQ-38213-9.1.3.1-348"]
def nHarqSum (n0 n1 : Nat) : Nat := n0 + n1

/-- `(V_last - Σ U_s) mod T_D` missed DCI formats of `N_TB` bits plus the bits received. -/
@[req "REQ-38213-9.1.3.1-337" "REQ-38213-9.1.3.1-349" "REQ-38213-9.1.3.1-343"
  "REQ-38213-9.1.3.1-357"]
def nHarqMc (vLast tD nTbMax : Nat) (u : List Nat) (received : List (List Nat)) : Nat :=
  ((vLast + tD - u.sum % tD) % tD) * nTbMax + (received.map List.sum).sum

/-- `V_DAI,m_last` is the total DAI of the last DCI format 1_3 of the last occasion with one,
0 without any. -/
@[req "REQ-38213-9.1.3.1-342" "REQ-38213-9.1.3.1-356"]
def vDaiLast (totals : List (List Nat)) : Nat :=
  ((totals.filter (!·.isEmpty)).getLast?.bind (·.getLast?)).getD 0

/-- `N_TB,max^DL,MC` without multi-PDSCH lists. -/
@[req "REQ-38213-9.1.3.1-344" "REQ-38213-9.1.3.1-360" "REQ-38213-9.1.3.1-361"]
def nTbMaxMc (bundling : Bool) (nTbSets nCellsSet : Nat) : Nat :=
  if bundling then nCellsSet else nTbSets

/-- With a multi-PDSCH list in the PUCCH group it is `N_sets^HARQ-ACK,max`. -/
@[req "REQ-38213-9.1.3.1-358" "REQ-38213-9.1.3.1-359"]
def nTbMaxMulti (hasMultiList : Bool) (nHarqSets : Nat) (other : Nat) : Nat :=
  if hasMultiList then nHarqSets else other

/-- The received transport blocks, TBGs or PDSCH groups count those not overlapping an UL
symbol. -/
@[req "REQ-38213-9.1.3.1-345" "REQ-38213-9.1.3.1-346" "REQ-38213-9.1.3.1-362"
  "REQ-38213-9.1.3.1-363"]
def nReceived (notUl : List Bool) : Nat := (notUl.filter id).length

@[req "REQ-38213-9.1.3.1-347" "REQ-38213-9.1.3.1-364" "REQ-38213-9.1.3.1-365"
  "REQ-38213-9.1.3.1-366"]
theorem nReceived_le (l : List Bool) : nReceived l ≤ l.length := List.length_filter_le _ _

/-! ### Sub-codebooks and dormancy -/

/-- A dormancy indication counts as a PDSCH with one transport block. -/
@[req "REQ-38213-9.1.3.1-341" "REQ-38213-9.1.3.1-354" "REQ-38213-9.1.3.1-377"
  "REQ-38213-9.1.3.1-378"]
def dormancyPdsch (dormancy : Bool) : Nat := if dormancy then 1 else 0

/-- Sub-codebook of a DCI format 1_3 and its scheduling: first for one PDSCH on one cell or
bundling group size 1. -/
@[req "REQ-38213-9.1.3.1-368" "REQ-38213-9.1.3.1-369" "REQ-38213-9.1.3.1-370"
  "REQ-38213-9.1.3.1-372"]
def inFirst (scheduledCells pdsch tbgMax : Nat) : Bool :=
  scheduledCells == 1 && (pdsch == 1 || tbgMax == 1)

/-- The second sub-codebook: several cells, several PDSCHs, or a dormancy indication with a
PDSCH. -/
@[req "REQ-38213-9.1.3.1-373" "REQ-38213-9.1.3.1-374" "REQ-38213-9.1.3.1-375"
  "REQ-38213-9.1.3.1-376"]
def inSecondMulti (scheduledCells pdsch tbgMax : Nat) (dormancy : Bool) : Bool :=
  1 < scheduledCells || (1 < pdsch && 1 < tbgMax) || (dormancy && 1 ≤ scheduledCells)

/-- The bits of a cell of the set: `N_TB · N_PDSCH^max`, or `N_TB · N_TBG` with bundling
groups. -/
@[req "REQ-38213-9.1.3.1-383" "REQ-38213-9.1.3.1-384" "REQ-38213-9.1.3.1-387"
  "REQ-38213-9.1.3.1-388"]
def cellWidth (nTb nPdschMax : Nat) (tbg : Option Nat) : Nat := nTb * tbg.getD nPdschMax

/-- The number of bits of a set, padded with NACK to `N_sets^HARQ-ACK,max`. -/
@[req "REQ-38213-9.1.3.1-382" "REQ-38213-9.1.3.1-385" "REQ-38213-9.1.3.1-394"
  "REQ-38213-9.1.3.1-397"]
def setBits (max : Nat) (cells : List (List Bool)) : List Bool :=
  FiveGLean.TS38213.Type2Sub.pad max cells.flatten

/-- A cell with a BWP change before the PUCCH and not triggered in the occasion is NACK. -/
@[req "REQ-38213-9.1.3.1-393"]
def skippedCell (beforeChange triggeredHere pucchAfter : Bool) : Bool :=
  beforeChange && !triggeredHere && pucchAfter

/-- Counter and total DAI apply per sub-codebook, the second appended to the first. -/
@[req "REQ-38213-9.1.3.1-398" "REQ-38213-9.1.3.1-399"]
def appended (first second : List Bool) : List Bool := first ++ second

/-- Table 9.1.3-1 gives `V = ((Y - 1) mod T_D) + 1` for `Y ≥ 1` pairs. -/
@[req "REQ-38213-9.1.3.1-404" "REQ-38213-9.1.3.1-411" "REQ-38213-9.1.3.1-412"]
def daiOfCount (tD y : Nat) : Nat := (y - 1) % tD + 1

theorem daiOfCount_range (tD y : Nat) (h : 0 < tD) : 1 ≤ daiOfCount tD y ∧ daiOfCount tD y ≤ tD
    := by
  unfold daiOfCount
  have := Nat.mod_lt (y - 1) h
  omega

end FiveGLean.TS38213.Type2McLoop
