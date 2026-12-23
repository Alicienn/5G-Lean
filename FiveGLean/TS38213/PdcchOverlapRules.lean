/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PdcchBudget

/-!
# TS 38.213 clause 10.1: overlapping occasions, pending DCI limits and DCI handling

Which CORESETs are monitored when `typeD` properties collide, how many scheduling DCI formats
can be pending, and how the fallback DCI formats of a CSS and a USS set are resolved.
-/

namespace FiveGLean.TS38213.PdcchOverlapRules

open FiveGLean.TS38213

/-- A `typeD` property: an SS/PBCH block or a CSI-RS, of a cell. -/
inductive TypeD
  | ssb (index : Nat)
  | csiRs (associatedSsb : Nat)
  deriving Repr, DecidableEq

/-- Whether two properties are the same: an SS/PBCH block differs from a CSI-RS, and CSI-RS
resources associated with the same block are the same, also across cells. -/
@[req "REQ-38213-10.1-372" "REQ-38213-10.1-373"]
def sameTypeD (a b : TypeD) : Bool := a == b

theorem ssb_ne_csiRs (i j : Nat) : sameTypeD (.ssb i) (.csiRs j) = false := rfl

/-- The CORESETs monitored in overlapping occasions: those with the property of the first
winner and, with two properties allowed, those of a second winner with a different one. -/
@[req "REQ-38213-10.1-360" "REQ-38213-10.1-361" "REQ-38213-10.1-362" "REQ-38213-10.1-369"]
def monitoredProperties (two : Bool) (ordered : List TypeD) : List TypeD :=
  match ordered with
  | [] => []
  | a :: rest =>
    if two then
      match rest.find? (fun b => !sameTypeD a b) with
      | some b => [a, b]
      | none => [a]
    else [a]

theorem monitoredProperties_length (two : Bool) (l : List TypeD) :
    (monitoredProperties two l).length ≤ if two then 2 else 1 := by
  unfold monitoredProperties
  cases l with
  | nil => simp
  | cons a r =>
    cases two <;> simp
    split <;> simp

/-- The USS sets considered are those with a candidate in the overlapping occasions. -/
@[req "REQ-38213-10.1-363" "REQ-38213-10.1-371"]
def overlappingUss (sets : List (Nat × Bool)) : Option Nat :=
  ((sets.filter (·.2)).map (·.1)).min?

/-- The properties are determined independently for each `coresetPoolIndex` value with
`twoQCL-TypeD-ForMultiDCI`. -/
@[req "REQ-38213-10.1-352" "REQ-38213-10.1-353" "REQ-38213-10.1-354" "REQ-38213-10.1-355"]
def perPool (two : Bool) (pool0 pool1 : List TypeD) : List TypeD :=
  monitoredProperties two pool0 ++ monitoredProperties two pool1

/-- Without any `typeD` property the UE monitors all the overlapping occasions. -/
@[req "REQ-38213-10.1-376" "REQ-38213-10.1-377" "REQ-38213-10.1-378" "REQ-38213-10.1-379"]
def monitorsAll (hasTypeD : Bool) : Bool := !hasTypeD

/-! ### Pending scheduling DCI formats -/

/-- At most 16 scheduling DCI formats per cell capability can be pending per direction. -/
@[req "REQ-38213-10.1-380" "REQ-38213-10.1-384" "REQ-38213-10.1-385" "REQ-38213-10.1-386"]
def pendingOk (cells pendingPdsch pendingPusch : Nat) : Bool :=
  pendingPdsch ≤ 16 * cells && pendingPusch ≤ 16 * cells

theorem pendingOk_mono (a b p q : Nat) (h : a ≤ b) (ha : pendingOk a p q = true) :
    pendingOk b p q = true := by
  simp only [pendingOk, Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
  omega

/-- With mixed releases each group of cells has its own limit of 16 per cell capability. -/
@[req "REQ-38213-10.1-398" "REQ-38213-10.1-400" "REQ-38213-10.1-405" "REQ-38213-10.1-406"]
def pendingPerGroupOk (groups : List (Nat × Nat × Nat)) : Bool :=
  groups.all fun g => pendingOk g.1 g.2.1 g.2.2

@[req "REQ-38213-10.1-407" "REQ-38213-10.1-408" "REQ-38213-10.1-411" "REQ-38213-10.1-412"]
theorem pendingPerGroupOk_append (a b : List (Nat × Nat × Nat)) :
    pendingPerGroupOk (a ++ b) = (pendingPerGroupOk a && pendingPerGroupOk b) := by
  simp [pendingPerGroupOk, List.all_append]

/-! ### Candidate allocation on the primary cell -/

/-- When USS allocation by candidate dropping applies to the sets of a CORESET: the primary
cell, without `monitoringCapabilityConfig` or with Rel-15 capability; if the limit with two
`coresetPoolIndex` values is larger than the single one, only the sets of the first CORESETs. -/
@[req "REQ-38213-10.1-326"]
def dropsUss (primary capabilityR15 twoPoolsOverLimit firstPool : Bool) : Bool :=
  primary && capabilityR15 && (!twoPoolsOverLimit || firstPool)

/-- The candidates of a set are doubled when it is the later of two linked sets and the UE
counts 3. -/
@[req "REQ-38213-10.1-333"]
def linkedDoubling (numBd : Nat) (later : Bool) (candidates : Nat) : Nat :=
  if numBd == 3 && later then 2 * candidates else candidates

/-- The CSS candidates counted before the USS sets are allocated. -/
@[req "REQ-38213-10.1-330" "REQ-38213-10.1-331" "REQ-38213-10.1-332" "REQ-38213-10.1-334"]
def cssTotal (perSet : List (List Nat)) : Nat := (perSet.map List.sum).sum

/-- The USS sets are considered in ascending order of index, from `j = 0`. -/
@[req "REQ-38213-10.1-338" "REQ-38213-10.1-343" "REQ-38213-10.1-344"]
def ussOrder (indices : List Nat) : List Nat := indices.mergeSort (· ≤ ·)

theorem ussOrder_length (l : List Nat) : (ussOrder l).length = l.length :=
  List.length_mergeSort l

/-! ### Fallback DCI formats of a CSS and a USS set -/

/-- With the same size, CCEs and scrambling in CORESET 0 the candidate of the CSS set is the
one decoded. -/
@[req "REQ-38213-10.1-425" "REQ-38213-10.1-426" "REQ-38213-10.1-427" "REQ-38213-10.1-429"]
def decodesCss (sameSize sameCces sameScrambling : Bool) : Bool :=
  sameSize && sameCces && sameScrambling

/-- A DCI format with inconsistent information is discarded as a whole. -/
@[req "REQ-38213-10.1-430"]
def acceptDci {α : Type} (consistent : Bool) (dci : α) : Option α :=
  if consistent then some dci else none

/-- After a BWP change the fields of the DCI format apply to the new active BWP. -/
@[req "REQ-38213-10.1-431"]
def applicableBwp (indicated active : Nat) (hasIndicator : Bool) : Nat :=
  if hasIndicator then indicated else active

/-- Unpaired spectrum: no PDCCH on cell `c1` overlapping an SRS transmission of a cell without
PUSCH or PUCCH. -/
@[req "REQ-38213-10.1-432"]
def monitorsOverSrs (unpaired overlapsSrs srsOnlyCell : Bool) : Bool :=
  !(unpaired && overlapsSrs && srsOnlyCell)

/-- A candidate overlapping the rate match resources is not monitored. -/
@[req "REQ-38213-10.1-434"]
def monitorsCandidate (overlapsRateMatch : Bool) : Bool := !overlapsRateMatch

/-- `dci-FormatsSL` and `dci-FormatsExt` are not both configured in a USS. -/
@[req "REQ-38213-10.1-435"]
def ussFormatsOk (sl ext : Bool) : Bool := !(sl && ext)

end FiveGLean.TS38213.PdcchOverlapRules
