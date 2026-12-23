/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PuschParams

/-!
# TS 38.213 clause 7.1.1: the conditions that select a PUSCH parameter case

The values of each case are in `PuschParams`; this file gives the conditions under which they
apply, the path loss RS for DCI format 0_0 and the SBFD bandwidth.
-/

namespace FiveGLean.TS38213.PuschCase

open PuschParam

/-! ### Configured grants with two SRS resource sets and `p0-PUSCH-Alpha2` -/

inductive Cg
  /-- retransmission or activation by a DCI format with an SRS resource set indicator -/
  | indicator
  /-- transmission of a Type 1 configured grant -/
  | type1
  /-- retransmission or activation by DCI format 0_0 -/
  | dci00
  deriving Repr, DecidableEq

structure Tx where
  twoSets : Bool
  alpha2 : Bool
  retransmissionOrActivation : Bool
  type1Transmission : Bool
  byDci00 : Bool
  indicatorField : Bool

/-- The case of the `P_O`, `α` and loop index of a configured grant transmission. -/
@[req "REQ-38213-7.1.1-023" "REQ-38213-7.1.1-027" "REQ-38213-7.1.1-030"]
def cgCase (t : Tx) : Option Cg :=
  if !(t.twoSets && t.alpha2) then none
  else if t.retransmissionOrActivation && t.indicatorField then some .indicator
  else if t.type1Transmission then some .type1
  else if t.retransmissionOrActivation && t.byDci00 then some .dci00
  else none

@[req "REQ-38213-7.1.1-160" "REQ-38213-7.1.1-164" "REQ-38213-7.1.1-167"]
theorem cgCase_needs_alpha2 (t : Tx) (h : t.alpha2 = false) : cgCase t = none := by
  simp [cgCase, h]

/-- Otherwise `P_O_UE(1)` and `α(1)` come from `p0-PUSCH-Alpha` of `ConfiguredGrantConfig` (or
the SDT, `rrc-`, LTM candidate variants). -/
@[req "REQ-38213-7.1.1-032" "REQ-38213-7.1.1-087"]
def cgDefaultSource {α : Type} (special cg : Option α) : Option α := special.or cg

@[req "REQ-38213-7.1.1-169"]
def cgLoopDefault (powerControlLoopToUse : Nat) : Nat := powerControlLoopToUse

/-! ### `j ≥ 2`: several `p0-PUSCH-AlphaSetId` values -/

/-- A mapping from the SRI field applies when `SRI-PUSCH-PowerControl` has more than one set
identifier; with two SRI fields there is one mapping per SRS resource set (`codebook` or
`nonCodebook`). -/
@[req "REQ-38213-7.1.1-035" "REQ-38213-7.1.1-037" "REQ-38213-7.1.1-041" "REQ-38213-7.1.1-089"]
def sriMapping (nIds : Nat) : Bool := 1 < nIds

structure OlpcCase where
  twoSriFields : Bool
  olpcField : Bool
  twoSets : Bool

/-- Two SRI fields and the open-loop indication field with two SRS resource sets: the value of
each set follows the indication. -/
@[req "REQ-38213-7.1.1-042" "REQ-38213-7.1.1-045" "REQ-38213-7.1.1-061" "REQ-38213-7.1.1-067"]
def olpcPerSet (c : OlpcCase) (olpc : Option Nat) : Option (P0Source × P0Source) :=
  if c.twoSriFields && c.olpcField && c.twoSets then some (olpcBoth olpc) else none

/-- No SRI field and two SRS resource sets: the indicator decides which sets transmit. -/
@[req "REQ-38213-7.1.1-054" "REQ-38213-7.1.1-060" "REQ-38213-7.1.1-066" "REQ-38213-7.1.1-174"]
def noSriSets (hasSri twoSets : Bool) (ind : SetIndicator) : List Nat :=
  if !hasSri && twoSets then selectedSets ind else []

theorem noSriSets_both (i : SetIndicator) (h : i = .i10 ∨ i = .i11) :
    noSriSets false true i = [1, 2] := by
  rcases h with rfl | rfl <;> rfl

/-- For `j` in `S_J` the `α` comes from the `P0-PUSCH-AlphaSet` with the indicated
identifier. -/
@[req "REQ-38213-7.1.1-088"]
def alphaOf (sets : List (Nat × Int)) (id : Nat) : Option Int := sets.lookup id

/-- The mapping of the two SRI fields to `l` values through `sri-PUSCH-ClosedLoopIndex`, one per
SRS resource set; with `nonCodebook` the second field takes the table of the same number of
layers as the first. -/
@[req "REQ-38213-7.1.1-170" "REQ-38213-7.1.1-171" "REQ-38213-7.1.1-172" "REQ-38213-7.1.1-173"]
def sriLoops (closedLoop : Nat → Nat) (first second : Nat) : Nat × Nat :=
  (closedLoop first, closedLoop second)

/-- With `twoPUSCH-PC-AdjustmentStates` the two states are kept. -/
@[req "REQ-38213-7.1.1-179"]
def adjustmentStates (two : Bool) : List Nat := if two then [0, 1] else [0]

/-! ### Power, path loss and bandwidth -/

/-- The PUSCH power of a transmission with parameter set `j` and adjustment state `l`. -/
@[req "REQ-38213-7.1.1-001" "REQ-38213-7.1.1-157" "REQ-38213-7.1.1-158"]
def power (pcmax openLoop tpcState : Int) : Int := min pcmax (openLoop + tpcState)

theorem power_le (a b c : Int) : power a b c ≤ a := Int.min_le_left _ _

/-- Table 7.1.1-1 has a row per TPC command field value with its accumulated and absolute
values. -/
@[req "REQ-38213-7.1.1-188" "REQ-38213-7.1.1-215" "REQ-38213-7.1.1-216"]
def tpcRow (absolute : Bool) (accumulated abs : Int) : Int := if absolute then abs else accumulated

/-- In SBFD symbols the bandwidth counts the RBs in both the BWP and the UL sub-band. -/
@[req "REQ-38213-7.1.1-100"]
def mRb (sbfd : Bool) (scheduled bwpSubband : Nat) : Nat := if sbfd then bwpSubband else scheduled

/-- The path loss is estimated with the RS `q_d` of the active DL BWP. -/
@[req "REQ-38213-7.1.1-101"]
def pathlossRs {α : Type} (activeBwpRs : α) : α := activeBwpRs

inductive Dci00Rs | pucchSpatial | primaryCellDefault | other
  deriving Repr, DecidableEq

/-- DCI format 0_0 without PUCCH resources (or a spatial setting for them) takes another path
loss RS. -/
@[req "REQ-38213-7.1.1-120" "REQ-38213-7.1.1-121" "REQ-38213-7.1.1-122"]
def dci00NoPucch (byDci00 hasPucch : Bool) : Bool := byDci00 && !hasPucch

@[req "REQ-38213-7.1.1-126" "REQ-38213-7.1.1-127" "REQ-38213-7.1.1-128"]
def dci00NoSpatial (byDci00 hasSpatial : Bool) : Bool := byDci00 && !hasSpatial

/-- A configured grant with `rrc-ConfiguredUplinkGrant`. -/
@[req "REQ-38213-7.1.1-132"]
def isType1 (rrcGrant : Bool) : Bool := rrcGrant

/-- Without `enablePL-RS-UpdateForPUSCH-SRS` the path loss RS is not updated by MAC CE. -/
@[req "REQ-38213-7.1.1-145"]
def plRsUpdatable (enabled : Bool) : Bool := enabled

end FiveGLean.TS38213.PuschCase
