/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.2.1.4.2: CQI without PMI, linked calibration reports and rank restrictions

The ports that each rank uses when only RI and CQI are reported, the link between a delay
calibration report and a coherent joint transmission report, and the two rank restrictions of
resource pair reports.
-/

namespace FiveGLean.TS38214.CsiNonPmi

/-! ### Port indications for `cri-RI-CQI` -/

/-- The position of the ports of rank `v` in the sequence
`p0(1), p0(2), p1(2), p0(3), …`: after the `1 + 2 + … + (v-1)` ports of the lower ranks. -/
def rankStart (v : Nat) : Nat := v * (v - 1) / 2

/-- The ports of rank `v` of `non-PMI-PortIndication`; without that parameter the CSI-RS ports
are taken in order: rank `v` uses the first `v`. -/
@[req "REQ-38214-5.2.1.4.2-015" "REQ-38214-5.2.1.4.2-018"]
def rankPorts (indication : Option (List Nat)) (v : Nat) : List Nat :=
  match indication with
  | some s => (s.drop (rankStart v)).take v
  | none => List.range v

theorem rankStart_succ (v : Nat) : rankStart (v + 1) = rankStart v + v := by
  have h : (v + 1) * v = v * (v - 1) + 2 * v := by
    cases v with
    | zero => rfl
    | succ n =>
      simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
        Nat.two_mul]
      omega
  unfold rankStart
  rw [show (v + 1) - 1 = v by omega, h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- A sequence long enough for rank `v` gives exactly `v` ports. -/
theorem length_rankPorts (s : List Nat) (v : Nat) (h : rankStart v + v ≤ s.length) :
    (rankPorts (some s) v).length = v := by
  simp only [rankPorts, List.length_take, List.length_drop]
  omega

/-- Only ranks with a configured port indication are reported. -/
@[req "REQ-38214-5.2.1.4.2-016"]
def reportableRank (configured : List Bool) (v : Nat) : Bool :=
  decide (1 ≤ v) && configured[v - 1]?.getD false

/-! ### Linked delay calibration and joint transmission reports -/

/-- The resource setting of the `cjtc-Dd` report has as many sets as the setting of the linked
`typeII-CJT-r18` report has resources, matched in their order of configuration (the two lists
are given in that order). -/
@[req "REQ-38214-5.2.1.4.2-055" "REQ-38214-5.2.1.4.2-056"]
def linkedSets (setIds resourceIds : List Nat) : Option (List (Nat × Nat)) :=
  if setIds.length = resourceIds.length then
    some (setIds.zip resourceIds)
  else none

theorem length_linkedSets (a b : List Nat) (l : List (Nat × Nat)) (h : linkedSets a b = some l) :
    l.length = a.length := by
  unfold linkedSets at h
  split at h
  · rename_i e
    cases h
    simp only [List.length_zip]
    omega
  · cases h

/-- Whether delay offsets are compensated: always with joint triggering, else by
`delayOffsetCompensation`; if it is configured for several linked reports of one trigger state,
for all of them. -/
@[req "REQ-38214-5.2.1.4.2-057" "REQ-38214-5.2.1.4.2-059"]
def compensates (jointlyTriggered configured : Bool) : Bool := jointlyTriggered || configured

/-- For separately triggered reports with `delayOffsetCompensation`, the CJTC-Dd report whose
values are compensated: the latest one whose last symbol is before the first symbol of the DCI
triggering the `typeII-CJT-r18` report (`reportLastSymbols` lists their last symbols). -/
@[req "REQ-38214-5.2.1.4.2-058"]
def separateTriggerCompensationSource (delayOffsetCompensation : Bool) (reportLastSymbols : List Nat)
    (dciFirstSymbol : Nat) : Option Nat :=
  if delayOffsetCompensation then (reportLastSymbols.filter (· < dciFirstSymbol)).max? else none

/-- Separately triggered, the offsets are those of the latest delay report that ended before
the triggering DCI. -/
def offsetReport (dciStart : Nat) (reportEnds : List Nat) : Option Nat :=
  (reportEnds.filter fun e => decide (e < dciStart)).max?

/-! ### Restrictions of resource pair reports -/

/-- `ri-RestrictionSTRP` applies to a CRI of a single resource, `ri-RestrictionSDM` to a pair:
bit `i` allows `i + 1` layers. -/
@[req "REQ-38214-5.2.1.4.2-150" "REQ-38214-5.2.1.4.2-151" "REQ-38214-5.2.1.4.2-152"]
def singleRankAllowed (strpBitmap v : Nat) : Bool :=
  decide (1 ≤ v) && strpBitmap.testBit (v - 1)

/-- With several resources and `valueOfM`, the restrictions of resource `k` apply to the report
on it. -/
def restrictionOf {α : Type} (perResource : List α) (cri : Nat) : Option α := perResource[cri]?

/-! ### Tests -/

example : rankStart 4 = 6 := by decide
example : rankPorts (some [0, 0, 1, 0, 2, 3]) 3 = [0, 2, 3] := by decide
example : reportableRank [true, false, true] 2 = false := by decide
example : offsetReport 10 [3, 8, 12] = some 8 := by decide

end FiveGLean.TS38214.CsiNonPmi
