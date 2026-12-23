/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 10.4: search space set group switching and PDCCH skipping

Times are in symbols from the start of the reference SCS slots.
-/

namespace FiveGLean.TS38213.Sssg

/-! ### Configuration -/

/-- A Type3 CSS or USS set has a group index from `searchSpaceGroupIdList` or its `-r17` form;
without one the switching procedures do not apply to it. -/
@[req "REQ-38213-10.4-001" "REQ-38213-10.4-002" "REQ-38213-10.4-003" "REQ-38213-10.4-004"]
def groupOf (legacy r17 : Option Nat) : Option Nat := r17.or legacy

theorem groupOf_none : groupOf none none = none := rfl

/-- With `cellGroupsForSwitchList` the procedures apply to each group of cells together. -/
@[req "REQ-38213-10.4-007"]
def switchedCells (groups : Option (List (List Nat))) (cell : Nat) : List Nat :=
  match groups with
  | some gs => (gs.find? (·.contains cell)).getD [cell]
  | none => [cell]

/-- When the group lists are provided the UE starts with group 0. -/
@[req "REQ-38213-10.4-008"]
def initialGroup (provided : Bool) : Option Nat := if provided then some 0 else none

/-! ### Slot boundaries -/

/-- The start of the first slot (or group of `x` slots) that is at least `p` symbols after `t`. -/
def nextBoundary (t p x : Nat) : Nat := (t + p + (14 * x - 1)) / (14 * x) * (14 * x)

theorem nextBoundary_ge (t p x : Nat) (hx : 0 < x) : t + p ≤ nextBoundary t p x := by
  unfold nextBoundary
  have h := Nat.div_add_mod (t + p + (14 * x - 1)) (14 * x)
  have h2 := Nat.mod_lt (t + p + (14 * x - 1)) (show 0 < 14 * x by omega)
  rw [Nat.mul_comm] at h
  omega

theorem nextBoundary_lt (t p x : Nat) (hx : 0 < x) : nextBoundary t p x < t + p + 14 * x := by
  unfold nextBoundary
  have h := Nat.div_mul_le_self (t + p + (14 * x - 1)) (14 * x)
  omega

/-- The slot group length used at `mu`: `X_s` slots for 5 and 6, else one slot. -/
@[req "REQ-38213-10.4-090" "REQ-38213-10.4-091"]
def groupLength (mu xs : Nat) : Nat := if mu = 5 ∨ mu = 6 then xs else 1

/-- The switch back to group 0: after the timer expiry or the end of the channel occupancy,
and not before a skipping duration ends. -/
@[req "REQ-38213-10.4-028" "REQ-38213-10.4-029" "REQ-38213-10.4-089" "REQ-38213-10.4-092"]
def switchBack (timerEnd : Nat) (cotEnd skipEnd : Option Nat) (p mu xs : Nat) : Nat :=
  max (nextBoundary (min timerEnd (cotEnd.getD timerEnd)) p (groupLength mu xs))
    (skipEnd.getD 0)

/-- With a DCI format 2_0 set, the timer expiry or the COT end also leads back to group 0. -/
@[req "REQ-38213-10.4-036" "REQ-38213-10.4-037"]
def switchBackDci20 (timerEnd : Nat) (dci20End : Option Nat) (p mu xs : Nat) : Nat :=
  nextBoundary (min timerEnd (dci20End.getD timerEnd)) p (groupLength mu xs)

/-! ### Timer -/

/-- The timer counts slots of the smallest SCS among the BWPs, and does not change with it. -/
@[req "REQ-38213-10.4-018"]
def referenceMu (mus : List Nat) : Nat := mus.foldl min 6

/-- A scheduling DCI in a slot resets the timer; otherwise it is decremented. -/
@[req "REQ-38213-10.4-086" "REQ-38213-10.4-087" "REQ-38213-10.4-088"]
def timerStep (value initial : Nat) (dciInSlot : Bool) : Nat :=
  if dciInSlot then initial else value - 1

theorem timerStep_le (v i : Nat) (d : Bool) (h : v ≤ i) : timerStep v i d ≤ i := by
  unfold timerStep; split <;> omega

/-- The slot and symbol to start or stop monitoring are determined per serving cell (or the
cells of its group). -/
@[req "REQ-38213-10.4-038"]
def appliesAt (cells : List Nat) (t : Nat) : List (Nat × Nat) := cells.map fun c => (c, t)

/-! ### The PDCCH monitoring adaptation field -/

inductive Action
  | none_
  | skip (duration : Nat)
  | switchTo (group : Nat) (stopOthers setTimer : Bool)
  | reserved
  deriving Repr, DecidableEq

/-- With skipping durations only: a one bit field. -/
@[req "REQ-38213-10.4-039" "REQ-38213-10.4-040" "REQ-38213-10.4-041" "REQ-38213-10.4-042"]
def skipOneBit (durations : List Nat) (field : Fin 2) : Action :=
  match field.val with
  | 0 => .none_
  | _ => match durations[0]? with
    | some d => .skip d
    | none => .reserved

/-- With skipping durations only: a two bit field, the value 3 being reserved for two
durations. -/
@[req "REQ-38213-10.4-043" "REQ-38213-10.4-044" "REQ-38213-10.4-045" "REQ-38213-10.4-046"]
def skipTwoBits (durations : List Nat) (field : Fin 4) : Action :=
  match field.val with
  | 0 => .none_
  | k + 1 => match durations[k]? with
    | some d => .skip d
    | none => .reserved

@[req "REQ-38213-10.4-047"]
theorem skipTwoBits_reserved (a b : Nat) : skipTwoBits [a, b] 3 = .reserved := rfl

/-- With groups only: a one bit field switches to group 0 or 1, stopping the others. -/
@[req "REQ-38213-10.4-048" "REQ-38213-10.4-049" "REQ-38213-10.4-050" "REQ-38213-10.4-051"]
def switchOneBit (field : Fin 2) : Action := .switchTo field.val true (field.val != 0)

/-- With groups only: a two bit field switches to group 0, 1 or 2; 3 is reserved. -/
@[req "REQ-38213-10.4-052" "REQ-38213-10.4-053" "REQ-38213-10.4-054" "REQ-38213-10.4-055"]
def switchTwoBits (field : Fin 4) : Action :=
  if field.val < 3 then .switchTo field.val true (field.val != 0) else .reserved

@[req "REQ-38213-10.4-056"]
theorem switchTwoBits_reserved : switchTwoBits 3 = .reserved := rfl

/-- With both and one duration: 00 and 01 switch, 10 skips, 11 is reserved. -/
@[req "REQ-38213-10.4-057" "REQ-38213-10.4-058" "REQ-38213-10.4-059" "REQ-38213-10.4-060"]
def mixedOne (duration : Nat) (field : Fin 4) : Action :=
  match field.val with
  | 0 => .switchTo 0 true false
  | 1 => .switchTo 1 true true
  | 2 => .skip duration
  | _ => .reserved

@[req "REQ-38213-10.4-061" "REQ-38213-10.4-062"]
theorem mixedOne_values (d : Nat) : mixedOne d 2 = .skip d ∧ mixedOne d 3 = .reserved :=
  ⟨rfl, rfl⟩

/-- With both and two durations: 00 and 01 switch, 10 and 11 skip for the two durations. -/
@[req "REQ-38213-10.4-063" "REQ-38213-10.4-064" "REQ-38213-10.4-065" "REQ-38213-10.4-066"]
def mixedTwo (d1 d2 : Nat) (field : Fin 4) : Action :=
  match field.val with
  | 0 => .switchTo 0 true false
  | 1 => .switchTo 1 true true
  | 2 => .skip d1
  | _ => .skip d2

@[req "REQ-38213-10.4-067"]
theorem mixedTwo_three (d1 d2 : Nat) : mixedTwo d1 d2 3 = .skip d2 := rfl

/-- A switch indication applies at the first slot (or slot group) at least `P_switch` after the
PDCCH. -/
@[req "REQ-38213-10.4-068" "REQ-38213-10.4-069" "REQ-38213-10.4-070"]
def switchStart (pdcchEnd p mu xs : Nat) : Nat := nextBoundary pdcchEnd p (groupLength mu xs)

theorem switchStart_after (t p mu xs : Nat) (h : 0 < xs) : t + p ≤ switchStart t p mu xs := by
  refine nextBoundary_ge _ _ _ ?_
  unfold groupLength; split <;> omega

/-! ### SR and random access -/

/-- With `sr-TriggeredSearchSpaceSwitchGroupId`, a positive SR moves to that group from the
first slot `P_switch` after the PUCCH, on all cells of the cell group, or during the RACH
windows. -/
@[req "REQ-38213-10.4-071" "REQ-38213-10.4-072" "REQ-38213-10.4-073"]
def srGroup (configured : Option Nat) (positiveSr rachWindow : Bool) : Option Nat :=
  if positiveSr ∨ rachWindow then configured else none

/-- Skipping starts at the first slot after the PDCCH. -/
@[req "REQ-38213-10.4-074"]
def skipStart (pdcchEnd : Nat) : Nat := (pdcchEnd / 14 + 1) * 14

theorem skipStart_gt (t : Nat) : t < skipStart t := by
  unfold skipStart; omega

structure Skip where
  srPendingBefore : Bool
  srAfter : Bool
  nackResumption : Bool
  raWindow : Bool
  contentionResolved : Bool
  srCancelled : Bool
  outsideActiveTime : Bool
  deriving Repr

/-- The UE skips unless one of the exceptions holds. -/
@[req "REQ-38213-10.4-075" "REQ-38213-10.4-076" "REQ-38213-10.4-077" "REQ-38213-10.4-082"]
def skips (s : Skip) : Bool :=
  !(s.srPendingBefore || s.srAfter || s.nackResumption || s.outsideActiveTime) &&
    !(s.raWindow || s.contentionResolved || s.srCancelled)

/-- No skipping during the random access windows or contention resolution timer, and resumption
after a successful contention resolution or a cancelled SR. -/
@[req "REQ-38213-10.4-078" "REQ-38213-10.4-079" "REQ-38213-10.4-080" "REQ-38213-10.4-081"]
theorem skips_raWindow (s : Skip) (h : s.raWindow = true ∨ s.contentionResolved = true ∨
    s.srCancelled = true) : skips s = false := by
  unfold skips
  rcases h with h | h | h <;> simp [h]

/-! ### BWP change -/

/-- On a new active BWP the UE resumes monitoring, with group 0 if group indexes are
provided. -/
@[req "REQ-38213-10.4-083" "REQ-38213-10.4-084" "REQ-38213-10.4-085"]
def onNewBwp (groupsProvided : Bool) : Action :=
  if groupsProvided then .switchTo 0 false false else .none_

/-! ### Two indications -/

/-- A second indication within the skipping slot, or within `P_switch` of a switch, is not
expected to differ. -/
@[req "REQ-38213-10.4-093" "REQ-38213-10.4-094" "REQ-38213-10.4-095" "REQ-38213-10.4-096"]
def secondConsistent (first second : Action) (secondSlot firstSlot : Nat) (skipFirst : Bool)
    (pStart : Nat) : Bool :=
  if (skipFirst ∧ secondSlot = firstSlot) ∨ (!skipFirst ∧ secondSlot < pStart) then
    first == second
  else true

@[req "REQ-38213-10.4-097" "REQ-38213-10.4-098"]
theorem secondConsistent_same (a : Action) (s f p : Nat) (k : Bool) :
    secondConsistent a a s f k p = true := by
  unfold secondConsistent; split <;> simp

/-- An indication to skip or switch to group 1 or 2 is not expected before `P_switch` after the
timer expiry. -/
@[req "REQ-38213-10.4-099"]
def indicationAllowed (indicates : Bool) (secondSlot expirySlot p : Nat) : Bool :=
  !indicates || decide (expirySlot + p ≤ secondSlot)

end FiveGLean.TS38213.Sssg
