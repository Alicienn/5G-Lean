/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.PdschRepetition

/-!
# TS 38.214 clause 6.1.2.1: two SRS resource sets over PUSCH repetitions

The SRS resource set indicator selects which of the two SRS resource sets each repetition uses,
which indicated TCI state goes with it, and where an aperiodic CSI report is sent.
-/

namespace FiveGLean.TS38214.PuschSrsAssoc

open FiveGLean.TS38214.PdschRepetition (TciMapping tciOfOccasion)

/-- The codepoints of the SRS resource set indicator. -/
inductive Indicator where
  | c00 | c01 | c10 | c11
  deriving DecidableEq, Repr

/-- The two SRS resource sets. -/
inductive SrsSet where
  | first | second
  deriving DecidableEq, Repr

def SrsSet.other : SrsSet → SrsSet
  | .first => .second
  | .second => .first

/-- The set of slot `i` of `K` with codepoint `10` or `11`, before swapping: alternating for
`K = 2` or `cyclicMapping`, in pairs for `sequentialMapping`. -/
@[req "REQ-38214-6.1.2.1-203" "REQ-38214-6.1.2.1-204" "REQ-38214-6.1.2.1-205"]
def pattern (m : TciMapping) (k i : Nat) : SrsSet :=
  if (tciOfOccasion (if k = 2 then .cyclic else m) i).val = 0 then .first else .second

/-- The set associated with slot `i`: one set for all slots, or the pattern, which `11` starts
with the second set. -/
@[req "REQ-38214-6.1.2.1-199" "REQ-38214-6.1.2.1-200" "REQ-38214-6.1.2.1-201"
  "REQ-38214-6.1.2.1-202"]
def setOfSlot (ind : Indicator) (m : TciMapping) (k i : Nat) : SrsSet :=
  match ind with
  | .c00 => .first
  | .c01 => .second
  | .c10 => pattern m k i
  | .c11 => (pattern m k i).other

/-- Codepoint `11` uses the other set in every slot than `10`. -/
@[req "REQ-38214-6.1.2.1-206" "REQ-38214-6.1.2.1-207" "REQ-38214-6.1.2.1-208"
  "REQ-38214-6.1.2.1-209"]
theorem setOfSlot_11 (m : TciMapping) (k i : Nat) :
    setOfSlot .c11 m k i = (setOfSlot .c10 m k i).other := rfl

/-- The pattern repeats every four slots. -/
theorem pattern_period (m : TciMapping) (k i : Nat) : pattern m k (i + 4) = pattern m k i := by
  have : ∀ m', (tciOfOccasion m' (i + 4)).val = (tciOfOccasion m' i).val := by
    intro m'
    cases m' <;> simp only [tciOfOccasion] <;> omega
  simp only [pattern, this]

/-- The indicated joint or UL TCI state follows the SRS resource set of the occasion. -/
@[req "REQ-38214-6.1.2.1-212" "REQ-38214-6.1.2.1-214"]
def tciState {α : Type} (states : α × α) (s : SrsSet) : α :=
  match s with
  | .first => states.1
  | .second => states.2

/-! ### Aperiodic CSI on the repetitions -/

/-- The repetitions that carry the CSI report of a type A transmission with a transport block,
given the first repetition of each set: both of them with `ap-CSI-MultiplexingMode` when no
other UCI is multiplexed, the first OCC group with OCC, else the first one. -/
@[req "REQ-38214-6.1.2.1-245" "REQ-38214-6.1.2.1-246" "REQ-38214-6.1.2.1-247"]
def csiOccasions (multiplexingMode otherUci occ : Bool) (firstSet secondSet : Nat)
    (occGroup : List Nat) : List Nat :=
  if multiplexingMode && !otherUci then [firstSet, secondSet]
  else if occ then occGroup
  else [0]

/-- TB processing over multiple slots sends the report on the first slot only. -/
@[req "REQ-38214-6.1.2.1-248"]
def tbomsCsiSlot : Nat := 0

/-- With repetition type B the report is sent on the two first actual repetitions of the sets
only if both have the same number of symbols. -/
@[req "REQ-38214-6.1.2.1-250" "REQ-38214-6.1.2.1-251"]
def csiOccasionsTypeB (multiplexingMode otherUci : Bool) (firstLen secondLen : Nat)
    (firstSet secondSet : Nat) : List Nat :=
  if multiplexingMode && !otherUci && firstLen == secondLen then [firstSet, secondSet]
  else [0]

/-- Without a transport block the report is sent on the first occasion, or on the first two. -/
@[req "REQ-38214-6.1.2.1-254" "REQ-38214-6.1.2.1-255"]
def csiOnlyOccasions (multiplexingMode otherUci : Bool) : List Nat :=
  if multiplexingMode && !otherUci then [0, 1] else [0]

/-! ### Tests -/

example : (List.range 8).map (setOfSlot .c10 .sequential 8) =
    [.first, .first, .second, .second, .first, .first, .second, .second] := by decide
example : (List.range 2).map (setOfSlot .c11 .sequential 2) = [.second, .first] := by decide

end FiveGLean.TS38214.PuschSrsAssoc
