/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 8.6, 8.6A, 8.6C, 8.6D and 8.6E: active BWP switching delay

Delays are in slots of numerology `µ`. The type 1 or type 2 value depends on the UE
capability `bwp-SwitchingDelay`. Clause 8.6A covers CCA, 8.6C satellite access, 8.6D
air-to-ground and 8.6E RedCap satellite access.
-/

namespace FiveGLean.TS38133.BwpSwitching

/-! ## Tables 8.6.2-1, 8.6A.2-1, 8.6C.2-1 and 8.6D.2-1 -/

/-- `T_BWPswitchDelay` in slots as `(µ, type 1, type 2)`. -/
def table : List (Nat × Nat × Nat) :=
  [(0, 1, 3), (1, 2, 5), (2, 3, 9), (3, 6, 18), (5, 20, 65), (6, 39, 129)]

/-- Highest numerology of each clause: all of the table in 8.6, up to 120 kHz in 8.6A, up to
60 kHz in 8.6C and 8.6D. -/
inductive Variant | nr | cca | ntn | atg
  deriving DecidableEq, Repr

def maxMu : Variant → Nat
  | .nr => 6
  | .cca => 3
  | .ntn => 2
  | .atg => 2

def switchDelay (v : Variant) (type2 : Bool) (mu : Nat) : Option Nat :=
  if maxMu v < mu then none else (table.lookup mu).map fun p => if type2 then p.2 else p.1

theorem type1_le_type2 : table.all (fun p => p.2.1 ≤ p.2.2) = true := by decide

/-- A change of SCS uses the smaller one. -/
def delayNumerology (muBefore muAfter : Nat) : Nat := min muBefore muAfter

@[req "REQ-38133-8.6.1-001" "REQ-38133-8.6A.1-001" "REQ-38133-8.6C.1-001"
  "REQ-38133-8.6D.1-001"]
def completedInTime (v : Variant) (type2 : Bool) (mu usedSlots : Nat) : Bool :=
  match switchDelay v type2 mu with
  | some d => decide (usedSlots ≤ d)
  | none => false

@[req "REQ-38133-8.6E.1-001"]
def redCapNtnCompletedInTime (type2 : Bool) (mu usedSlots : Nat) : Bool :=
  completedInTime .ntn type2 mu usedSlots

/-! ## DCI and timer based switching -/

/-- The first slot in which the UE can use the new BWP: after `T_BWPswitchDelay + Y` slots
from the start of slot `n`. -/
def firstUsableSlot (n delay y : Nat) : Nat := n + delay + y

@[req "REQ-38133-8.6.2-001" "REQ-38133-8.6A.2-001" "REQ-38133-8.6C.2-001"
  "REQ-38133-8.6D.2-001"]
def dciSwitchSlot (n delay y : Nat) : Nat := firstUsableSlot n delay y

theorem dci_switch_after (n d y : Nat) : n + d ≤ dciSwitchSlot n d y := by
  unfold dciSwitchSlot firstUsableSlot; omega

/-- `Y = 0` for a same-carrier DCI; otherwise it counts in the smallest SCS of the scheduling
and scheduled cells. -/
def yNumerology (schedulingMu beforeMu afterMu : Nat) : Nat :=
  min schedulingMu (min beforeMu afterMu)

@[req "REQ-38133-8.6.2-002" "REQ-38133-8.6A.2-002" "REQ-38133-8.6C.2-002"
  "REQ-38133-8.6D.2-002"]
def delayAndYNumerology (schedulingMu beforeMu afterMu : Nat) : Nat :=
  yNumerology schedulingMu beforeMu afterMu

/-- With both cells in FR2-2, `Y` and `X` follow 120 kHz (`µ = 3`). -/
@[req "REQ-38133-8.6.2-003" "REQ-38133-8.6.2-011" "REQ-38133-8.6.2A.1-006"
  "REQ-38133-8.6.2A.1-012"]
def fr22Numerology (bothFr22 : Bool) (otherwise : Nat) : Nat :=
  if bothFr22 then 3 else otherwise

/-- A timer switch starts in the first slot of the first (half-)subframe after
`bwp-InactivityTimer` expires. `slotsPerUnit` is the number of slots of a subframe (FR1) or
half-subframe (FR2). -/
def timerStartSlot (expirySlot slotsPerUnit : Nat) : Nat :=
  (expirySlot / slotsPerUnit + 1) * slotsPerUnit

@[req "REQ-38133-8.6.2-004" "REQ-38133-8.6A.2-003" "REQ-38133-8.6C.2-003"
  "REQ-38133-8.6D.2-003"]
def timerSwitchStart (expirySlot slotsPerUnit : Nat) : Nat :=
  timerStartSlot expirySlot slotsPerUnit

theorem timer_start_after (e u : Nat) (h : 0 < u) : e < timerSwitchStart e u := by
  have := Nat.lt_div_mul_add (a := e) h
  unfold timerSwitchStart timerStartSlot
  rw [Nat.add_mul, Nat.one_mul]
  exact this

@[req "REQ-38133-8.6.2-005" "REQ-38133-8.6A.2-004" "REQ-38133-8.6C.2-004"
  "REQ-38133-8.6D.2-004"]
def requiredDelay (v : Variant) (type2 : Bool) (muBefore muAfter : Nat) : Option Nat :=
  switchDelay v type2 (delayNumerology muBefore muAfter)

/-! ## TCI states around the switch -/

/-- Without the TCI information of the new BWP the old states are used until the delay of the
MAC CE that updates them (clause 8.10 or its variant) has passed. -/
def tciInUse (hasNewInfo : Bool) (slot macCeReadySlot : Nat) (old new : List Nat) :
    List Nat :=
  if hasNewInfo || decide (macCeReadySlot ≤ slot) then new else old

@[req "REQ-38133-8.6.2-006" "REQ-38133-8.6.2-007" "REQ-38133-8.6.2-008"
  "REQ-38133-8.6.2-009"]
def dciTci (hasNewInfo : Bool) (slot ready : Nat) (old new : List Nat) : List Nat :=
  tciInUse hasNewInfo slot ready old new

@[req "REQ-38133-8.6.2A.1-007" "REQ-38133-8.6.2A.1-008" "REQ-38133-8.6.2A.1-009"
  "REQ-38133-8.6.2A.1-010"]
def multiCcTci (hasNewInfo : Bool) (slot ready : Nat) (old new : List Nat) : List Nat :=
  tciInUse hasNewInfo slot ready old new

@[req "REQ-38133-8.6.2B.1-002" "REQ-38133-8.6.2B.1-003" "REQ-38133-8.6.2B.1-004"
  "REQ-38133-8.6.2B.1-005"]
def timerMultiCcTci (hasNewInfo : Bool) (slot ready : Nat) (old new : List Nat) : List Nat :=
  tciInUse hasNewInfo slot ready old new

@[req "REQ-38133-8.6.2B.2-002" "REQ-38133-8.6.2B.2-003" "REQ-38133-8.6.2B.2-004"
  "REQ-38133-8.6.2B.2-005"]
def nonSimultaneousTci (hasNewInfo : Bool) (slot ready : Nat) (old new : List Nat) :
    List Nat :=
  tciInUse hasNewInfo slot ready old new

@[req "REQ-38133-8.6A.2-005" "REQ-38133-8.6A.2-006" "REQ-38133-8.6A.2-007"]
def ccaTci (hasNewInfo : Bool) (slot ready : Nat) (old new : List Nat) : List Nat :=
  tciInUse hasNewInfo slot ready old new

@[req "REQ-38133-8.6C.2-005" "REQ-38133-8.6C.2-006" "REQ-38133-8.6C.2-007"]
def ntnTci (hasNewInfo : Bool) (slot ready : Nat) (old new : List Nat) : List Nat :=
  tciInUse hasNewInfo slot ready old new

@[req "REQ-38133-8.6D.2-005" "REQ-38133-8.6D.2-006" "REQ-38133-8.6D.2-007"
  "REQ-38133-8.6D.2-008"]
def atgTci (hasNewInfo : Bool) (slot ready : Nat) (old new : List Nat) : List Nat :=
  tciInUse hasNewInfo slot ready old new

@[req "REQ-38133-8.6D.2A.1-006" "REQ-38133-8.6D.2A.1-007" "REQ-38133-8.6D.2A.1-008"
  "REQ-38133-8.6D.2A.1-009"]
def atgMultiCcTci (hasNewInfo : Bool) (slot ready : Nat) (old new : List Nat) : List Nat :=
  tciInUse hasNewInfo slot ready old new

@[req "REQ-38133-8.6D.2B.1-002" "REQ-38133-8.6D.2B.1-003" "REQ-38133-8.6D.2B.1-004"
  "REQ-38133-8.6D.2B.1-005"]
def atgTimerMultiCcTci (hasNewInfo : Bool) (slot ready : Nat) (old new : List Nat) :
    List Nat :=
  tciInUse hasNewInfo slot ready old new

@[req "REQ-38133-8.6D.2B.2-002" "REQ-38133-8.6D.2B.2-003" "REQ-38133-8.6D.2B.2-004"
  "REQ-38133-8.6D.2B.2-005"]
def atgNonSimultaneousTci (hasNewInfo : Bool) (slot ready : Nat) (old new : List Nat) :
    List Nat :=
  tciInUse hasNewInfo slot ready old new

/-! ## Dormant BWPs -/

/-- `T_dormantBWPswitchDelay`: `X` more slots, and `Z` (one slot of the indicating cell) when
the indication comes after the first three symbols of a slot. -/
def dormantDelay (delay x z : Nat) (inFirstThreeSymbols : Bool) : Nat :=
  if inFirstThreeSymbols then delay + x else delay + x + z

theorem dormant_at_least (d x z : Nat) (b : Bool) : d ≤ dormantDelay d x z b := by
  cases b <;> simp [dormantDelay] <;> omega

@[req "REQ-38133-8.6.2-010" "REQ-38133-8.6A.2-008" "REQ-38133-8.6C.2-008"
  "REQ-38133-8.6D.2-009"]
def dormantSwitchDelay (delay x z : Nat) (inFirstThreeSymbols : Bool) : Nat :=
  dormantDelay delay x z inFirstThreeSymbols

@[req "REQ-38133-8.6.2-012" "REQ-38133-8.6A.2-009" "REQ-38133-8.6C.2-009"
  "REQ-38133-8.6D.2-010"]
def dormantCsiRsSlot (n dormantDelaySlots : Nat) : Nat := n + dormantDelaySlots

/-! ## Several component carriers -/

/-- `T_MultipleBWPswitchDelay = T_BWPswitchDelay + D (N - 1) + D1 (N1 - 1)`: `N`
non-dormant and `N1` dormant switches. -/
def multipleDelay (delay d n d1 n1 : Nat) : Nat := delay + d * (n - 1) + d1 * (n1 - 1)

theorem multiple_single (delay d d1 : Nat) : multipleDelay delay d 1 d1 1 = delay := by
  simp [multipleDelay]

@[req "REQ-38133-8.6.2A.1-001" "REQ-38133-8.6.2A.1-002" "REQ-38133-8.6D.2A.1-001"
  "REQ-38133-8.6D.2A.1-002"]
def multiSwitchSlot (firstRequest delay d n d1 n1 y : Nat) : Nat :=
  firstUsableSlot firstRequest (multipleDelay delay d n d1 n1) y

/-- `T_BWPswitchDelay` is taken at the smallest SCS of all involved carriers. -/
def smallestNumerology (mus : List Nat) : Nat := mus.foldl min 6

@[req "REQ-38133-8.6.2A.1-003" "REQ-38133-8.6.2A.1-004" "REQ-38133-8.6D.2A.1-003"
  "REQ-38133-8.6D.2A.1-004"]
def multiDelayNumerology (mus : List Nat) : Nat := smallestNumerology mus

@[req "REQ-38133-8.6.2A.1-005" "REQ-38133-8.6D.2A.1-005"]
def d1Valid (d d1 : Nat) : Bool := decide (d1 ≤ d)

@[req "REQ-38133-8.6.2A.1-011" "REQ-38133-8.6D.2A.1-010"]
def multiDormantDelay (multiple x z : Nat) (inFirstThreeSymbols : Bool) : Nat :=
  dormantDelay multiple x z inFirstThreeSymbols

@[req "REQ-38133-8.6.2B.1-001" "REQ-38133-8.6D.2B.1-001"]
def multiTimerStart (earliestExpirySlot slotsPerUnit : Nat) : Nat :=
  timerStartSlot earliestExpirySlot slotsPerUnit

@[req "REQ-38133-8.6.2B.2-001" "REQ-38133-8.6D.2B.2-001"]
def nonSimultaneousSlot (n delay : Nat) : Nat := firstUsableSlot n delay 0

/-! ## RRC based switching -/

/-- `T_BWPswitchDelayRRC`, in ms. -/
def bwpRrcMs : Nat := 6

/-- Usable after `(T_RRCprocessingDelay + T_BWPswitchDelayRRC) / NR slot length` slots, at the
smaller SCS, from the start of the last slot of the PDSCH carrying the command. -/
def rrcSwitchSlot (n mu rrcProcessingMs : Nat) : Nat :=
  n + (rrcProcessingMs + bwpRrcMs) * 2 ^ mu

@[req "REQ-38133-8.6.3-001" "REQ-38133-8.6A.3-001" "REQ-38133-8.6C.3-001"
  "REQ-38133-8.6D.3-001"]
def rrcSwitchSlotSingle (n mu rrcProcessingMs : Nat) : Nat := rrcSwitchSlot n mu rrcProcessingMs

@[req "REQ-38133-8.6.3A.1-001" "REQ-38133-8.6D.3A.1-001"]
def rrcSwitchSlotMultiple (n mu rrcProcessingMs : Nat) : Nat :=
  rrcSwitchSlot n mu rrcProcessingMs

@[req "REQ-38133-8.6.3A.2-001"]
def rrcSwitchSlotNonSimultaneous (n mu rrcProcessingMs : Nat) : Nat :=
  rrcSwitchSlot n mu rrcProcessingMs

/-- Cells for which the multiple carrier RRC clause applies to a change of configuration. -/
inductive CellKind | spcell | scell
  deriving DecidableEq, Repr

/-- SCells qualify unless `firstActiveDownlinkBWP-Id` or `firstActiveUplinkBWP-Id` changes. -/
@[req "REQ-38133-8.6.3A-001" "REQ-38133-8.6.3A-002" "REQ-38133-8.6.3A-003"]
def rrcMultiApplies (c : CellKind) (changesFirstActiveBwp : Bool) : Bool :=
  c == .spcell || !changesFirstActiveBwp

@[req "REQ-38133-8.6D.3A-001" "REQ-38133-8.6D.3A-002" "REQ-38133-8.6D.3A-003"]
def atgRrcMultiApplies (c : CellKind) (changesFirstActiveDl : Bool) : Bool :=
  rrcMultiApplies c changesFirstActiveDl

/-! ## Consistent uplink CCA failure -/

/-- PRACH on the new uplink BWP from the first slot after `n + T_BWPswitchDelay + 1`. -/
@[req "REQ-38133-8.6.4-001" "REQ-38133-8.6.4-002"]
def prachReadySlot (n delay : Nat) : Nat := n + delay + 1

@[req "REQ-38133-8.6.4-003"]
def ulSwitchDelay (type2 : Bool) (mu : Nat) : Option Nat := switchDelay .nr type2 mu

/-! ## RedCap satellite access -/

@[req "REQ-38133-8.6E.2-001" "REQ-38133-8.6E.3-001"]
def redCapNtnClauses : List String := ["8.6C.2", "8.6C.3"]

example : switchDelay .nr true 6 = some 129 := by decide
example : switchDelay .ntn false 3 = none := by decide
example : timerSwitchStart 5 2 = 6 := by decide

end FiveGLean.TS38133.BwpSwitching
