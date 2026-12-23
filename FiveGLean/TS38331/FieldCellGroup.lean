/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 6.3.2: cell group and MAC cell group configuration fields

Constraints on the simultaneous update lists of serving cells and on delay
status reporting, and what the UE does with the fields of `CellGroupConfig`
and `MAC-CellGroupConfig` or their absence.
-/

namespace FiveGLean.TS38331.FieldCg

open FiveGLean.Spec

/-! ## Simultaneous update lists -/

/-- Two lists of serving cell indexes share no cell. -/
@[req "REQ-38331-6.3.2-038" "REQ-38331-6.3.2-040" "REQ-38331-6.3.2-042"]
def disjoint (a b : List Nat) : Bool := a.all fun c => !b.contains c

/-- All the lists of a set are pairwise disjoint. -/
def pairwiseDisjoint : List (List Nat) → Bool
  | [] => true
  | l :: rest => rest.all (disjoint l) && pairwiseDisjoint rest

theorem disjoint_spec (a b : List Nat) (h : disjoint a b = true) : ∀ c ∈ a, c ∉ b := by
  intro c hc
  simpa using List.all_eq_true.mp h c hc

/-- A serving cell with the number of distinct `coresetPoolIndex` values of its
bandwidth parts. -/
structure Cell where
  index : Nat
  poolIndexValues : Nat
  deriving Repr, DecidableEq

/-- No cell with two pool index values in the listed cells. -/
@[req "REQ-38331-6.3.2-039" "REQ-38331-6.3.2-041"]
def singlePool (cells : List Cell) (list : List Nat) : Bool :=
  cells.all fun c => !list.contains c.index || c.poolIndexValues < 2

/-- The cells of one list have the same number of pool index values. -/
@[req "REQ-38331-6.3.2-043"]
def samePoolCount (cells : List Cell) (list : List Nat) : Bool :=
  let listed := cells.filter fun c => list.contains c.index
  listed.all fun c => listed.all fun d => c.poolIndexValues == d.poolIndexValues

theorem single_pool_is_same_count (cells : List Cell) (list : List Nat)
    (h : samePoolCount cells list = true) (c d : Cell) (hc : c ∈ cells) (hd : d ∈ cells)
    (hcl : list.contains c.index = true) (hdl : list.contains d.index = true) :
    c.poolIndexValues = d.poolIndexValues := by
  have hc' : c ∈ cells.filter fun c => list.contains c.index := List.mem_filter.mpr ⟨hc, hcl⟩
  have hd' : d ∈ cells.filter fun c => list.contains c.index := List.mem_filter.mpr ⟨hd, hdl⟩
  simpa using List.all_eq_true.mp (List.all_eq_true.mp h c hc') d hd'

/-- The state list matches `servCellIndexList` in size. -/
@[req "REQ-38331-6.3.2-051"]
def sameSize {α β : Type} (a : List α) (b : List β) : Bool := a.length == b.length

/-! ## Uplink transmit switching and autonomous gaps -/

/-- Slots of the validity period over which autonomous denial is counted. -/
@[req "REQ-38331-6.3.2-035"]
def denialAllowed (deniedSlots : List Bool) (validity maximum : Nat) : Bool :=
  ((deniedSlots.take validity).filter id).length ≤ maximum

inductive F1cPath where
  | lte
  | nr
  | both
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-036" "REQ-38331-6.3.2-037"]
def f1cTransfer (configured : Option F1cPath) (dualConnectivity : Bool) : Option F1cPath :=
  if dualConnectivity then configured else none

structure UplinkSwitching where
  configuredPorts : Nat
  nonCodebook : Bool
  deriving Repr, DecidableEq

/-- Without the field, one uplink uses one antenna port and no non-codebook
MIMO. -/
@[req "REQ-38331-6.3.2-044"]
def defaultSwitchingSide (s : UplinkSwitching) : Bool := s.configuredPorts == 1 && !s.nonCodebook

/-! ## Handover and SCG deactivation fields -/

/-- With `bfd-and-RLM` the deactivated SCG is still monitored, and beam failure
recovery is not configured there. -/
@[req "REQ-38331-6.3.2-045"]
def bfdAndRlmValid (bfdAndRlm beamFailureConfigured : Bool) : Bool :=
  !bfdAndRlm || !beamFailureConfigured

/-- What a handover without RACH brings. -/
structure RachLess where
  beam : Option Nat := none
  timingAdvance : Option Nat := none
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-046" "REQ-38331-6.3.2-047" "REQ-38331-6.3.2-048" "REQ-38331-6.3.2-049"]
def rachLessValid (inReconfiguration : Bool) (r : RachLess) : Bool :=
  !inReconfiguration || (r.beam.isSome && r.timingAdvance.isSome)

@[req "REQ-38331-6.3.2-050"]
def srAtCellSwitch (idInCommand : Option Nat) (configured : List Nat) : Option Nat :=
  idInCommand.filter configured.contains

/-! ## SCells, measurement gaps and DRX groups -/

@[req "REQ-38331-6.3.2-052" "REQ-38331-6.3.2-053"]
def gapActivation (preconfigured networkControlled : Bool) : Option Bool :=
  if preconfigured then some networkControlled else none

/-- The gap bit of a gap that is not preconfigured is ignored. -/
theorem bit_ignored (n : Bool) : gapActivation false n = none := rfl

inductive SCellState where
  | activated
  | deactivated
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-054"]
def initialScellState (activatedFlag : Bool) : SCellState :=
  if activatedFlag then .activated else .deactivated

/-- Cells of one DRX group are all in one frequency range, the other group in
the other one. -/
@[req "REQ-38331-6.3.2-055"]
def drxGroupsValid (default secondary : List Bool) : Bool :=
  default.all (fun fr2 => secondary.all fun fr2' => fr2 != fr2')

/-- The secondary group flag goes with its configuration. -/
@[req "REQ-38331-6.3.2-056" "REQ-38331-6.3.2-057"]
def secondaryGroupFlag (groupConfigured added stored : Bool) : Bool :=
  groupConfigured && (added || stored)

/-! ## MAC cell group -/

/-- One scheduling request configuration per failure detection set. -/
@[req "REQ-38331-6.3.2-180" "REQ-38331-6.3.2-181"]
def bfrSchedulingRequest (set1 set2 : Nat) (failedSet : Bool) : Nat :=
  if failedSet then set1 else set2

/-- With enhanced skipping, the number of repetitions of the grant is used. -/
@[req "REQ-38331-6.3.2-182"]
def repetitionNumber (enhancedSkip : Bool) (grant configured : Nat) : Nat :=
  if enhancedSkip then grant else configured

@[req "REQ-38331-6.3.2-183"]
def preemptiveBsrAllowed (iabMt flag : Bool) : Bool := iabMt && flag

inductive HarqFeedback where
  | dciDecides
  | enabled
  | disabled
  deriving Repr, DecidableEq

/-- HARQ feedback for MBS multicast. -/
@[req "REQ-38331-6.3.2-184" "REQ-38331-6.3.2-185" "REQ-38331-6.3.2-186"]
def providesFeedback (mode : HarqFeedback) (dciEnables : Bool) : Bool :=
  match mode with
  | .dciDecides => dciEnables
  | .enabled => true
  | .disabled => false

/-- Delay status reporting thresholds: one of them reaches the remaining time
threshold, and groups with such a threshold also have the list. -/
structure Lcg where
  thresholds : List Nat := []
  remainingTime : Option Nat := none
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-187"]
def thresholdReaches (g : Lcg) : Bool :=
  g.thresholds.isEmpty || g.remainingTime.all fun t => g.thresholds.any (t ≤ ·)

@[req "REQ-38331-6.3.2-188"]
def listsEverywhere (groups : List Lcg) : Bool :=
  groups.all (fun g => g.thresholds.isEmpty)
    || groups.all fun g => !g.remainingTime.isSome || !g.thresholds.isEmpty

@[req "REQ-38331-6.3.2-189"]
def statusOrder (nonDelayFirst : Bool) (delayData nonDelayData : Nat) : List Nat :=
  if nonDelayFirst then [nonDelayData, delayData] else [delayData, nonDelayData]

/-! ## Examples -/

#guard disjoint [1, 2] [3]
#guard !disjoint [1, 2] [2]
#guard providesFeedback .enabled false
#guard rachLessValid false {}
#guard !rachLessValid true {}

end FiveGLean.TS38331.FieldCg
