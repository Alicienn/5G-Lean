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
@[req "REQ-38331-6.3.2-038" "REQ-38331-6.3.2-040"]
def disjoint (a b : List Nat) : Bool := a.all fun c => !b.contains c

/-- All the lists of a set are pairwise disjoint: different lists contain no
serving cell in common. -/
@[req "REQ-38331-6.3.2-042"]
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

inductive MrDc where
  | enDc
  | nrDc
  deriving Repr, DecidableEq

/-- The F1-C transfer path of an IAB-MT: `f1c-TransferPath` in EN-DC and
`f1c-TransferPathNRDC` in NR-DC. -/
@[req "REQ-38331-6.3.2-036" "REQ-38331-6.3.2-037"]
def f1cPath (mode : MrDc) (enDcField nrDcField : Option F1cPath) : Option F1cPath :=
  match mode with
  | .enDc => enDcField
  | .nrDc => nrDcField

structure UplinkSwitching where
  configuredPorts : Nat
  nonCodebook : Bool
  deriving Repr, DecidableEq

/-- Without `uplinkTxSwitching-2T-Mode`, one of the uplinks configured with
`uplinkTxSwitching` uses at most one antenna port on its SRS resources and no
non-codebook MIMO. -/
@[req "REQ-38331-6.3.2-044"]
def oneTxSideValid (twoTxMode : Bool) (switching : List UplinkSwitching) : Bool :=
  twoTxMode || switching.isEmpty
    || switching.any fun s => decide (s.configuredPorts ≤ 1) && !s.nonCodebook

/-! ## Handover and SCG deactivation fields -/

inductive Monitoring where
  | rlm
  | bfd
  deriving Repr, DecidableEq

/-- With `bfd-and-RLM`, the UE performs RLM and BFD on the PSCell of a
deactivated SCG, and `beamFailure` is not configured in the radio link monitoring
of the downlink BWP on which it detects beam failure (`none`: not a valid
configuration). -/
@[req "REQ-38331-6.3.2-045"]
def deactivatedScgMonitoring (bfdAndRlm beamFailureConfigured : Bool) :
    Option (List Monitoring) :=
  if bfdAndRlm then (if beamFailureConfigured then none else some [.rlm, .bfd]) else some []

/-- What a handover without RACH brings. -/
structure RachLess where
  beam : Option Nat := none
  timingAdvance : Option Nat := none
  deriving Repr, DecidableEq

/-- `targetNTA` is configured in every `rach-LessHO` of an
`RRCReconfiguration`. -/
@[req "REQ-38331-6.3.2-048"]
def rachLessValid (inReconfiguration : Bool) (r : RachLess) : Bool :=
  !inReconfiguration || r.timingAdvance.isSome

@[req "REQ-38331-6.3.2-050"]
def srAtCellSwitch (idInCommand : Option Nat) (configured : List Nat) : Option Nat :=
  idInCommand.filter configured.contains

/-! ## SCells, measurement gaps and DRX groups -/

inductive GapMechanism where
  | networkControlled
  | autonomous
  deriving Repr, DecidableEq

/-- How a preconfigured measurement gap is activated and deactivated, depending
on whether `preConfGapStatus` is configured (on the BWP or the SCell). The bit
of a gap that is not preconfigured is ignored (`gapStatusBit`). -/
@[req "REQ-38331-6.3.2-012" "REQ-38331-6.3.2-052"]
def gapMechanism (preconfigured statusConfigured : Bool) : Option GapMechanism :=
  if preconfigured then some (if statusConfigured then .networkControlled else .autonomous)
  else none

/-- A gap that is not preconfigured follows neither mechanism. -/
theorem no_mechanism_unless_preconfigured (n : Bool) : gapMechanism false n = none := rfl

/-- The bit of one measurement gap in `preConfGapStatus`, which the UE ignores
unless the gap is a pre-configured one. -/
@[req "REQ-38331-6.3.2-013" "REQ-38331-6.3.2-053"]
def gapStatusBit (preconfigured bit : Bool) : Option Bool :=
  if preconfigured then some bit else none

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

/-- The scheduling request configuration used when a beam failure is detected
on one failure detection set and not on the other: `schedulingRequestID-BFR` for
set one, `schedulingRequestID-BFR2` for set two. -/
@[req "REQ-38331-6.3.2-180" "REQ-38331-6.3.2-181"]
def bfrSchedulingRequest (bfr bfr2 : Nat) (failed1 failed2 : Bool) : Option Nat :=
  if failed1 && !failed2 then some bfr
  else if failed2 && !failed1 then some bfr2
  else none

/-- With enhanced uplink skipping, `REPETITION_NUMBER` of the uplink grant is
one. -/
@[req "REQ-38331-6.3.2-182"]
def repetitionNumber (enhancedSkip : Bool) (indicated : Nat) : Nat :=
  if enhancedSkip then 1 else indicated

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
