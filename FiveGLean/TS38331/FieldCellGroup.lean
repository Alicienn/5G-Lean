/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38133.GapConfiguration
import FiveGLean.TS38323.Dsr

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
def disjoint (a b : List Nat) : Bool := a.all fun c => !b.contains c

/-- All the lists of a set are pairwise disjoint: different lists contain no
serving cell in common. -/
def pairwiseDisjoint : List (List Nat) → Bool
  | [] => true
  | l :: rest => rest.all (disjoint l) && pairwiseDisjoint rest

/-- `simultaneousSpatial-UpdatedList1` and `-List2` share no serving cell. -/
@[req "REQ-38331-6.3.2-038"]
def spatialUpdatedListsValid (spatialUpdatedList1 spatialUpdatedList2 : List Nat) : Bool :=
  disjoint spatialUpdatedList1 spatialUpdatedList2

/-- `simultaneousTCI-UpdateList1` and `-List2` share no serving cell. -/
@[req "REQ-38331-6.3.2-040"]
def tciUpdateListsValid (tciUpdateList1 tciUpdateList2 : List Nat) : Bool :=
  disjoint tciUpdateList1 tciUpdateList2

/-- The four `simultaneousU-TCI-UpdateList`s share no serving cell. -/
@[req "REQ-38331-6.3.2-042"]
def uTciUpdateListsValid (uTciUpdateList1 uTciUpdateList2 uTciUpdateList3
    uTciUpdateList4 : List Nat) : Bool :=
  pairwiseDisjoint [uTciUpdateList1, uTciUpdateList2, uTciUpdateList3, uTciUpdateList4]

theorem disjoint_spec (a b : List Nat) (h : disjoint a b = true) : ∀ c ∈ a, c ∉ b := by
  intro c hc
  simpa using List.all_eq_true.mp h c hc

/-- A serving cell with, for each of its bandwidth parts, the `coresetPoolIndex`
values of the CORESETs of that bandwidth part. -/
structure Cell where
  index : Nat
  bwpPoolValues : List (List Nat)
  deriving Repr, DecidableEq

/-- No listed cell has a bandwidth part with two different `coresetPoolIndex`
values. -/
@[req "REQ-38331-6.3.2-039" "REQ-38331-6.3.2-041"]
def singlePool (cells : List Cell) (list : List Nat) : Bool :=
  cells.all fun c =>
    !list.contains c.index || c.bwpPoolValues.all fun values => values.eraseDups.length < 2

-- One value in each bandwidth part is allowed, even when the two values differ.
#guard singlePool [⟨1, [[0], [1]]⟩] [1]
#guard !singlePool [⟨1, [[0], [0, 1]]⟩] [1]

/-- The bandwidth parts of the cells of one list have the same number of
`coresetPoolIndex` values. -/
@[req "REQ-38331-6.3.2-043"]
def samePoolCount (cells : List Cell) (list : List Nat) : Bool :=
  let counts := (cells.filter fun c => list.contains c.index).flatMap fun c =>
    c.bwpPoolValues.map (·.eraseDups.length)
  counts.all fun n => counts.all (n == ·)

#guard samePoolCount [⟨1, [[0], [1]]⟩, ⟨2, [[1]]⟩] [1, 2]
#guard !samePoolCount [⟨1, [[0]]⟩, ⟨2, [[0, 1]]⟩] [1, 2]

def sameSize {α β : Type} (a : List α) (b : List β) : Bool := a.length == b.length

/-- `IntraBandCC-Combination` has the size of `servCellIndexList`. -/
@[req "REQ-38331-6.3.2-051"]
def intraBandCcCombinationValid {α β : Type} (intraBandCcCombination : List α)
    (servCellIndexList : List β) : Bool :=
  sameSize intraBandCcCombination servCellIndexList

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

/-- Without `uplinkTxSwitching-2T-Mode`, there is one uplink, or one uplink
band in the intra-band case, configured with `uplinkTxSwitching` whose uplinks
all use at most one antenna port on their SRS resources and no non-codebook
MIMO. Each element of `uplinksOrBands` lists the uplinks of one such side. -/
@[req "REQ-38331-6.3.2-044"]
def oneTxSideValid (twoTxMode : Bool) (uplinksOrBands : List (List UplinkSwitching)) : Bool :=
  twoTxMode || uplinksOrBands.isEmpty
    || uplinksOrBands.any fun side =>
      !side.isEmpty && side.all fun s => decide (s.configuredPorts ≤ 1) && !s.nonCodebook

#guard oneTxSideValid false [[⟨1, false⟩, ⟨1, false⟩], [⟨2, false⟩]]
#guard !oneTxSideValid false [[⟨1, false⟩, ⟨2, false⟩], [⟨2, false⟩]]

/-! ## Handover and SCG deactivation fields -/

inductive Monitoring where
  | rlm
  | bfd
  deriving Repr, DecidableEq

/-- With `bfd-and-RLM`, the UE performs RLM and BFD on the PSCell of a
deactivated SCG, and `beamFailure` is not configured in the radio link monitoring
of the downlink BWP on which it detects beam failure (`none`: not a valid
configuration). -/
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

/-- Where the UE may send the scheduling request during an LTM cell switch.
`ltmSchedulingRequestInfo` gives the PUCCH resource of each scheduling request
configuration, and `idInCommand` is the configuration named by the LTM cell
switch command MAC CE. The result is that configuration with its PUCCH
resource, and `none` when the command names no configuration. -/
@[req "REQ-38331-6.3.2-050"]
def srAtCellSwitch {PucchResource : Type} (idInCommand : Option Nat)
    (ltmSchedulingRequestInfo : List (Nat × PucchResource)) : Option (Nat × PucchResource) :=
  idInCommand.bind fun i => (ltmSchedulingRequestInfo.lookup i).map (i, ·)

#guard srAtCellSwitch (some 2) [(1, "a"), (2, "b")] = some (2, "b")
#guard srAtCellSwitch none [(1, "a")] = none

/-! ## SCells, measurement gaps and DRX groups -/

/-- The status of a pre-configured measurement gap, when the UE switches to the
BWP or while the SCell is deactivated: as its bit of `preConfGapStatus` says when
that field is configured (network-controlled, 1 is activated), else as the UE
decides by itself from which measurements need gaps (autonomous, TS 38.133
clause 9.1.7). `none` for a gap that is not pre-configured. -/
@[req "REQ-38331-6.3.2-012" "REQ-38331-6.3.2-052"]
def preConfiguredGapStatus (preconfigured : Bool) (statusBit : Option Bool)
    (needsGaps : List Bool) : Option TS38133.GapConfiguration.PreMgStatus :=
  if preconfigured then
    some (match statusBit with
      | some bit => if bit then .activated else .deactivated
      | none => TS38133.GapConfiguration.preMgStatus needsGaps)
  else none

#guard preConfiguredGapStatus true (some true) [] = some .activated
#guard preConfiguredGapStatus true none [false] = some .deactivated

/-- A gap that is not pre-configured has no such status. -/
theorem no_status_unless_preconfigured (bit : Option Bool) (needsGaps : List Bool) :
    preConfiguredGapStatus false bit needsGaps = none := rfl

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

/-- The delay status reporting data volume of the i:th threshold of a logical
channel (TS 38.323 clause 5.15), which considers the non-delay-reporting data
when `dsr-ReportNonDelayCriticalData` says so. -/
@[req "REQ-38331-6.3.2-189"]
def dsrDataVolume (reportNonDelayCriticalData : Bool) (a : TS38323.DsrAssoc)
    (kind : TS38323.RbKind) (n : Nat) (st : TS38323.TxState) (i : Nat) : Nat :=
  TS38323.dsrVolume { a with reportNonDelay := reportNonDelayCriticalData } kind n st i

/-! ## Examples -/

#guard disjoint [1, 2] [3]
#guard !disjoint [1, 2] [2]
#guard providesFeedback .enabled false
#guard rachLessValid false {}
#guard !rachLessValid true {}

end FiveGLean.TS38331.FieldCg
