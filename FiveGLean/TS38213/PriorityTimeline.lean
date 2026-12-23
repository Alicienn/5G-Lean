/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 9: priorities, timeline and expectations of the UE
-/

namespace FiveGLean.TS38213.PriorityTimeline

/-! ### Which channels and priorities -/

/-- The PUCCH of the first SPS PDSCH after an activation counts as answering a DCI format. -/
@[req "REQ-38213-9-034" "REQ-38213-9-035"]
def answersDci (scheduledByDci firstAfterActivation : Bool) : Bool :=
  scheduledByDci || firstAfterActivation

/-- With separate feedback for two CORESET pools the codebook procedures apply to each, and two
codebooks or `subslotLengthForPUCCH` are not expected. -/
@[req "REQ-38213-9-037" "REQ-38213-9-038" "REQ-38213-9-039" "REQ-38213-9-042"]
def separatePoolsOk (separate subslot twoCodebooks : Bool) : Bool :=
  !separate || (!subslot && !twoCodebooks)

/-- With NR-DC and both groups in the same frequency range, the power headroom of one group
assumes no transmission on the other. -/
@[req "REQ-38213-9-043"]
def phAssumesOtherSilent (sameRange : Bool) : Bool := sameRange

/-- A PUCCH-SCell is not configured with NR-DC. -/
@[req "REQ-38213-9-044"]
def nrDcOk (nrDc pucchSCellConfigured : Bool) : Bool := !(nrDc && pucchSCellConfigured)

/-- "SR" includes LRR and UEIRI. -/
inductive SrLike | sr | lrr | ueiri
  deriving Repr, DecidableEq

@[req "REQ-38213-9-045"]
def isSr : SrLike → Bool := fun _ => true

/-- The priority of a PUCCH with SR is that of clause 9.2.4. -/
@[req "REQ-38213-9-049"]
def srPriority (configured : Option Nat) : Nat := configured.getD 0

/-! ### Sub-slots -/

/-- With one `PUCCH-Config`, a sub-slot length binds SR of priority 0 and CSI resources; with
two, the first binds SR 0 and CSI of any configuration, the second SR of priority 1. -/
@[req "REQ-38213-9-052" "REQ-38213-9-053" "REQ-38213-9-054" "REQ-38213-9-055"]
def boundSubslot (twoConfigs : Bool) (csi : Bool) (srPrio : Nat) : Nat :=
  if twoConfigs && !csi && srPrio = 1 then 2 else 1

/-- A resource lies inside its sub-slot. -/
@[req "REQ-38213-9-056"]
def withinSubslot (first nsym subslot : Nat) : Bool := decide (first + nsym ≤ subslot)

/-- With sub-slots and HARQ-ACK in the slot, SPS HARQ-ACK or SR of the priority does not move to
another sub-slot. -/
@[req "REQ-38213-9-057"]
def staysInSubslot (before after : Nat) : Bool := before == after

/-- A priority index from the priority indicator field, when the UE monitors such a format and
reports the capability. -/
@[req "REQ-38213-9-058" "REQ-38213-9-059"]
def dciPriority (indicatorField : Option Nat) (rrc : Option Nat) : Nat :=
  indicatorField.getD (rrc.getD 0)

/-! ### Overlaps with sidelink, two panels, NTN -/

/-- With two panels and two CORESET pools the overlaps of the PUSCHs of each filter are
resolved separately. -/
@[req "REQ-38213-9-061" "REQ-38213-9-062" "REQ-38213-9-063" "REQ-38213-9-064"]
def panelGroups (twoPanel : Bool) (firstFilter secondFilter : List Nat) : List (List Nat) :=
  if twoPanel then [firstFilter, secondFilter] else [firstFilter ++ secondFilter]

inductive ReportMode | modeA | modeB
  deriving Repr, DecidableEq

inductive CsiKind | aperiodic | semiPersistent
  deriving Repr, DecidableEq

/-- UE-initiated reports of modes A and B count as aperiodic and semi-persistent CSI. -/
@[req "REQ-38213-9-065"]
def csiKind : ReportMode → CsiKind
  | .modeA => .aperiodic
  | .modeB => .semiPersistent

/-- With an OCC group on an NTN cell the conditions use the first repetition, and the UCI goes
in all or none of the repetitions. -/
@[req "REQ-38213-9-066" "REQ-38213-9-067" "REQ-38213-9-068" "REQ-38213-9-069"]
def occGroupMux (sendsUci sendsRepetitions : Bool) (group : List Nat) : List Nat :=
  if sendsUci && sendsRepetitions then group else []

/-- SL HARQ-ACK PUCCH overlaps are resolved for each priority index before the other PUCCHs and
PUSCHs. -/
@[req "REQ-38213-9-070"]
def resolveOrder : List String := ["sl-pucch", "pucch", "pusch"]

/-- The `K` PUCCHs of `K` UEIRIs overlapping a PUSCH count as one PUCCH. -/
@[req "REQ-38213-9-071"]
def ueiriAsOne (ueiris : List Nat) : List (List Nat) := [ueiris]

/-! ### The timeline for different priority indexes -/

/-- `N2` in symbols times two, for a UE with fast processing on every involved cell or not. -/
@[req "REQ-38213-9-131" "REQ-38213-9-132" "REQ-38213-9-134" "REQ-38213-9-135"]
def n2x2 (fast : Bool) (mu : Nat) : Option Nat :=
  if fast then
    match mu with | 0 => some 10 | 1 => some 11 | 2 => some 22 | _ => none
  else
    match mu with
    | 0 => some 20 | 1 => some 24 | 2 => some 46 | 3 => some 72 | 5 => some 288 | 6 => some 576
    | _ => none

/-- With fast processing the preparation time is shorter. -/
theorem n2x2_fast_lt (mu a b : Nat) (ha : n2x2 true mu = some a) (hb : n2x2 false mu = some b) :
    a < b := by
  match mu with
  | 0 | 1 | 2 => simp [n2x2] at ha hb; omega
  | _ + 3 => simp [n2x2] at ha

/-- The smallest SCS among the PDCCHs and the PUCCHs and PUSCHs gives `mu`. -/
@[req "REQ-38213-9-129"]
def timelineMu (mus : List Nat) : Nat := mus.foldl min 6

/-- The first channel may start only after `T_proc,2` past its PDCCH. -/
@[req "REQ-38213-9-128" "REQ-38213-9-148" "REQ-38213-9-149"]
def startAllowed (pdcchEnd channelStart tProc2 : Nat) : Bool :=
  decide (pdcchEnd + tProc2 ≤ channelStart)

/-- A larger priority PUSCH against a smaller one with SP-CSI: no cancellation when the earliest
starts after `N2 + d2,1` symbols. -/
@[req "REQ-38213-9-136" "REQ-38213-9-137"]
def spCsiNotSent (earliestStart dciEnd needed : Nat) : Option Bool :=
  if dciEnd + needed ≤ earliestStart then some true else none

/-- The pairs for which the smaller priority repetition is cancelled. -/
inductive LowChannel | pucch | pusch | cgPusch | spCsiPusch | spsAckPucch
  /-- PUCCH with HARQ-ACK of dynamically scheduled PDSCHs -/
  | dgAckPucch
  deriving Repr, DecidableEq

inductive HighChannel | srPucch | cgPusch | spsAckPucch | spCsiPusch | dgPusch
  deriving Repr, DecidableEq

@[req "REQ-38213-9-138" "REQ-38213-9-139" "REQ-38213-9-140" "REQ-38213-9-141"]
def cancels (h : HighChannel) (l : LowChannel) : Bool :=
  match h, l with
  | .srPucch, _ => true
  | .cgPusch, .pucch | .cgPusch, .spsAckPucch | .cgPusch, .dgAckPucch => true
  | .spsAckPucch, .spsAckPucch | .spsAckPucch, .pucch | .spsAckPucch, .cgPusch
  | .spsAckPucch, .spCsiPusch => true
  | _, _ => false

@[req "REQ-38213-9-142" "REQ-38213-9-143" "REQ-38213-9-144"]
def cancelsSameCell (h : HighChannel) (l : LowChannel) : Bool :=
  match h, l with
  | .spCsiPusch, .pucch | .spCsiPusch, .spsAckPucch => true
  | .cgPusch, .cgPusch | .cgPusch, .spCsiPusch => true
  | .spCsiPusch, .cgPusch | .spCsiPusch, .spCsiPusch => true
  | _, _ => false

/-! ### Expectations of the UE -/

/-- A SL HARQ-ACK PUCCH against a smaller priority PUSCH without UCI is resolved as in clause
9.2.5; against a larger priority PUSCH it is not sent. -/
@[req "REQ-38213-9-151" "REQ-38213-9-152"]
def slPucchSent (puschHigher : Bool) : Bool := !puschHigher

/-- SL HARQ-ACK PUCCH does not overlap with A-CSI or SP-CSI PUSCH, and a smaller priority
transmission is not scheduled over larger priority HARQ-ACK of SPS or SP-CSI PUSCH without
`uci-MuxWithDiffPrio`. -/
@[req "REQ-38213-9-157" "REQ-38213-9-158" "REQ-38213-9-159"]
def scheduleAllowed (muxDiffPrio overlap : Bool) : Bool := muxDiffPrio || !overlap

inductive Stage | muxSamePriority | limitations
  deriving Repr, DecidableEq

/-- UCI of one priority is multiplexed before the cell DRX and symbol limitations. -/
@[req "REQ-38213-9-160"]
def stages : List Stage := [.muxSamePriority, .limitations]

/-- The rules that follow are for channels of one priority, or with SL HARQ-ACK. -/
@[req "REQ-38213-9-162"]
def inScope (samePriority withSl : Bool) : Bool := samePriority || withSl

/-- With `subslotLengthForPUCCH`, a slot of a HARQ-ACK PUCCH resource has that many symbols. -/
@[req "REQ-38213-9-163"]
def slotSymbols (subslot : Option Nat) : Nat := subslot.getD 14

/-- A PUCCH and PUSCH UCI overlap with A-CSI or SP-CSI in the PUSCH: only HARQ-ACK and UEIRI go
in the PUSCH and the PUCCH is dropped. -/
@[req "REQ-38213-9-166" "REQ-38213-9-169" "REQ-38213-9-170" "REQ-38213-9-200"]
def movedToPusch (hasCsiOnPusch : Bool) (uci : List String) : List String :=
  if hasCsiOnPusch then uci.filter (fun s => s == "harq" || s == "ueiri") else uci

/-- HARQ-ACK is not split over PUCCHs of one priority, and a multiplexed PUCCH overlaps at most
one PUSCH with A-CSI. -/
@[req "REQ-38213-9-173" "REQ-38213-9-174"]
def puschMuxOk (pucchsOfPriority aCsiPuschsOverlapped : Nat) : Bool :=
  decide (pucchsOfPriority ≤ 1) && decide (aCsiPuschsOverlapped ≤ 1)

/-- A later DCI without PDSCH does not add HARQ-ACK to a codebook already multiplexed in a PUSCH
scheduled by an earlier DCI. -/
@[req "REQ-38213-9-175" "REQ-38213-9-176" "REQ-38213-9-177"]
def lateAckExpected (puschDciEarlier multiplexed : Bool) : Bool := !(puschDciEarlier && multiplexed)

/-- Without the mux-after-grant options, or with `uci-MuxWithDiffPrio`, a DCI for a PDSCH after
the DCI scheduling the PUSCH is not expected to add HARQ-ACK to it. -/
@[req "REQ-38213-9-178" "REQ-38213-9-179" "REQ-38213-9-180" "REQ-38213-9-181"]
def afterGrantExpected (muxAfterGrant muxDiffPrio firstRepetition : Bool) : Bool :=
  !((!muxAfterGrant || muxDiffPrio) && firstRepetition)

@[req "REQ-38213-9-182" "REQ-38213-9-183" "REQ-38213-9-184"]
def addAllowed (expected puschDciEarlier : Bool) : Bool := expected || !puschDciEarlier

/-- With mux after grant and a later repetition, the codebook includes the PDSCH of a later DCI
if the timing holds. -/
@[req "REQ-38213-9-185" "REQ-38213-9-186" "REQ-38213-9-187" "REQ-38213-9-188"]
def includesLater (muxAfterGrant muxDiffPrio laterRepetition : Bool) : Bool :=
  muxAfterGrant && !muxDiffPrio && laterRepetition

/-- The conditions for that inclusion: the resource overlaps the repetition, the PUSCH DCI and
the timeline hold, and it matches the resource determined from an earlier DCI. -/
@[req "REQ-38213-9-189" "REQ-38213-9-190" "REQ-38213-9-191" "REQ-38213-9-192"]
def laterIncluded (included overlapsRep scheduled multiplexed : Bool) : Bool :=
  included && overlapsRep && scheduled && multiplexed

@[req "REQ-38213-9-193" "REQ-38213-9-195" "REQ-38213-9-197" "REQ-38213-9-198"]
def resourceMatches (first second : Nat × Nat) (lastDlDciNotLater spsOnlyNotLater : Bool) :
    Bool :=
  first == second && (lastDlDciNotLater || spsOnlyNotLater)

/-- The codebook size for the DAI of the PUSCH grant does not change without
`enableDiffCB-Size`. -/
@[req "REQ-38213-9-199"]
def sizeUnchanged (diffSize : Bool) (before after : Nat) : Bool := diffSize || before == after

/-! ### Choosing the PUSCH, DCI kinds -/

/-- Without a HARQ-ACK PUCCH in the slot, a DAI grant multiplexes HARQ-ACK in the PUSCH when it
is the only one, or with `mux-HARQ-ACK-withoutPUCCH-onPUSCH` for several. -/
@[req "REQ-38213-9-202"]
def muxWithoutPucch (nPusch : Nat) (noPucch capability : Bool) : Bool :=
  noPucch && (decide (nPusch = 1) || capability)

/-- The candidate PUSCHs are all that overlap the PUCCH. -/
@[req "REQ-38213-9-201" "REQ-38213-9-204"]
def candidates {P : Type} (overlaps : P → Bool) (puschs : List P) : List P := puschs.filter overlaps

/-- With repetition type B and a single-slot PUCCH, the UCI goes in the earliest overlapping
actual repetition, and not all of them are one symbol long. -/
@[req "REQ-38213-9-212" "REQ-38213-9-213"]
def earliestRep (lengths : List Nat) : Option Nat := lengths.findIdx? (1 < ·)

/-- A DAI field of the grant applies to every slot's multiplexed HARQ-ACK. -/
@[req "REQ-38213-9-214"]
def daiPerSlot (dai slots : Nat) : List Nat := List.replicate slots dai

/-- Unicast and multicast DCI formats, PDSCH receptions and HARQ-ACK. -/
inductive Cast | unicast | multicast
  deriving Repr, DecidableEq

@[req "REQ-38213-9-216" "REQ-38213-9-217" "REQ-38213-9-218" "REQ-38213-9-219"]
def castOfFormat (format : Nat) : Cast := if 40 ≤ format ∧ format ≤ 42 then .multicast else .unicast

/-! ### PUCCH-sSCell -/

/-- The sSCell procedures need an activated, non-dormant PUCCH-sSCell and do not apply to the
slots of a repeated PUCCH on the PCell. -/
@[req "REQ-38213-9-225" "REQ-38213-9-226" "REQ-38213-9-227"]
def sscellApplies (provided activated dormant repeatedOnPcell : Bool) : Bool :=
  provided && activated && !dormant && !repeatedOnPcell

/-- A slot of the sSCell overlaps at most one slot of the PCell. -/
@[req "REQ-38213-9-230"]
def slotOverlapOk (pcellSlots : Nat) : Bool := decide (pcellSlots ≤ 1)

/-- The cell indicator does not pick the sSCell for a slot overlapping a PCell slot with another
PUCCH. -/
@[req "REQ-38213-9-234"]
def indicatorAllowed (overlappingPcellPucch : Bool) : Bool := !overlappingPcellPucch

end FiveGLean.TS38213.PriorityTimeline
