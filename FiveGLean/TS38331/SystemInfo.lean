/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.2.1 and 5.2.2.1 to 5.2.2.3.2: system information acquisition

Which SIBs the UE needs, when a stored SIB is still valid, how SI changes are
signalled, and where the SI windows fall. The on-demand requests are in
`FiveGLean.TS38331.SiRequest` and the actions on reception of each SIB in
`FiveGLean.TS38331.SibReception`.

Time is counted in seconds for the age of stored SIBs, and in radio frames
(`H-SFN * 1024 + SFN`) for the modification periods.
-/

namespace FiveGLean.TS38331.Si

open FiveGLean.Spec

/-- The RRC state, with whether T311 runs when connected. -/
inductive Mode where
  | idle
  | inactive
  | connected (t311Running : Bool)
  deriving Repr, DecidableEq

/-- Idle, inactive, or connected while T311 runs: the states in which the UE
acquires the broadcast information of a cell by itself. -/
def Mode.camping : Mode → Bool
  | .idle => true
  | .inactive => true
  | .connected t311 => t311

/-- A block of system information. -/
inductive Block where
  | mib
  | sib (number : Nat)
  | sib17bis
  | posSib (posSibType : Nat)
  deriving Repr, DecidableEq

/-! ## Required blocks (5.2.2.1) -/

/-- What makes the UE need each optional SIB. Each flag stands for the
capability together with the upper layer or network condition of 5.2.2.1. -/
structure Needs where
  eutra : Bool := false
  idleMeasurements : Bool := false
  nrSidelink : Bool := false
  v2xSidelink : Bool := false
  disasterRoaming : Bool := false
  sliceReselection : Bool := false
  trsPowerSaving : Bool := false
  usesSib17bis : Bool := false
  ntn : Bool := false
  atg : Bool := false
  slPositioning : Bool := false
  odSib1 : Bool := false
  mbsBroadcast : Bool := false
  posSibs : List Nat := []
  deriving Repr

private def when (c : Bool) (l : List Block) : List Block := if c then l else []

/-- The blocks of which an idle or inactive UE keeps a valid version. -/
@[req "REQ-38331-5.2.2.1-001"]
def requiredInIdle (n : Needs) : List Block :=
  [.mib, .sib 1, .sib 2, .sib 3, .sib 4]
    ++ when n.eutra [.sib 5]
    ++ when n.idleMeasurements [.sib 11]
    ++ when n.nrSidelink [.sib 12]
    ++ when n.v2xSidelink [.sib 13, .sib 14]
    ++ when n.disasterRoaming [.sib 15]
    ++ when n.sliceReselection [.sib 16]
    ++ when n.trsPowerSaving [if n.usesSib17bis then .sib17bis else .sib 17]
    ++ when n.ntn [.sib 19]
    ++ when n.atg [.sib 22]
    ++ when n.slPositioning [.sib 23]

/-- The blocks that the UE keeps valid in any state on top of the state
dependent ones: SIB26 for OD-SIB1, SIB20 for MBS broadcast, and the posSIBs
that upper layers ask for. -/
@[req "REQ-38331-5.2.2.1-002" "REQ-38331-5.2.2.1-003" "REQ-38331-5.2.2.1-004"]
def requiredAlways (n : Needs) : List Block :=
  when n.odSib1 [.sib 26] ++ when n.mbsBroadcast [.sib 20] ++ n.posSibs.map .posSib

/-- All the blocks required in the given state. -/
def required (mode : Mode) (n : Needs) : List Block :=
  (if mode = .idle ∨ mode = .inactive then requiredInIdle n else []) ++ requiredAlways n

/-- An idle UE always needs the MIB and SIB1. -/
theorem idle_needs_mib_and_sib1 (n : Needs) :
    Block.mib ∈ required .idle n ∧ Block.sib 1 ∈ required .idle n := by
  simp [required, requiredInIdle]

/-- A UE receiving MBS broadcast needs SIB20 in every state. -/
theorem mbs_needs_sib20 (mode : Mode) (n : Needs) (h : n.mbsBroadcast = true) :
    Block.sib 20 ∈ required mode n := by
  simp [required, requiredAlways, when, h]

/-! ## When acquisition runs, and what is stored (5.2.2.2.1) -/

/-- Events that start the system information acquisition procedure. -/
inductive AcquisitionTrigger where
  | cellSelection
  | cellReselection
  | returnFromOutOfCoverage
  | reconfigurationWithSyncDone
  | entryFromOtherRat
  | siChangeIndication
  | pwsNotification
  | upperLayerRequest
  deriving Repr, DecidableEq

/-- The procedure runs on a trigger, and whenever a needed block has no valid
stored version. -/
@[req "REQ-38331-5.2.2.2.1-001"]
def acquisitionRuns (trigger : Option AcquisitionTrigger) (missing : List Block) : Bool :=
  trigger.isSome || !missing.isEmpty

/-- A stored version may be reused, except for the MIB, SIB1 and the warning
SIBs. -/
@[req "REQ-38331-5.2.2.2.1-004"]
def mayUseStored : Block → Bool
  | .mib => false
  | .sib n => n != 1 && n != 6 && n != 7 && n != 8
  | .sib17bis => true
  | .posSib _ => true

/-- An L2 U2N Remote UE need not read system information over Uu, unless
5.2.2.2.2 requires it with multi-path. -/
@[req "REQ-38331-5.2.2.2.1-005"]
def uuSiRequired (remoteUe mpRequiresUu : Bool) : Bool := !remoteUe || mpRequiresUu

/-- What `si-SchedulingInfo` (or `posSIB-MappingInfo`) says about a block of
the serving cell. -/
structure SchedInfo where
  areaScope : Option Nat := none
  /-- The first PLMN identity of `PLMN-IdentityInfoList`. -/
  plmn : Nat
  /-- The first identity of `NPN-IdentityInfoList`. -/
  npn : Nat := 0
  cellIdentity : Nat
  areaId : Option Nat := none
  valueTag : Option Nat := none
  deriving Repr, DecidableEq

/-- The serving cell and the UE, as far as identities go. -/
structure CellCtx where
  npnCapable : Bool := false
  npnOnlyCell : Bool := false
  deriving Repr, DecidableEq

/-- The network identity that goes with a stored block: the NPN identity in an
NPN-only cell, the PLMN identity otherwise. -/
def identityFor (c : CellCtx) (i : SchedInfo) : Nat :=
  if c.npnCapable && c.npnOnlyCell then i.npn else i.plmn

/-- A stored version of a block. -/
structure Stored where
  block : Block
  areaScope : Option Nat
  identity : Nat
  cellIdentity : Nat
  areaId : Option Nat
  valueTag : Option Nat
  /-- The second at which the version was last confirmed valid. -/
  confirmedAt : Nat
  /-- `expirationTime` of a posSIB. -/
  expiresAt : Option Nat
  deriving Repr, DecidableEq

/-- Store an acquired block with its scheduling information. -/
@[req "REQ-38331-5.2.2.2.1-002" "REQ-38331-5.2.2.2.1-003"]
def store (c : CellCtx) (b : Block) (i : SchedInfo) (now : Nat)
    (expiresAt : Option Nat := none) : Stored :=
  { block := b, areaScope := i.areaScope, identity := identityFor c i,
    cellIdentity := i.cellIdentity, areaId := i.areaId, valueTag := i.valueTag,
    confirmedAt := now, expiresAt }

/-- Whether a stored SIB is valid for the serving cell: by area (identity,
`systemInformationAreaID`, `valueTag`) when it has an area scope, by cell
(identity, `cellIdentity`, `valueTag`) when it has none. -/
@[req "REQ-38331-5.2.2.2.1-008" "REQ-38331-5.2.2.2.1-009" "REQ-38331-5.2.2.2.1-010"
  "REQ-38331-5.2.2.2.1-011"]
def validSib (c : CellCtx) (s : Stored) (i : SchedInfo) : Bool :=
  s.identity == identityFor c i && s.valueTag == i.valueTag &&
    match s.areaScope, i.areaScope with
    | some a, some b => a == b && s.areaId == i.areaId
    | none, none => s.cellIdentity == i.cellIdentity
    | _, _ => false

/-- A posSIB is current when its `valueTag` matches or it has not expired. -/
def posCurrent (s : Stored) (i : SchedInfo) (now : Nat) : Bool :=
  (s.valueTag.isSome && s.valueTag == i.valueTag) ||
    match s.expiresAt with
    | some e => decide (now < e)
    | none => false

/-- Whether a stored posSIB is valid for the serving cell. -/
@[req "REQ-38331-5.2.2.2.1-012" "REQ-38331-5.2.2.2.1-013"]
def validPosSib (s : Stored) (i : SchedInfo) (now : Nat) : Bool :=
  posCurrent s i now &&
    match s.areaScope, i.areaScope with
    | some a, some b => a == b && s.areaId == i.areaId
    | none, none => s.cellIdentity == i.cellIdentity
    | _, _ => false

/-- Stored versions last three hours from their last confirmation. -/
def maxAge : Nat := 3 * 60 * 60

/-- Delete the stored versions that are three hours old. -/
@[req "REQ-38331-5.2.2.2.1-007"]
def purge (now : Nat) (l : List Stored) : List Stored :=
  l.filter fun s => decide (now < s.confirmedAt + maxAge)

/-- Nothing older than three hours survives the purge. -/
theorem purge_young (now : Nat) (l : List Stored) :
    ∀ s ∈ purge now l, now < s.confirmedAt + maxAge := by
  intro s hs
  simpa [purge] using (List.mem_filter.mp hs).2

/-- A changed `valueTag` invalidates the stored SIB. -/
theorem changed_valueTag_invalid (c : CellCtx) (s : Stored) (i : SchedInfo)
    (h : s.valueTag ≠ i.valueTag) : validSib c s i = false := by
  simp [validSib, beq_eq_false_iff_ne.mpr h]

/-- An area specific SIB stays valid in another cell of the same area: the
`cellIdentity` does not matter. -/
theorem area_sib_valid_across_cells (c : CellCtx) (b : Block) (i j : SchedInfo) (now a : Nat)
    (hi : i.areaScope = some a) (hj : j.areaScope = some a) (hid : identityFor c i = identityFor c j)
    (harea : i.areaId = j.areaId) (htag : i.valueTag = j.valueTag) :
    validSib c (store c b i now) j = true := by
  simp [validSib, store, hi, hj, hid, harea, htag]

/-- A cell specific SIB is not valid in a cell with another `cellIdentity`. -/
theorem cell_sib_invalid_elsewhere (c : CellCtx) (b : Block) (i j : SchedInfo) (now : Nat)
    (hi : i.areaScope = none) (h : i.cellIdentity ≠ j.cellIdentity) :
    validSib c (store c b i now) j = false := by
  cases hj : j.areaScope <;> simp [validSib, store, hi, hj, beq_eq_false_iff_ne.mpr h]

/-! ## SI change and PWS indications (5.2.2.2.2) -/

/-- The first frame of the modification period after `now`, for a period of `m`
frames. -/
def nextBoundary (m now : Nat) : Nat := (now / m + 1) * m

/-- The eDRX acquisition period: `H-SFN mod 1024 = 0`, so 1024 hyperframes. -/
def eDrxPeriod : Nat := 1024 * 1024

theorem nextBoundary_is_boundary (m now : Nat) : nextBoundary m now % m = 0 := by
  simp [nextBoundary]

theorem now_lt_nextBoundary (m now : Nat) (h : 0 < m) : now < nextBoundary m now := by
  have := Nat.lt_div_mul_add (a := now) h
  simpa [nextBoundary, Nat.add_mul] using this

/-- How the UE has to watch the Short Messages. -/
inductive Monitoring where
  | ownPagingOccasion
  /-- Any paging occasion, at least once per modification period. With
  `exceptAdaptationOnly`, not the occasions that are only for UEs that support
  paging adaptation. -/
  | anyOccasionPerModificationPeriod (exceptAdaptationOnly : Bool)
  /-- Any paging occasion, at least once per `defaultPagingCycle`, with the same
  exception. -/
  | anyOccasionPerDefaultPagingCycle (exceptAdaptationOnly : Bool)
  | none
  deriving Repr, DecidableEq

/-- The state that decides how the UE monitors. -/
structure MonitorCtx where
  mode : Mode
  sdtOngoing : Bool := false
  /-- T319a not running, CG-SDT selected and `cg-SDT-PeriodicityExt`
  configured. -/
  extendedCgSdt : Bool := false
  /-- The initial downlink BWP used by SDT has a CD-SSB. -/
  cdSsb : Bool := false
  /-- The active BWP has the paging, SIB1 and other SI search spaces. -/
  searchSpaces : Bool := false
  deriving Repr

private def monitorWith (c : MonitorCtx) (other : Bool → Monitoring) : Monitoring :=
  match c.mode with
  | .connected _ => if c.searchSpaces then other true else .none
  | .idle => .ownPagingOccasion
  | .inactive =>
    if !c.sdtOngoing || c.extendedCgSdt then .ownPagingOccasion
    else if c.cdSsb then other false else .none

/-- Whether a paging occasion is one that the UE may use under the given way of
monitoring; `adaptationOnly` says that the occasion is only for UEs supporting
paging adaptation, and `own` that it is one of the UE's own occasions. -/
def Monitoring.uses (own adaptationOnly : Bool) : Monitoring → Bool
  | .ownPagingOccasion => own
  | .anyOccasionPerModificationPeriod except_ => !(except_ && adaptationOnly)
  | .anyOccasionPerDefaultPagingCycle except_ => !(except_ && adaptationOnly)
  | .none => false

/-- Monitoring for SI change indications. -/
@[req "REQ-38331-5.2.2.2.2-002" "REQ-38331-5.2.2.2.2-003" "REQ-38331-5.2.2.2.2-004"
  "REQ-38331-5.2.2.2.2-005"]
def siChangeMonitoring (c : MonitorCtx) : Monitoring :=
  monitorWith c .anyOccasionPerModificationPeriod

/-- Monitoring for PWS notifications by an ETWS or CMAS capable UE. -/
@[req "REQ-38331-5.2.2.2.2-007" "REQ-38331-5.2.2.2.2-008" "REQ-38331-5.2.2.2.2-009"
  "REQ-38331-5.2.2.2.2-010"]
def pwsMonitoring (etwsOrCmasCapable : Bool) (c : MonitorCtx) : Monitoring :=
  if etwsOrCmasCapable then monitorWith c .anyOccasionPerDefaultPagingCycle else .none

/-- The bits of a Short Message that concern system information. -/
structure ShortMessage where
  systemInfoModification : Bool := false
  systemInfoModificationEdrx : Bool := false
  etwsAndCmasIndication : Bool := false
  deriving Repr

/-- The UE and cell facts that a Short Message is read against. -/
structure ShortMessageCtx where
  etws : Bool := false
  cmas : Bool := false
  /-- `searchSpaceSIB1` and `searchSpaceOtherSystemInformation` are provided. -/
  searchSpaces : Bool := false
  /-- The SIBs listed in `si-SchedulingInfo`. -/
  scheduled : List Nat := []
  /-- An idle eDRX cycle longer than the modification period. -/
  longEdrx : Bool := false
  deriving Repr

/-- What the UE does on a Short Message. -/
inductive SmAction where
  | reacquireSib1
  | acquireSib (number : Nat)
  /-- Apply the acquisition procedure from this frame. -/
  | acquireFrom (frame : Nat)
  deriving Repr, DecidableEq

/-- The immediate acquisitions on a PWS notification. -/
@[req "REQ-38331-5.2.2.2.2-012" "REQ-38331-5.2.2.2.2-013" "REQ-38331-5.2.2.2.2-014"
  "REQ-38331-5.2.2.2.2-015"]
def pwsActions (c : ShortMessageCtx) (s : ShortMessage) : List SmAction :=
  if (c.etws || c.cmas) && s.etwsAndCmasIndication && c.searchSpaces then
    [.reacquireSib1]
      ++ (if c.etws && c.scheduled.contains 6 then [.acquireSib 6] else [])
      ++ (if c.etws && c.scheduled.contains 7 then [.acquireSib 7] else [])
      ++ (if c.cmas && c.scheduled.contains 8 then [.acquireSib 8] else [])
  else []

/-- All the actions on a Short Message received at frame `now`, with a
modification period of `m` frames. A change indication takes effect at the next
boundary; its repetitions within the preceding period give the same frame. -/
@[req "REQ-38331-5.2.2.2.2-016" "REQ-38331-5.2.2.2.2-017"]
def shortMessageActions (c : ShortMessageCtx) (s : ShortMessage) (m now : Nat) : List SmAction :=
  pwsActions c s ++
    if c.longEdrx then
      if s.systemInfoModificationEdrx then [.acquireFrom (nextBoundary eDrxPeriod now)] else []
    else if s.systemInfoModification then [.acquireFrom (nextBoundary m now)] else []

/-- An SI change never takes effect before the next boundary. -/
theorem change_applies_at_boundary (c : ShortMessageCtx) (s : ShortMessage) (m now t : Nat)
    (hm : 0 < m) (h : SmAction.acquireFrom t ∈ shortMessageActions c s m now) :
    now < t := by
  have hp : SmAction.acquireFrom t ∉ pwsActions c s := by
    unfold pwsActions
    split <;> simp
  rcases List.mem_append.mp h with h | h
  · exact absurd h hp
  · split at h
    · split at h <;> simp at h
      subst h
      exact now_lt_nextBoundary _ _ (by decide)
    · split at h <;> simp at h
      subst h
      exact now_lt_nextBoundary _ _ hm

/-- Two repetitions of the indication within one modification period lead to the
same acquisition frame. -/
theorem repetitions_agree (m a b : Nat) (h : a / m = b / m) :
    nextBoundary m a = nextBoundary m b := by
  simp [nextBoundary, h]

/-! ## Broadcast acquisition (5.2.2.3.1) -/

/-- Steps of the acquisition of MIB and SIB1. -/
inductive AcqStep where
  | applyBcchConfig
  | acquireMib
  | receiveMib
  | acquireSib1
  | receiveSib1
  /-- Request OD-SIB1 (5.2.2.3.3b). -/
  | requestOdSib1
  /-- The actions of 5.2.2.5. -/
  | unable
  deriving Repr, DecidableEq

/-- The MIB step while camping: `decoded` says whether the MIB was read. -/
@[req "REQ-38331-5.2.2.3.1-002" "REQ-38331-5.2.2.3.1-003"]
def mibSteps (mode : Mode) (decoded : Bool) : List AcqStep :=
  .applyBcchConfig ::
    if mode.camping then
      .acquireMib :: (if decoded then [.receiveMib] else [.unable])
    else []

/-- What the UE knows about SIB1 in the cell. -/
structure Sib1Ctx where
  required : Bool
  /-- `ssb-SubcarrierOffset` says that SIB1 is transmitted. -/
  broadcast : Bool
  /-- A valid stored `od-sib1-Config` for this cell. -/
  odConfigStored : Bool := false
  /-- The acquisition follows an SI change or a PWS notification. -/
  onChange : Bool := false
  /-- A connected UE has the SIB1 search space on the active BWP and either
  received a change indication, or lacks a required block that SIB1 was not
  read for, or that is not broadcast. -/
  connectedTrigger : Bool := false
  deriving Repr

/-- The SIB1 step, while camping or on the connected triggers. -/
@[req "REQ-38331-5.2.2.3.1-006" "REQ-38331-5.2.2.3.1-008" "REQ-38331-5.2.2.3.1-009"]
def sib1Steps (mode : Mode) (c : Sib1Ctx) (decoded : Bool) : List AcqStep :=
  if !(mode.camping || c.connectedTrigger) || !c.required then []
  else if c.broadcast then
    .acquireSib1 :: (if decoded then [.receiveSib1] else [.unable])
  else if c.odConfigStored then
    if c.onChange then [.acquireSib1]
    else if mode.camping then [.requestOdSib1] else []
  else [.unable]

/-- Without SIB1 broadcast and without a stored OD-SIB1 configuration the UE
cannot acquire SIB1. -/
def sib1Unobtainable (c : Sib1Ctx) : Bool := c.required && !c.broadcast && !c.odConfigStored

/-- Such a UE reaches the step of 5.2.2.5. -/
theorem unobtainable_sib1_bars (mode : Mode) (c : Sib1Ctx) (d : Bool)
    (hm : (mode.camping || c.connectedTrigger) = true)
    (h : sib1Unobtainable c = true) : sib1Steps mode c d = [.unable] := by
  simp [sib1Unobtainable] at h
  simp [sib1Steps, hm, h]

/-- The acquisition of the MIB, then of SIB1. -/
def acquisitionSteps (mode : Mode) (c : Sib1Ctx) (mibDecoded sib1Decoded : Bool) : List AcqStep :=
  mibSteps mode mibDecoded ++
    if mibDecoded || !mode.camping then sib1Steps mode c sib1Decoded else []

/-- Actions of the UE that cannot acquire the MIB or SIB1 (5.2.2.5). -/
inductive UnableAction where
  | considerBarred
  | reselectOnSameFrequency
  deriving Repr, DecidableEq

def unableActions (mode : Mode) : List UnableAction :=
  if mode.camping then [.considerBarred, .reselectOnSameFrequency] else []

/-- A UE camping or running T311 that could not acquire the MIB or SIB1
considers the cell barred and reselects on the same frequency. -/
@[req "REQ-38331-5.2.2.5-002" "REQ-38331-5.2.2.5-003"]
def essentialInfoMissing (mode : Mode) (mibAcquired sib1Acquired : Bool) : List UnableAction :=
  if !mibAcquired || !sib1Acquired then unableActions mode else []

/-! ## SI windows (5.2.2.3.2) -/

/-- The start of an SI window: slot `slot` of the radio frames with
`SFN mod T = frame`. -/
structure WindowStart where
  frame : Nat
  slot : Nat
  deriving Repr, DecidableEq

/-- The window that starts `x` slots into the period, with `perFrame` slots in a
radio frame. -/
def windowAt (x perFrame : Nat) : WindowStart := ⟨x / perFrame, x % perFrame⟩

/-- An SI message of `schedulingInfoList`, at position `n` (from 1). -/
@[req "REQ-38331-5.2.2.3.2-002" "REQ-38331-5.2.2.3.2-003"]
def listWindow (n w perFrame : Nat) : WindowStart := windowAt ((n - 1) * w) perFrame

/-- An SI message of `schedulingInfoList2`, placed by `si-WindowPosition`. -/
@[req "REQ-38331-5.2.2.3.2-004" "REQ-38331-5.2.2.3.2-005"]
def positionWindow (position w perFrame : Nat) : WindowStart :=
  windowAt ((position - 1) * w) perFrame

/-- A positioning SI message without `offsetToSI-Used`: its position in
`posSchedulingInfoList` counts after the `siMessages` of
`schedulingInfoList`. -/
@[req "REQ-38331-5.2.2.3.2-006" "REQ-38331-5.2.2.3.2-007" "REQ-38331-5.2.2.3.2-008"]
def posWindow (siMessages n w perFrame : Nat) : WindowStart :=
  listWindow (siMessages + n) w perFrame

/-- A positioning SI message with `offsetToSI-Used`: it follows the SI
messages of `schedulingInfoList` with a periodicity of 8 radio frames, eight
frames later. `periodicities` are those of the list, in frames. -/
@[req "REQ-38331-5.2.2.3.2-009" "REQ-38331-5.2.2.3.2-010" "REQ-38331-5.2.2.3.2-011"]
def offsetPosWindow (periodicities : List Nat) (n w perFrame : Nat) : WindowStart :=
  let m := periodicities.count 8
  let s := windowAt (m * w + (n - 1) * w) perFrame
  ⟨s.frame + 8, s.slot⟩

/-- Whether an SI window of period `T` frames starts at `sfn`, `slot`. -/
def WindowStart.opensAt (s : WindowStart) (T sfn slot : Nat) : Bool :=
  sfn % T == s.frame && slot == s.slot

/-- The slot of a window start lies within a radio frame. -/
theorem slot_lt (x perFrame : Nat) (h : 0 < perFrame) : (windowAt x perFrame).slot < perFrame :=
  Nat.mod_lt _ h

/-- Frame and slot give back the offset `x`. -/
theorem window_offset (x perFrame : Nat) :
    (windowAt x perFrame).frame * perFrame + (windowAt x perFrame).slot = x :=
  Nat.div_add_mod' x perFrame

/-- The windows of two entries of `schedulingInfoList` do not overlap: the
earlier one ends before the later one starts. -/
theorem windows_disjoint (n k w : Nat) (hn : 0 < n) (h : n < k) :
    (n - 1) * w + w ≤ (k - 1) * w := by
  have : n - 1 + 1 ≤ k - 1 := by omega
  simpa [Nat.add_mul] using Nat.mul_le_mul_right w this

/-- Reception of one SI message: keep monitoring to the end of the window, and
if the message was missed, try the next window. -/
inductive Reception where
  | monitorUntilWindowEnd
  | retryNextWindow
  | done (stopT350 : Bool)
  deriving Repr, DecidableEq

@[req "REQ-38331-5.2.2.3.2-012" "REQ-38331-5.2.2.3.2-013"]
def receiveWindow (received windowOver allRequestedAcquired : Bool) : Reception :=
  if received then .done allRequestedAcquired
  else if windowOver then .retryNextWindow else .monitorUntilWindowEnd

/-! ## PSCell MIB and NTN uplink synchronisation (5.2.1, 5.2.2.6) -/

/-- The role of a serving cell of a connected UE. -/
inductive CellRole where
  | pCell
  | psCell
  | sCell
  deriving Repr, DecidableEq

/-- The blocks a UE reads over the air from each serving cell: from a PSCell only
the MIB, for the SFN timing of the SCG, and from an SCell nothing, the network
providing the rest by dedicated signalling. -/
@[req "REQ-38331-5.2.1-003"]
def broadcastBlocks (role : CellRole) (pCellBlocks : List Block) : List Block :=
  match role with
  | .pCell => pCellBlocks
  | .psCell => [.mib]
  | .sCell => []

/-- Actions around the expiry of T430. -/
inductive NtnAction where
  | ulSyncLost
  | acquireSib19
  | ulSyncObtained
  deriving Repr, DecidableEq

/-- T430 expiry in connected state; `sib19` says whether SIB19 was acquired. -/
@[req "REQ-38331-5.2.2.6-002" "REQ-38331-5.2.2.6-003" "REQ-38331-5.2.2.6-004"]
def t430Expiry (mode : Mode) (sib19 : Bool) : List NtnAction :=
  match mode with
  | .connected _ => [.ulSyncLost, .acquireSib19] ++ if sib19 then [.ulSyncObtained] else []
  | _ => []

/-! ## Uplink emission and power from `nr-NS-PmaxList` -/

/-- An entry of `nr-NS-PmaxList`. -/
structure NsPmax where
  /-- `additionalSpectrumEmission`. -/
  emission : Nat
  additionalPmax : Option Int := none
  deriving Repr, DecidableEq

/-- The first listed entry whose emission value the UE supports. -/
def selectEmission (supported : List Nat) (l : List NsPmax) : Option NsPmax :=
  l.find? fun e => supported.contains e.emission

/-- What the UE applies on an uplink: the emission value and the maximum
power. -/
structure UlPower where
  emission : Option Nat
  pMax : Option Int
  deriving Repr, DecidableEq

/-- The `additionalPmax` of the selected entry replaces `p-Max`. -/
def uplinkPower (supported : List Nat) (l : List NsPmax) (pMax : Option Int) : UlPower :=
  let e := selectEmission supported l
  ⟨e.map (·.emission), (e.bind (·.additionalPmax)).or pMax⟩

/-- The selected entry is listed and supported. -/
theorem selectEmission_supported (supported : List Nat) (l : List NsPmax) (e : NsPmax)
    (h : selectEmission supported l = some e) : e ∈ l ∧ e.emission ∈ supported := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  simpa using List.find?_some h

/-! ## Examples -/

#guard listWindow 3 20 20 = ⟨2, 0⟩
#guard offsetPosWindow [8, 16, 8] 1 5 20 = ⟨8, 10⟩
#guard nextBoundary 64 130 = 192
#guard pwsMonitoring true { mode := .idle } = .ownPagingOccasion
#guard pwsMonitoring false { mode := .idle } = .none
#guard validSib {} (store {} (.sib 2) { plmn := 1, cellIdentity := 7 } 0)
  { plmn := 1, cellIdentity := 7 }
#guard purge 10800 [store {} (.sib 2) { plmn := 1, cellIdentity := 7 } 0] = []

end FiveGLean.TS38331.Si
