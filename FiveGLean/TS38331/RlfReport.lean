/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.LinkFailure

/-!
# TS 38.331 clause 5.3.10.5: contents of the radio link failure report

The fields of `VarRLF-Report`: serving cell and neighbour results, conditional
handover and LTM information, the failure type with the previous cell and
elapsed times, and the random access and radio link monitoring details.
-/

namespace FiveGLean.TS38331.RlfReport

open FiveGLean.Spec

/-! ## Cell identities -/

/-! ## Measurements -/

structure Neighbour where
  pci : Nat
  rsrp : Option Int := none
  rsrq : Option Int := none
  sinr : Option Int := none
  deriving Repr, DecidableEq

/-- The sorting quantity: RSRP if available, then RSRQ, then SINR. -/
def key (cells : List Neighbour) (c : Neighbour) : Int :=
  if cells.any (·.rsrp.isSome) then c.rsrp.getD (-1000)
  else if cells.any (·.rsrq.isSome) then c.rsrq.getD (-1000)
  else c.sinr.getD (-1000)

/-- Highest first by the sorting quantity. -/
def ordered (cells : List Neighbour) : List Neighbour :=
  cells.mergeSort fun a b => key cells b ≤ key cells a

/-- Best cells first, without the source PCell and, for CHO with candidate
SCGs, the source PSCell. -/
def bestNeighbours (excluded : List Nat) (cells : List Neighbour) : List Neighbour :=
  ordered (cells.filter fun c => !excluded.contains c.pci)

theorem source_cells_excluded (ex : List Nat) (cs : List Neighbour) :
    ∀ c ∈ bestNeighbours ex cs, c.pci ∉ ex := by
  intro c h
  have m := List.mem_mergeSort.mp h
  simpa using (List.mem_filter.mp m).2

/-- The NR neighbour results of one frequency, best cells first. The source
PCell (handover failure) or PCell (radio link failure) is left out, and, for a
UE that supports the report for CHO with candidate SCGs and was configured with
both execution conditions (`choWithScg`), the source PSCell (PSCell change) or
PSCell (no change) as well. A cell is identified by its physical identity and
its frequency. -/
@[req "REQ-38331-5.3.10.5-011" "REQ-38331-5.3.10.5-013"]
def neighbourResults (handoverFailure choWithScg pscellChange : Bool) (sourcePCell pCell : CellId)
    (sourcePSCell pSCell : Option CellId) (frequency : Nat) (cells : List Neighbour) :
    List Neighbour :=
  let left := (if handoverFailure then sourcePCell else pCell) ::
    (if choWithScg then (if pscellChange then sourcePSCell else pSCell).toList else [])
  ordered (cells.filter fun c => !left.any fun x => x.pci == c.pci && x.frequency == frequency)

/-- `measResultListEUTRA`: for each configured E-UTRA frequency with available
measurements, its measured cells, highest RSRP first where RSRP is available
and highest RSRQ first otherwise. -/
@[req "REQ-38331-5.3.10.5-028"]
def eutraResults (frequencies : List (Nat × List Neighbour)) : List (Nat × List Neighbour) :=
  (frequencies.filter fun f => !f.2.isEmpty).map fun f => (f.1, ordered f.2)

/-- What the serving results are taken from. -/
structure ServingCtx where
  handoverFailure : Bool := false
  sourcePCell : Neighbour := { pci := 0 }
  pCell : Neighbour := { pci := 0 }
  /-- The UE supports the report for CHO with candidate SCGs and was configured
  with `condExecutionCond` and `condExecutionCondPSCell`. -/
  choWithCandidateScg : Bool := false
  pscellChange : Bool := false
  sourcePSCell : Option (Neighbour × CellId) := none
  pSCell : Option (Neighbour × CellId) := none
  fastRecoveryReport : Bool := false
  t316 : Bool := false

structure Serving where
  lastServCell : Neighbour
  lastServPSCell : Option Neighbour
  pSCellId : Option Identity

/-- The cell level results of the source PCell (handover failure) or PCell
(radio link failure), and of the PSCell for CHO with candidate SCGs. -/
@[req "REQ-38331-5.3.10.5-003" "REQ-38331-5.3.10.5-004" "REQ-38331-5.3.10.5-005"]
def serving (c : ServingCtx) : Serving :=
  let ps := if c.pscellChange then c.sourcePSCell else c.pSCell
  { lastServCell := if c.handoverFailure then c.sourcePCell else c.pCell,
    lastServPSCell := if c.choWithCandidateScg then ps.map (·.1) else none,
    pSCellId :=
      if c.choWithCandidateScg && (!c.fastRecoveryReport || !c.t316) then
        ps.map (identify ·.2)
      else none }

/-- The beam results of the PCell, and of the PSCell for CHO with candidate
SCGs, for the SS/PBCH block and for the CSI-RS measurements alike. -/
@[req "REQ-38331-5.3.10.5-006" "REQ-38331-5.3.10.5-007" "REQ-38331-5.3.10.5-008"
  "REQ-38331-5.3.10.5-009"]
def beamResults (choWithCandidateScg : Bool) (pcell pscell : List Neighbour) :
    List Neighbour × Option (List Neighbour) :=
  (ordered pcell, if choWithCandidateScg then some (ordered pscell) else none)

/-- The L1-RSRP values of the serving cell, highest first, for a UE that
supports the LTM report and was configured with LTM. -/
@[req "REQ-38331-5.3.10.5-010"]
def l1Serving (ltmReport : Bool) (values : List Int) : Option (List Int) :=
  if ltmReport then some (values.mergeSort fun a b => b ≤ a) else none

/-- The report may be discarded 48 hours after the failure. -/
@[req "REQ-38331-5.3.10.5-012"]
def mayDiscard (hours : Nat) : Bool := 48 ≤ hours

/-- Without measurements, NTN conditional handover candidates are still
listed by identity. -/
@[req "REQ-38331-5.3.10.5-014"]
def unmeasuredCandidates (measured ntnSupport : Bool) (candidates : List Nat) :
    List Neighbour :=
  if !measured && ntnSupport then candidates.map fun p => { pci := p } else []

/-- The LTM candidate cells with L1-RSRP values, ordered by their best value, for
a UE that supports the LTM report and was configured with LTM. -/
@[req "REQ-38331-5.3.10.5-027"]
def l1Neighbours (ltmReport : Bool) (cells : List (Nat × List Int)) :
    Option (List (Nat × List Int)) :=
  if ltmReport then
    some ((cells.filter fun c => !c.2.isEmpty).mergeSort fun a b =>
      (b.2.max?.getD (-1000)) ≤ (a.2.max?.getD (-1000)))
  else none

/-! ## Conditional handover execution conditions -/

structure Condition where
  event : String
  fulfilledAt : Option Nat := none
  deriving Repr, DecidableEq

structure ChoResult where
  config : List String
  firstTriggered : Option String := none
  timeBetween : Option Nat := none
  distance2 : Option Nat := none
  deriving Repr, DecidableEq

/-- The fulfilled condition that was first in time. -/
def earliest (conds : List Condition) : Option (String × Nat) :=
  (conds.filterMap fun c => c.fulfilledAt.map fun t => (c.event, t))
    |>.mergeSort (fun a b => a.2 ≤ b.2) |>.head?

def choResult (d2Support : Bool) (conds : List Condition) (distance : Option Nat) : ChoResult :=
  { config := conds.map (·.event),
    firstTriggered := (earliest conds).map (·.1),
    timeBetween :=
      match conds.filterMap (·.fulfilledAt) with
      | [a, b] => some (max a b - min a b)
      | _ => none,
    distance2 :=
      if d2Support && conds.any (·.event == "condEventD2") then distance else none }

/-- `choConfig` and the fields derived from it for one neighbour cell. They are
set for a candidate cell with `reconfigurationWithSync` when the UE supports the
report for conditional handover and only measurement based conditions concern
the cell (`choReport`, `measurementOnly`), the report for time or location based
conditions (`ntnReport`), or the report for CHO with candidate SCGs
(`choScgReport`). -/
@[req "REQ-38331-5.3.10.5-015" "REQ-38331-5.3.10.5-016" "REQ-38331-5.3.10.5-017"
  "REQ-38331-5.3.10.5-018"]
def neighbourChoResult (choReport ntnReport choScgReport candidate measurementOnly : Bool)
    (conds : List Condition) (distance : Option Nat) : Option ChoResult :=
  if candidate && ((choReport && measurementOnly) || ntnReport || choScgReport) then
    some (choResult ntnReport conds distance)
  else none

@[req "REQ-38331-5.3.10.5-019"]
def distanceFromReference1 (d2Support d2Configured : Bool) (distance : Nat) : Option Nat :=
  if d2Support && d2Configured then some distance else none

theorem no_fulfilled_condition_no_trigger (c : List Condition)
    (h : ∀ x ∈ c, x.fulfilledAt = none) : (choResult true c none).firstTriggered = none := by
  have e : (c.filterMap fun c => c.fulfilledAt.map fun t => (c.event, t)) = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun x hx => ?_
    simp [h x hx]
  simp [choResult, earliest, e]

/-! ## CHO with candidate SCG -/

structure ScgCondition where
  choAt : Option Nat := none
  cpacAt : Option Nat := none
  deriving Repr, DecidableEq

inductive First where
  | cho
  | cpac
  | neither
  deriving Repr, DecidableEq

structure ScgInfo where
  first : Option First := none
  betweenFulfilments : Option Nat := none
  lastToFailure : Option Nat := none
  deriving Repr, DecidableEq

/-- `pCellId` and `psCellId` of an entry: those of the target candidate PCell
and PSCell stored in its `condRRCReconfig`. -/
def candidateIds (targetPCell targetPSCell : CellId) : Identity × Identity :=
  (identify targetPCell, identify targetPSCell)

/-- Which of the two conditions was fulfilled first, and how long before the
other one or before the failure. -/
def scgInfo (failure : Nat) (c : ScgCondition) : ScgInfo :=
  match c.choAt, c.cpacAt with
  | some a, some b =>
    { first := some (if a ≤ b then .cho else .cpac), betweenFulfilments := some (max a b - min a b) }
  | some a, none => { first := some .cho, lastToFailure := some (failure - a) }
  | none, some b => { first := some .cpac, lastToFailure := some (failure - b) }
  | none, none => {}

theorem both_or_failure_time (f : Nat) (c : ScgCondition) :
    (scgInfo f c).betweenFulfilments = none ∨ (scgInfo f c).lastToFailure = none := by
  obtain ⟨a, b⟩ := c
  cases a <;> cases b <;> simp [scgInfo]

def fulfilledWhenChoOnly (laterChoOnly : Bool) (choFulfilled cpacFulfilled : Bool) :
    Option First :=
  if !laterChoOnly then none
  else if choFulfilled then some .cho
  else if cpacFulfilled then some .cpac else some .neither

/-- The times of `cho-WithCandidateSCGInfoList`, one entry per `condReconfigList`
entry with both execution conditions, for a UE that supports the report for CHO
with candidate SCGs. -/
@[req "REQ-38331-5.3.10.5-020" "REQ-38331-5.3.10.5-021" "REQ-38331-5.3.10.5-022"
  "REQ-38331-5.3.10.5-023"]
def choScgTiming (supported : Bool) (failure : Nat) (entries : List ScgCondition) :
    List ScgInfo :=
  if supported then entries.map (scgInfo failure) else []

/-- The target cells of such an entry and what was fulfilled when a later
configuration without `condExecutionCondPSCell` arrived for the same PCell. -/
structure ScgTarget where
  pCell : CellId
  psCell : CellId
  laterChoOnly : Bool := false
  choFulfilled : Bool := false
  cpacFulfilled : Bool := false

/-- `pCellId`, `psCellId` and `fulfilledConfigWhenChoOnly` of each entry, for a
UE that supports the report for CHO with candidate SCGs. -/
@[req "REQ-38331-5.3.10.5-024" "REQ-38331-5.3.10.5-025" "REQ-38331-5.3.10.5-026"]
def choScgCells (supported : Bool) (entries : List ScgTarget) :
    List (Identity × Identity × Option First) :=
  if supported then
    entries.map fun e =>
      let ids := candidateIds e.pCell e.psCell
      (ids.1, ids.2, fulfilledWhenChoOnly e.laterChoOnly e.choFulfilled e.cpacFulfilled)
  else []

/-! ## Failure type, previous cell and times -/

@[req "REQ-38331-5.3.10.5-029"]
def reportedCRnti (handoverFailure : Bool) (source current : Nat) : Nat :=
  if handoverFailure then source else current

inductive LastHo where
  | daps
  | cho
  | ltm
  | choWithCandidateScg
  deriving Repr, DecidableEq

/-- What the last `reconfigurationWithSync` concerned, and the handover types
for which the UE supports the radio link failure report. -/
structure History where
  daps : Bool := false
  cho : Bool := false
  ltm : Bool := false
  choScg : Bool := false
  supportsDaps : Bool := true
  supportsCho : Bool := true
  supportsLtm : Bool := true
  supportsChoScg : Bool := true
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.10.5-037" "REQ-38331-5.3.10.5-038" "REQ-38331-5.3.10.5-039"]
def lastHoType (h : History) : Option LastHo :=
  if h.supportsCho && h.cho then some .cho else if h.supportsLtm && h.ltm then some .ltm
  else if h.supportsChoScg && h.choScg then some .choWithCandidateScg else none

@[req "REQ-38331-5.3.10.5-052" "REQ-38331-5.3.10.5-053" "REQ-38331-5.3.10.5-054"
  "REQ-38331-5.3.10.5-055"]
def lastHoTypeAtRlf (h : History) : Option LastHo :=
  if h.supportsDaps && h.daps then some .daps else lastHoType h

theorem daps_first_at_rlf (h : History) (s : h.supportsDaps = true) (d : h.daps = true) :
    lastHoTypeAtRlf h = some .daps := by
  simp [lastHoTypeAtRlf, s, d]

/-- The global identity and tracking area code of a previous cell. -/
structure CgiTac where
  global : Nat
  tac : Nat
  deriving Repr, DecidableEq

inductive FailureType where
  | rlf
  | hof
  deriving Repr, DecidableEq

structure Daps where
  /-- The UE supports the report for DAPS handover. -/
  supported : Bool := true
  /-- A DAPS bearer was configured while T304 was running. -/
  configured : Bool := false
  sourceRlfAt : Option Nat := none
  executedAt : Nat := 0
  sourceTrigger : LinkFail.Trigger := .t310
  deriving Repr, DecidableEq

structure DapsFields where
  connectionFailureType : FailureType
  lastHoType : Option LastHo := none
  timeConnSourceDapsFailure : Option Nat := none
  rlfCause : Option LinkFail.Cause := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.10.5-030" "REQ-38331-5.3.10.5-031" "REQ-38331-5.3.10.5-032"
  "REQ-38331-5.3.10.5-033"]
def handoverFailureDaps (d : Daps) : DapsFields :=
  if d.supported && d.configured then
    { connectionFailureType := .hof, lastHoType := some .daps,
      timeConnSourceDapsFailure := d.sourceRlfAt.map (· - d.executedAt),
      rlfCause := d.sourceRlfAt.map fun _ => LinkFail.rlfCause d.sourceTrigger }
  else { connectionFailureType := .hof }

structure Cho where
  /-- A conditional handover configuration is in the MCG
  `VarConditionalReconfig` and the UE supports the report. -/
  available : Bool := false
  executedTowardsTarget : Bool := false
  executionAt : Nat := 0
  targetConfigAt : Nat := 0
  lastConfigAt : Nat := 0
  candidates : List CellId := []
  /-- The physical identity and frequency of each measured neighbour. -/
  measured : List (Nat × Nat) := []
  deriving Repr, DecidableEq

/-- Time between receiving the relevant conditional configuration and executing
the handover that failed. -/
@[req "REQ-38331-5.3.10.5-034" "REQ-38331-5.3.10.5-035"]
def timeSinceChoReconfig (c : Cho) : Option Nat :=
  if c.available then
    some (c.executionAt - (if c.executedTowardsTarget then c.targetConfigAt else c.lastConfigAt))
  else none

/-- Candidates not already among the measured neighbours. -/
@[req "REQ-38331-5.3.10.5-036" "REQ-38331-5.3.10.5-060"]
def choCandidates (c : Cho) : List Identity :=
  if c.available then
    (c.candidates.filter fun p => !c.measured.contains (p.pci, p.frequency)).map identify
  else []

theorem candidates_not_repeated (c : Cho) :
    ∀ i ∈ choCandidates c, ∃ p ∈ c.candidates, (p.pci, p.frequency) ∉ c.measured ∧
      i = identify p := by
  intro i h
  unfold choCandidates at h
  split at h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    have := List.mem_filter.mp hp
    exact ⟨p, this.1, by simpa using this.2, rfl⟩
  · simp at h

structure Hof where
  target : CellId
  previous : CgiTac
  appliedAt : Nat
  failedAt : Nat
  deriving Repr, DecidableEq

structure HofFields where
  connectionFailureType : FailureType
  failedPCell : Identity
  previous : CgiTac
  timeConnFailure : Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.10.5-040" "REQ-38331-5.3.10.5-041" "REQ-38331-5.3.10.5-042"]
def handoverFailure (h : Hof) : HofFields :=
  { connectionFailureType := .hof, failedPCell := identify h.target, previous := h.previous,
    timeConnFailure := h.failedAt - h.appliedAt }

structure Mobility where
  toEutra : Bool := false
  eutraReport : Bool := true
  target : CellId
  previous : CgiTac
  initiatedAt : Nat := 0
  failedAt : Nat := 0
  voiceFallbackReport : Bool := true
  voiceFallbackIndication : Bool := false
  deriving Repr, DecidableEq

structure MobilityReport where
  connectionFailureType : FailureType
  eutraFailedPCell : Option Identity
  previous : CgiTac
  timeConnFailure : Nat
  voiceFallbackHo : Bool
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.10.5-044" "REQ-38331-5.3.10.5-045" "REQ-38331-5.3.10.5-046"
  "REQ-38331-5.3.10.5-047"]
def mobilityFailure (m : Mobility) : MobilityReport :=
  { connectionFailureType := .hof,
    eutraFailedPCell := if m.toEutra && m.eutraReport then some (identify m.target) else none,
    previous := m.previous, timeConnFailure := m.failedAt - m.initiatedAt,
    voiceFallbackHo := m.voiceFallbackReport && m.voiceFallbackIndication }

/-- A mobility from NR failure is reported as a handover failure. -/
@[req "REQ-38331-5.3.10.5-043"]
theorem mobility_failure_type (m : Mobility) : (mobilityFailure m).connectionFailureType = .hof :=
  rfl

/-- What kind of handover the last `reconfigurationWithSync` was. -/
inductive SyncKind where
  | intraNr
  | mcgLtm
  /-- A handover to NR from E-UTRA. -/
  | fromEutra
  deriving Repr, DecidableEq

structure LastSync where
  kind : SyncKind
  previous : CgiTac
  /-- The target of that handover is the PCell where the failure is detected. -/
  targetIsFailing : Bool := true
  /-- When the message was applied; for a handover from E-UTRA, received. -/
  appliedAt : Nat := 0
  history : History := {}
  deriving Repr, DecidableEq

structure Rlf where
  trigger : LinkFail.Trigger
  cell : CellId
  lastSync : Option LastSync := none
  /-- T316 or T311 ran before entering the cell. -/
  t316Before : Bool := false
  t311Before : Bool := false
  /-- The UE supports the report for inter-RAT handover from E-UTRA. -/
  eutraReport : Bool := true
  failedAt : Nat := 0
  deriving Repr, DecidableEq

structure RlfFields where
  connectionFailureType : FailureType
  rlfCause : LinkFail.Cause
  failedPCell : Identity
  previous : Option CgiTac := none
  eutraPrevious : Option CgiTac := none
  lastHoType : Option LastHo := none
  timeConnFailure : Option Nat := none
  deriving Repr, DecidableEq

/-- The fields that every radio link failure report has. -/
def rlfBase (r : Rlf) : RlfFields :=
  { connectionFailureType := .rlf, rlfCause := LinkFail.rlfCause r.trigger,
    failedPCell := identify r.cell }

/-- The previous cell is that of an intra NR handover or LTM switch that reached
this cell directly, or the E-UTRA cell of a handover from E-UTRA. -/
@[req "REQ-38331-5.3.10.5-048" "REQ-38331-5.3.10.5-049" "REQ-38331-5.3.10.5-050"]
def radioLinkFailure (r : Rlf) : RlfFields :=
  match r.lastSync with
  | none => rlfBase r
  | some s =>
    if s.kind ≠ .fromEutra && s.targetIsFailing && !r.t316Before && !r.t311Before then
      { rlfBase r with previous := some s.previous, lastHoType := lastHoTypeAtRlf s.history,
                       timeConnFailure := some (r.failedAt - s.appliedAt) }
    else if s.kind = .fromEutra && r.eutraReport then
      { rlfBase r with eutraPrevious := some s.previous,
                       timeConnFailure := some (r.failedAt - s.appliedAt) }
    else rlfBase r

@[req "REQ-38331-5.3.10.5-051" "REQ-38331-5.3.10.5-056"]
theorem previous_cell_reached_directly (r : Rlf) (s : LastSync) (h : r.lastSync = some s)
    (k : s.kind ≠ .fromEutra) (t : s.targetIsFailing = true) (a : r.t316Before = false)
    (b : r.t311Before = false) :
    (radioLinkFailure r).previous = some s.previous ∧
      (radioLinkFailure r).timeConnFailure = some (r.failedAt - s.appliedAt) := by
  simp [radioLinkFailure, h, k, t, a, b]

@[req "REQ-38331-5.3.10.5-057" "REQ-38331-5.3.10.5-058"]
theorem eutra_previous_cell (r : Rlf) (s : LastSync) (h : r.lastSync = some s)
    (k : s.kind = .fromEutra) (e : r.eutraReport = true) :
    (radioLinkFailure r).eutraPrevious = some s.previous ∧
      (radioLinkFailure r).previous = none ∧
      (radioLinkFailure r).timeConnFailure = some (r.failedAt - s.appliedAt) := by
  simp [radioLinkFailure, rlfBase, h, k, e]

theorem recovered_cell_has_no_previous (r : Rlf) (h : r.t311Before = true) :
    (radioLinkFailure r).previous = none := by
  unfold radioLinkFailure
  split
  · rfl
  · simp only [h, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
    split <;> rfl

@[req "REQ-38331-5.3.10.5-059"]
def timeSinceChoAtRlf (available : Bool) (failedAt lastConfigAt : Nat) : Option Nat :=
  if available then some (failedAt - lastConfigAt) else none

/-! ## Random access, LBT and monitoring details -/

structure Details where
  cause : LinkFail.Cause
  handover : Bool := false
  randomAccessTriggered : Bool := false
  duringRandomAccess : Bool := false
  intraRat : Bool := true
  deriving Repr, DecidableEq

def includesRaInfo (d : Details) : Bool :=
  if d.handover then d.intraRat && d.randomAccessTriggered
  else d.cause == .randomAccessProblem || d.cause == .beamFailureRecoveryFailure
    || (d.cause == .lbtFailure && d.duringRandomAccess)

/-- `ra-InformationCommon`: the random access information of clause 5.7.10.5
(`information`) is included for a random access related failure. -/
@[req "REQ-38331-5.3.10.5-061"]
def raInformationCommon {α : Type} (d : Details) (information : α) : Option α :=
  if includesRaInfo d then some information else none

@[req "REQ-38331-5.3.10.5-062"]
def lbtBwp (d : Details) (locationAndBandwidth subcarrierSpacing : Nat) : Option (Nat × Nat) :=
  if !d.handover && d.cause == .lbtFailure && !d.duringRandomAccess then
    some (locationAndBandwidth, subcarrierSpacing)
  else none

@[req "REQ-38331-5.3.10.5-063"]
def rlmConfig (cause : LinkFail.Cause) (ssbBitmap csiRsBitmap : Option (List Bool)) :
    Option (Option (List Bool) × Option (List Bool)) :=
  if cause == .t310Expiry || cause == .t312Expiry then some (ssbBitmap, csiRsBitmap) else none

/-- An LBT failure is described either by the random access or by the BWP. -/
theorem lbt_described_once (d : Details) (h : d.handover = false) (c : d.cause = .lbtFailure)
    (l s : Nat) : includesRaInfo d = (lbtBwp d l s).isNone := by
  obtain ⟨cause, ho, t, ra, i⟩ := d
  simp only at h c
  subst h c
  cases ra <;> simp [includesRaInfo, lbtBwp]

/-! ## Examples -/

#guard identify { pci := 3, frequency := 640000 } = .physical 3 640000
#guard scgInfo 100 { choAt := some 40 } = { first := some .cho, lastToFailure := some 60 }
#guard lastHoTypeAtRlf { ltm := true } = some .ltm
#guard rlmConfig .t310Expiry (some [true]) none = some (some [true], none)
private def recovered : Rlf :=
  { trigger := .t310, cell := { pci := 1, frequency := 5 }, t311Before := true,
    lastSync := some { kind := .intraNr, previous := { global := 7, tac := 2 } } }

#guard (radioLinkFailure recovered).previous = none

end FiveGLean.TS38331.RlfReport
