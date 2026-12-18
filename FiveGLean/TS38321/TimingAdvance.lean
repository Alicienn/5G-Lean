/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RaProcedure

/-!
# TS 38.321 clause 5.2: maintenance of uplink time alignment

In plain words: the UE may only transmit on the uplink while it knows its
timing advance. Every Timing Advance Group (TAG) has a `timeAlignmentTimer`.
A Timing Advance Command restarts it; when it expires the UE stops uplink
transmission on the cells of that TAG: it flushes the HARQ buffers, asks RRC
to release PUCCH and SRS, and clears configured grants and assignments. When
the timer of the primary TAG (PTAG) expires this is done for all Serving
Cells and every other `timeAlignmentTimer` is considered expired.

The entity is a `TimedMachine` (docs/LTS.md); one tick is 1 ms. Timers:
`timeAlignmentTimer` per TAG (at most four TAGs), `cg-SDT-TimeAlignmentTimer`,
`inactivePosSRS-TimeAlignmentTimer` and `inactivePosSRS-ValidityAreaTAT`.
Which TAGs form a Serving Cell with two TAGs is in `TaConfig`.

Main theorems:

* `expiry_ptag_flushes_harq`: the expiry of the only PTAG's
  `timeAlignmentTimer` flushes all HARQ buffers.
* `expiry_ptag_stops_all`: it also stops every other `timeAlignmentTimer`.
* `tacCe_starts_timer`: a Timing Advance Command MAC CE for a TAG with
  maintained NTA applies the command and (re)starts that TAG's timer.
* `ulAllowed_implies_running`: uplink transmission (other than preamble and
  MSGA) is allowed only if some governing timer runs.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- A Timing Advance Group identity (at most four TAGs). -/
abbrev TagId := Fin 4

/-- Timers of clause 5.2. -/
inductive TaTimer where
  | timeAlignmentTimer (g : TagId)
  | cgSdtTimeAlignmentTimer
  | inactivePosSrsTimeAlignmentTimer
  | inactivePosSrsValidityAreaTat
  /-- `ltm-TimeAlignmentTimer` (`second = false`) or `ltm-TimeAlignmentTimerTag2`
  (`second = true`) of the CLTM candidate cell in slot `c` (at most eight candidate
  cells are tracked: a model bound, the number is not limited by clause 5.2b). -/
  | ltmTimeAlignmentTimer (c : Fin 8) (second : Bool)
  deriving Repr, DecidableEq, Inhabited

instance : Enum TaTimer where
  all := [.timeAlignmentTimer 0, .timeAlignmentTimer 1, .timeAlignmentTimer 2,
    .timeAlignmentTimer 3, .cgSdtTimeAlignmentTimer, .inactivePosSrsTimeAlignmentTimer,
    .inactivePosSrsValidityAreaTat] ++
    (List.finRange 8).flatMap fun c => [.ltmTimeAlignmentTimer c false, .ltmTimeAlignmentTimer c true]
  complete t := by
    cases t with
    | timeAlignmentTimer g => revert g; decide
    | ltmTimeAlignmentTimer c s => revert c s; decide
    | _ => simp
  nodup := by decide

/-- A `CSI-ReportConfig` as clause 5.2 needs it on a `timeAlignmentTimer` expiry:
the TAG of the SCell whose PUCCH resource for mode-B UE-initiated CSI reporting it
indicates, whether it is a mode-B UE-initiated configuration, and the configured
grant Type 1 it indicates (if any). -/
structure CsiReportCfg where
  id : Nat
  tag : TagId := 0
  modeB : Bool := true
  cg1 : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- The configured grants Type 1 to clear when the PUCCH resources of the SCells of TAG
`g` are released: those indicated in a mode-B UE-initiated `CSI-ReportConfig` of such an
SCell and not indicated by any other `CSI-ReportConfig` (clause 5.2). -/
@[req "REQ-38321-5.2-061"]
def csiCg1ToClear (cs : List CsiReportCfg) (g : TagId) : List Nat :=
  cs.filterMap fun c =>
    match c.cg1 with
    | some n =>
      if c.modeB && c.tag == g && !(cs.any fun c' => c'.id != c.id && c'.cg1 == some n)
      then some n else none
    | none => none

/-- RRC configuration of the TAGs and timer values (ms). -/
structure TaConfig where
  /-- Whether the TAG is a primary TAG (the SpCell's). -/
  isPtag : TagId → Bool := fun g => g == 0
  /-- For a TAG of a Serving Cell configured with two TAGs, the other TAG of
  that cell (or, for the PTAGs of an SpCell with two PTAGs, the other PTAG). -/
  otherTag : TagId → Option TagId := fun _ => none
  /-- `timeAlignmentTimer` value of each TAG. -/
  tatValue : TagId → Nat := fun _ => 1000
  cgSdtValue : Nat := 1000
  posSrsValue : Nat := 1000
  posValidityValue : Nat := 1000
  /-- `ltm-TimeAlignmentTimer` value of the CLTM candidate cells. -/
  ltmTatValue : Nat := 1000
  /-- The `CSI-ReportConfig`s of the cell group. -/
  csiReports : List CsiReportCfg := []
  deriving Inhabited

/-- Inputs of the time alignment entity. -/
inductive TaInput where
  /-- Timing Advance Command MAC CE for a TAG. -/
  | tacMacCe (g : TagId) (cmd : Nat)
  /-- Timing Advance Command in a RAR or MSGB for TAG `g`. `cfra`: the
  preamble was not selected among the contention-based preambles. -/
  | tacInRar (g : TagId) (cmd : Nat) (cfra : Bool)
  /-- Absolute Timing Advance Command MAC CE in response to a MSGA with a
  C-RNTI MAC CE (clause 5.1.4a). -/
  | absoluteTacMacCe (g : TagId) (cmd : Nat)
  /-- Contention Resolution not successful (clause 5.1.5). -/
  | contentionResolutionFailed
  /-- Contention Resolution successful for an SI request, after the HARQ
  feedback was sent. -/
  | contentionResolutionSiHarqSent
  /-- Contention Resolution successful while CG-SDT or positioning SRS
  transmission in RRC_INACTIVE is ongoing. -/
  | contentionResolutionSucceeded
  /-- RRC is configured with `rach-LessHO` and `targetNTA`. -/
  | rachLessHandover (targetNta : Nat)
  /-- Upper layer instructions. -/
  | startPtagTimer (g : TagId)
  | startPosSrsTimer
  | stopPosSrsTimer
  | startCgSdtTimer
  | stopCgSdtTimer
  | startPosValidityTimer
  | stopPosValidityTimer
  /-- State indications from other procedures. -/
  | setCgSdtOngoing (b : Bool)
  | setPosSrsOngoing (b : Bool) (validityArea : Bool)
  | setRachLessCltmSwitch (b : Bool)
  /-- The maximum uplink timing difference between TAGs is exceeded and uplink
  transmission on the TAG is stopped. -/
  | maxTimingDifferenceExceeded (g : TagId)
  /-- Uplink synchronization indication / loss from upper layers (5.2a);
  `satelliteSwitch`: loss due to satellite switch with re-synchronization. -/
  | ulSyncIndication (afterSatelliteSwitchLoss : Bool)
  | ulSyncLoss (satelliteSwitch : Bool)
  /-- (Enhanced) LTM Cell Switch Command MAC CE (clause 6.1.3.75 and 6.1.3.75a):
  the Timing Advance Command (`isFff`: set as FFF) and whether the UE has
  successfully measured the Timing Advance (clause 5.18.35). -/
  | ltmCellSwitchCe (cmd : Nat) (isFff measured : Bool)
  /-- Conditional LTM cell switch procedure triggered for a CLTM candidate cell or
  indicated by upper layers (clause 5.36.3): the candidate cell, whether it has two
  TAGs, whether the TAG of the selected SSB / CSI-RS is the second one, and whether
  the UE has successfully measured the Timing Advance. -/
  | cltmSwitchTriggered (c : Fin 8) (twoTags tag2 measured : Bool)
  /-- LTM Candidate Timing Advance Command MAC CE (clause 6.1.3.4b) for a candidate
  cell and TAG (`tag2`: the second TAG; `twoTags`: the cell has two TAGs). -/
  | ltmCandidateTac (c : Fin 8) (twoTags tag2 : Bool) (cmd : Nat)
  /-- The CLTM candidate configuration(s) or all execution condition(s) of the cell
  were released (TS 38.331). -/
  | cltmConfigReleased (c : Fin 8)
  deriving Repr, DecidableEq

/-- Outputs: actions requested from other entities. -/
inductive TaOutput where
  | applyTimingAdvance (g : TagId) (cmd : Nat)
  | setNta (g : TagId) (value : Nat)
  | restoreNtaBeforeCommand (g : TagId)
  | maintainNta (all : Bool) (g : TagId)
  | flushAllHarq
  | flushHarqOfScells (g : TagId)
  | notifyRrcReleasePucch (all : Bool)
  | notifyRrcReleaseSrs (all : Bool)
  | clearConfiguredAssignmentsAndGrants (all : Bool)
  | clearSpCsiPusch (all : Bool)
  | clearByTciAssociation (g : TagId)
  | considerAllTatExpired
  | notifyRrcReleasePosSrs
  | initiateRandomAccessOnSpCell
  | considerRachBasedCltmOngoing
  | clearConfiguredUplinkGrants
  | cgSdtTerminated
  | indicateCgSdtTatExpiry
  | setNtaZero
  | zeroDifferentialKoffset
  | allowUplink
  | disallowUplink
  /-- Apply the Timing Advance measured by the UE (clause 5.18.35). -/
  | applyMeasuredTimingAdvance (g : TagId)
  /-- Apply the TA value stored for a CLTM candidate cell (clause 6.1.3.4b). -/
  | applyStoredTimingAdvance (g : TagId) (value : Nat)
  /-- Clear the configured grant Type 1 indicated in a `CSI-ReportConfig` whose
  PUCCH resource for mode-B UE-initiated CSI reporting is released. -/
  | clearCsiReportCg1 (grant : Nat)
  deriving Repr, DecidableEq

/-- State of the time alignment entity. -/
structure TaState where
  /-- NTA is maintained with the TAG. -/
  ntaMaintained : TagId → Bool := fun _ => true
  cgSdtOngoing : Bool := false
  posSrsOngoing : Bool := false
  validityAreaConfigured : Bool := false
  rachLessCltmSwitch : Bool := false
  /-- The TAG whose `timeAlignmentTimer` was started by a contention-based RAR
  and is stopped again if contention resolution fails. -/
  pendingCbTag : Option TagId := none
  /-- Uplink transmission is allowed after the synchronization indications of
  clause 5.2a. -/
  ulSyncAllowed : Bool := true
  /-- A PDCCH-free record of the last command applied (for tests). -/
  lastCommand : Option (TagId × Nat) := none
  /-- The TA value stored for each CLTM candidate cell and TAG (clause 5.2b). If the UE
  receives more TA values than it can store, which ones are kept is an implementation
  choice: here all (slots) are kept. -/
  cltmStored : Fin 8 → Bool → Option Nat := fun _ _ => none
  deriving Inhabited

/-- A step result. -/
abbrev TaStep := TaState × List (TimerCmd TaTimer) × List TaOutput

/-- Start or restart the `timeAlignmentTimer` of a TAG. -/
def tatStart (cfg : TaConfig) (g : TagId) : TimerCmd TaTimer :=
  .start (.timeAlignmentTimer g) (cfg.tatValue g)

/-- The timers started after a Timing Advance Command was applied to TAG `g`
outside the Random Access Response: the positioning SRS timer when that
transmission is ongoing (validity-area timer if configured), and the CG-SDT
timer if a CG-SDT procedure is ongoing, else the `timeAlignmentTimer` of the
TAG. -/
def tacTimers (cfg : TaConfig) (s : TaState) (g : TagId) : List (TimerCmd TaTimer) :=
  (if s.posSrsOngoing then
    [if s.validityAreaConfigured then .start .inactivePosSrsValidityAreaTat cfg.posValidityValue
     else .start .inactivePosSrsTimeAlignmentTimer cfg.posSrsValue]
   else []) ++
  [if s.cgSdtOngoing then .start .cgSdtTimeAlignmentTimer cfg.cgSdtValue else tatStart cfg g]

/-- Timers started after a Timing Advance Command MAC CE (clause 5.2): the
positioning SRS timer when that transmission is ongoing (validity-area timer
if configured), and the CG-SDT timer if a CG-SDT procedure is ongoing, else the
`timeAlignmentTimer` of the TAG. -/
@[req "REQ-38321-5.2-002" "REQ-38321-5.2-003" "REQ-38321-5.2-004" "REQ-38321-5.2-005"
  "REQ-38321-5.2-006"]
def onTacMacCe (cfg : TaConfig) (s : TaState) (g : TagId) (cmd : Nat) : TaStep :=
  if s.ntaMaintained g then
    ({ s with lastCommand := some (g, cmd) }, tacTimers cfg s g, [.applyTimingAdvance g cmd])
  else (s, [], [])

/-- Absolute Timing Advance Command MAC CE received in response to a MSGA
with a C-RNTI MAC CE (clause 5.2, clause 5.1.4a). For an SpCell configured with
two TAGs: apply the command for the PTAG and start or restart its
`timeAlignmentTimer` only. For an SpCell not configured with two TAGs: apply
the command for the PTAG, then the positioning SRS, CG-SDT or
`timeAlignmentTimer` rules as for the Timing Advance Command MAC CE. No
"NTA maintained" condition applies. -/
@[req "REQ-38321-5.2-024" "REQ-38321-5.2-025" "REQ-38321-5.2-026" "REQ-38321-5.2-027"
  "REQ-38321-5.2-028" "REQ-38321-5.2-029" "REQ-38321-5.2-030"]
def onAbsoluteTac (cfg : TaConfig) (s : TaState) (g : TagId) (cmd : Nat) : TaStep :=
  let s' := { s with lastCommand := some (g, cmd) }
  if (cfg.otherTag g).isSome then (s', [tatStart cfg g], [.applyTimingAdvance g cmd])
  else (s', tacTimers cfg s g, [.applyTimingAdvance g cmd])

/-- Timing Advance Command in a RAR or MSGB (clause 5.2). With a preamble not
selected among the contention-based ones: apply and start or restart the
timer. Otherwise only when the timer of the TAG is not running: apply, start,
and remember to stop it if contention resolution fails; else ignore. -/
@[req "REQ-38321-5.2-007" "REQ-38321-5.2-008" "REQ-38321-5.2-009" "REQ-38321-5.2-010"
  "REQ-38321-5.2-012" "REQ-38321-5.2-013" "REQ-38321-5.2-014" "REQ-38321-5.2-015"
  "REQ-38321-5.2-016" "REQ-38321-5.2-023"]
def onTacInRar (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId) (cmd : Nat)
    (cfra : Bool) : TaStep :=
  if cfra then
    ({ s with lastCommand := some (g, cmd) }, [tatStart cfg g], [.applyTimingAdvance g cmd])
  else if ctx.timers.isRunning (.timeAlignmentTimer g) then (s, [], [])
  else
    ({ s with lastCommand := some (g, cmd), pendingCbTag := some g }, [tatStart cfg g],
     [.applyTimingAdvance g cmd])

/-- Expiry of `timeAlignmentTimer` of TAG `g` (clause 5.2). -/
@[req "REQ-38321-5.2-050" "REQ-38321-5.2-051" "REQ-38321-5.2-052" "REQ-38321-5.2-053"
  "REQ-38321-5.2-054" "REQ-38321-5.2-055" "REQ-38321-5.2-056" "REQ-38321-5.2-057"
  "REQ-38321-5.2-058" "REQ-38321-5.2-059" "REQ-38321-5.2-060" "REQ-38321-5.2-062"
  "REQ-38321-5.2-063" "REQ-38321-5.2-064" "REQ-38321-5.2-065" "REQ-38321-5.2-066"
  "REQ-38321-5.2-067" "REQ-38321-5.2-068" "REQ-38321-5.2-069"]
def onTatExpiry (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId) : TaStep :=
  let otherRunning : Bool :=
    match cfg.otherTag g with
    | some o => ctx.timers.isRunning (.timeAlignmentTimer o)
    | none => false
  if cfg.isPtag g && !otherRunning then
    if s.rachLessCltmSwitch then
      ({ s with rachLessCltmSwitch := false }, [],
       [.initiateRandomAccessOnSpCell, .considerRachBasedCltmOngoing])
    else
      (s,
       [.stop (.timeAlignmentTimer 0), .stop (.timeAlignmentTimer 1),
        .stop (.timeAlignmentTimer 2), .stop (.timeAlignmentTimer 3)],
       [.flushAllHarq, .notifyRrcReleasePucch true, .notifyRrcReleaseSrs true,
        .clearConfiguredAssignmentsAndGrants true, .clearSpCsiPusch true,
        .considerAllTatExpired, .maintainNta true g])
  else if !cfg.isPtag g && !otherRunning then
    (s, [],
     [.flushHarqOfScells g, .notifyRrcReleasePucch false] ++
     (csiCg1ToClear cfg.csiReports g).map TaOutput.clearCsiReportCg1 ++
     [.notifyRrcReleaseSrs false,
      .clearConfiguredAssignmentsAndGrants false, .clearSpCsiPusch false, .maintainNta false g])
  else
    (s, [], [.clearByTciAssociation g, .maintainNta false g])

/-- Expiry of the other timers of clause 5.2. -/
@[req "REQ-38321-5.2-070" "REQ-38321-5.2-071" "REQ-38321-5.2-072" "REQ-38321-5.2-073"
  "REQ-38321-5.2-074" "REQ-38321-5.2-075"]
def onOtherExpiry (s : TaState) (t : TaTimer) (c_rntiPdcchAfterInitialTx : Bool := false) :
    TaStep :=
  match t with
  | .inactivePosSrsTimeAlignmentTimer => (s, [], [.notifyRrcReleasePosSrs])
  | .cgSdtTimeAlignmentTimer =>
    ({ s with cgSdtOngoing := s.cgSdtOngoing && c_rntiPdcchAfterInitialTx }, [],
     [.clearConfiguredUplinkGrants] ++
     (if c_rntiPdcchAfterInitialTx then [] else [.cgSdtTerminated, .indicateCgSdtTatExpiry]) ++
     [.flushAllHarq, .maintainNta false 0])
  | _ => (s, [], [])

/-- The handler. -/
@[req "REQ-38321-5.2-011" "REQ-38321-5.2-017" "REQ-38321-5.2-018" "REQ-38321-5.2-019"
  "REQ-38321-5.2-020" "REQ-38321-5.2-021" "REQ-38321-5.2-022" "REQ-38321-5.2-024"
  "REQ-38321-5.2-025" "REQ-38321-5.2-026" "REQ-38321-5.2-027" "REQ-38321-5.2-028"
  "REQ-38321-5.2-029" "REQ-38321-5.2-030" "REQ-38321-5.2-031" "REQ-38321-5.2-032"
  "REQ-38321-5.2-033" "REQ-38321-5.2-034" "REQ-38321-5.2-035" "REQ-38321-5.2-036"
  "REQ-38321-5.2-037" "REQ-38321-5.2-038" "REQ-38321-5.2-039" "REQ-38321-5.2-083"
  "REQ-38321-5.2-084" "REQ-38321-5.2-085" "REQ-38321-5.2-086" "REQ-38321-5.2-087"
  "REQ-38321-5.2-088" "REQ-38321-5.2-001" "REQ-38321-5.2-082" "REQ-38321-5.2-089"
  "REQ-38321-5.2-040" "REQ-38321-5.2-041" "REQ-38321-5.2-042" "REQ-38321-5.2-043"
  "REQ-38321-5.2-044" "REQ-38321-5.2-045" "REQ-38321-5.2-046" "REQ-38321-5.2-047"
  "REQ-38321-5.2-048" "REQ-38321-5.2-049" "REQ-38321-5.2-090" "REQ-38321-5.2-091"
  "REQ-38321-5.2-092" "REQ-38321-5.2-093"]
def taHandle (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) :
    TEvent TaInput TaTimer → TaStep
  | .input (.tacMacCe g cmd) => onTacMacCe cfg s g cmd
  | .input (.tacInRar g cmd cfra) => onTacInRar cfg ctx s g cmd cfra
  | .input (.absoluteTacMacCe g cmd) => onAbsoluteTac cfg s g cmd
  | .input .contentionResolutionFailed =>
    -- The NTA restore applies only to a Serving Cell not configured with two TAGs.
    match s.pendingCbTag with
    | some g =>
      ({ s with pendingCbTag := none }, [.stop (.timeAlignmentTimer g)],
       if !(cfg.otherTag g).isSome && (s.cgSdtOngoing || s.posSrsOngoing)
       then [.restoreNtaBeforeCommand g] else [])
    | none => (s, [], [])
  | .input .contentionResolutionSiHarqSent =>
    -- Only for a Serving Cell not configured with two TAGs.
    match s.pendingCbTag with
    | some g =>
      ({ s with pendingCbTag := none },
       if (cfg.otherTag g).isSome then [] else [.stop (.timeAlignmentTimer g)], [])
    | none => (s, [], [])
  | .input .contentionResolutionSucceeded =>
    -- Only for a Serving Cell not configured with two TAGs.
    match s.pendingCbTag with
    | some g =>
      let cg : List (TimerCmd TaTimer) :=
        if s.cgSdtOngoing then
          [.stop (.timeAlignmentTimer g), .start .cgSdtTimeAlignmentTimer cfg.cgSdtValue] else []
      let pos : List (TimerCmd TaTimer) :=
        if s.posSrsOngoing then
          [if s.validityAreaConfigured then .start .inactivePosSrsValidityAreaTat cfg.posValidityValue
           else .start .inactivePosSrsTimeAlignmentTimer cfg.posSrsValue] else []
      ({ s with pendingCbTag := none }, if (cfg.otherTag g).isSome then [] else cg ++ pos, [])
    | none => (s, [], [])
  | .input (.rachLessHandover n) =>
    -- `targetNTA` applies to the PTAG (the first TAG that `isPtag`).
    let ptag : TagId := ((List.finRange 4).find? cfg.isPtag).getD 0
    (s, [tatStart cfg ptag], [.setNta ptag n])
  | .input (.startPtagTimer g) => (s, [tatStart cfg g], [])
  | .input .startPosSrsTimer => (s, [.start .inactivePosSrsTimeAlignmentTimer cfg.posSrsValue], [])
  | .input .stopPosSrsTimer => (s, [.stop .inactivePosSrsTimeAlignmentTimer], [])
  | .input .startCgSdtTimer => (s, [.start .cgSdtTimeAlignmentTimer cfg.cgSdtValue], [])
  | .input .stopCgSdtTimer =>
    -- "consider the cg-SDT-TimeAlignmentTimer as expired": stop it and run the expiry actions
    let r := onOtherExpiry s .cgSdtTimeAlignmentTimer
    (r.1, [.stop .cgSdtTimeAlignmentTimer] ++ r.2.1, r.2.2)
  | .input .startPosValidityTimer =>
    (s, [.start .inactivePosSrsValidityAreaTat cfg.posValidityValue], [])
  | .input .stopPosValidityTimer => (s, [.stop .inactivePosSrsValidityAreaTat], [])
  | .input (.setCgSdtOngoing b) => ({ s with cgSdtOngoing := b }, [], [])
  | .input (.setPosSrsOngoing b v) => ({ s with posSrsOngoing := b, validityAreaConfigured := v }, [], [])
  | .input (.setRachLessCltmSwitch b) => ({ s with rachLessCltmSwitch := b }, [], [])
  | .input (.maxTimingDifferenceExceeded g) =>
    let e := onTatExpiry cfg ctx s g
    (e.1, [.stop (.timeAlignmentTimer g)] ++ e.2.1, e.2.2)
  | .input (.ulSyncIndication afterSwitch) =>
    ({ s with ulSyncAllowed := true }, [],
     (if afterSwitch then [.setNtaZero, .zeroDifferentialKoffset] else []) ++ [.allowUplink])
  | .input (.ulSyncLoss satSwitch) =>
    ({ s with ulSyncAllowed := false }, [],
     (if satSwitch then [] else [.flushAllHarq]) ++ [.disallowUplink])
  | .input (.ltmCellSwitchCe cmd isFff measured) =>
    let ptag : TagId := ((List.finRange 4).find? cfg.isPtag).getD 0
    if !isFff then (s, [tatStart cfg ptag], [.applyTimingAdvance ptag cmd])
    else if measured then (s, [tatStart cfg ptag], [.applyMeasuredTimingAdvance ptag])
    else (s, [], [])
  | .input (.cltmSwitchTriggered c twoTags tag2 measured) =>
    let ptag : TagId := ((List.finRange 4).find? cfg.isPtag).getD 0
    let second := twoTags && tag2
    let t := TaTimer.ltmTimeAlignmentTimer c second
    match ctx.timers.remaining t with
    | some rem =>
      (s, [.start (.timeAlignmentTimer ptag) rem],
       [.applyStoredTimingAdvance ptag ((s.cltmStored c second).getD 0)])
    | none =>
      if measured then (s, [tatStart cfg ptag], [.applyMeasuredTimingAdvance ptag])
      else (s, [], [])
  | .input (.ltmCandidateTac c twoTags tag2 cmd) =>
    let second := twoTags && tag2
    ({ s with cltmStored := fun c' t' => if c' = c && t' = second then some cmd else s.cltmStored c' t' },
     [.start (.ltmTimeAlignmentTimer c second) cfg.ltmTatValue], [])
  | .input (.cltmConfigReleased c) =>
    ({ s with cltmStored := fun c' t' => if c' = c then none else s.cltmStored c' t' },
     [.stop (.ltmTimeAlignmentTimer c false), .stop (.ltmTimeAlignmentTimer c true)], [])
  | .expiry (.timeAlignmentTimer g) => onTatExpiry cfg ctx s g
  | .expiry t => onOtherExpiry s t

/-- The time alignment entity as a timed machine. -/
def taMachine (cfg : TaConfig) : TimedMachine TaState TaInput TaOutput TaTimer where
  init := {}
  handle := taHandle cfg

/-! ## Uplink transmission rule -/

/-- Uplink transmission other than the Random Access Preamble and MSGA is
allowed on a Serving Cell only if a `timeAlignmentTimer` of a TAG of the cell
runs, or a CG-SDT procedure or positioning SRS transmission in RRC_INACTIVE
is ongoing (clause 5.2). -/
@[req "REQ-38321-5.2-076"]
def ulAllowed (running : TagId → Bool) (cellTags : List TagId) (cgSdt posSrs : Bool) : Bool :=
  cellTags.any running || cgSdt || posSrs

/-- Uplink transmission on any Serving Cell, other than the Random Access Preamble and
MSGA transmission on the SpCell, requires that a `timeAlignmentTimer` of a PTAG runs or
a CG-SDT procedure or positioning SRS transmission in RRC_INACTIVE is ongoing
(clause 5.2). `raPreambleOrMsgA`: the transmission is one of the excepted ones; `onSpCell`: it is on the SpCell. -/
@[req "REQ-38321-5.2-077"]
def ulAllowedAnyCell (ptagRunning : List Bool) (cgSdt posSrs raPreambleOrMsgA onSpCell : Bool) :
    Bool :=
  (raPreambleOrMsgA && onSpCell) || ptagRunning.any id || cgSdt || posSrs

/-- The exception covers the SpCell only: a preamble or MSGA on an SCell is not allowed
by it. -/
theorem ulAllowedAnyCell_scell (ptagRunning : List Bool) (cgSdt posSrs : Bool)
    (h : ptagRunning.any id = false) (hc : cgSdt = false) (hp : posSrs = false) :
    ulAllowedAnyCell ptagRunning cgSdt posSrs true false = false := by
  simp [ulAllowedAnyCell, h, hc, hp]

/-- During an ongoing CG-SDT procedure no uplink transmission other than the Random
Access Preamble and MSGA is performed when `cg-SDT-TimeAlignmentTimer` and the
positioning SRS timers (`inactivePosSRS-TimeAlignmentTimer` or
`inactivePosSRS-ValidityAreaTAT`) are not running. -/
@[req "REQ-38321-5.2-078"]
def ulAllowedCgSdt (cgSdtOngoing cgSdtTatRunning posSrsTatRunning raPreambleOrMsgA : Bool) :
    Bool :=
  raPreambleOrMsgA || !cgSdtOngoing || cgSdtTatRunning || posSrsTatRunning

/-- Uplink transmission (other than the Random Access Preamble and MSGA) using TCI
state(s) associated with a TAG is allowed only when its `timeAlignmentTimer` runs. -/
@[req "REQ-38321-5.2-079"]
def ulAllowedByTci (tciTagRunning : List Bool) (raPreambleOrMsgA : Bool) : Bool :=
  raPreambleOrMsgA || tciTagRunning.all id

/-- Multi-panel SDM PUSCH transmission is allowed only if every TCI state it uses is
associated with a TAG whose `timeAlignmentTimer` runs. -/
@[req "REQ-38321-5.2-080"]
def multiPanelSdmPuschAllowed (tciTagRunning : List Bool) : Bool := tciTagRunning.all id

/-- A UE Initiated Report Indication on PUCCH for a mode-B UE-initiated CSI report of a
Serving Cell is transmitted only if its TAG's `timeAlignmentTimer` runs. -/
@[req "REQ-38321-5.2-081"]
def ueInitiatedReportIndicationAllowed (tagRunning : Bool) : Bool := tagRunning

theorem ulAllowedByTci_not_running (l : List Bool) (h : ulAllowedByTci l false = true) :
    false ∉ l := by
  simp [ulAllowedByTci] at h
  simpa using h

theorem ulAllowed_implies_running (running : TagId → Bool) (cellTags : List TagId)
    (cgSdt posSrs : Bool) (h : ulAllowed running cellTags cgSdt posSrs = true) :
    (∃ g ∈ cellTags, running g = true) ∨ cgSdt = true ∨ posSrs = true := by
  simp [ulAllowed, List.any_eq_true] at h
  rcases h with (⟨g, hg, hr⟩ | h) | h
  · exact Or.inl ⟨g, hg, hr⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ## Theorems on the handler -/

/-- The expiry of the `timeAlignmentTimer` of a PTAG that has no running
partner PTAG, with no RACH-less CLTM switch ongoing, flushes all HARQ
buffers. -/
theorem expiry_ptag_flushes_harq (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (hp : cfg.isPtag g = true) (ho : cfg.otherTag g = none) (hr : s.rachLessCltmSwitch = false) :
    TaOutput.flushAllHarq ∈ (taHandle cfg ctx s (.expiry (.timeAlignmentTimer g))).2.2 := by
  simp [taHandle, onTatExpiry, hp, ho, hr]

/-- ... and stops (considers expired) every `timeAlignmentTimer`. -/
theorem expiry_ptag_stops_all (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (hp : cfg.isPtag g = true) (ho : cfg.otherTag g = none) (hr : s.rachLessCltmSwitch = false)
    (h : TagId) :
    TimerCmd.stop (TaTimer.timeAlignmentTimer h) ∈
      (taHandle cfg ctx s (.expiry (.timeAlignmentTimer g))).2.1 := by
  simp [taHandle, onTatExpiry, hp, ho, hr]
  revert h; decide

/-- A Timing Advance Command MAC CE for a TAG with maintained NTA applies the
command and starts the `timeAlignmentTimer` of the TAG when neither CG-SDT nor
positioning SRS is ongoing. -/
theorem tacCe_starts_timer (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (cmd : Nat) (hn : s.ntaMaintained g = true) (hc : s.cgSdtOngoing = false)
    (hp : s.posSrsOngoing = false) :
    TaOutput.applyTimingAdvance g cmd ∈ (taHandle cfg ctx s (.input (.tacMacCe g cmd))).2.2 ∧
    tatStart cfg g ∈ (taHandle cfg ctx s (.input (.tacMacCe g cmd))).2.1 := by
  simp [taHandle, onTacMacCe, tacTimers, hn, hc, hp]

end FiveGLean.TS38321
