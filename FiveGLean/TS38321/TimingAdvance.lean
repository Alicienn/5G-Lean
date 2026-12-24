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

Each sub-procedure is factored into small helpers corresponding to the exact
branches of clauses 5.2, 5.2a and 5.2b, and `taHandle` dispatches to them.

Main theorems:

* `expiry_ptag_flushes_harq`: the expiry of the only PTAG's
  `timeAlignmentTimer` flushes all HARQ buffers.
* `expiry_ptag_stops_all`: it also stops every other `timeAlignmentTimer`.
* `tacCe_starts_timer`: a Timing Advance Command MAC CE for a TAG with
  maintained NTA applies the command and (re)starts that TAG's timer.
* `ulAllowed_implies_running`: uplink transmission (other than preamble and
  MSGA) is allowed only if some governing timer runs.
* `ulSyncLoss_disallows_ul`, `cltmCandidateTac_stores_and_starts`: properties of
  clauses 5.2a and 5.2b.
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
  /-- `pdcchReceived`: a PDCCH addressed to the C-RNTI was received after the initial
  transmission for the CG-SDT with CCCH message. -/
  | stopCgSdtTimer (pdcchReceived : Bool := false)
  | startPosValidityTimer
  | stopPosValidityTimer
  /-- State indications from other procedures. -/
  | setCgSdtOngoing (b : Bool)
  /-- A PDCCH addressed to the C-RNTI was received after the initial transmission for the CG-SDT
  with CCCH message. -/
  | cgSdtPdcchReceived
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
  /-- A PDCCH addressed to the C-RNTI was received after the initial transmission of the ongoing
  CG-SDT procedure. -/
  cgSdtPdcchReceived : Bool := false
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

/-- Positioning SRS timer command started after a Timing Advance Command when positioning SRS
transmission in RRC_INACTIVE is ongoing (clause 5.2). -/
def tacPosSrsTimer (cfg : TaConfig) (s : TaState) : List (TimerCmd TaTimer) :=
  if s.posSrsOngoing then
    [if s.validityAreaConfigured then .start .inactivePosSrsValidityAreaTat cfg.posValidityValue
     else .start .inactivePosSrsTimeAlignmentTimer cfg.posSrsValue]
  else []

/-- CG-SDT or TAG `timeAlignmentTimer` command started after a Timing Advance Command
(clause 5.2). After an Absolute Timing Advance Command `g` is the PTAG. -/
def tacCgSdtOrTatTimer (cfg : TaConfig) (s : TaState) (g : TagId) : TimerCmd TaTimer :=
  if s.cgSdtOngoing then .start .cgSdtTimeAlignmentTimer cfg.cgSdtValue else tatStart cfg g

/-- The timers started after a Timing Advance Command was applied to TAG `g`
outside the Random Access Response: the positioning SRS timer when that
transmission is ongoing (validity-area timer if configured), and the CG-SDT
timer if a CG-SDT procedure is ongoing, else the `timeAlignmentTimer` of the
TAG. -/
def tacTimers (cfg : TaConfig) (s : TaState) (g : TagId) : List (TimerCmd TaTimer) :=
  tacPosSrsTimer cfg s ++ [tacCgSdtOrTatTimer cfg s g]

/-- Apply a Timing Advance Command MAC CE for TAG `g` when `NTA` is maintained (clause 5.2). -/
def tacMacCeApply (s : TaState) (g : TagId) (cmd : Nat) : Option (TaState × TaOutput) :=
  if s.ntaMaintained g then
    some ({ s with lastCommand := some (g, cmd) }, .applyTimingAdvance g cmd)
  else none

/-- Timers started after a Timing Advance Command MAC CE (clause 5.2): the
positioning SRS timer when that transmission is ongoing (validity-area timer
if configured), and the CG-SDT timer if a CG-SDT procedure is ongoing, else the
`timeAlignmentTimer` of the TAG. -/
@[req "REQ-38321-5.2-003" "REQ-38321-5.2-004" "REQ-38321-5.2-005" "REQ-38321-5.2-006"]
def onTacMacCe (cfg : TaConfig) (s : TaState) (g : TagId) (cmd : Nat) : TaStep :=
  match tacMacCeApply s g cmd with
  | some (s', out) => (s', tacTimers cfg s g, [out])
  | none => (s, [], [])

/-! ## Absolute Timing Advance Command MAC CE (clause 5.2) -/

/-- Absolute Timing Advance Command for an SpCell configured with two TAGs. -/
def absTacTwoTagsStep (cfg : TaConfig) (s : TaState) (g : TagId) (cmd : Nat) : TaStep :=
  ({ s with lastCommand := some (g, cmd) }, [tatStart cfg g], [.applyTimingAdvance g cmd])

/-- Absolute Timing Advance Command for an SpCell without two TAGs: apply the command and
start/restart the positioning SRS timer if ongoing. -/
def absTacOneTagPosSrs (cfg : TaConfig) (s : TaState) (g : TagId) (cmd : Nat) :
    TaState × List (TimerCmd TaTimer) × List TaOutput :=
  ({ s with lastCommand := some (g, cmd) }, tacPosSrsTimer cfg s, [.applyTimingAdvance g cmd])

/-- Absolute Timing Advance Command MAC CE received in response to a MSGA
with a C-RNTI MAC CE (clause 5.2, clause 5.1.4a). For an SpCell configured with
two TAGs: apply the command for the PTAG and start or restart its
`timeAlignmentTimer` only. For an SpCell not configured with two TAGs: apply
the command for the PTAG, then the positioning SRS, CG-SDT or
`timeAlignmentTimer` rules as for the Timing Advance Command MAC CE. No
"NTA maintained" condition applies. -/
@[req "REQ-38321-5.2-029" "REQ-38321-5.2-030"]
def onAbsoluteTac (cfg : TaConfig) (s : TaState) (g : TagId) (cmd : Nat) : TaStep :=
  if (cfg.otherTag g).isSome then absTacTwoTagsStep cfg s g cmd
  else
    let (s', posCmds, outs) := absTacOneTagPosSrs cfg s g cmd
    (s', posCmds ++ [tacCgSdtOrTatTimer cfg s g], outs)

/-! ## Timing Advance Command in RAR / MSGB and contention resolution (clause 5.2) -/

/-- RAR/MSGB Timing Advance Command for a Serving Cell with two TAGs, contention-free preamble. -/
def rarTwoTagCfraStep (cfg : TaConfig) (s : TaState) (g : TagId) (cmd : Nat) : TaStep :=
  ({ s with lastCommand := some (g, cmd) }, [tatStart cfg g], [.applyTimingAdvance g cmd])

/-- RAR/MSGB Timing Advance Command for a Serving Cell with two TAGs, contention-based preamble
(records `pendingCbTag` so contention resolution failure stops the timer). -/
def rarTwoTagCbStep (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId) (cmd : Nat) :
    TaStep :=
  if ctx.timers.isRunning (.timeAlignmentTimer g) then (s, [], [])
  else
    ({ s with lastCommand := some (g, cmd), pendingCbTag := some g }, [tatStart cfg g],
     [.applyTimingAdvance g cmd])

/-- RAR/MSGB Timing Advance Command for a Serving Cell without two TAGs, contention-free preamble. -/
def rarOneTagCfraStep (cfg : TaConfig) (s : TaState) (g : TagId) (cmd : Nat) : TaStep :=
  ({ s with lastCommand := some (g, cmd) }, [tatStart cfg g], [.applyTimingAdvance g cmd])

/-- RAR/MSGB Timing Advance Command for a Serving Cell without two TAGs, contention-based
preamble (ignore if timer is running). -/
def rarOneTagCbStep (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId) (cmd : Nat) :
    TaStep :=
  if ctx.timers.isRunning (.timeAlignmentTimer g) then (s, [], [])
  else
    ({ s with lastCommand := some (g, cmd), pendingCbTag := some g }, [tatStart cfg g],
     [.applyTimingAdvance g cmd])

/-- Timing Advance Command in a RAR or MSGB (clause 5.2). With a preamble not
selected among the contention-based ones: apply and start or restart the
timer. Otherwise only when the timer of the TAG is not running: apply, start,
and remember to stop it if contention resolution fails; else ignore. -/
def onTacInRar (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId) (cmd : Nat)
    (cfra : Bool) : TaStep :=
  if (cfg.otherTag g).isSome then
    if cfra then rarTwoTagCfraStep cfg s g cmd
    else rarTwoTagCbStep cfg ctx s g cmd
  else
    if cfra then rarOneTagCfraStep cfg s g cmd
    else rarOneTagCbStep cfg ctx s g cmd

/-- Restore `NTA` to its value before the Timing Advance Command when contention resolution
fails on a single-TAG Serving Cell during CG-SDT or positioning SRS in RRC_INACTIVE. -/
def onCrFailedRestoreNta (cfg : TaConfig) (s : TaState) (g : TagId) : List TaOutput :=
  if !(cfg.otherTag g).isSome && (s.cgSdtOngoing || s.posSrsOngoing)
  then [.restoreNtaBeforeCommand g] else []

/-- Timer updates when contention resolution succeeds on a single-TAG Serving Cell while CG-SDT
or positioning SRS transmission in RRC_INACTIVE is ongoing. -/
def onCrSucceededOneTag (cfg : TaConfig) (s : TaState) (g : TagId) : List (TimerCmd TaTimer) :=
  let cg : List (TimerCmd TaTimer) :=
    if s.cgSdtOngoing then
      [.stop (.timeAlignmentTimer g), .start .cgSdtTimeAlignmentTimer cfg.cgSdtValue] else []
  let pos : List (TimerCmd TaTimer) :=
    if s.posSrsOngoing then
      [if s.validityAreaConfigured then .start .inactivePosSrsValidityAreaTat cfg.posValidityValue
       else .start .inactivePosSrsTimeAlignmentTimer cfg.posSrsValue] else []
  cg ++ pos

/-! ## Upper-layer instructions and RACH-less HO (clause 5.2) -/

/-- Configuration of `rach-LessHO`: set PTAG `NTA` to `targetNta` and start its timer. -/
@[req "REQ-38321-5.2-031" "REQ-38321-5.2-032"]
def onRachLessHandover (cfg : TaConfig) (s : TaState) (targetNta : Nat) : TaStep :=
  let ptag : TagId := ((List.finRange 4).find? cfg.isPtag).getD 0
  (s, [tatStart cfg ptag], [.setNta ptag targetNta])

/-- Upper-layer instruction to stop or start `inactivePosSRS-TimeAlignmentTimer`. -/
@[req "REQ-38321-5.2-033" "REQ-38321-5.2-034"]
def onPosSrsTimerInstruction (cfg : TaConfig) (s : TaState) (start : Bool) : TaStep :=
  if start then (s, [.start .inactivePosSrsTimeAlignmentTimer cfg.posSrsValue], [])
  else (s, [.stop .inactivePosSrsTimeAlignmentTimer], [])

/-- Upper-layer instruction to stop or start `inactivePosSRS-ValidityAreaTAT`. -/
@[req "REQ-38321-5.2-037" "REQ-38321-5.2-038"]
def onPosValidityTimerInstruction (cfg : TaConfig) (s : TaState) (start : Bool) : TaStep :=
  if start then (s, [.start .inactivePosSrsValidityAreaTat cfg.posValidityValue], [])
  else (s, [.stop .inactivePosSrsValidityAreaTat], [])

/-- Upper-layer instruction to start the `timeAlignmentTimer` of the indicated PTAG. -/
def onStartPtagTimerInstruction (cfg : TaConfig) (s : TaState) (g : TagId) : TaStep :=
  (s, [tatStart cfg g], [])

/-! ## LTM and CLTM cell switch timing advance (clause 5.2) -/

/-- (Enhanced) LTM Cell Switch Command MAC CE when the Timing Advance Command is not `FFF`. -/
def onLtmCellSwitchTaNotFff (cfg : TaConfig) (s : TaState) (ptag : TagId) (cmd : Nat) : TaStep :=
  (s, [tatStart cfg ptag], [.applyTimingAdvance ptag cmd])

/-- (Enhanced) LTM Cell Switch Command MAC CE when the Timing Advance Command is `FFF` and the
UE has successfully measured the Timing Advance. -/
def onLtmCellSwitchTaFffMeasured (cfg : TaConfig) (s : TaState) (ptag : TagId) : TaStep :=
  (s, [tatStart cfg ptag], [.applyMeasuredTimingAdvance ptag])

/-- CLTM switch triggered for a single-TAG candidate cell with a running `ltm-TimeAlignmentTimer`. -/
def onCltmOneTagStored (s : TaState) (ptag : TagId) (c : Fin 8) (rem : Nat) : TaStep :=
  (s, [.start (.timeAlignmentTimer ptag) rem],
   [.applyStoredTimingAdvance ptag ((s.cltmStored c false).getD 0)])

/-- CLTM switch triggered for a two-TAG candidate cell with the selected TAG's timer running:
the stored value of that TAG is applied for the corresponding PTAG (`ptag` for the first TAG, the
other PTAG for the second one) and its `timeAlignmentTimer` starts with the remaining time. -/
def onCltmTwoTagStored (cfg : TaConfig) (s : TaState) (ptag : TagId) (c : Fin 8) (tag2 : Bool)
    (rem : Nat) : TaStep :=
  let g := if tag2 then (cfg.otherTag ptag).getD ptag else ptag
  (s, [.start (.timeAlignmentTimer g) rem],
   [.applyStoredTimingAdvance g ((s.cltmStored c tag2).getD 0)])

/-- CLTM switch fallback when no stored TA timer runs but the UE measured the Timing Advance. -/
def onCltmMeasuredFallback (cfg : TaConfig) (s : TaState) (ptag : TagId) : TaStep :=
  (s, [tatStart cfg ptag], [.applyMeasuredTimingAdvance ptag])

/-! ## Expiry actions (clause 5.2) -/

/-- PTAG `timeAlignmentTimer` expiry while a RACH-less CLTM cell switch is ongoing. -/
def tatExpiryRachLessCltm (s : TaState) : TaStep :=
  ({ s with rachLessCltmSwitch := false }, [],
   [.initiateRandomAccessOnSpCell, .considerRachBasedCltmOngoing])

/-- PTAG expiry: flush all HARQ buffers and notify RRC to release PUCCH and SRS. -/
def tatExpiryPtagFlushAndNotify : List TaOutput :=
  [.flushAllHarq, .notifyRrcReleasePucch true, .notifyRrcReleaseSrs true]

/-- PTAG expiry: clear configured assignments/grants and SP-CSI PUSCH, expire all timers, and
maintain `NTA` of all TAGs. -/
def tatExpiryPtagClearAndExpire (g : TagId) : List TaOutput :=
  [.clearConfiguredAssignmentsAndGrants true, .clearSpCsiPusch true,
   .considerAllTatExpired, .maintainNta true g]

/-- SCell TAG expiry (no running partner TAG): flush HARQ and notify RRC to release PUCCH/SRS. -/
def tatExpiryStagFlushAndNotify (cfg : TaConfig) (g : TagId) : List TaOutput :=
  [.flushHarqOfScells g, .notifyRrcReleasePucch false] ++
    (csiCg1ToClear cfg.csiReports g).map TaOutput.clearCsiReportCg1 ++
    [.notifyRrcReleaseSrs false]

/-- SCell TAG expiry (no running partner TAG): clear configured assignments/grants and SP-CSI
PUSCH, and maintain `NTA` of this TAG. -/
def tatExpiryStagClearAndMaintain (g : TagId) : List TaOutput :=
  [.clearConfiguredAssignmentsAndGrants false, .clearSpCsiPusch false, .maintainNta false g]

/-- A resource associated with activated TCI state TAGs on a Serving Cell configured with two
TAGs (clause 5.2). -/
structure TwoTagResource where
  /-- Identifier of the assignment, grant or SP-CSI PUSCH resource. -/
  id : Nat
  /-- TAG(s) of the activated TCI state(s) for all PUCCH resources of a DL assignment, or for
  the UL grant / SP-CSI PUSCH resource. -/
  tciTags : List TagId
  deriving Repr, DecidableEq

/-- Resources cleared when the `timeAlignmentTimer` of TAG `g` expires on a two-TAG Serving Cell
whose other TAG's timer is still running (clause 5.2); `none` when the Serving Cell of `g` has no
other TAG or that TAG's timer is not running. -/
def twoTagResourcesToClear (cfg : TaConfig) (ctx : TCtx TaTimer) (g : TagId)
    (dlAssignments ulGrants spCsiPusch : List TwoTagResource) :
    Option (List Nat × List Nat × List Nat × TaOutput) :=
  if !(cfg.otherTag g).any fun o => ctx.timers.isRunning (.timeAlignmentTimer o) then none else
  let associated := fun (r : TwoTagResource) => !r.tciTags.isEmpty && r.tciTags.all (· == g)
  some ((dlAssignments.filter associated).map (·.id),
    (ulGrants.filter associated).map (·.id),
    (spCsiPusch.filter associated).map (·.id),
    .maintainNta false g)

/-- Expiry of `timeAlignmentTimer` of TAG `g` (clause 5.2). For a PTAG without a running partner
during a RACH-less CLTM cell switch, Random Access is initiated on the SpCell. -/
@[req "REQ-38321-5.2-050" "REQ-38321-5.2-051"]
def onTatExpiry (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId) : TaStep :=
  let otherRunning : Bool :=
    match cfg.otherTag g with
    | some o => ctx.timers.isRunning (.timeAlignmentTimer o)
    | none => false
  if cfg.isPtag g && !otherRunning then
    if s.rachLessCltmSwitch then tatExpiryRachLessCltm s
    else
      (s,
       [.stop (.timeAlignmentTimer 0), .stop (.timeAlignmentTimer 1),
        .stop (.timeAlignmentTimer 2), .stop (.timeAlignmentTimer 3)],
       tatExpiryPtagFlushAndNotify ++ tatExpiryPtagClearAndExpire g)
  else if !cfg.isPtag g && !otherRunning then
    (s, [], tatExpiryStagFlushAndNotify cfg g ++ tatExpiryStagClearAndMaintain g)
  else
    (s, [], [.clearByTciAssociation g, .maintainNta false g])

/-- Expiry for a PTAG with no running partner PTAG and no RACH-less CLTM switch ongoing: all
HARQ buffers are flushed and RRC is notified to release PUCCH and SRS. -/
@[req "REQ-38321-5.2-052" "REQ-38321-5.2-053" "REQ-38321-5.2-054"]
theorem onTatExpiry_ptag_release (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (hp : cfg.isPtag g = true)
    (ho : ∀ o, cfg.otherTag g = some o → ctx.timers.isRunning (.timeAlignmentTimer o) = false)
    (hr : s.rachLessCltmSwitch = false) :
    let out := (onTatExpiry cfg ctx s g).2.2
    TaOutput.flushAllHarq ∈ out ∧ TaOutput.notifyRrcReleasePucch true ∈ out ∧
      TaOutput.notifyRrcReleaseSrs true ∈ out := by
  cases h : cfg.otherTag g with
  | none => simp [onTatExpiry, hp, h, hr, tatExpiryPtagFlushAndNotify]
  | some o => simp [onTatExpiry, hp, h, ho o h, hr, tatExpiryPtagFlushAndNotify]

/-- In the same case the configured assignments, grants and SP-CSI PUSCH resources are cleared,
all `timeAlignmentTimer`s are considered expired and `NTA` of all TAGs is maintained. -/
@[req "REQ-38321-5.2-055" "REQ-38321-5.2-056" "REQ-38321-5.2-057" "REQ-38321-5.2-058"]
theorem onTatExpiry_ptag_clear (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (hp : cfg.isPtag g = true)
    (ho : ∀ o, cfg.otherTag g = some o → ctx.timers.isRunning (.timeAlignmentTimer o) = false)
    (hr : s.rachLessCltmSwitch = false) :
    let out := (onTatExpiry cfg ctx s g).2.2
    TaOutput.clearConfiguredAssignmentsAndGrants true ∈ out ∧
      TaOutput.clearSpCsiPusch true ∈ out ∧ TaOutput.considerAllTatExpired ∈ out ∧
      TaOutput.maintainNta true g ∈ out := by
  cases h : cfg.otherTag g with
  | none =>
    simp [onTatExpiry, hp, h, hr, tatExpiryPtagFlushAndNotify, tatExpiryPtagClearAndExpire]
  | some o =>
    simp [onTatExpiry, hp, h, ho o h, hr, tatExpiryPtagFlushAndNotify, tatExpiryPtagClearAndExpire]

/-- Expiry for an SCell TAG with no running partner TAG: the HARQ buffers of those SCells are
flushed, RRC is notified to release PUCCH and SRS, and the configured grants Type 1 of released
mode-B CSI report configurations are cleared. -/
@[req "REQ-38321-5.2-059" "REQ-38321-5.2-060" "REQ-38321-5.2-061" "REQ-38321-5.2-062"]
theorem onTatExpiry_scell_release (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (hp : cfg.isPtag g = false)
    (ho : ∀ o, cfg.otherTag g = some o → ctx.timers.isRunning (.timeAlignmentTimer o) = false) :
    let out := (onTatExpiry cfg ctx s g).2.2
    TaOutput.flushHarqOfScells g ∈ out ∧ TaOutput.notifyRrcReleasePucch false ∈ out ∧
      (∀ i ∈ csiCg1ToClear cfg.csiReports g, TaOutput.clearCsiReportCg1 i ∈ out) ∧
      TaOutput.notifyRrcReleaseSrs false ∈ out := by
  cases h : cfg.otherTag g with
  | none =>
    simp +contextual [onTatExpiry, hp, h, tatExpiryStagFlushAndNotify]
  | some o =>
    simp +contextual [onTatExpiry, hp, h, ho o h, tatExpiryStagFlushAndNotify]

/-- In the same case the configured assignments, grants and SP-CSI PUSCH resources of those
SCells are cleared and `NTA` of the TAG is maintained. -/
@[req "REQ-38321-5.2-063" "REQ-38321-5.2-064" "REQ-38321-5.2-065"]
theorem onTatExpiry_scell_clear (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (hp : cfg.isPtag g = false)
    (ho : ∀ o, cfg.otherTag g = some o → ctx.timers.isRunning (.timeAlignmentTimer o) = false) :
    let out := (onTatExpiry cfg ctx s g).2.2
    TaOutput.clearConfiguredAssignmentsAndGrants false ∈ out ∧
      TaOutput.clearSpCsiPusch false ∈ out ∧ TaOutput.maintainNta false g ∈ out := by
  cases h : cfg.otherTag g with
  | none => simp [onTatExpiry, hp, h, tatExpiryStagClearAndMaintain]
  | some o => simp [onTatExpiry, hp, h, ho o h, tatExpiryStagClearAndMaintain]

/-- Expiry while the partner TAG's timer is running: a configured DL assignment, UL grant or
SP-CSI PUSCH resource whose activated TCI states are all associated with the expired TAG is
cleared, and `NTA` of that TAG is maintained. -/
@[req "REQ-38321-5.2-066" "REQ-38321-5.2-067" "REQ-38321-5.2-068" "REQ-38321-5.2-069"]
theorem onTatExpiry_twoTags_clear (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState)
    (g o : TagId) (ho : cfg.otherTag g = some o)
    (hr : ctx.timers.isRunning (.timeAlignmentTimer o) = true)
    (dl ul csi : List TwoTagResource) :
    (onTatExpiry cfg ctx s g).2.2 = [.clearByTciAssociation g, .maintainNta false g] ∧
      ∃ cleared, twoTagResourcesToClear cfg ctx g dl ul csi = some cleared ∧
        (∀ r ∈ dl, r.tciTags ≠ [] → (∀ t ∈ r.tciTags, t = g) → r.id ∈ cleared.1) ∧
        (∀ r ∈ ul, r.tciTags ≠ [] → (∀ t ∈ r.tciTags, t = g) → r.id ∈ cleared.2.1) ∧
        (∀ r ∈ csi, r.tciTags ≠ [] → (∀ t ∈ r.tciTags, t = g) → r.id ∈ cleared.2.2.1) := by
  have key : ∀ (l : List TwoTagResource), ∀ r ∈ l, r.tciTags ≠ [] → (∀ t ∈ r.tciTags, t = g) →
      r.id ∈ (l.filter fun x => !x.tciTags.isEmpty && x.tciTags.all (· == g)).map (·.id) := by
    intro l r hm hne hall
    refine List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hm, ?_⟩, rfl⟩
    simp [hne]
    exact hall
  refine ⟨by simp [onTatExpiry, ho, hr], _, by simp [twoTagResourcesToClear, ho, hr]; rfl,
    key dl, key ul, key csi⟩

/-- Expiry of `inactivePosSRS-TimeAlignmentTimer`. -/
def onPosSrsExpiry (s : TaState) : TaStep :=
  (s, [], [.notifyRrcReleasePosSrs])

/-- On expiry of `cg-SDT-TimeAlignmentTimer` the `NTA` of its TAG, the PTAG, is maintained. -/
def cgSdtExpiryMaintainNta (ptag : TagId) : TaOutput := .maintainNta false ptag

/-- Expiry of `cg-SDT-TimeAlignmentTimer`. -/
def onCgSdtExpiry (s : TaState) (ptag : TagId) (c_rntiPdcchAfterInitialTx : Bool) : TaStep :=
  ({ s with cgSdtOngoing := s.cgSdtOngoing && c_rntiPdcchAfterInitialTx }, [],
   [.clearConfiguredUplinkGrants] ++
   (if c_rntiPdcchAfterInitialTx then [] else [.cgSdtTerminated, .indicateCgSdtTatExpiry]) ++
   [.flushAllHarq, cgSdtExpiryMaintainNta ptag])

/-- Expiry of the other timers of clause 5.2. -/
def onOtherExpiry (cfg : TaConfig) (s : TaState) (t : TaTimer)
    (c_rntiPdcchAfterInitialTx : Bool := false) : TaStep :=
  match t with
  | .inactivePosSrsTimeAlignmentTimer => onPosSrsExpiry s
  | .cgSdtTimeAlignmentTimer =>
    onCgSdtExpiry s (((List.finRange 4).find? cfg.isPtag).getD 0) c_rntiPdcchAfterInitialTx
  | _ => (s, [], [])

/-- Upper-layer instruction to start or stop (consider expired) `cg-SDT-TimeAlignmentTimer`. -/
@[req "REQ-38321-5.2-035" "REQ-38321-5.2-036"]
def onCgSdtTimerInstruction (cfg : TaConfig) (s : TaState) (start : Bool)
    (c_rntiPdcchAfterInitialTx : Bool := false) : TaStep :=
  if start then (s, [.start .cgSdtTimeAlignmentTimer cfg.cgSdtValue], [])
  else
    let r := onOtherExpiry cfg s .cgSdtTimeAlignmentTimer c_rntiPdcchAfterInitialTx
    (r.1, [.stop .cgSdtTimeAlignmentTimer] ++ r.2.1, r.2.2)

/-! ## Maintenance of UL synchronization (clause 5.2a) -/

/-- Clause 5.2a: indication of uplink synchronization from upper layers. -/
def onUlSyncIndication (cfg : TaConfig) (s : TaState) (afterSatelliteSwitchLoss : Bool) :
    TaStep :=
  let ptag : TagId := ((List.finRange 4).find? cfg.isPtag).getD 0
  ({ s with ulSyncAllowed := true }, [],
   (if afterSatelliteSwitchLoss then [.setNta ptag 0, .zeroDifferentialKoffset] else []) ++
     [.allowUplink])

/-- Clause 5.2a: indication of uplink synchronization loss from upper layers. -/
def onUlSyncLoss (s : TaState) (satelliteSwitch : Bool) : TaStep :=
  ({ s with ulSyncAllowed := false }, [],
   (if satelliteSwitch then [] else [.flushAllHarq]) ++ [.disallowUplink])

/-! ## Maintenance of UL synchronization for CLTM candidate cell (clause 5.2b) -/

/-- Clause 5.2b: LTM Candidate Timing Advance Command MAC CE for a candidate cell with two TAGs. -/
def onCltmCandidateTacTwoTags (cfg : TaConfig) (s : TaState) (c : Fin 8) (tag2 : Bool)
    (cmd : Nat) : TaStep :=
  ({ s with cltmStored := fun c' t' => if c' = c && t' = tag2 then some cmd else s.cltmStored c' t' },
   [.start (.ltmTimeAlignmentTimer c tag2) cfg.ltmTatValue], [])

/-- Clause 5.2b: LTM Candidate Timing Advance Command MAC CE for a candidate cell with one TAG. -/
def onCltmCandidateTacOneTag (cfg : TaConfig) (s : TaState) (c : Fin 8) (cmd : Nat) : TaStep :=
  ({ s with cltmStored := fun c' t' => if c' = c && t' = false then some cmd else s.cltmStored c' t' },
   [.start (.ltmTimeAlignmentTimer c false) cfg.ltmTatValue], [])

/-- Contention Resolution not successful after a contention-based preamble whose Timing Advance
Command started a `timeAlignmentTimer`: that timer is stopped. -/
@[req "REQ-38321-5.2-018"]
def onCrFailed (cfg : TaConfig) (s : TaState) : TaStep :=
  match s.pendingCbTag with
  | some g =>
    ({ s with pendingCbTag := none }, [.stop (.timeAlignmentTimer g)],
     onCrFailedRestoreNta cfg s g)
  | none => (s, [], [])

/-- Contention Resolution successful for an SI request, after the HARQ feedback for the MAC PDU
with the UE Contention Resolution Identity MAC CE was transmitted: on a Serving Cell without two
TAGs the `timeAlignmentTimer` started by the Timing Advance Command is stopped. -/
def onCrSiHarqSent (cfg : TaConfig) (s : TaState) : TaStep :=
  match s.pendingCbTag with
  | some g =>
    ({ s with pendingCbTag := none },
     if (cfg.otherTag g).isSome then [] else [.stop (.timeAlignmentTimer g)], [])
  | none => (s, [], [])

/-- The handler. -/
def taHandle (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) :
    TEvent TaInput TaTimer → TaStep
  | .input (.tacMacCe g cmd) => onTacMacCe cfg s g cmd
  | .input (.tacInRar g cmd cfra) => onTacInRar cfg ctx s g cmd cfra
  | .input (.absoluteTacMacCe g cmd) => onAbsoluteTac cfg s g cmd
  | .input .contentionResolutionFailed => onCrFailed cfg s
  | .input .contentionResolutionSiHarqSent => onCrSiHarqSent cfg s
  | .input .contentionResolutionSucceeded =>
    match s.pendingCbTag with
    | some g =>
      ({ s with pendingCbTag := none },
       if (cfg.otherTag g).isSome then [] else onCrSucceededOneTag cfg s g, [])
    | none => (s, [], [])
  | .input (.rachLessHandover n) => onRachLessHandover cfg s n
  | .input (.startPtagTimer g) => onStartPtagTimerInstruction cfg s g
  | .input .startPosSrsTimer => onPosSrsTimerInstruction cfg s true
  | .input .stopPosSrsTimer => onPosSrsTimerInstruction cfg s false
  | .input .startCgSdtTimer => onCgSdtTimerInstruction cfg s true
  | .input (.stopCgSdtTimer received) =>
    onCgSdtTimerInstruction cfg s false (received || s.cgSdtPdcchReceived)
  | .input .startPosValidityTimer => onPosValidityTimerInstruction cfg s true
  | .input .stopPosValidityTimer => onPosValidityTimerInstruction cfg s false
  | .input (.setCgSdtOngoing b) =>
    ({ s with cgSdtOngoing := b, cgSdtPdcchReceived := false }, [], [])
  | .input .cgSdtPdcchReceived => ({ s with cgSdtPdcchReceived := true }, [], [])
  | .input (.setPosSrsOngoing b v) => ({ s with posSrsOngoing := b, validityAreaConfigured := v }, [], [])
  | .input (.setRachLessCltmSwitch b) => ({ s with rachLessCltmSwitch := b }, [], [])
  | .input (.maxTimingDifferenceExceeded g) =>
    let e := onTatExpiry cfg ctx s g
    (e.1, [.stop (.timeAlignmentTimer g)] ++ e.2.1, e.2.2)
  | .input (.ulSyncIndication afterSwitch) => onUlSyncIndication cfg s afterSwitch
  | .input (.ulSyncLoss satSwitch) => onUlSyncLoss s satSwitch
  | .input (.ltmCellSwitchCe cmd isFff measured) =>
    let ptag : TagId := ((List.finRange 4).find? cfg.isPtag).getD 0
    if !isFff then onLtmCellSwitchTaNotFff cfg s ptag cmd
    else if measured then onLtmCellSwitchTaFffMeasured cfg s ptag
    else (s, [], [])
  | .input (.cltmSwitchTriggered c twoTags tag2 measured) =>
    let ptag : TagId := ((List.finRange 4).find? cfg.isPtag).getD 0
    let second := twoTags && tag2
    let t := TaTimer.ltmTimeAlignmentTimer c second
    match ctx.timers.remaining t with
    | some rem =>
      if twoTags then onCltmTwoTagStored cfg s ptag c second rem
      else onCltmOneTagStored s ptag c rem
    | none =>
      if measured then onCltmMeasuredFallback cfg s ptag
      else (s, [], [])
  | .input (.ltmCandidateTac c twoTags tag2 cmd) =>
    if twoTags then onCltmCandidateTacTwoTags cfg s c tag2 cmd
    else onCltmCandidateTacOneTag cfg s c cmd
  | .input (.cltmConfigReleased c) =>
    ({ s with cltmStored := fun c' t' => if c' = c then none else s.cltmStored c' t' },
     [.stop (.ltmTimeAlignmentTimer c false), .stop (.ltmTimeAlignmentTimer c true)], [])
  | .expiry (.timeAlignmentTimer g) => onTatExpiry cfg ctx s g
  | .expiry t => onOtherExpiry cfg s t s.cgSdtPdcchReceived

/-- Contention Resolution succeeds while a command applied after a contention-based preamble is
pending on a single-TAG Serving Cell: during CG-SDT the `timeAlignmentTimer` is stopped and the
CG-SDT timer started; during positioning SRS transmission in RRC_INACTIVE the validity area timer
is started if the area is configured, else the positioning SRS time alignment timer. -/
@[req "REQ-38321-5.2-019" "REQ-38321-5.2-020" "REQ-38321-5.2-021" "REQ-38321-5.2-022"]
theorem taHandle_cr_succeeded (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (hp : s.pendingCbTag = some g) (h1 : cfg.otherTag g = none) :
    let cmds := (taHandle cfg ctx s (.input .contentionResolutionSucceeded)).2.1
    (s.cgSdtOngoing = true → TimerCmd.stop (TaTimer.timeAlignmentTimer g) ∈ cmds ∧
        TimerCmd.start TaTimer.cgSdtTimeAlignmentTimer cfg.cgSdtValue ∈ cmds) ∧
      (s.posSrsOngoing = true → s.validityAreaConfigured = true →
        TimerCmd.start TaTimer.inactivePosSrsValidityAreaTat cfg.posValidityValue ∈ cmds) ∧
      (s.posSrsOngoing = true → s.validityAreaConfigured = false →
        TimerCmd.start TaTimer.inactivePosSrsTimeAlignmentTimer cfg.posSrsValue ∈ cmds) := by
  cases hc : s.cgSdtOngoing <;> cases hs : s.posSrsOngoing <;>
    cases hv : s.validityAreaConfigured <;>
    simp [taHandle, onCrSucceededOneTag, hp, h1, hc, hs, hv]

/-- On a single-TAG Serving Cell the timer started by a Timing Advance Command after a
contention-based preamble is stopped both when Contention Resolution is not successful and when
it is successful for an SI request, after the HARQ feedback was transmitted. -/
@[req "REQ-38321-5.2-017"]
theorem taHandle_cr_stops_timer (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (hp : s.pendingCbTag = some g) (h1 : cfg.otherTag g = none) :
    TimerCmd.stop (TaTimer.timeAlignmentTimer g) ∈
        (taHandle cfg ctx s (.input .contentionResolutionFailed)).2.1 ∧
      TimerCmd.stop (TaTimer.timeAlignmentTimer g) ∈
        (taHandle cfg ctx s (.input .contentionResolutionSiHarqSent)).2.1 := by
  simp [taHandle, onCrFailed, onCrSiHarqSent, hp, h1]

/-- A CLTM switch to a candidate cell without two TAGs whose `ltm-TimeAlignmentTimer` is running:
the stored value is applied for the PTAG and its timer started with the remaining time. -/
@[req "REQ-38321-5.2-044" "REQ-38321-5.2-045"]
theorem taHandle_cltm_oneTag (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (c : Fin 8)
    (tag2 measured : Bool) (rem : Nat)
    (h : ctx.timers.remaining (.ltmTimeAlignmentTimer c false) = some rem) :
    let ptag : TagId := ((List.finRange 4).find? cfg.isPtag).getD 0
    let r := taHandle cfg ctx s (.input (.cltmSwitchTriggered c false tag2 measured))
    r.2.2 = [.applyStoredTimingAdvance ptag ((s.cltmStored c false).getD 0)] ∧
      r.2.1 = [.start (.timeAlignmentTimer ptag) rem] := by
  simp [taHandle, onCltmOneTagStored, h]

/-- A CLTM switch to a candidate cell with two TAGs whose timer for the selected TAG is running:
the stored value of that TAG is applied for the corresponding PTAG and its timer started with the
remaining time. -/
@[req "REQ-38321-5.2-046" "REQ-38321-5.2-047"]
theorem taHandle_cltm_twoTags (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (c : Fin 8)
    (tag2 measured : Bool) (rem : Nat)
    (h : ctx.timers.remaining (.ltmTimeAlignmentTimer c tag2) = some rem) :
    let ptag : TagId := ((List.finRange 4).find? cfg.isPtag).getD 0
    let g := if tag2 then (cfg.otherTag ptag).getD ptag else ptag
    let r := taHandle cfg ctx s (.input (.cltmSwitchTriggered c true tag2 measured))
    r.2.2 = [.applyStoredTimingAdvance g ((s.cltmStored c tag2).getD 0)] ∧
      r.2.1 = [.start (.timeAlignmentTimer g) rem] := by
  simp [taHandle, onCltmTwoTagStored, h]

/-- The time alignment entity as a timed machine. -/
def taMachine (cfg : TaConfig) : TimedMachine TaState TaInput TaOutput TaTimer where
  init := {}
  handle := taHandle cfg

/-! ## Uplink transmission rule -/

/-- Uplink transmission is allowed on a Serving Cell if it is a Random Access Preamble or MSGA
transmission (`raPreambleOrMsgA`), if a `timeAlignmentTimer` of a TAG of the cell runs, or if a
CG-SDT procedure or positioning SRS transmission in RRC_INACTIVE is ongoing (clause 5.2). -/
@[req "REQ-38321-5.2-076"]
def ulAllowed (running : TagId → Bool) (cellTags : List TagId)
    (cgSdt posSrs raPreambleOrMsgA : Bool) : Bool :=
  raPreambleOrMsgA || cellTags.any running || cgSdt || posSrs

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
def ulAllowedCgSdt (cgSdtOngoing cgSdtTatRunning posSrsTatRunning posSrsValidityTatRunning
    raPreambleOrMsgA : Bool) : Bool :=
  raPreambleOrMsgA || !cgSdtOngoing || cgSdtTatRunning || posSrsTatRunning
    || posSrsValidityTatRunning

/-- Uplink transmission (other than the Random Access Preamble and MSGA) using TCI
state(s) associated with a TAG is allowed only when its `timeAlignmentTimer` runs. -/
@[req "REQ-38321-5.2-079"]
def ulAllowedByTci (tciTagRunning : List Bool) (raPreambleOrMsgA : Bool) : Bool :=
  raPreambleOrMsgA || tciTagRunning.all id

/-- Multi-panel SDM PUSCH transmission is allowed only if every TCI state it uses is
associated with a TAG whose `timeAlignmentTimer` runs. -/
@[req "REQ-38321-5.2-080"]
def multiPanelSdmPuschAllowed (multipanelSchemeSdm : Bool) (puschTciTagRunning : List Bool) :
    Bool :=
  !multipanelSchemeSdm || puschTciTagRunning.all id

/-- A UE Initiated Report Indication on PUCCH for a mode-B UE-initiated CSI report of a
Serving Cell is transmitted only if its TAG's `timeAlignmentTimer` runs. -/
@[req "REQ-38321-5.2-081"]
def ueInitiatedReportIndicationAllowed (modeB tagRunning : Bool) : Bool := !modeB || tagRunning

theorem ulAllowedByTci_not_running (l : List Bool) (h : ulAllowedByTci l false = true) :
    false ∉ l := by
  simp [ulAllowedByTci] at h
  simpa using h

theorem ulAllowed_implies_running (running : TagId → Bool) (cellTags : List TagId)
    (cgSdt posSrs : Bool) (h : ulAllowed running cellTags cgSdt posSrs false = true) :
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
  simp [taHandle, onTatExpiry, hp, ho, hr, tatExpiryPtagFlushAndNotify]

/-- ... and stops (considers expired) every `timeAlignmentTimer`. -/
theorem expiry_ptag_stops_all (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (hp : cfg.isPtag g = true) (ho : cfg.otherTag g = none) (hr : s.rachLessCltmSwitch = false)
    (h : TagId) :
    TimerCmd.stop (TaTimer.timeAlignmentTimer h) ∈
      (taHandle cfg ctx s (.expiry (.timeAlignmentTimer g))).2.1 := by
  simp [taHandle, onTatExpiry, hp, ho, hr]
  revert h; decide

/-! ## Timing Advance Command reception, case by case (clause 5.2) -/

/-- A Timing Advance Command MAC CE for a TAG with maintained `NTA`: the command is applied for
that TAG. -/
@[req "REQ-38321-5.2-002"]
theorem taHandle_tacMacCe_apply (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (cmd : Nat) (hn : s.ntaMaintained g = true) :
    (taHandle cfg ctx s (.input (.tacMacCe g cmd))).2.2 = [.applyTimingAdvance g cmd] := by
  simp [taHandle, onTacMacCe, tacMacCeApply, hn]

/-- RAR or MSGB command, Serving Cell with two TAGs, contention-free preamble: the command is
applied for the indicated TAG and its `timeAlignmentTimer` is started or restarted. -/
@[req "REQ-38321-5.2-007" "REQ-38321-5.2-008"]
theorem taHandle_rar_twoTags_cfra (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (cmd : Nat) (h : (cfg.otherTag g).isSome = true) :
    taHandle cfg ctx s (.input (.tacInRar g cmd true)) =
      ({ s with lastCommand := some (g, cmd) }, [tatStart cfg g],
        [.applyTimingAdvance g cmd]) := by
  simp [taHandle, onTacInRar, rarTwoTagCfraStep, h]

/-- RAR or MSGB command, Serving Cell with two TAGs, contention-based preamble: ignored if the
`timeAlignmentTimer` of the TAG is running, else applied and the timer started. -/
@[req "REQ-38321-5.2-009" "REQ-38321-5.2-010" "REQ-38321-5.2-012"]
theorem taHandle_rar_twoTags_cb (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (cmd : Nat) (h : (cfg.otherTag g).isSome = true) :
    taHandle cfg ctx s (.input (.tacInRar g cmd false)) =
      if ctx.timers.isRunning (.timeAlignmentTimer g) then (s, [], [])
      else ({ s with lastCommand := some (g, cmd), pendingCbTag := some g }, [tatStart cfg g],
        [.applyTimingAdvance g cmd]) := by
  simp [taHandle, onTacInRar, rarTwoTagCbStep, h]

/-- Serving Cell with two TAGs: after a contention-based command that started the
`timeAlignmentTimer` of a TAG, unsuccessful Contention Resolution stops that timer. -/
@[req "REQ-38321-5.2-011"]
theorem taHandle_rar_twoTags_cr_failed (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState)
    (g : TagId) (cmd : Nat) (h : (cfg.otherTag g).isSome = true)
    (hr : ctx.timers.isRunning (.timeAlignmentTimer g) = false) :
    (taHandle cfg ctx (taHandle cfg ctx s (.input (.tacInRar g cmd false))).1
        (.input .contentionResolutionFailed)).2.1 = [.stop (.timeAlignmentTimer g)] := by
  simp [taHandle, onTacInRar, rarTwoTagCbStep, onCrFailed, h, hr]

/-- RAR or MSGB command, Serving Cell without two TAGs, contention-free preamble: the command is
applied and the `timeAlignmentTimer` of the TAG is started or restarted. -/
@[req "REQ-38321-5.2-013" "REQ-38321-5.2-014"]
theorem taHandle_rar_oneTag_cfra (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (cmd : Nat) (h : (cfg.otherTag g).isSome = false) :
    taHandle cfg ctx s (.input (.tacInRar g cmd true)) =
      ({ s with lastCommand := some (g, cmd) }, [tatStart cfg g],
        [.applyTimingAdvance g cmd]) := by
  simp [taHandle, onTacInRar, rarOneTagCfraStep, h]

/-- RAR or MSGB command, Serving Cell without two TAGs, contention-based preamble: ignored if the
`timeAlignmentTimer` of the TAG is running, else applied and the timer started. -/
@[req "REQ-38321-5.2-015" "REQ-38321-5.2-016" "REQ-38321-5.2-023"]
theorem taHandle_rar_oneTag_cb (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (cmd : Nat) (h : (cfg.otherTag g).isSome = false) :
    taHandle cfg ctx s (.input (.tacInRar g cmd false)) =
      if ctx.timers.isRunning (.timeAlignmentTimer g) then (s, [], [])
      else ({ s with lastCommand := some (g, cmd), pendingCbTag := some g }, [tatStart cfg g],
        [.applyTimingAdvance g cmd]) := by
  simp [taHandle, onTacInRar, rarOneTagCbStep, h]

/-- Absolute Timing Advance Command MAC CE, SpCell with two TAGs: the command is applied for the
indicated PTAG and its `timeAlignmentTimer` is started or restarted. -/
@[req "REQ-38321-5.2-024" "REQ-38321-5.2-025"]
theorem taHandle_absTac_twoTags (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (cmd : Nat) (_hp : cfg.isPtag g = true) (h : (cfg.otherTag g).isSome = true) :
    taHandle cfg ctx s (.input (.absoluteTacMacCe g cmd)) =
      ({ s with lastCommand := some (g, cmd) }, [tatStart cfg g],
        [.applyTimingAdvance g cmd]) := by
  simp [taHandle, onAbsoluteTac, absTacTwoTagsStep, h]

/-- Absolute Timing Advance Command MAC CE, SpCell without two TAGs: the command is applied for
the PTAG; with positioning SRS transmission ongoing the validity area timer is started if the area
is configured, else the positioning SRS time alignment timer. -/
@[req "REQ-38321-5.2-026" "REQ-38321-5.2-027" "REQ-38321-5.2-028"]
theorem taHandle_absTac_oneTag (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (cmd : Nat) (_hp : cfg.isPtag g = true) (h : (cfg.otherTag g).isSome = false) :
    taHandle cfg ctx s (.input (.absoluteTacMacCe g cmd)) =
      ({ s with lastCommand := some (g, cmd) },
        (if s.posSrsOngoing then
          [if s.validityAreaConfigured then
              .start .inactivePosSrsValidityAreaTat cfg.posValidityValue
            else .start .inactivePosSrsTimeAlignmentTimer cfg.posSrsValue]
          else []) ++ [tacCgSdtOrTatTimer cfg s g],
        [.applyTimingAdvance g cmd]) := by
  simp [taHandle, onAbsoluteTac, absTacOneTagPosSrs, tacPosSrsTimer, h]

/-! ## Instructions, LTM switches and timer expiries, case by case (clause 5.2) -/

/-- The upper layer instruction to start the `timeAlignmentTimer` of an indicated PTAG starts that
timer. -/
@[req "REQ-38321-5.2-039"]
theorem taHandle_startPtagTimer (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (_hp : cfg.isPtag g = true) :
    taHandle cfg ctx s (.input (.startPtagTimer g)) = (s, [tatStart cfg g], []) := by
  simp [taHandle, onStartPtagTimerInstruction]

/-- (Enhanced) LTM Cell Switch Command MAC CE with a Timing Advance Command not set as `FFF`: the
command is applied for the PTAG and its `timeAlignmentTimer` is started or restarted. -/
@[req "REQ-38321-5.2-040" "REQ-38321-5.2-041"]
theorem taHandle_ltmSwitch_command (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (cmd : Nat)
    (measured : Bool) :
    let ptag : TagId := ((List.finRange 4).find? cfg.isPtag).getD 0
    taHandle cfg ctx s (.input (.ltmCellSwitchCe cmd false measured)) =
      (s, [tatStart cfg ptag], [.applyTimingAdvance ptag cmd]) := by
  simp [taHandle, onLtmCellSwitchTaNotFff]

/-- (Enhanced) LTM Cell Switch Command MAC CE with a Timing Advance Command set as `FFF` and a
successful measurement: the measured value is applied for the PTAG and its `timeAlignmentTimer` is
started or restarted. -/
@[req "REQ-38321-5.2-042" "REQ-38321-5.2-043"]
theorem taHandle_ltmSwitch_measured (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState)
    (cmd : Nat) :
    let ptag : TagId := ((List.finRange 4).find? cfg.isPtag).getD 0
    taHandle cfg ctx s (.input (.ltmCellSwitchCe cmd true true)) =
      (s, [tatStart cfg ptag], [.applyMeasuredTimingAdvance ptag]) := by
  simp [taHandle, onLtmCellSwitchTaFffMeasured]

/-- Conditional LTM cell switch without a running `ltm-TimeAlignmentTimer` for the candidate cell
and TAG, but with a successful measurement: the measured value is applied for the PTAG and its
`timeAlignmentTimer` is started or restarted. -/
@[req "REQ-38321-5.2-048" "REQ-38321-5.2-049"]
theorem taHandle_cltm_measured (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (c : Fin 8)
    (twoTags tag2 : Bool)
    (h : ctx.timers.remaining (.ltmTimeAlignmentTimer c (twoTags && tag2)) = none) :
    let ptag : TagId := ((List.finRange 4).find? cfg.isPtag).getD 0
    taHandle cfg ctx s (.input (.cltmSwitchTriggered c twoTags tag2 true)) =
      (s, [tatStart cfg ptag], [.applyMeasuredTimingAdvance ptag]) := by
  simp [taHandle, onCltmMeasuredFallback, h]

/-- Expiry of `inactivePosSRS-TimeAlignmentTimer`: RRC is notified to release the positioning SRS
configuration for RRC_INACTIVE. -/
@[req "REQ-38321-5.2-070"]
theorem taHandle_posSrsTat_expiry (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) :
    taHandle cfg ctx s (.expiry .inactivePosSrsTimeAlignmentTimer) =
      (s, [], [.notifyRrcReleasePosSrs]) := by
  simp [taHandle, onOtherExpiry, onPosSrsExpiry]

/-- Expiry of `cg-SDT-TimeAlignmentTimer`: configured uplink grants are cleared, all HARQ buffers
are flushed and the `NTA` of the PTAG is maintained. -/
@[req "REQ-38321-5.2-071" "REQ-38321-5.2-074" "REQ-38321-5.2-075"]
theorem taHandle_cgSdtTat_expiry (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) :
    let ptag : TagId := ((List.finRange 4).find? cfg.isPtag).getD 0
    let outs := (taHandle cfg ctx s (.expiry .cgSdtTimeAlignmentTimer)).2.2
    TaOutput.clearConfiguredUplinkGrants ∈ outs ∧ TaOutput.flushAllHarq ∈ outs ∧
      TaOutput.maintainNta false ptag ∈ outs := by
  simp [taHandle, onOtherExpiry, onCgSdtExpiry, cgSdtExpiryMaintainNta]

/-- Expiry of `cg-SDT-TimeAlignmentTimer` without any PDCCH received after the initial CG-SDT
transmission: the CG-SDT procedure is terminated and the expiry is indicated to the upper layer. -/
@[req "REQ-38321-5.2-072" "REQ-38321-5.2-073"]
theorem taHandle_cgSdtTat_expiry_noPdcch (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState)
    (h : s.cgSdtPdcchReceived = false) :
    let r := taHandle cfg ctx s (.expiry .cgSdtTimeAlignmentTimer)
    r.1.cgSdtOngoing = false ∧ TaOutput.cgSdtTerminated ∈ r.2.2 ∧
      TaOutput.indicateCgSdtTatExpiry ∈ r.2.2 := by
  simp [taHandle, onOtherExpiry, onCgSdtExpiry, h]

/-- After a PDCCH addressed to the C-RNTI was received, the expiry of `cg-SDT-TimeAlignmentTimer`
does not terminate the CG-SDT procedure. -/
theorem taHandle_cgSdtTat_expiry_pdcch (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState)
    (h : s.cgSdtPdcchReceived = true) :
    TaOutput.cgSdtTerminated ∉
      (taHandle cfg ctx s (.expiry .cgSdtTimeAlignmentTimer)).2.2 := by
  simp [taHandle, onOtherExpiry, onCgSdtExpiry, cgSdtExpiryMaintainNta, h]

/-- Indication of uplink synchronization from upper layers: uplink transmission is allowed; after
a loss due to satellite switch with re-synchronization, the PTAG `NTA` is first set to zero and a
zero Differential Koffset is indicated to lower layers. -/
@[req "REQ-38321-5.2-083" "REQ-38321-5.2-084" "REQ-38321-5.2-085"]
theorem taHandle_ulSyncIndication (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState)
    (afterSatelliteSwitchLoss : Bool) :
    let ptag : TagId := ((List.finRange 4).find? cfg.isPtag).getD 0
    taHandle cfg ctx s (.input (.ulSyncIndication afterSatelliteSwitchLoss)) =
      ({ s with ulSyncAllowed := true }, [],
        (if afterSatelliteSwitchLoss then [.setNta ptag 0, .zeroDifferentialKoffset] else []) ++
          [.allowUplink]) := by
  simp [taHandle, onUlSyncIndication]

/-- Indication of uplink synchronization loss from upper layers: uplink transmission is not
allowed; HARQ buffers are flushed unless the loss is due to satellite switch with
re-synchronization. -/
@[req "REQ-38321-5.2-086" "REQ-38321-5.2-087" "REQ-38321-5.2-088"]
theorem taHandle_ulSyncLoss (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState)
    (satelliteSwitch : Bool) :
    taHandle cfg ctx s (.input (.ulSyncLoss satelliteSwitch)) =
      ({ s with ulSyncAllowed := false }, [],
        (if satelliteSwitch then [] else [.flushAllHarq]) ++ [.disallowUplink]) := by
  simp [taHandle, onUlSyncLoss]

/-- LTM Candidate Timing Advance Command MAC CE for a candidate cell with two TAGs: the value is
stored for the indicated cell and TAG and the timer of that TAG is started or restarted. -/
@[req "REQ-38321-5.2-090" "REQ-38321-5.2-091"]
theorem taHandle_ltmCandidateTac_twoTags (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState)
    (c : Fin 8) (tag2 : Bool) (cmd : Nat) :
    taHandle cfg ctx s (.input (.ltmCandidateTac c true tag2 cmd)) =
      ({ s with cltmStored := fun c' t' =>
          if c' = c && t' = tag2 then some cmd else s.cltmStored c' t' },
        [.start (.ltmTimeAlignmentTimer c tag2) cfg.ltmTatValue], []) := by
  simp [taHandle, onCltmCandidateTacTwoTags]

/-- LTM Candidate Timing Advance Command MAC CE for a candidate cell without two TAGs: the value
is stored for the indicated cell and its `ltm-TimeAlignmentTimer` is started or restarted. -/
@[req "REQ-38321-5.2-092" "REQ-38321-5.2-093"]
theorem taHandle_ltmCandidateTac_oneTag (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState)
    (c : Fin 8) (tag2 : Bool) (cmd : Nat) :
    taHandle cfg ctx s (.input (.ltmCandidateTac c false tag2 cmd)) =
      ({ s with cltmStored := fun c' t' =>
          if c' = c && t' = false then some cmd else s.cltmStored c' t' },
        [.start (.ltmTimeAlignmentTimer c false) cfg.ltmTatValue], []) := by
  simp [taHandle, onCltmCandidateTacOneTag]

/-- A Timing Advance Command MAC CE for a TAG with maintained NTA applies the
command and starts the `timeAlignmentTimer` of the TAG when neither CG-SDT nor
positioning SRS is ongoing. -/
theorem tacCe_starts_timer (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState) (g : TagId)
    (cmd : Nat) (hn : s.ntaMaintained g = true) (hc : s.cgSdtOngoing = false)
    (hp : s.posSrsOngoing = false) :
    TaOutput.applyTimingAdvance g cmd ∈ (taHandle cfg ctx s (.input (.tacMacCe g cmd))).2.2 ∧
    tatStart cfg g ∈ (taHandle cfg ctx s (.input (.tacMacCe g cmd))).2.1 := by
  simp [taHandle, onTacMacCe, tacMacCeApply, tacTimers, tacPosSrsTimer, tacCgSdtOrTatTimer,
    hn, hc, hp]

/-- Clause 5.2a: uplink synchronization loss always disables uplink transmission and flushes
HARQ buffers when the loss is not due to satellite switch with re-synchronization. -/
theorem ulSyncLoss_disallows_ul (s : TaState) (satSwitch : Bool) :
    (onUlSyncLoss s satSwitch).1.ulSyncAllowed = false ∧
      TaOutput.disallowUplink ∈ (onUlSyncLoss s satSwitch).2.2 ∧
      (satSwitch = false → TaOutput.flushAllHarq ∈ (onUlSyncLoss s satSwitch).2.2) := by
  refine ⟨by simp [onUlSyncLoss], by simp [onUlSyncLoss], ?_⟩
  intro h
  simp [onUlSyncLoss, h]

/-- Clause 5.2a: uplink synchronization indication after satellite switch loss zeros `NTA` and
Differential Koffset and allows uplink transmission. -/
theorem ulSyncIndication_after_switch (cfg : TaConfig) (s : TaState) :
    (onUlSyncIndication cfg s true).1.ulSyncAllowed = true ∧
      (onUlSyncIndication cfg s true).2.2 =
        [.setNta (((List.finRange 4).find? cfg.isPtag).getD 0) 0, .zeroDifferentialKoffset,
          .allowUplink] := by
  simp [onUlSyncIndication]

/-- Clause 5.2b: receiving an LTM Candidate Timing Advance Command MAC CE stores the TA value
and starts the corresponding `ltm-TimeAlignmentTimer` (or `ltm-TimeAlignmentTimerTag2`). -/
theorem cltmCandidateTac_stores_and_starts (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState)
    (c : Fin 8) (twoTags tag2 : Bool) (cmd : Nat) :
    let effTag2 := twoTags && tag2
    let step := taHandle cfg ctx s (.input (.ltmCandidateTac c twoTags tag2 cmd))
    step.1.cltmStored c effTag2 = some cmd ∧
      step.2.1 = [.start (.ltmTimeAlignmentTimer c effTag2) cfg.ltmTatValue] := by
  cases twoTags <;> cases tag2 <;>
    simp [taHandle, onCltmCandidateTacTwoTags, onCltmCandidateTacOneTag]

/-! ## Module checks -/

example :
    twoTagResourcesToClear { otherTag := fun _ => some 0 }
      { timers := ⟨fun _ => some 5⟩, now := 0 } 1
      [{ id := 10, tciTags := [1, 1] }, { id := 11, tciTags := [1, 2] }]
      [{ id := 20, tciTags := [1] }]
      [{ id := 30, tciTags := [] }] =
      some ([10], [20], [], .maintainNta false 1) := by decide

example :
    twoTagResourcesToClear { otherTag := fun _ => some 0 }
      { timers := ⟨fun _ => none⟩, now := 0 } 1 [{ id := 10, tciTags := [1] }] [] [] =
      none := by decide

example :
    (onUlSyncIndication {} {} true).2.2 =
      [.setNta 0 0, .zeroDifferentialKoffset, .allowUplink] := by decide

example :
    (onCltmCandidateTacTwoTags {} {} 2 true 42).1.cltmStored 2 true = some 42 := by decide

end FiveGLean.TS38321
