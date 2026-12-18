/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Misc.Engine

/-!
# Warning message transmission (TS 38.413 clause 8.9)

Write-Replace Warning, PWS Cancel, PWS Restart Indication and PWS Failure
Indication. The NG-RAN node keeps the table of ongoing broadcasts per cell
(`NodeState.bcasts`). The cells designated by a warning area are given by the
parameter `Cfg.cellsOf` (the area is a list of cell identities, tracking areas
or emergency area IDs whose mapping to cells is a node configuration).
-/

namespace FiveGLean.TS38413.Misc

open FiveGLean.ASN1 FiveGLean.Spec

/-- The cells of the broadcast: those of the Warning Area List, or all the cells
of the NG-RAN node when the IE is absent. -/
@[req "REQ-38413-8.9.1.2-007" "REQ-38413-8.9.2.2-002" "REQ-38413-8.9.2.2-006"]
def warnCells (cfg : Cfg) (areas : Option Val) : List Nat :=
  match areas with
  | none => cfg.allCells
  | some a => cfg.cellsOf a

/-- Whether the secondary notification (the warning message itself) is
broadcast, given the abnormal conditions of 8.9.1.4: a number of broadcasts of
0 without the Concurrent Warning Message Indicator, or a repetition period of 0
with a number of broadcasts other than 1, stop the broadcast. -/
@[req "REQ-38413-8.9.1.4-001" "REQ-38413-8.9.1.4-002" "REQ-38413-8.9.1.4-003"]
def secondaryAllowed (r : WriteReq) : Bool :=
  (r.concurrent || r.broadcasts != 0) && (r.repetition != 0 || r.broadcasts == 1)

/-- Whether a broadcast of the message `(msgId, serial)` is ongoing in `cell`. -/
def ongoing (st : NodeState) (msgId serial : Val) (cell : Nat) : Bool :=
  st.bcasts.any fun b => b.cell == cell && b.msgId == msgId && b.serial == serial

/-- The broadcast table after a WRITE-REPLACE WARNING REQUEST in the cells
`fresh` (cells where the message is not already broadcast): without the
Concurrent Warning Message Indicator the message replaces those being broadcast
in the cell, with it the new message is scheduled next to them. -/
@[req "REQ-38413-8.9.1.2-002" "REQ-38413-8.9.1.2-003" "REQ-38413-8.9.1.2-004"]
def writeTable (st : NodeState) (r : WriteReq) (fresh : List Nat) : List Bcast :=
  let kept := if r.concurrent then st.bcasts else st.bcasts.filter (fun b => !fresh.contains b.cell)
  kept ++ fresh.map fun c => ⟨r.msgId, r.serial, c⟩

/-- Handling of a WRITE-REPLACE WARNING REQUEST by the NG-RAN node. -/
@[req "REQ-38413-8.9.1.2-001" "REQ-38413-8.9.1.2-002" "REQ-38413-8.9.1.2-003"
  "REQ-38413-8.9.1.2-004" "REQ-38413-8.9.1.2-005" "REQ-38413-8.9.1.2-006"
  "REQ-38413-8.9.1.2-007" "REQ-38413-8.9.1.2-008" "REQ-38413-8.9.1.2-009"
  "REQ-38413-8.9.1.2-010"]
def writeRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match writeReq? m with
  | none => (st, effs [.ignored m .logicalError])
  | some r =>
    let cells := warnCells cfg r.areas
    let same := cells.filter (ongoing st r.msgId r.serial)
    let fresh := cells.filter (fun c => !ongoing st r.msgId r.serial c)
    let replaced := if r.concurrent then [] else
      fresh.filter fun c => st.bcasts.any (·.cell == c)
    let plan : BcastPlan :=
      { cells := fresh, msgId := r.msgId, serial := r.serial,
        primary := r.warningType.isSome,
        secondary := r.dcs.isSome && r.contents.isSome && secondaryAllowed r,
        indefinite := r.concurrent && r.broadcasts == 0 && r.repetition != 0,
        repetition := r.repetition, broadcasts := r.broadcasts, coords := r.coords,
        concurrent := r.concurrent }
    let st' := { st with bcasts := writeTable st r fresh }
    let es : List Eff :=
      [.prioritise] ++ (if replaced.isEmpty then [] else [.stopAllBroadcasts replaced]) ++
      (if fresh.isEmpty then [] else [.broadcast plan])
    if fresh.isEmpty then
      -- 8.9.1.2-006: nothing is started or replaced, the node still answers with the
      -- Broadcast Completed Area List set according to the ongoing broadcast.
      answerNow st' m es (.accept (if same.isEmpty then [] else [(idBroadcastCompletedAreaList, cfg.areasVal same)]))
    else awaitDecision st' m es

/-- Handling of a PWS CANCEL REQUEST by the NG-RAN node: the broadcasts of the
requested message (or all broadcasts with the Cancel-All indicator) are stopped
in the requested area (all the cells without Warning Area List) and the response
copies the Message Identifier and Serial Number and reports the areas where a
broadcast was stopped; with the Cancel-All indicator the Number of Broadcasts is
set to 0. -/
@[req "REQ-38413-8.9.2.2-001" "REQ-38413-8.9.2.2-002" "REQ-38413-8.9.2.2-003"
  "REQ-38413-8.9.2.2-006" "REQ-38413-8.9.2.2-007"]
def cancelRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match cancelReq? m with
  | none => (st, effs [.ignored m .logicalError])
  | some r =>
    let cells := warnCells cfg r.areas
    let hit (b : Bcast) : Bool :=
      cells.contains b.cell && (r.cancelAll || (b.msgId == r.msgId && b.serial == r.serial))
    let stopped := cells.filter fun c => st.bcasts.any fun b => b.cell == c && hit b
    let st' := { st with bcasts := st.bcasts.filter fun b => !hit b }
    let es : List Eff :=
      if stopped.isEmpty then []
      else if r.cancelAll then [.stopAllBroadcasts stopped]
      else [.stopBroadcast stopped r.msgId r.serial]
    answerNow st' m es (.accept
      (if stopped.isEmpty then [] else [(idBroadcastCancelledAreaList, cfg.cancelledVal stopped r.cancelAll)]))

/-- The AMF's reading of a WRITE-REPLACE WARNING RESPONSE: without the
Broadcast Completed Area List the broadcast is unsuccessful in all cells. -/
@[req "REQ-38413-8.9.1.2-011"]
def writeOutcome (cfg : Cfg) (req resp : NgMsg) : List Eff :=
  match writeReq? req with
  | none => []
  | some r =>
    let done := (resp.find? idBroadcastCompletedAreaList).map cfg.completedCells
    [.warnOutcome r.msgId r.serial (warnCells cfg r.areas) (done.getD []) done.isNone]

/-- The AMF's reading of a PWS CANCEL RESPONSE: a requested area that is not in
the Broadcast Cancelled Area List had no ongoing broadcast to stop; without the
IE no broadcast was stopped. -/
@[req "REQ-38413-8.9.2.2-004" "REQ-38413-8.9.2.2-005"]
def cancelOutcome (cfg : Cfg) (req resp : NgMsg) : List Eff :=
  match cancelReq? req with
  | none => []
  | some r =>
    let st := (resp.find? idBroadcastCancelledAreaList).map cfg.cancelledCells
    [.cancelOutcome r.msgId r.serial (warnCells cfg r.areas) (st.getD []) st.isNone]

/-- The areas of the request that had no ongoing broadcast to stop. -/
@[req "REQ-38413-8.9.2.2-004"]
def noneToStopAreas (requested stopped : List Nat) : List Nat :=
  requested.filter fun c => !stopped.contains c

/-- Builder of a PWS RESTART INDICATION: the Emergency Area ID list is included
when the Emergency Area ID is available. -/
@[req "REQ-38413-8.9.3.2-002"]
def mkPwsRestart (cells tais : Val) (global : Val) (emergency : Option Val) : NgMsg :=
  mkMsg .pwsRestartIndication .initiating
    ([(idCellIDListForRestart, cells), (idGlobalRANNodeID, global), (idTAIListForRestart, tais)] ++
      (match emergency with | some e => [(idEmergencyAreaIDListForRestart, e)] | none => []))

/-- Builder of a PWS FAILURE INDICATION. -/
def mkPwsFailure (failedCells global : Val) : NgMsg :=
  mkMsg .pwsFailureIndication .initiating
    [(idPWSFailedCellIDList, failedCells), (idGlobalRANNodeID, global)]

/-- Reception of the PWS indications by the AMF (it acts as TS 23.527 and
TS 23.041 define; the purpose of the Restart Indication is that PWS information
may be reloaded from the CBC). -/
@[req "REQ-38413-8.9.3.1-001" "REQ-38413-8.9.3.2-001" "REQ-38413-8.9.4.2-001"]
def pwsIndicationRx (st : NodeState) (m : NgMsg) : R := (st, effs [.act m])

/-- Reception of the messages of clause 8.9. -/
def warnRx (cfg : Cfg) (side : Side) (st : NodeState) (m : NgMsg) : R :=
  match m.ep, side with
  | .writeReplaceWarning, .gnb => writeRx cfg st m
  | .pwsCancel, .gnb => cancelRx cfg st m
  | .pwsRestartIndication, .amf | .pwsFailureIndication, .amf => pwsIndicationRx st m
  | _, _ => (st, effs [.unexpected m])

/-- Reception of a response of clause 8.9 by the AMF. -/
def warnResp (cfg : Cfg) (req resp : NgMsg) : List Eff :=
  match req.ep with
  | .writeReplaceWarning => writeOutcome cfg req resp
  | .pwsCancel => cancelOutcome cfg req resp
  | _ => []

end FiveGLean.TS38413.Misc
