/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.E2E.LteCommon
import FiveGLean.TS36413.HandoverSource
import FiveGLean.TS36413.HandoverTarget
import FiveGLean.TS36413.HandoverMme
import FiveGLean.TS36413.StatusTransfer

/-!
# An S1 handover in LTE with lost messages and silent peers

The UE (TS 36.331), the source eNodeB, the target eNodeB and the MME (TS 36.413) and the S-GW
(TS 29.274) run an intra-LTE S1 handover of three E-RABs, without MME or S-GW relocation. The
target has no radio resources for E-RAB 7.

The losses and the timers are those of `FiveGLean.E2E.Lte.X2`. S1AP runs over SCTP: the loss of
`HANDOVER REQUIRED`, `HANDOVER REQUEST`, its acknowledgement, `HANDOVER COMMAND` or
`HANDOVER CANCEL ACKNOWLEDGE` stands for a peer that does not answer.

`cancelOnGiveUp` says whether, when the UE comes back to the source or the source asks for the
release of the UE context, the handover is also cancelled towards the target: by the source with
`HANDOVER CANCEL` (TS 36.413 clause 8.4.5), or by the MME when it releases the context.
-/

namespace FiveGLean.E2E.Lte.S1

open FiveGLean.Core FiveGLean.TS36331 FiveGLean.E2E
open FiveGLean.TS36413
open FiveGLean.TS29274
open FiveGLean.TS38331 (DrbId)

inductive Peer where
  | ue | src | tgt | mme | sgw
  deriving DecidableEq, Repr

inductive Body where
  | required
  | cancel
  | statusTransfer (items : List StatusItem)
  | releaseRequest
  | request (r : HoRequest)
  /-- Release of the resources prepared at the target. -/
  | release
  | status (items : List StatusItem)
  | ack (admitted : List TS36413.ErabId)
  | failure
  | notify
  | command (cmd : Reconfig)
  | preparationFailure
  | cancelAcknowledge
  | releaseCommand
  | dl (m : DlMsg)
  | ul (m : UlMsg)
  | gtp (d : List UInt8)

structure Msg where
  src : Peer
  dst : Peer
  body : Body

def msg (a b : Peer) (body : Body) : Msg := ⟨a, b, body⟩

def sameLink (a b : Msg) : Bool := a.src == b.src && a.dst == b.dst

def arp : FiveGLean.TS23401.Arp := { level := 9, preemptCap := false, preemptVuln := true }

structure Setup where
  cancelOnGiveUp : Bool := true
  target : TargetNode :=
    { policy := { gbrQci := fun q => q ≤ 4, resources := fun i _ => i != 7 },
      allowed := { ciphering := [2, 1], integrity := [2, 1] } }

structure Nodes where
  ue : UeSt
  ueCell : Peer := .src
  source : SrcState := .serving []
  sourceTx : Bool := true
  /-- UEs for which the MME has a handover towards the target under way. -/
  mmePrepared : List Nat := []
  /-- The target holds resources for the handover. -/
  reserved : Bool := false
  target : Bool := false
  admitted : List Nat := []
  refused : List Nat := []
  /-- What the target applied from the status transfer. -/
  applied : List (TS36413.ErabId × BearerStatus) := []
  epc : Epc := {}

def ueId : Nat := 1

def item (i : TS36413.ErabId) : HoItem := { id := i, qos := { qci := 9, arp := arp } }

def request : HoRequest :=
  { erabs := [item 5, item 6, item 7],
    capabilities := { encryption := [true, true], integrity := [true, true] } }

/-- The SN status of the bearers whose PDCP status is preserved. -/
def statusItems : List StatusItem :=
  [5, 6].map fun i => sourceItem i .bits12 ⟨100, 0⟩ ⟨200, 0⟩ false []

def command (refused : List Nat) : Reconfig :=
  { mobility := some 3, drbToRelease := refused.map (Fin.ofNat 32) }

def fromUe (cell : Peer) (ms : List UlMsg) : List Msg := ms.map fun m => msg .ue cell (.ul m)

/-- What the source eNodeB sends after a step of its handover machine. -/
def sourceMsgs : SrcOutput → Option Msg
  | .handoverRequired _ _ => some (msg .src .mme .required)
  | .handoverCancel _ => some (msg .src .mme .cancel)
  | .requestContextRelease => some (msg .src .mme .releaseRequest)
  | _ => none

def sourceStep (n : Nodes) (i : SrcInput) : Nodes × List SrcOutput × List Msg :=
  let r := srcStep n.source i
  ({ n with source := r.1 }, r.2, r.2.filterMap sourceMsgs)

/-- The UE comes back: the source cancels the handover, or only serves the UE again. -/
def giveUp (s : Setup) (n : Nodes) : Nodes × List Msg :=
  let r := sourceStep n (if s.cancelOnGiveUp then .cancel .handoverCancelled else .ueReturns)
  ({ r.1 with sourceTx := true }, r.2.2)

/-- The MME releases what it prepared at the target. -/
def mmeRelease (n : Nodes) : Nodes × List Msg :=
  let r := epcCancel n.mmePrepared ueId
  ({ n with mmePrepared := r.1 },
    if n.mmePrepared.contains ueId then [msg .mme .tgt .release] else [])

def arrive (n : Nodes) : Nodes := { n with target := true, reserved := false }

def recv (s : Setup) (n : Nodes) (m : Msg) : Option (Nodes × List Msg) :=
  match m.dst, m.body with
  | .mme, .required =>
    some ({ n with mmePrepared := [ueId] }, [msg .mme .tgt (.request request)])
  | .tgt, .request r =>
    match handleHandover s.target r with
    | .acknowledge a =>
      some ({ n with reserved := true, admitted := a.admitted.map (·.val),
                     refused := a.failed.map (·.1.val) },
        [msg .tgt .mme (.ack a.admitted)])
    | .failure _ => some (n, [msg .tgt .mme .failure])
  | .mme, .ack admitted =>
    -- An acknowledgement after a cancellation is ignored: the release is on its way.
    if !n.mmePrepared.contains ueId then some (n, [])
    else
      let c := handoverCommand (some 0) (request.erabs.map (·.id)) admitted
      some (n, [msg .mme .src (.command (command (c.toRelease.map (·.val))))])
  | .mme, .failure =>
    if n.mmePrepared.contains ueId then
      some ({ n with mmePrepared := (epcCancel n.mmePrepared ueId).1 },
        [msg .mme .src .preparationFailure])
    else some (n, [])
  | .src, .command cmd =>
    let r := sourceStep n (.command true)
    if r.2.1.contains .executeHandover then
      some ({ r.1 with sourceTx := false },
        r.2.2 ++ [msg .src .ue (.dl (.reconfiguration cmd)),
          msg .src .mme (.statusTransfer statusItems)])
    else some (r.1, r.2.2)
  | .src, .preparationFailure =>
    let r := sourceStep n (.preparationFailure false); some (r.1, r.2.2)
  | .mme, .statusTransfer items =>
    some (n, if n.mmePrepared.contains ueId || n.target then [msg .mme .tgt (.status items)]
      else [])
  | .tgt, .status items =>
    match applyStatus false (n.reserved || n.target) items with
    | some a => some ({ n with applied := a }, [])
    | none => some (n, [])
  | .mme, .cancel =>
    let r := mmeRelease n
    some (r.1, r.2 ++ [msg .mme .src .cancelAcknowledge])
  | .tgt, .release => some ({ n with reserved := false, target := false, applied := [] }, [])
  | .src, .cancelAcknowledge => let r := sourceStep n .cancelAcknowledge; some (r.1, r.2.2)
  | .ue, .dl d =>
    let handover := match d with
      | .reconfiguration r => r.mobility.isSome
      | _ => false
    if m.src != n.ueCell then some (n, [])
    else
      let cell := if handover then .tgt else n.ueCell
      let r := ueReceive n.ue d
      some ({ n with ue := r.1, ueCell := cell }, fromUe cell r.2)
  | .tgt, .ul (.reconfigurationComplete _) =>
    if n.target then some (n, [])
    else if n.reserved then
      let r := ueInput n.ue (.lower .randomAccessSuccess)
      some (arrive { n with ue := r.1 }, [msg .tgt .mme .notify])
    else some (n, [])
  | .tgt, .ul (.reestablishmentRequest _) =>
    if n.target || n.reserved then
      some (arrive n, [msg .tgt .ue (.dl .reestablishment)])
    else some (n, [msg .tgt .ue (.dl .reestablishmentReject)])
  | .tgt, .ul .reestablishmentComplete =>
    some (n, [msg .tgt .ue (.dl (.reconfiguration
      { drbToRelease := n.refused.map (Fin.ofNat 32) })), msg .tgt .mme .notify])
  | .src, .ul (.reestablishmentRequest _) =>
    if n.source != .done then
      let r := giveUp s n
      some (r.1, r.2 ++ [msg .src .ue (.dl .reestablishment)])
    else some (n, [msg .src .ue (.dl .reestablishmentReject)])
  | .src, .ul .reestablishmentComplete =>
    some (n, [msg .src .ue (.dl (.reconfiguration {}))])
  | .src, .ul _ => some (n, [])
  | .mme, .notify =>
    let gone := (Lifecycle.ebis n.epc.mme).filter (!n.admitted.contains ·)
    let r := n.epc.startSwitch gone
    some ({ n with epc := r.1, mmePrepared := [] }, r.2.map fun d => msg .mme .sgw (.gtp d))
  | .sgw, .gtp d =>
    let r := n.epc.sgwReceive d
    some ({ n with epc := r.1 }, r.2.map fun x => msg .sgw .mme (.gtp x))
  | .mme, .gtp d =>
    let gone := (Lifecycle.ebis n.epc.mme).filter (!n.admitted.contains ·)
    let r := n.epc.mmeReceive gone d
    some ({ n with epc := r.1 }, if r.2 then [msg .mme .src .releaseCommand] else [])
  | .mme, .releaseRequest =>
    let r := if s.cancelOnGiveUp then mmeRelease n else (n, [])
    some (r.1, r.2 ++ [msg .mme .src .releaseCommand])
  | .src, .releaseCommand =>
    let r := sourceStep n .releaseCommand
    some ({ r.1 with sourceTx := false }, r.2.2)
  | _, _ => none

def net (s : Setup) : Choreo Nodes Msg := { recv := recv s, sameLink := sameLink }

/-! ## Timers, cell selection and radio link failure -/

def servedByCell (n : Nodes) : Bool :=
  if n.ueCell == .src then n.source != .done && n.sourceTx else n.target

def ueRecovery (n : Nodes) : List (Nodes × List Msg) :=
  if running n.ue .t304 then
    let r := ueExpire n.ue .t304
    [({ n with ue := r.1 }, fromUe n.ueCell r.2)]
  else
    match n.ue.st.proc with
    | .reestSelecting _ =>
      [Peer.src, Peer.tgt].map fun cell =>
        let r := ueInput n.ue (.lower .eutraCellSelected)
        ({ n with ue := r.1, ueCell := cell }, fromUe cell r.2)
    | .reestWaiting =>
      let r := ueExpire n.ue .t301
      [({ n with ue := r.1 }, fromUe n.ueCell r.2)]
    | _ =>
      if settled n.ue && !servedByCell n then
        let r := ueInput n.ue (.lower .rlcMaxRetx)
        [({ n with ue := r.1 }, fromUe n.ueCell r.2)]
      else []

/-- `TS1RELOCprep`, the missing cancel acknowledgement, `TS1RELOCOverall` and T3-RESPONSE. -/
def networkExpiry (n : Nodes) : List (Nodes × List Msg) :=
  (match n.source with
    | .preparing .. => let r := sourceStep n .prepExpiry; [(r.1, r.2.2)]
    | .cancelling _ => let r := sourceStep n .cancelAcknowledgeMissing; [(r.1, r.2.2)]
    | .executing _ => let r := sourceStep n .overallExpiry; [(r.1, r.2.2)]
    | _ => []) ++
  (match n.epc.expire with
    | some (e, ds, _) => [({ n with epc := e }, ds.map fun d => msg .mme .sgw (.gtp d))]
    | none => [])

def quiet (n : Nodes) : List (Nodes × List Msg) :=
  match ueRecovery n with
  | [] => networkExpiry n
  | l => l

structure Lossy where
  c : Nodes × List Msg
  losses : Nat

def droppable (m : Msg) : Bool :=
  match m.body with
  | .required | .request _ | .ack _ | .command _ | .cancelAcknowledge | .gtp _ => true
  | .dl (.reconfiguration r) => r.mobility.isSome
  | .ul (.reestablishmentRequest _) => true
  | .ul (.reconfigurationComplete _) => m.dst == .tgt
  | _ => false

def succ (s : Setup) (drop : Msg → Bool) (x : Lossy) : List (Option Lossy) :=
  ((net s).succ x.c).map (·.map fun c => { x with c := c }) ++
  (match x.losses with
   | 0 => []
   | k + 1 => (List.range x.c.2.length).filterMap fun i =>
      if (x.c.2[i]?).any drop then
        some (some { c := (x.c.1, x.c.2.eraseIdx i), losses := k })
      else none) ++
  (if x.c.2.isEmpty then (quiet x.c.1).map fun c => some { x with c := c } else [])

/-- The source eNodeB has decided to hand over. -/
def start (losses : Nat) : Lossy :=
  let n : Nodes := { ue := ueStart }
  let r := sourceStep n (.decide .unspecified none false)
  { c := (r.1, r.2.2), losses := losses }

/-! ## Properties -/

def safe (x : Lossy) : Bool :=
  let n := x.c.1
  !(n.source != .done && n.sourceTx && n.target) &&
  (n.ue.st.source.isSome == running n.ue .t304) &&
  (!n.epc.path.newPath || n.target || n.ue.st.rrc == .idle)

def completed (n : Nodes) : Bool :=
  settled n.ue && n.ueCell == .tgt && n.target && n.source == .done && n.mmePrepared.isEmpty &&
  n.epc.path.newPath && sameSet (activeDrbs n.ue) [5, 6] && sameSet n.admitted [5, 6] &&
  sameSet (n.applied.map (·.1.val)) [5, 6] &&
  sameSet (Lifecycle.ebis n.epc.mme) [5, 6] && sameSet (Lifecycle.ebis n.epc.sgw) [5, 6]

def returned (n : Nodes) : Bool :=
  settled n.ue && n.ueCell == .src && (n.source matches .serving _) && n.sourceTx && !n.target &&
  !n.reserved && n.mmePrepared.isEmpty && !n.epc.path.newPath &&
  sameSet (activeDrbs n.ue) [5, 6, 7] &&
  sameSet (Lifecycle.ebis n.epc.mme) [5, 6, 7] && sameSet (Lifecycle.ebis n.epc.sgw) [5, 6, 7]

def released (n : Nodes) : Bool :=
  n.ue.st.rrc == .idle && n.source == .done && !n.target && !n.reserved && n.mmePrepared.isEmpty

def goal (x : Lossy) : Bool := completed x.c.1 || returned x.c.1 || released x.c.1

/-! ## Theorems -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem s1_loss_check :
    Explore.check (succ {} droppable) safe goal 80 (start 2) = true := by
  decide +kernel

/-- With up to two lost messages, every run is safe (one eNodeB at most serves the UE), no
message is unexpected, the run ends within 80 steps, and a run with nothing left to do has
completed the handover on the admitted bearers, returned the UE to the source with its three
bearers and no reservation at the target, or released everything at the eNodeBs and the MME. -/
theorem s1_loss_sound {k : Nat} {t : Lossy}
    (h : Explore.Steps (succ {} droppable) (start 2) k t) :
    safe t = true ∧ none ∉ succ {} droppable t ∧
      (succ {} droppable t = [] → goal t = true) ∧ k < 80 :=
  Explore.check_sound s1_loss_check h

theorem s1_completes :
    ∃ k t, Explore.Steps (succ {} droppable) (start 2) k t ∧
      ((succ {} droppable t).isEmpty && completed t.c.1) = true :=
  Explore.somewhere_sound (fuel := 60) (by decide +kernel)

theorem s1_returns :
    ∃ k t, Explore.Steps (succ {} droppable) (start 2) k t ∧
      ((succ {} droppable t).isEmpty && returned t.c.1) = true :=
  Explore.somewhere_sound (fuel := 60) (by decide +kernel)

theorem s1_releases :
    ∃ k t, Explore.Steps (succ {} droppable) (start 2) k t ∧
      ((succ {} droppable t).isEmpty && released t.c.1) = true :=
  Explore.somewhere_sound (fuel := 60) (by decide +kernel)

/-- Without cancelling the handover towards the target, a run ends with the UE back at the source
while the target keeps its reservation or the MME keeps the preparation. -/
theorem s1_without_cancel_keeps_preparation :
    ∃ k t, Explore.Steps (succ { cancelOnGiveUp := false } droppable) (start 2) k t ∧
      ((succ { cancelOnGiveUp := false } droppable t).isEmpty && t.c.1.ueCell == .src &&
        settled t.c.1.ue && (t.c.1.reserved || !t.c.1.mmePrepared.isEmpty)) = true :=
  Explore.somewhere_sound (fuel := 60) (by decide +kernel)

end FiveGLean.E2E.Lte.S1
