/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.E2E.LteCommon
import FiveGLean.TS36423.Mobility.Admission
import FiveGLean.TS36423.Mobility.Target
import FiveGLean.TS36413.HandoverMme

/-!
# An X2 handover in LTE with lost messages and silent peers

The UE (TS 36.331), the source eNodeB and the target eNodeB (TS 36.423), the MME (the path switch
of TS 36.413) and the S-GW (TS 29.274) run an immediate handover of three E-RABs. The target
refuses E-RAB 7.

## What may be lost

* on the radio: the handover command, the random access at the target (the UE's
  `RRCConnectionReconfigurationComplete`) and the re-establishment request;
* between the eNodeBs: the handover request, its acknowledgement and `UE CONTEXT RELEASE`
  (X2AP runs over SCTP, so these stand for a peer that does not answer);
* on S11: any Modify Bearer Request or Response.

## Timers

A timer expires once no message is in flight. The UE's own recovery comes first: T304, the
selection of a cell, T301 and the detection of a radio link failure; only then `TRELOCprep`,
`TX2RELOCoverall` and T3-RESPONSE. This is the assumption that the network's supervision timers
are longer than the UE's recovery. The source eNodeB detects nothing by itself: it learns of a
failure by the re-establishment request of the UE or by `TX2RELOCoverall`.

## A choice the specification leaves open

When the UE comes back, or the MME releases the UE context, TS 36.423 clause 8.2.3.4 only says
that the source eNodeB serves the UE again (or releases it). Clause 8.2.4.1 allows it to cancel an
already prepared handover. `cancelOnGiveUp` says whether it does.
-/

namespace FiveGLean.E2E.Lte.X2

open FiveGLean.Core FiveGLean.TS36331 FiveGLean.E2E
open FiveGLean.TS36423.Mobility
open FiveGLean.TS29274
open FiveGLean.TS38331 (DrbId)

inductive Peer where
  | ue | src | tgt | mme | sgw
  deriving DecidableEq, Repr

inductive Body where
  | request (r : HandoverRequest)
  /-- The acknowledgement with the handover command in the transparent container. -/
  | ack (command : Reconfig)
  | refusal
  | cancel (c : HandoverCancel)
  | release
  | dl (m : DlMsg)
  | ul (m : UlMsg)
  | pathSwitch (ids : List TS36413.ErabId)
  | pathSwitchAck
  | pathSwitchFailure
  | gtp (d : List UInt8)
  | releaseRequest
  | releaseCommand
  deriving Repr

structure Msg where
  src : Peer
  dst : Peer
  body : Body
  deriving Repr

def msg (a b : Peer) (body : Body) : Msg := ⟨a, b, body⟩

def sameLink (a b : Msg) : Bool := a.src == b.src && a.dst == b.dst

/-- The choices of the scenario. -/
structure Setup where
  /-- The source eNodeB cancels the prepared handover when it gives up. -/
  cancelOnGiveUp : Bool := true
  /-- The radio admission of the target. -/
  target : TargetPolicy := { ciphering := [2, 1], integrity := [2, 1], admits := (·.id != 7) }

structure Nodes where
  ue : UeSt
  /-- The cell the UE is on, or is trying to reach. -/
  ueCell : Peer := .src
  source : SourceUe := {}
  /-- The source eNodeB schedules the UE: it has not sent the handover command, or the UE came
  back. -/
  sourceTx : Bool := true
  prepared : Prepared := []
  /-- The target eNodeB serves the UE. -/
  target : Bool := false
  /-- The E-RABs the target admitted, and those it refused. -/
  admitted : List Nat := []
  refused : List Nat := []
  epc : Epc := {}

def request : HandoverRequest :=
  { targetCell := 1, capabilities := { ciphering := [1, 2], integrity := [1, 2, 7] },
    erabs := [{ id := 5, dlForwarding := true }, { id := 6, dlForwarding := true },
      { id := 7 }] }

/-- The handover command: `mobilityControlInfo` with T304, and the release of the DRBs whose
E-RABs were not admitted. -/
def command (refused : List Nat) : Reconfig :=
  { mobility := some 3, drbToRelease := refused.map (Fin.ofNat 32) }

def cellId : Nat := 1
def oldUeId : Nat := 1
def newUeId : Nat := 2

/-- What the UE sends, to the cell it is on. -/
def fromUe (cell : Peer) (ms : List UlMsg) : List Msg := ms.map fun m => msg .ue cell (.ul m)

/-- The source eNodeB takes an event, and sends the cancels among its actions. -/
def sourceStep (n : Nodes) (e : SourceEvent) : Nodes × List SourceAction × List Msg :=
  let r := n.source.step e
  ({ n with source := r.1 }, r.2,
    r.2.filterMap fun
      | .sendCancel cells =>
        some (msg .src .tgt (.cancel (handoverCancel oldUeId (some newUeId) 0 (some cells))))
      | _ => none)

/-- The source cancels when it gives up, if it makes that choice. -/
def giveUp (s : Setup) (n : Nodes) (otherwise : SourceEvent) : Nodes × List Msg :=
  if s.cancelOnGiveUp then
    let a := sourceStep n .cancel
    let b := sourceStep a.1 otherwise
    (b.1, a.2.2 ++ b.2.2)
  else
    let b := sourceStep n otherwise
    (b.1, b.2.2)

def hasPreparation (n : Nodes) : Bool := n.prepared.any (·.oldUeId == oldUeId)

/-- The UE arrived: the target serves it and the preparation is over. -/
def arrive (n : Nodes) : Nodes :=
  { n with target := true, prepared := n.prepared.filter (·.oldUeId != oldUeId) }

def pathSwitchRequest (n : Nodes) : Msg :=
  msg .tgt .mme (.pathSwitch (n.admitted.map (Fin.ofNat 16)))

/-- The deliveries. A message that its receiver has nothing to do with is ignored, as the
specifications require for a message about an unknown context. -/
def recv (s : Setup) (n : Nodes) (m : Msg) : Option (Nodes × List Msg) :=
  match m.dst, m.body with
  | .tgt, .request r =>
    match handleRequest s.target { plmns := [] } (fun _ _ => false) r with
    | .ok a =>
      let refused := a.notAdmitted.map (·.1.val)
      some ({ n with
          prepared := acceptPreparation n.prepared none cellId
            { oldUeId := oldUeId, newUeId := newUeId, cells := [cellId] }
          admitted := a.admitted.map (·.id.val), refused := refused },
        [msg .tgt .src (.ack (command refused))])
    | .error _ => some (n, [msg .tgt .src .refusal])
  | .tgt, .cancel c => some ({ n with prepared := cancelPreparation n.prepared c }, [])
  | .src, .ack cmd =>
    let r := sourceStep n (.ack cellId none)
    if r.2.1.contains .startOverall then
      some ({ r.1 with sourceTx := false }, r.2.2 ++ [msg .src .ue (.dl (.reconfiguration cmd))])
    else some (r.1, r.2.2)
  | .src, .refusal => let r := sourceStep n (.failure cellId); some (r.1, r.2.2)
  | .ue, .dl d =>
    -- A message of a cell the UE has left does not reach it.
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
    else if hasPreparation n then
      -- The random access succeeded: MAC tells the UE's RRC.
      let r := ueInput n.ue (.lower .randomAccessSuccess)
      let n := arrive { n with ue := r.1 }
      some (n, [pathSwitchRequest n])
    else some (n, [])
  | .tgt, .ul (.reestablishmentRequest _) =>
    if n.target || hasPreparation n then
      some (arrive n, [msg .tgt .ue (.dl .reestablishment)])
    else some (n, [msg .tgt .ue (.dl .reestablishmentReject)])
  | .tgt, .ul .reestablishmentComplete =>
    some (n, [msg .tgt .ue (.dl (.reconfiguration
      { drbToRelease := n.refused.map (Fin.ofNat 32) })), pathSwitchRequest n])
  | .src, .ul (.reestablishmentRequest _) =>
    if n.source.context then
      let r := giveUp s n .ueReturns
      some ({ r.1 with sourceTx := true }, r.2 ++ [msg .src .ue (.dl .reestablishment)])
    else some (n, [msg .src .ue (.dl .reestablishmentReject)])
  | .src, .ul .reestablishmentComplete =>
    some (n, [msg .src .ue (.dl (.reconfiguration {}))])
  | .src, .ul _ => some (n, [])
  | .mme, .pathSwitch ids =>
    let ctx : TS36413.PathContext := { erabs := (Lifecycle.ebis n.epc.mme).map (Fin.ofNat 16) }
    let q : TS36413.PathSwitchRequest := { toSwitch := ids }
    match TS36413.pathSwitch ctx (fun _ => true) q with
    | .acknowledge _ _ =>
      let r := n.epc.startSwitch ((TS36413.implicitlyReleased ctx q).map (·.val))
      some ({ n with epc := r.1 }, r.2.map fun d => msg .mme .sgw (.gtp d))
    | .failure _ => some (n, [msg .mme .tgt .pathSwitchFailure])
  | .sgw, .gtp d =>
    let r := n.epc.sgwReceive d
    some ({ n with epc := r.1 }, r.2.map fun x => msg .sgw .mme (.gtp x))
  | .mme, .gtp d =>
    let gone := (Lifecycle.ebis n.epc.mme).filter (!n.admitted.contains ·)
    let r := n.epc.mmeReceive gone d
    some ({ n with epc := r.1 }, if r.2 then [msg .mme .tgt .pathSwitchAck] else [])
  | .tgt, .pathSwitchAck =>
    if n.target then some (n, [msg .tgt .src .release]) else some (n, [])
  | .tgt, .pathSwitchFailure =>
    some ({ n with target := false }, [msg .tgt .ue (.dl (.release .other false none))])
  | .src, .release =>
    let r := sourceStep n .contextRelease
    some (if r.1.source.context then r.1 else { r.1 with sourceTx := false }, r.2.2)
  | .mme, .releaseRequest => some (n, [msg .mme .src .releaseCommand])
  | .src, .releaseCommand =>
    let r := giveUp s n .mmeRelease
    some ({ r.1 with sourceTx := false }, r.2)
  | _, _ => none

def net (s : Setup) : Choreo Nodes Msg := { recv := recv s, sameLink := sameLink }

/-! ## Timers, cell selection and radio link failure -/

/-- The eNodeB of the UE's cell schedules it. -/
def servedByCell (n : Nodes) : Bool :=
  if n.ueCell == .src then n.source.context && n.sourceTx else n.target

/-- What the UE does by itself once the links are quiet. -/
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
      -- A connected UE that nobody schedules finds out: radio link failure.
      if settled n.ue && !servedByCell n then
        let r := ueInput n.ue (.lower .rlcMaxRetx)
        [({ n with ue := r.1 }, fromUe n.ueCell r.2)]
      else []

/-- The supervision timers of the source eNodeB and T3-RESPONSE of the MME. -/
def networkExpiry (n : Nodes) : List (Nodes × List Msg) :=
  (match n.source.preparing with
    | c :: _ => let r := sourceStep n (.prepExpiry c); [(r.1, r.2.2)]
    | [] => []) ++
  (if n.source.overall then
    let r := sourceStep n .overallExpiry
    [(r.1, r.2.2 ++
      (if r.2.1.contains .requestMmeRelease then [msg .src .mme .releaseRequest] else []))]
   else []) ++
  (match n.epc.expire with
    | some (e, ds, gaveUp) =>
      [({ n with epc := e }, ds.map (fun d => msg .mme .sgw (.gtp d)) ++
        (if gaveUp then [msg .mme .tgt .pathSwitchFailure] else []))]
    | none => [])

/-- What happens when no message is in flight. -/
def quiet (n : Nodes) : List (Nodes × List Msg) :=
  match ueRecovery n with
  | [] => networkExpiry n
  | l => l

/-- A configuration with the losses left. -/
structure Lossy where
  c : Nodes × List Msg
  losses : Nat

/-- The messages that may be lost. -/
def droppable (m : Msg) : Bool :=
  match m.body with
  | .request _ | .ack _ | .release | .gtp _ => true
  | .dl (.reconfiguration r) => r.mobility.isSome
  | .ul (.reestablishmentRequest _) => true
  | .ul (.reconfigurationComplete _) => m.dst == .tgt
  | _ => false

/-- A delivery, a loss, or a timer once no message is in flight. -/
def succ (s : Setup) (drop : Msg → Bool) (x : Lossy) : List (Option Lossy) :=
  ((net s).succ x.c).map (·.map fun c => { x with c := c }) ++
  (match x.losses with
   | 0 => []
   | k + 1 => (List.range x.c.2.length).filterMap fun i =>
      if (x.c.2[i]?).any drop then
        some (some { c := (x.c.1, x.c.2.eraseIdx i), losses := k })
      else none) ++
  (if x.c.2.isEmpty then (quiet x.c.1).map fun c => some { x with c := c } else [])

/-- The source has sent `HANDOVER REQUEST`. -/
def start (losses : Nat) : Lossy :=
  let n : Nodes := { ue := ueStart }
  let r := sourceStep n (.prepare cellId false)
  { c := (r.1, [msg .src .tgt (.request request)]), losses := losses }

/-! ## Properties -/

def ueBearers (n : Nodes) : List Nat := n.ue.st.cfg.eutra.drbs.map (·.val)

/-- At every state: at most one eNodeB serves the UE; the UE keeps the source configuration
aside only while T304 runs; a downlink path switched to the target finds the target serving the
UE, or the UE gone. -/
def safe (x : Lossy) : Bool :=
  let n := x.c.1
  !(n.source.context && n.sourceTx && n.target) &&
  (n.ue.st.source.isSome == running n.ue .t304) &&
  (!n.epc.path.newPath || n.target || n.ue.st.rrc == .idle)

/-- The handover is complete: the UE is at the target, the source has no context, nothing is
prepared, and the UE, the target, the MME and the S-GW hold exactly the admitted bearers. -/
def completed (n : Nodes) : Bool :=
  settled n.ue && n.ueCell == .tgt && n.target && !n.source.context && n.prepared.isEmpty &&
  n.epc.path.newPath && sameSet (activeDrbs n.ue) [5, 6] && sameSet n.admitted [5, 6] &&
  sameSet (Lifecycle.ebis n.epc.mme) [5, 6] && sameSet (Lifecycle.ebis n.epc.sgw) [5, 6]

/-- The handover is abandoned: the UE is served by the source with its three bearers, which are
those of the core, and nothing is left at the target. -/
def returned (n : Nodes) : Bool :=
  settled n.ue && n.ueCell == .src && n.source.context && n.sourceTx && !n.target &&
  n.prepared.isEmpty && !n.epc.path.newPath && sameSet (activeDrbs n.ue) [5, 6, 7] &&
  sameSet (Lifecycle.ebis n.epc.mme) [5, 6, 7] && sameSet (Lifecycle.ebis n.epc.sgw) [5, 6, 7]

/-- The connection is lost: the UE is idle and no eNodeB holds anything of it. -/
def released (n : Nodes) : Bool :=
  n.ue.st.rrc == .idle && !n.source.context && !n.target && n.prepared.isEmpty

def goal (x : Lossy) : Bool := completed x.c.1 || returned x.c.1 || released x.c.1

/-! ## Theorems -/

set_option maxRecDepth 20000 in
theorem x2_loss_check :
    Explore.check (succ {} droppable) safe goal 80 (start 3) = true := by
  decide +kernel

/-- With up to three lost messages, every run is safe (one eNodeB at most serves the UE), no
message is unexpected, the run ends within 80 steps, and a run with nothing left to do has
completed the handover on the admitted bearers, returned the UE to the source with its three
bearers, or released everything at the eNodeBs. -/
theorem x2_loss_sound {k : Nat} {t : Lossy}
    (h : Explore.Steps (succ {} droppable) (start 3) k t) :
    safe t = true ∧ none ∉ succ {} droppable t ∧
      (succ {} droppable t = [] → goal t = true) ∧ k < 80 :=
  Explore.check_sound x2_loss_check h

/-- Some run completes the handover, and nothing is left to do in it. -/
theorem x2_completes :
    ∃ k t, Explore.Steps (succ {} droppable) (start 2) k t ∧
      ((succ {} droppable t).isEmpty && completed t.c.1) = true :=
  Explore.somewhere_sound (fuel := 60) (by decide +kernel)

/-- Some run abandons the handover and returns the UE to the source. -/
theorem x2_returns :
    ∃ k t, Explore.Steps (succ {} droppable) (start 2) k t ∧
      ((succ {} droppable t).isEmpty && returned t.c.1) = true :=
  Explore.somewhere_sound (fuel := 60) (by decide +kernel)

/-- Some run loses the connection, and no eNodeB keeps anything of the UE. -/
theorem x2_releases :
    ∃ k t, Explore.Steps (succ {} droppable) (start 2) k t ∧
      ((succ {} droppable t).isEmpty && released t.c.1) = true :=
  Explore.somewhere_sound (fuel := 60) (by decide +kernel)

/-- Without the `HANDOVER CANCEL` when the source gives up, a run ends with the UE back at the
source while the target still holds the prepared handover: TS 36.423 does not require the cancel
when the UE returns (clause 8.2.3.4). -/
theorem x2_without_cancel_keeps_preparation :
    ∃ k t, Explore.Steps (succ { cancelOnGiveUp := false } droppable) (start 2) k t ∧
      ((succ { cancelOnGiveUp := false } droppable t).isEmpty && t.c.1.ueCell == .src &&
        settled t.c.1.ue && !t.c.1.prepared.isEmpty) = true :=
  Explore.somewhere_sound (fuel := 60) (by decide +kernel)

end FiveGLean.E2E.Lte.X2
