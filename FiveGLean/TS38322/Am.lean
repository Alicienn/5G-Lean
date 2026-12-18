/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.LTS
import FiveGLean.Core.Timer
import FiveGLean.TS38322.Reception
import FiveGLean.TS38322.Um

/-!
# TS 38.322: acknowledged mode (clauses 4.2.1.3, 5.2.3, 5.3, 5.4, 5.5)

The AM RLC entity (`amEntity`) is a `TimedMachine` with the four timers of clause 7.3
(`t-PollRetransmit`, `t-Reassembly`, `t-StatusProhibit`, `t-RxDiscard`), one tick per
millisecond. Its inputs are the SDUs and indications of the upper layer, the RLC PDUs of the
lower layer and the transmission opportunities of MAC (the grant size is an input, so the
scheduler is not modelled); its outputs are PDUs for the lower layer and SDUs and indications for
the upper layer.

*Transmitting side*: SN assignment (at the first PDU of an SDU, see `AMB-9302`), transmitting
window, segmentation and re-segmentation to the grant, retransmission, polling (clause 5.3.3),
`RETX_COUNT` and `maxRetxThreshold`, SDU discard, handling of STATUS PDUs.
*Receiving side*: receiving window, duplicate detection, reassembly and delivery, `t-Reassembly`,
`t-RxDiscard`, STATUS triggering and construction, `t-StatusProhibit`.

The pure helpers (`AmTx.*`, `AmRx.*`) are separate from the machine so that properties can be
proved about them (see `AmProofs.lean`).
-/

namespace FiveGLean.TS38322

open FiveGLean.Core

namespace AmSn

/-- Size of the AMD header without SO: 2 octets (12 bit SN) or 3 octets (18 bit SN)
(clause 6.2.2.4). -/
def hdr : AmSn → Nat
  | twelve => 2
  | eighteen => 3

/-- Size of a NACK set without the optional fields. -/
def nackSize : AmSn → Nat
  | twelve => 2
  | eighteen => 3

end AmSn

/-! ## Interface -/

/-- Inputs of an AM RLC entity. -/
inductive AmIn where
  /-- An RLC SDU from the upper layer, with the upper layer's reference. -/
  | sdu (id : Nat) (data : Bytes)
  /-- The upper layer indicates the discard of an SDU (clause 5.4). -/
  | discard (id : Nat)
  /-- An RLC PDU (AMD or STATUS) from the lower layer. -/
  | pdu (bs : Bytes)
  /-- A transmission opportunity: the total size of the RLC PDUs to submit. -/
  | txOpp (grant : Nat)
  /-- The condition of remaining-time-based RLC polling is met (clause 5.3.3.2). -/
  | pollInd
  /-- The condition of remaining-time-based RLC retransmission is met for an SDU
  (clause 5.3.2). -/
  | retxInd (id : Nat)
  /-- Re-establishment (clause 5.1.2). -/
  | reestablish
  /-- Release (clause 5.1.3). -/
  | release
  deriving Repr, DecidableEq

/-- Outputs of an AM RLC entity. -/
inductive AmOut where
  /-- An RLC PDU for the lower layer. -/
  | pdu (bs : Bytes)
  /-- A reassembled RLC SDU for the upper layer (`sn` is observational only). -/
  | deliver (sn : Nat) (data : Bytes)
  /-- Indication to the upper layer of successful delivery of an SDU. -/
  | acked (id : Nat)
  /-- Indication to the upper layers that the maximum number of retransmissions was reached. -/
  | maxRetx (id : Nat)
  deriving Repr, DecidableEq

/-! ## Transmitting side state -/

/-- An RLC SDU that was assigned a sequence number. -/
structure TxSdu where
  sn : Nat
  id : Nat
  data : Bytes
  /-- Bytes `[0, newOff)` were submitted to the lower layer at least once. -/
  newOff : Nat := 0
  /-- A positive acknowledgement was received. -/
  acked : Bool := false
  /-- `RETX_COUNT`; `none` until the SDU is considered for retransmission for the first time. -/
  retx : Option Nat := none
  /-- `stopReTxDiscardedSDU` is configured and a discard indication was received. -/
  stopped : Bool := false
  deriving Repr, DecidableEq

/-- State of the transmitting side of an AM RLC entity. -/
structure AmTxState where
  vars : AmTxVars := {}
  /-- SDUs without SN yet, oldest first. -/
  pending : List (Nat × Bytes) := []
  /-- SDUs with an SN in the transmitting window, in SN order. -/
  sdus : List TxSdu := []
  /-- Byte ranges `(sn, first, end)` (end excluded) pending retransmission. -/
  retxQ : List (Nat × Nat × Nat) := []
  /-- A poll must be included in the next AMD PDU (expiry of `t-PollRetransmit` or remaining-time
  based polling). -/
  pollNext : Bool := false
  deriving Repr, DecidableEq

/-- State of the receiving side of an AM RLC entity. -/
structure AmRxState where
  vars : AmRxVars := {}
  buf : RxBuf := []
  /-- A STATUS report has been triggered and not sent yet. -/
  statusPending : Bool := false
  /-- SN of a polling AMD PDU whose STATUS report is delayed (clause 5.3.4). -/
  pollWait : Option Nat := none
  deriving Repr, DecidableEq

/-- State of an AM RLC entity. -/
structure AmState where
  tx : AmTxState := {}
  rx : AmRxState := {}
  released : Bool := false
  deriving Repr, DecidableEq

namespace AmTxState

/-- The numbered SDU with sequence number `sn`. -/
def find (tx : AmTxState) (sn : Nat) : Option TxSdu := tx.sdus.find? (·.sn == sn)

/-- Replaces the numbered SDU `u` (same SN). -/
def update (tx : AmTxState) (u : TxSdu) : AmTxState :=
  { tx with sdus := tx.sdus.map (fun v => if v.sn == u.sn then u else v) }

/-- The highest SN of the AMD PDUs submitted to lower layer (the last numbered SDU). -/
def highestSubmitted (tx : AmTxState) : Option Nat := (tx.sdus.getLast?).map (·.sn)

/-- Whether the next new SDU can be numbered: its SN is inside the transmitting window
(clause 5.2.3.1.1). -/
def windowOpen (l : AmSn) (tx : AmTxState) : Bool :=
  tx.vars.inTxWindow l tx.vars.txNext

/-- Whether a numbered SDU still has bytes never submitted; the bytes of an SDU for which a
discard indication was received with `stopReTxDiscardedSDU` are not considered (clause 5.2.3.1.1). -/
def hasPartial (tx : AmTxState) : Bool :=
  tx.sdus.any (fun u => !u.stopped && u.newOff < u.data.length)

/-- The transmission buffer and the retransmission buffer are empty (transmitted SDUs awaiting
acknowledgement are excluded). -/
def buffersEmpty (tx : AmTxState) : Bool :=
  tx.pending.isEmpty && !tx.hasPartial && tx.retxQ.isEmpty

/-- No new SDU or segment can be transmitted because of the transmitting window. -/
def stalled (l : AmSn) (tx : AmTxState) : Bool :=
  !tx.hasPartial && !tx.pending.isEmpty && !tx.windowOpen l

/-- Drops the retransmission requests that are obsolete: SDU gone, acknowledged or
stopped, or empty range. -/
def cleanRetx (tx : AmTxState) : AmTxState :=
  { tx with retxQ := tx.retxQ.filter fun r =>
      match tx.find r.1 with
      | some u => !u.acked && !u.stopped && r.2.1 < r.2.2 && r.2.2 ≤ u.newOff
      | none => false }

/-- Considers the byte range `[a, e)` of the SDU `sn` for retransmission (clause 5.3.2).
`inc` lists the SNs whose `RETX_COUNT` was already incremented for the current STATUS PDU.
Returns the new state, the new `inc` and the indications for the upper layer. -/
@[req "REQ-38322-5.3.2-002" "REQ-38322-5.3.2-004" "REQ-38322-5.3.2-005" "REQ-38322-5.3.2-006"
  "REQ-38322-5.3.2-007" "REQ-38322-5.3.2-008"]
def consider (cfg : AmConfig) (tx : AmTxState) (inc : List Nat) (sn a e : Nat) :
    AmTxState × List Nat × List AmOut :=
  match tx.find sn with
  | none => (tx, inc, [])
  | some u =>
    let e := min e u.newOff
    if u.acked || (cfg.stopReTxDiscardedSDU && u.stopped) || e ≤ a then (tx, inc, [])
    else
      let pending := tx.retxQ.any (fun r => r.1 == sn && r.2.1 ≤ a && e ≤ r.2.2)
      let incNow := u.retx.isSome && !pending && !inc.contains sn
      let cnt : Nat := match u.retx with
        | none => 0
        | some c => if incNow then c + 1 else c
      let tx1 := tx.update { u with retx := some cnt }
      let tx2 := if pending then tx1 else { tx1 with retxQ := tx1.retxQ ++ [(sn, a, e)] }
      (tx2, if incNow then sn :: inc else inc,
        if cnt == cfg.maxRetxThreshold then [.maxRetx u.id] else [])

/-- Considers the whole submitted part of an SDU for retransmission. -/
def considerAll (cfg : AmConfig) (tx : AmTxState) (inc : List Nat) (sn : Nat) :
    AmTxState × List Nat × List AmOut :=
  match tx.find sn with
  | none => (tx, inc, [])
  | some u => consider cfg tx inc sn 0 u.newOff

end AmTxState

namespace AmTxState

/-- The SNs covered by a NACK set with their byte ranges `(sn, first, end)`; `end = none`
means "up to the last byte of the SDU" (`SOend = 0xFFFF`, or no SO field). `SOstart` applies to
the first SN and `SOend` to the last SN of a NACK range (clauses 6.2.3.14, 6.2.3.15). -/
def nackItems (m : Nat) (n : Nack) : List (Nat × Nat × Option Nat) :=
  let r := n.range.getD 1
  (List.range r).map fun k =>
    let a := if k = 0 then (match n.so with | some (s, _) => s | none => 0) else 0
    let e : Option Nat :=
      if k = r - 1 then
        (match n.so with
          | some (_, en) => if en = 0xFFFF then none else some (en + 1)
          | none => none)
      else none
    ((n.sn + k) % m, a, e)

/-- Advances `TX_Next_Ack` to the smallest SN not positively acknowledged (clause 5.2.3.1.1)
and forgets the acknowledged SDUs at the lower edge of the window. -/
def advance (tx : AmTxState) : AmTxState :=
  let sdus := tx.sdus.dropWhile (·.acked)
  let ack := match sdus with
    | u :: _ => u.sn
    | [] => tx.vars.txNext
  AmTxState.cleanRetx { tx with sdus := sdus, vars := { tx.vars with txNextAck := ack } }

/-- Reception of a STATUS PDU by the transmitting side: positive acknowledgements, negative
acknowledgements (clause 5.3.2) and `t-PollRetransmit` (clause 5.3.3.3). A STATUS PDU whose
`ACK_SN` is beyond `TX_Next` is not valid and is discarded (`AMB-9306`). -/
@[req "REQ-38322-5.2.3.1.1-012" "REQ-38322-5.2.3.1.1-013" "REQ-38322-5.2.3.1.1-014"
  "REQ-38322-5.3.2-001" "REQ-38322-5.3.2-003" "REQ-38322-5.3.3.3-001" "REQ-38322-5.3.3.3-002"]
def handleStatus (cfg : AmConfig) (running : Bool) (tx : AmTxState) (st : Status) :
    AmTxState × List (TimerCmd AmTimer) × List AmOut :=
  let m := cfg.snLen.modulus
  let v := tx.vars
  let ackRel := Modular.sub m st.ackSn v.txNextAck
  if Modular.sub m v.txNext v.txNextAck < ackRel then (tx, [], [])
  else
    let nacked := st.nacks.flatMap fun n => (List.range (n.range.getD 1)).map fun k => (n.sn + k) % m
    let newly := fun (u : TxSdu) =>
      Modular.sub m u.sn v.txNextAck < ackRel && !u.acked && !nacked.contains u.sn
    let outs1 := (tx.sdus.filter newly).map fun u => AmOut.acked u.id
    let tx1 : AmTxState := { tx with sdus := tx.sdus.map fun u => if newly u then { u with acked := true } else u }
    let r := st.nacks.foldl
      (fun (acc : AmTxState × List Nat × List AmOut) n =>
        (nackItems m n).foldl
          (fun (acc2 : AmTxState × List Nat × List AmOut) it =>
            match acc2.1.find it.1 with
            | none => acc2
            | some u =>
              let r := acc2.1.consider cfg acc2.2.1 it.1 it.2.1 (it.2.2.getD u.data.length)
              (r.1, r.2.1, acc2.2.2 ++ r.2.2))
          acc)
      (tx1, [], [])
    let pollAcked := Modular.sub m v.pollSn v.txNextAck < ackRel
    (r.1.advance, if running && pollAcked then [.stop .pollRetransmit] else [], outs1 ++ r.2.2)

/-- Builds one AMD PDU from the byte range `[a, e)` of `u` that fits in `grant`. -/
def emit (h grant : Nat) (u : TxSdu) (a e : Nat) : Option (Nat × Amd) :=
  (cutRange h h (h + 2) u.data.length a e grant).map fun e' =>
    (e', { p := false, si := SI.ofRange u.data.length a e', sn := u.sn, so := a,
           data := (u.data.drop a).take (e' - a) })

/-- Chooses the content of the next AMD PDU: retransmissions have priority over new data
(clause 5.2.3.1.1). Returns the new state, the PDU, whether it holds new bytes and how many. -/
def choose (cfg : AmConfig) (tx : AmTxState) (grant : Nat) :
    Option (AmTxState × Amd × Nat) :=
  let h := cfg.snLen.hdr
  match tx.retxQ with
  | (sn, a, e) :: rq =>
    match tx.find sn with
    | none => none
    | some u =>
      (emit h grant u a e).map fun (e', p) =>
        ({ tx with retxQ := if e' < e then (sn, e', e) :: rq else rq }, p, 0)
  | [] =>
    match tx.sdus.find? (fun u => !u.stopped && u.newOff < u.data.length) with
    | some u =>
      (emit h grant u u.newOff u.data.length).map fun (e', p) =>
        (tx.update { u with newOff := e' }, p, e' - u.newOff)
    | none =>
      match tx.pending with
      | (id, d) :: pq =>
        if tx.windowOpen cfg.snLen then
          let u : TxSdu := { sn := tx.vars.txNext, id := id, data := d }
          (emit h grant u 0 d.length).map fun (e', p) =>
            ({ tx with pending := pq, sdus := tx.sdus ++ [{ u with newOff := e' }],
                       vars := { tx.vars with txNext := (tx.vars.txNext + 1) % cfg.snLen.modulus } },
              p, e')
        else none
      | [] => none

/-- Builds one AMD PDU for a transmission opportunity and applies the polling rules of
clause 5.3.3.2. -/
@[req "REQ-38322-5.2.3.1.1-001" "REQ-38322-5.2.3.1.1-002" "REQ-38322-5.2.3.1.1-006"
  "REQ-38322-5.2.3.1.1-007" "REQ-38322-5.2.3.1.1-008" "REQ-38322-5.2.3.1.1-009"
  "REQ-38322-5.2.3.1.1-010" "REQ-38322-5.2.3.1.1-011" "REQ-38322-5.3.2-009"
  "REQ-38322-5.3.2-010" "REQ-38322-5.3.2-011" "REQ-38322-5.3.2-012" "REQ-38322-5.3.2-013"
  "REQ-38322-5.3.2-014" "REQ-38322-5.3.2-015" "REQ-38322-5.3.3.2-001" "REQ-38322-5.3.3.2-002"
  "REQ-38322-5.3.3.2-003" "REQ-38322-5.3.3.2-004" "REQ-38322-5.3.3.2-005"
  "REQ-38322-5.3.3.2-006" "REQ-38322-5.3.3.2-007" "REQ-38322-5.3.3.2-008"
  "REQ-38322-5.3.3.2-009" "REQ-38322-5.3.3.2-010" "REQ-38322-5.3.3.2-011"
  "REQ-38322-5.3.3.2-012" "REQ-38322-5.3.3.2-013" "REQ-38322-5.3.3.2-014"
  "REQ-38322-4.2.1.3.2-001" "REQ-38322-4.2.1.3.2-002"]
def buildPdu (cfg : AmConfig) (tx : AmTxState) (grant : Nat) :
    Option (AmTxState × List (TimerCmd AmTimer) × Amd) :=
  (choose cfg tx.cleanRetx grant).map fun (tx', p, newBytes) =>
    let v := tx'.vars
    let isNew := newBytes > 0
    let pduWP := if isNew then v.pduWithoutPoll + 1 else v.pduWithoutPoll
    let byteWP := v.byteWithoutPoll + newBytes
    let c1 := match cfg.pollPDU with | some n => decide (n ≤ pduWP) | none => false
    let c2 := match cfg.pollByte with | some n => decide (n ≤ byteWP) | none => false
    let poll := c1 || c2 || tx'.cleanRetx.buffersEmpty || tx'.stalled cfg.snLen || tx'.pollNext
    if poll then
      ({ tx' with vars := { v with pduWithoutPoll := 0, byteWithoutPoll := 0,
                                   pollSn := (tx'.highestSubmitted).getD v.pollSn },
                  pollNext := false },
        [.start .pollRetransmit cfg.tPollRetransmit], { p with p := true })
    else
      ({ tx' with vars := { v with pduWithoutPoll := pduWP, byteWithoutPoll := byteWP } }, [], p)

/-- Fills a transmission opportunity with AMD PDUs while the grant allows. -/
def fill (cfg : AmConfig) (tx : AmTxState) (grant : Nat) :
    Nat → AmTxState × List (TimerCmd AmTimer) × List Amd
  | 0 => (tx, [], [])
  | f + 1 =>
    match buildPdu cfg tx grant with
    | none => (tx, [], [])
    | some (tx', cmds, p) =>
      let r := fill cfg tx' (grant - (p.encode cfg.snLen).length) f
      (r.1, cmds ++ r.2.1, p :: r.2.2)

end AmTxState

namespace AmRxState

/-- The condition "`RX_Next_Highest > x + 1`, or `RX_Next_Highest = x + 1` and a byte segment of
the SDU `x` is missing", with `RX_Next` as modulus base. -/
def startCond (l : AmSn) (st : AmRxState) (x : Nat) : Bool :=
  let m := l.modulus
  let v := st.vars
  let x1 := Modular.add m x 1
  Modular.lt m v.rxNext x1 v.rxNextHighest || (v.rxNextHighest % m == x1 && st.buf.hasHole x)

/-- The stop condition of `t-Reassembly` and `t-RxDiscard` for a trigger variable `trig`
(clause 5.2.3.2.3). -/
def stopCond (l : AmSn) (st : AmRxState) (trig : Nat) : Bool :=
  let m := l.modulus
  let v := st.vars
  trig % m == v.rxNext % m ||
    (trig % m == Modular.add m v.rxNext 1 && !st.buf.hasHole v.rxNext) ||
    (!(v.inRxWindow l trig) && trig % m != Modular.add m v.rxNext l.windowSize)

/-- `t-Reassembly` handling after a PDU was placed in the buffer (clause 5.2.3.2.3). The timer
is never started while it is running (clause 7.3). -/
@[req "REQ-38322-5.2.3.2.3-006" "REQ-38322-5.2.3.2.3-007" "REQ-38322-5.2.3.2.3-008"
  "REQ-38322-7.3-001"]
def reassTimer (cfg : AmConfig) (running : Bool) (st : AmRxState) :
    AmRxState × List (TimerCmd AmTimer) :=
  let stop := running && stopCond cfg.snLen st st.vars.rxNextStatusTrigger
  let stopCmd : List (TimerCmd AmTimer) := if stop then [.stop .reassembly] else []
  if (!running || stop) && startCond cfg.snLen st st.vars.rxNext then
    ({ st with vars := { st.vars with rxNextStatusTrigger := st.vars.rxNextHighest } },
      stopCmd ++ [.start .reassembly cfg.tReassembly])
  else (st, stopCmd)

/-- `t-RxDiscard` handling after a PDU was placed in the buffer; only when `t-RxDiscard` is
configured (clauses 5.2.3.2.3 and 7.3). -/
@[req "REQ-38322-5.2.3.2.3-009" "REQ-38322-5.2.3.2.3-010" "REQ-38322-5.2.3.2.3-011"
  "REQ-38322-7.3-002"]
def discardTimer (cfg : AmConfig) (running : Bool) (st : AmRxState) :
    AmRxState × List (TimerCmd AmTimer) :=
  match cfg.tRxDiscard with
  | none => (st, [])
  | some d =>
    let stop := running && stopCond cfg.snLen st st.vars.rxNextDiscardTrigger
    let stopCmd : List (TimerCmd AmTimer) := if stop then [.stop .rxDiscard] else []
    if (!running || stop) && startCond cfg.snLen st st.vars.rxNext then
      ({ st with vars := { st.vars with rxNextDiscardTrigger := st.vars.rxNextHighest } },
        stopCmd ++ [.start .rxDiscard d])
    else (st, stopCmd)

/-- A delayed STATUS report is triggered once `x < RX_Highest_Status` or
`x ≥ RX_Next + AM_Window_Size` (clause 5.3.4). -/
@[req "REQ-38322-5.3.4-001" "REQ-38322-5.3.4-002" "REQ-38322-5.3.4-003"]
def releasePoll (l : AmSn) (st : AmRxState) : AmRxState :=
  match st.pollWait with
  | some x =>
    if Modular.lt l.modulus st.vars.rxNext x st.vars.rxHighestStatus || !(st.vars.inRxWindow l x)
    then { st with statusPending := true, pollWait := none }
    else st
  | none => st

/-- The state variables after the AMD PDU with SN `sn` was placed in the buffer `rb`;
`done` tells that the SDU was completed and delivered (clause 5.2.3.2.3). -/
def newVars (l : AmSn) (v : AmRxVars) (sn : Nat) (rb : RxBuf) (done : Bool) : AmRxVars :=
  let m := l.modulus
  let v1 : AmRxVars :=
    if Modular.le m v.rxNext v.rxNextHighest sn then { v with rxNextHighest := (sn + 1) % m }
    else v
  if done then
    let a : AmRxVars :=
      if sn == v1.rxHighestStatus then
        { v1 with rxHighestStatus := rb.skipDone m m ((sn + 1) % m) }
      else v1
    if sn == a.rxNext then { a with rxNext := rb.skipDone m m ((sn + 1) % m) } else a
  else v1

/-- Whether all bytes carried by the AMD PDU `x` were received before. -/
def isDup (st : AmRxState) (x : Amd) : Bool :=
  match st.buf.get x.sn with
  | some .done => true
  | some (.part b) => b.knows x.so x.data.length
  | none => false

/-- The state after the AMD PDU `x` was placed in the buffer: variables, pruned buffer,
timers (clause 5.2.3.2.3) and the polling trigger (clause 5.3.4). `rb` is the buffer after
reception and `out` the reassembled SDU, if any. -/
def accept (cfg : AmConfig) (rRun dRun : Bool) (st : AmRxState) (x : Amd) (rb : RxBuf)
    (out : Option Bytes) : AmRxState × List (TimerCmd AmTimer) :=
  let l := cfg.snLen
  let v2 := newVars l st.vars x.sn rb out.isSome
  let st1 : AmRxState :=
    { st with vars := v2, buf := rb.keep (fun s => Modular.inWindow l.modulus v2.rxNext l.windowSize s) }
  let r2 := reassTimer cfg rRun st1
  let r3 := discardTimer cfg dRun r2.1
  (releasePoll l (if x.p then { r3.1 with pollWait := some x.sn } else r3.1), r2.2 ++ r3.2)

/-- Handling of a received AMD PDU (clauses 5.2.3.2.1 to 5.2.3.2.3 and the polling trigger of
clause 5.3.4). `rRun` and `dRun` tell whether `t-Reassembly` and `t-RxDiscard` are running. -/
@[req "REQ-38322-5.2.3.2.1-004" "REQ-38322-5.2.3.2.1-005" "REQ-38322-5.2.3.2.1-006"
  "REQ-38322-5.2.3.2.2-001" "REQ-38322-5.2.3.2.2-002" "REQ-38322-5.2.3.2.2-003"
  "REQ-38322-5.2.3.2.2-004" "REQ-38322-5.2.3.2.3-001" "REQ-38322-5.2.3.2.3-002"
  "REQ-38322-5.2.3.2.3-003" "REQ-38322-5.2.3.2.3-004" "REQ-38322-5.2.3.2.3-005"
  "REQ-38322-4.2.1.3.3-001" "REQ-38322-4.2.1.3.3-002" "REQ-38322-4.2.1.3.3-003"
  "REQ-38322-4.2.1.3.3-004"]
def handleAmd (cfg : AmConfig) (rRun dRun : Bool) (st : AmRxState) (x : Amd) :
    AmRxState × List (TimerCmd AmTimer) × List AmOut :=
  if !(st.vars.inRxWindow cfg.snLen x.sn) || st.isDup x then
    -- discarded PDU: a poll triggers a STATUS report at once (clause 5.3.4)
    ({ st with statusPending := st.statusPending || x.p }, [], [])
  else
    let r := st.buf.receive x.sn x.so x.data x.si.isLastSeg
    let t := accept cfg rRun dRun st x r.1 r.2
    (t.1, t.2, r.2.toList.map (AmOut.deliver x.sn))

/-- Expiry of `t-Reassembly` (clause 5.2.3.2.4), then a STATUS report is triggered (clause
5.3.4, note 2). -/
@[req "REQ-38322-5.2.3.2.4-001" "REQ-38322-5.2.3.2.4-002" "REQ-38322-5.2.3.2.4-003"
  "REQ-38322-5.2.3.2.4-004" "REQ-38322-5.3.4-004"]
def expireReass (cfg : AmConfig) (st : AmRxState) : AmRxState × List (TimerCmd AmTimer) :=
  let l := cfg.snLen
  let m := l.modulus
  let v := st.vars
  let rhs := st.buf.skipDone m m v.rxNextStatusTrigger
  let st1 : AmRxState := { st with vars := { v with rxHighestStatus := rhs } }
  if startCond l st1 rhs then
    ({ st1 with vars := { st1.vars with rxNextStatusTrigger := v.rxNextHighest },
                statusPending := true }, [.start .reassembly cfg.tReassembly])
  else ({ st1 with statusPending := true }, [])

/-- Expiry of `t-RxDiscard` (clause 5.2.3.2.5), then a STATUS report is triggered (clause 5.3.4,
note 3). -/
@[req "REQ-38322-5.2.3.2.5-001" "REQ-38322-5.2.3.2.5-002" "REQ-38322-5.2.3.2.5-003"
  "REQ-38322-5.2.3.2.5-004" "REQ-38322-5.2.3.2.5-005" "REQ-38322-5.2.3.2.5-006"
  "REQ-38322-5.3.4-005"]
def expireDiscard (cfg : AmConfig) (d : Nat) (st : AmRxState) :
    AmRxState × List (TimerCmd AmTimer) :=
  let l := cfg.snLen
  let m := l.modulus
  let v := st.vars
  let dt := v.rxNextDiscardTrigger
  let rb1 := st.buf.keep (fun s => !(Modular.lt m v.rxNext s dt))
  let next := rb1.skipDone m m dt
  let v1 : AmRxVars := { v with rxNext := next }
  let v2 : AmRxVars :=
    if v1.inRxWindow l v1.rxHighestStatus then v1 else { v1 with rxHighestStatus := next }
  let st1 : AmRxState :=
    { st with vars := v2, buf := rb1.keep (fun s => Modular.inWindow m next l.windowSize s) }
  if startCond l st1 next then
    ({ st1 with vars := { st1.vars with rxNextDiscardTrigger := v.rxNextHighest },
                statusPending := true }, [.start .rxDiscard d])
  else ({ st1 with statusPending := true }, [])

/-! ### STATUS PDU construction (clause 5.3.4) -/

/-- The NACK sets for the SNs `sn, sn + 1, ...` (`fuel` of them) not completely received: a NACK
for an SDU of which nothing was received, a set with `SOstart`/`SOend` for each missing byte
range of a partly received SDU. Pairs the NACK with its SN. -/
def rawItems (rb : RxBuf) (m : Nat) : Nat → Nat → List (Nat × Nack)
  | 0, _ => []
  | f + 1, sn0 =>
    let sn := sn0 % m
    match rb.get sn with
    | some .done => rawItems rb m f (sn + 1)
    | some (.part b) =>
      (b.gaps.map fun g => (sn, ({ sn := sn, so := some g } : Nack))) ++ rawItems rb m f (sn + 1)
    | none => (sn, ({ sn := sn } : Nack)) :: rawItems rb m f (sn + 1)

/-- Merges runs of consecutive SNs of which nothing was received into one NACK set with a NACK
range (at most 255 SNs). -/
def mergeAbs (m : Nat) : List (Nat × Nack) → List (Nat × Nack)
  | a :: b :: rest =>
    let ra := a.2.range.getD 1
    if a.2.so.isNone && b.2.so.isNone && b.2.range.isNone && decide (ra < 255) &&
        b.2.sn == (a.2.sn + ra) % m then
      mergeAbs m ((a.1, { a.2 with range := some (ra + 1) }) :: rest)
    else a :: mergeAbs m (b :: rest)
  | l => l
termination_by l => l.length

/-- Size in octets of a NACK set. -/
def Nack.size (l : AmSn) (n : Nack) : Nat :=
  l.nackSize + (if n.so.isSome then 4 else 0) + (if n.range.isSome then 1 else 0)

/-- The NACK sets that fit in `grant` (`used` octets are taken), and the SN of the first set
that does not fit. -/
def takeFit (l : AmSn) (grant : Nat) : List (Nat × Nack) → Nat → List (Nat × Nack) × Option Nat
  | [], _ => ([], none)
  | (s, nk) :: rest, used =>
    if used + Nack.size l nk ≤ grant then
      let r := takeFit l grant rest (used + Nack.size l nk)
      ((s, nk) :: r.1, r.2)
    else ([], some s)

/-- Constructs a STATUS PDU that fits in `grant` octets: NACKs, in increasing SN order, for the
SDUs with `RX_Next ≤ SN < RX_Highest_Status` not completely received, and `ACK_SN`
= `RX_Highest_Status`, or the SN of the first SDU that no longer fits. `none` if not even the
fixed part fits. -/
@[req "REQ-38322-5.3.4-011" "REQ-38322-5.3.4-012" "REQ-38322-5.3.4-013" "REQ-38322-5.3.4-014"
  "REQ-38322-5.3.4-015" "REQ-38322-5.3.4-016"]
def buildStatus (l : AmSn) (rx : AmRxState) (grant : Nat) : Option Status :=
  if grant < 3 then none
  else
    let m := l.modulus
    let v := rx.vars
    let n := Modular.sub m v.rxHighestStatus v.rxNext
    let items := mergeAbs m (rawItems rx.buf m n v.rxNext)
    let r := takeFit l grant items 3
    match r.2 with
    | none => some ⟨v.rxHighestStatus, r.1.map (·.2)⟩
    | some s => some ⟨s, (r.1.filter (·.1 != s)).map (·.2)⟩

end AmRxState

/-! ## The entity -/

/-- All timers: stopped on re-establishment and release (clause 5.1.2). -/
def amStopAll : List (TimerCmd AmTimer) :=
  [.stop .pollRetransmit, .stop .reassembly, .stop .statusProhibit, .stop .rxDiscard]

/-- Removes the first pending SDU with the given id. -/
def removePending (id : Nat) : List (Nat × Bytes) → List (Nat × Bytes)
  | [] => []
  | p :: q => if p.1 = id then q else p :: removePending id q

/-- The handler of the AM RLC entity. -/
def amHandle (cfg : AmConfig) (ctx : TCtx AmTimer) (s : AmState) :
    TEvent AmIn AmTimer → AmState × List (TimerCmd AmTimer) × List AmOut
  | ev =>
  if s.released then (s, [], []) else
  match ev with
  | .input (.sdu id d) =>
    if sduOk d then ({ s with tx := { s.tx with pending := s.tx.pending ++ [(id, d)] } }, [], [])
    else (s, [], [])
  | .input (.discard id) =>
    -- clause 5.4: an SDU of which nothing was submitted is discarded without SN gap, because
    -- the SN is assigned at the first PDU (AMB-9302); clause 5.2.3.1.1: stopReTxDiscardedSDU
    if s.tx.pending.any (·.1 == id) then
      ({ s with tx := { s.tx with pending := removePending id s.tx.pending } }, [], [])
    else if cfg.stopReTxDiscardedSDU then
      match s.tx.sdus.find? (·.id == id) with
      | some u =>
        let tx1 := s.tx.update { u with stopped := true }
        ({ s with tx := { tx1 with retxQ := tx1.retxQ.filter (·.1 != u.sn) } }, [], [])
      | none => (s, [], [])
    else (s, [], [])
  | .input .pollInd => ({ s with tx := { s.tx with pollNext := true } }, [], [])
  | .input (.retxInd id) =>
    match s.tx.sdus.find? (·.id == id) with
    | some u =>
      let r := s.tx.considerAll cfg [] u.sn
      ({ s with tx := r.1 }, [], r.2.2)
    | none => (s, [], [])
  | .input (.pdu bs) =>
    match decodeAmPdu cfg.snLen bs with
    | .error _ => (s, [], [])
    | .ok (.data x) =>
      let r := AmRxState.handleAmd cfg (ctx.timers.isRunning .reassembly)
        (ctx.timers.isRunning .rxDiscard) s.rx x
      ({ s with rx := r.1 }, r.2.1, r.2.2)
    | .ok (.status st) =>
      let r := s.tx.handleStatus cfg (ctx.timers.isRunning .pollRetransmit) st
      ({ s with tx := r.1 }, r.2.1, r.2.2)
  | .input (.txOpp g) =>
    let rx := s.rx
    -- STATUS PDUs have priority over AMD PDUs (clause 5.2.3.1.1), subject to t-StatusProhibit
    let st : AmRxState × Nat × List (TimerCmd AmTimer) × List AmOut :=
      if rx.statusPending && !ctx.timers.isRunning .statusProhibit then
        match AmRxState.buildStatus cfg.snLen rx g with
        | some stp =>
          let b := stp.encode cfg.snLen
          ({ rx with statusPending := false }, g - b.length,
            [.start .statusProhibit cfg.tStatusProhibit], [.pdu b])
        | none => (rx, g, [], [])
      else (rx, g, [], [])
    let r := AmTxState.fill cfg s.tx st.2.1 st.2.1
    ({ s with rx := st.1, tx := r.1 }, st.2.2.1 ++ r.2.1,
      st.2.2.2 ++ r.2.2.map (fun p => AmOut.pdu (p.encode cfg.snLen)))
  | .input .reestablish => ({}, amStopAll, [])
  | .input .release => ({ released := true }, amStopAll, [])
  | .expiry .pollRetransmit =>
    let tx := s.tx
    if tx.cleanRetx.buffersEmpty || tx.stalled cfg.snLen then
      let r := match tx.sdus.reverse.find? (fun u => !u.acked && !u.stopped) with
        | some u => tx.considerAll cfg [] u.sn
        | none => (tx, [], [])
      ({ s with tx := { r.1 with pollNext := true } }, [], r.2.2)
    else (s, [], [])
  | .expiry .reassembly =>
    let r := AmRxState.expireReass cfg s.rx
    ({ s with rx := r.1 }, r.2, [])
  | .expiry .statusProhibit => (s, [], [])
  | .expiry .rxDiscard =>
    match cfg.tRxDiscard with
    | some d =>
      let r := AmRxState.expireDiscard cfg d s.rx
      ({ s with rx := r.1 }, r.2, [])
    | none => (s, [], [])

/-- The AM RLC entity (both sides) as a timed machine. -/
@[req "REQ-38322-5.1.2-001" "REQ-38322-5.1.2-002" "REQ-38322-5.1.2-003" "REQ-38322-5.1.2-004"
  "REQ-38322-5.1.3-001" "REQ-38322-5.1.3-002" "REQ-38322-5.1.3-003"
  "REQ-38322-5.3.3.3-001" "REQ-38322-5.3.3.4-001" "REQ-38322-5.3.3.4-002"
  "REQ-38322-5.3.3.4-003" "REQ-38322-5.3.3.4-004" "REQ-38322-5.3.4-006" "REQ-38322-5.3.4-007"
  "REQ-38322-5.3.4-008" "REQ-38322-5.3.4-009" "REQ-38322-5.3.4-010" "REQ-38322-5.4-001"
  "REQ-38322-5.4-002" "REQ-38322-5.2.3.1.1-015" "REQ-38322-5.6.1-001" "REQ-38322-5.6.1-002"
  "REQ-38322-5.2.3.2.1-007" "REQ-38322-5.2.3.2.1-008" "REQ-38322-5.2.3.2.1-009"
  "REQ-38322-5.2.3.2.1-010" "REQ-38322-5.1.1-001" "REQ-38322-5.1.1-002" "REQ-38322-5.1.1-003"
  "REQ-38322-5.1.1-004"]
def amEntity (cfg : AmConfig) : TimedMachine AmState AmIn AmOut AmTimer where
  init := {}
  handle := amHandle cfg

/-! ## Data volume (clause 5.5) -/

/-- The RLC data volume restricted to the SDUs selected by `sel` (indexed by the upper layer's
SDU id): SDU bytes not yet in a PDU, with one header per SDU or segment, plus, when `withRetx`
(all pending retransmissions) and `withStatus` (the estimated size of the STATUS PDU when a
report is triggered and `t-StatusProhibit` is not running), those parts. -/
def AmState.volumeBy (cfg : AmConfig) (timers : Timers AmTimer) (s : AmState)
    (sel : Nat → Bool) (withRetx withStatus : Bool) : Nat :=
  let h := cfg.snLen.hdr
  let pend := s.tx.pending.foldl (fun a p => if sel p.1 then a + p.2.length + h else a) 0
  let unsent := s.tx.sdus.foldl
    (fun a u => if sel u.id && !u.stopped && u.newOff < u.data.length then
      a + (u.data.length - u.newOff) + h + 2 else a) 0
  let retx := if withRetx then
    s.tx.cleanRetx.retxQ.foldl (fun a r => a + (r.2.2 - r.2.1) + h + (if 0 < r.2.1 then 2 else 0)) 0
    else 0
  let status :=
    if withStatus && s.rx.statusPending && !timers.isRunning .statusProhibit then
      match AmRxState.buildStatus cfg.snLen s.rx 1000000000 with
      | some st => (st.encode cfg.snLen).length
      | none => 0
    else 0
  pend + unsent + retx + status

/-- The RLC data volume for MAC buffer status reporting: SDU bytes not yet in a PDU, with one
header per SDU or segment, retransmissions pending, and the estimated size of the STATUS PDU
when a report is triggered and `t-StatusProhibit` is not running. -/
@[req "REQ-38322-5.5-001" "REQ-38322-5.5-002" "REQ-38322-5.5-003" "REQ-38322-5.5-004"
  "REQ-38322-5.5-012"]
def AmState.dataVolume (cfg : AmConfig) (timers : Timers AmTimer) (s : AmState) : Nat :=
  s.volumeBy cfg timers (fun _ => true) true true

/-- The delay-critical RLC data volume for MAC single entry delay status reporting; `dc id`
tells whether the upper layer marked the SDU `id` as delay-critical. All pending
retransmissions and the STATUS PDU are included (clause 5.5). -/
@[req "REQ-38322-5.5-005" "REQ-38322-5.5-006" "REQ-38322-5.5-007" "REQ-38322-5.5-008"]
def AmState.delayCriticalVolume (cfg : AmConfig) (timers : Timers AmTimer) (s : AmState)
    (dc : Nat → Bool) : Nat :=
  s.volumeBy cfg timers dc true true

/-- The delay-reporting RLC data volume associated with the `i`:th `DSR-ReportingThreshold`
(`i` from 1) for MAC multiple entry delay status reporting; `dsr id` is the index of the
threshold of the DSR data indication received for the SDU `id` (each SDU belongs to one
threshold, so it is not counted for any other). Pending retransmissions and the STATUS PDU are
part of the first threshold only (clause 5.5). -/
@[req "REQ-38322-5.5-009" "REQ-38322-5.5-010" "REQ-38322-5.5-011"]
def AmState.delayReportingVolume (cfg : AmConfig) (timers : Timers AmTimer) (s : AmState)
    (dsr : Nat → Option Nat) (i : Nat) : Nat :=
  s.volumeBy cfg timers (fun id => dsr id == some i) (i == 1) (i == 1)

/-- The RLC data volume of the SDUs selected by `sel` (by upper layer id) of a transmitting UM
entity: queued SDU bytes and headers. -/
def UmTxState.volumeBy (l : UmSn) (s : UmTxState) (sel : Nat → Bool) : Nat :=
  s.queue.foldl (fun a p => if sel p.1 then a + p.2.length + l.hdrFirst else a) 0 -
    (match s.queue with
     | p :: _ => if sel p.1 then s.off else 0
     | [] => 0)

/-- The RLC data volume of a transmitting UM entity: queued SDU bytes and headers. -/
@[req "REQ-38322-5.5-001" "REQ-38322-5.5-002" "REQ-38322-5.5-003"]
def UmTxState.dataVolume (l : UmSn) (s : UmTxState) : Nat := s.volumeBy l (fun _ => true)

/-- The delay-critical RLC data volume of a transmitting UM entity (single entry delay status
reporting); `dc id` tells whether the upper layer marked the SDU `id` delay-critical. -/
def UmTxState.delayCriticalVolume (l : UmSn) (s : UmTxState) (dc : Nat → Bool) : Nat :=
  s.volumeBy l dc

/-- The delay-reporting RLC data volume of a transmitting UM entity associated with the `i`:th
`DSR-ReportingThreshold`; `dsr id` is the threshold index of the DSR data indication of the SDU
`id`. -/
def UmTxState.delayReportingVolume (l : UmSn) (s : UmTxState) (dsr : Nat → Option Nat)
    (i : Nat) : Nat :=
  s.volumeBy l (fun id => dsr id == some i)

end FiveGLean.TS38322
