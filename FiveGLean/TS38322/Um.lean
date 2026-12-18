/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.LTS
import FiveGLean.Core.Timer
import FiveGLean.TS38322.Reception

/-!
# TS 38.322: unacknowledged mode (clauses 4.2.1.2, 5.2.2, 5.4, 5.5)

* `umTx`: the transmitting UM RLC entity. SDUs are queued; at a transmission opportunity the
  head SDU is segmented as needed to fit the grant (one UMD PDU per opportunity, so several
  opportunities model several PDUs in one MAC PDU). A UMD PDU of a segmented SDU carries
  `TX_Next` as SN, and `TX_Next` is incremented with the last segment (clause 5.2.2.1.1).
* `umRx`: the receiving UM RLC entity as a `TimedMachine` with `t-Reassembly`; reassembly
  window, `RX_Next_Reassembly`, `RX_Timer_Trigger`, `RX_Next_Highest` follow clause 5.2.2.2.
  The timer unit is the millisecond.

SDUs must be non-empty and shorter than 65536 bytes (the SO field has 16 bits); other SDUs are
not accepted by the model (see `AMB-9304`).
-/

namespace FiveGLean.TS38322

open FiveGLean.Core

namespace UmSn

/-- Size of the UMD header of a segment that carries an SN but no SO. -/
def hdrFirst : UmSn → Nat
  | six => 1
  | twelve => 2

end UmSn

/-! ## Transmitting side -/

/-- Inputs of a transmitting UM RLC entity. `id` is the upper layer's reference of the SDU
(used by the discard indication of clause 5.4). -/
inductive UmTxIn where
  | sdu (id : Nat) (data : Bytes)
  | discard (id : Nat)
  | txOpp (grant : Nat)
  | reestablish
  | release
  deriving Repr, DecidableEq

/-- State of a transmitting UM RLC entity: `TX_Next`, the queued SDUs and the number of bytes
of the head SDU already submitted. -/
structure UmTxState where
  vars : UmTxVars := {}
  queue : List (Nat × Bytes) := []
  off : Nat := 0
  released : Bool := false
  deriving Repr, DecidableEq

/-- Whether the model accepts an SDU: non-empty, and its byte offsets fit the 16 bit SO. -/
def sduOk (d : Bytes) : Bool := !d.isEmpty && d.length < 65536

/-- Removes the first element with the given id. -/
def removeId (id : Nat) : List (Nat × Bytes) → List (Nat × Bytes)
  | [] => []
  | p :: q => if p.1 = id then q else p :: removeId id q

/-- One transmission opportunity of the UM entity: builds at most one UMD PDU. -/
@[req "REQ-38322-4.2.1.2.2-001" "REQ-38322-4.2.1.2.2-002" "REQ-38322-5.2.2.1.1-001"]
def umTxOpp (l : UmSn) (s : UmTxState) (grant : Nat) : UmTxState × List Umd :=
  match s.queue with
  | [] => (s, [])
  | (id, d) :: q =>
    match cutRange 1 l.hdrFirst (l.hdrFirst + 2) d.length s.off d.length grant with
    | none => (s, [])
    | some e =>
      let si := SI.ofRange d.length s.off e
      let pdu : Umd := { si := si, sn := if si = .full then 0 else s.vars.txNext,
                         so := if si.hasSo then s.off else 0,
                         data := (d.drop s.off).take (e - s.off) }
      if e = d.length then
        ({ s with queue := q, off := 0,
                  vars := if si = .full then s.vars
                          else { txNext := (s.vars.txNext + 1) % l.modulus } }, [pdu])
      else ({ s with off := e }, [pdu])

/-- The transmitting UM RLC entity. Outputs are encoded UMD PDUs. -/
def umTx (l : UmSn) : Machine UmTxState UmTxIn Bytes where
  init := {}
  step s i :=
    if s.released then (s, []) else
    match i with
    | .sdu id d => if sduOk d then ({ s with queue := s.queue ++ [(id, d)] }, []) else (s, [])
    | .discard id =>
      -- clause 5.4: only an SDU of which no segment was submitted can be discarded
      match s.queue with
      | (id', _) :: q => if id' = id ∧ s.off ≠ 0 then (s, []) else
          ({ s with queue := removeId id s.queue }, [])
      | [] => (s, [])
    | .txOpp g => let r := umTxOpp l s g; (r.1, r.2.map (Umd.encode l))
    | .reestablish => ({}, [])
    | .release => ({ released := true }, [])

/-! ## Receiving side -/

/-- Inputs of a receiving UM RLC entity. -/
inductive UmRxIn where
  | pdu (bs : Bytes)
  | reestablish
  | release
  deriving Repr, DecidableEq

/-- State of a receiving UM RLC entity. -/
structure UmRxState where
  vars : UmRxVars := {}
  buf : RxBuf := []
  released : Bool := false
  /-- Sidelink groupcast/broadcast: the receiving entity has not yet seen a UMD PDU with an SN
  (clause 5.1.1, clause 7.1). -/
  awaitFirst : Bool := false
  deriving Repr, DecidableEq

namespace UmRx

/-- The modulus base of the reassembly window: `RX_Next_Highest - UM_Window_Size`. -/
def base (l : UmSn) (v : UmRxVars) : Nat :=
  Modular.sub l.modulus v.rxNextHighest l.windowSize

/-- The condition "`RX_Next_Highest > RX_Next_Reassembly + 1`, or `RX_Next_Highest =
RX_Next_Reassembly + 1` and a byte segment of `RX_Next_Reassembly` is missing". -/
def startCond (l : UmSn) (st : UmRxState) : Bool :=
  let v := st.vars
  let r1 := Modular.add l.modulus v.rxNextReassembly 1
  Modular.lt l.modulus (base l v) r1 v.rxNextHighest ||
    (v.rxNextHighest % l.modulus == r1 && st.buf.hasHole v.rxNextReassembly)

/-- Starting and stopping `t-Reassembly` after a PDU was placed in the buffer (the last two
bullets of clause 5.2.2.2.3). -/
@[req "REQ-38322-5.2.2.2.3-007" "REQ-38322-5.2.2.2.3-008" "REQ-38322-5.2.2.2.3-009"
  "REQ-38322-7.3-001"]
def timerUpdate (cfg : UmConfig) (running : Bool) (st : UmRxState) :
    UmRxState × List (TimerCmd UmTimer) :=
  let l := cfg.snLen
  let v := st.vars
  let m := l.modulus
  let b := base l v
  let r1 := Modular.add m v.rxNextReassembly 1
  let stop := running &&
    (Modular.le m b v.rxTimerTrigger v.rxNextReassembly ||
      (!(Modular.inWindow m b l.windowSize v.rxTimerTrigger) &&
        v.rxTimerTrigger % m != v.rxNextHighest % m) ||
      (v.rxNextHighest % m == r1 && !st.buf.hasHole v.rxNextReassembly))
  let stopCmd : List (TimerCmd UmTimer) := if stop then [.stop .reassembly] else []
  if (!running || stop) && startCond l st then
    ({ st with vars := { v with rxTimerTrigger := v.rxNextHighest } },
      stopCmd ++ [.start .reassembly cfg.tReassembly])
  else (st, stopCmd)

/-- Handling of a received UMD PDU (clauses 5.2.2.2.1 to 5.2.2.2.3). -/
@[req "REQ-38322-5.2.2.2.1-004" "REQ-38322-5.2.2.2.1-005" "REQ-38322-5.2.2.2.1-006"
  "REQ-38322-5.2.2.2.2-001" "REQ-38322-5.2.2.2.2-002" "REQ-38322-5.2.2.2.2-003"
  "REQ-38322-5.2.2.2.2-004" "REQ-38322-5.2.2.2.3-001" "REQ-38322-5.2.2.2.3-002"
  "REQ-38322-5.2.2.2.3-003" "REQ-38322-5.2.2.2.3-004" "REQ-38322-5.2.2.2.3-005"
  "REQ-38322-5.2.2.2.3-006" "REQ-38322-4.2.1.2.3-001" "REQ-38322-4.2.1.2.3-003"
  "REQ-38322-4.2.1.2.3-004"]
def handlePdu (cfg : UmConfig) (running : Bool) (st : UmRxState) (x : Umd) :
    UmRxState × List (TimerCmd UmTimer) × List Bytes :=
  if x.si = .full then (st, [], [x.data])
  else
    let l := cfg.snLen
    let m := l.modulus
    let v := st.vars
    let sn := x.sn
    if Modular.lt m (base l v) sn v.rxNextReassembly then (st, [], [])
    else
      let outside := !(v.inReassemblyWindow l sn)
      let (rb, out) := st.buf.receive sn x.so x.data (x.si == .last)
      let v1 : UmRxVars :=
        if out.isSome && sn == v.rxNextReassembly then
          { v with rxNextReassembly := rb.skipDone m m ((v.rxNextReassembly + 1) % m) }
        else v
      -- the outside-window branch is the `else` of "all byte segments with SN = x are received"
      -- (same list level in the specification, AMB-9301)
      let (v2, rb2) : UmRxVars × RxBuf :=
        if outside && out.isNone then
          let v' := { v1 with rxNextHighest := (sn + 1) % m }
          let b' := base l v'
          let rb' := rb.keep (fun s => Modular.inWindow m b' l.windowSize s)
          if Modular.inWindow m b' l.windowSize v'.rxNextReassembly then (v', rb')
          else ({ v' with rxNextReassembly := rb'.skipDone m m b' }, rb')
        else (v1, rb)
      let r := timerUpdate cfg running { st with vars := v2, buf := rb2 }
      (r.1, r.2, out.toList)

/-- Expiry of `t-Reassembly` (clause 5.2.2.2.4). -/
@[req "REQ-38322-5.2.2.2.4-001" "REQ-38322-5.2.2.2.4-002" "REQ-38322-5.2.2.2.4-003"
  "REQ-38322-5.2.2.2.4-004" "REQ-38322-5.2.2.2.4-005"]
def handleExpiry (cfg : UmConfig) (st : UmRxState) :
    UmRxState × List (TimerCmd UmTimer) × List Bytes :=
  let l := cfg.snLen
  let m := l.modulus
  let v := st.vars
  let r' := st.buf.skipDone m m v.rxTimerTrigger
  let b := base l v
  let st1 : UmRxState := { st with vars := { v with rxNextReassembly := r' },
                                   buf := st.buf.keep (fun s => !(Modular.lt m b s r')) }
  if startCond l st1 then
    ({ st1 with vars := { st1.vars with rxTimerTrigger := v.rxNextHighest } },
      [.start .reassembly cfg.tReassembly], [])
  else (st1, [], [])

end UmRx

/-- The receiving UM RLC entity as a timed machine. A PDU that cannot be decoded (reserved or
invalid values) is discarded (clause 5.6.1). Delivered SDUs are the outputs. -/
@[req "REQ-38322-5.2.2.2.1-007" "REQ-38322-5.2.2.2.1-008" "REQ-38322-5.6.1-001"
  "REQ-38322-5.6.1-002" "REQ-38322-5.1.2-001" "REQ-38322-5.1.2-002" "REQ-38322-5.1.2-003"
  "REQ-38322-5.1.2-004"
  "REQ-38322-4.2.1.2.3-002"]
def umRx (cfg : UmConfig) : TimedMachine UmRxState UmRxIn Bytes UmTimer where
  init := {}
  handle ctx st ev :=
    if st.released then (st, [], []) else
    match ev with
    | .input (.pdu bs) =>
      match decodeUmd cfg.snLen bs with
      | .error _ => (st, [], [])
      | .ok x => UmRx.handlePdu cfg (ctx.timers.isRunning .reassembly) st x
    | .input .reestablish => ({}, [.stop .reassembly], [])
    | .input .release => ({ released := true }, [.stop .reassembly], [])
    | .expiry .reassembly => UmRx.handleExpiry cfg st

/-- The receiving UM RLC entity of NR sidelink groupcast and broadcast or SL-SRB4. It is
established when the first UMD PDU of a (source, destination, LCID) triple is received (the
instance models one such triple, created by the first input); its `RX_Next_Highest` and
`RX_Next_Reassembly` are initially set to the SN of the first received UMD PDU containing an SN
(clauses 5.1.1 and 7.1). -/
@[req "REQ-38322-5.1.1-005" "REQ-38322-5.1.1-006" "REQ-38322-5.1.1-007" "REQ-38322-5.1.1-008"]
def umRxSidelink (cfg : UmConfig) : TimedMachine UmRxState UmRxIn Bytes UmTimer where
  init := { awaitFirst := true }
  handle ctx st ev :=
    match ev with
    | .input (.pdu bs) =>
      if st.awaitFirst then
        match decodeUmd cfg.snLen bs with
        | .ok x =>
          let st' : UmRxState :=
            if x.si = .full then st
            else { st with awaitFirst := false,
                           vars := { st.vars with rxNextHighest := x.sn, rxNextReassembly := x.sn } }
          (umRx cfg).handle ctx st' ev
        | .error _ => (st, [], [])
      else (umRx cfg).handle ctx st ev
    | _ => (umRx cfg).handle ctx st ev

end FiveGLean.TS38322
