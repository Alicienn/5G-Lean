/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.E2E.Choreography
import FiveGLean.TS36423.EnDc.System
import FiveGLean.TS29274.Lifecycle
import FiveGLean.TS29274.Reliability
import FiveGLean.TS36300.Handover

/-!
# What the LTE handover scenarios share: the UE and the core network

The UE is the LTE RRC machine of TS 36.331 with its timers, and the core keeps the EPS bearers in
the machines of TS 29.274 at the MME and at the Serving Gateway. The path switch of a handover is
a Modify Bearer exchange over GTPv2-C, run with the reliable delivery of TS 29.274 clause 7.6:
GTPv2-C runs over UDP, so this is the interface of a handover that really loses messages. The
Serving Gateway then moves the downlink path and sends end markers (TS 36.300 clause 10.1.2.2).

The UE has three E-RABs, 5 (default), 6 and 7, with one DRB each of the same number.
-/

namespace FiveGLean.E2E.Lte

open FiveGLean.Core FiveGLean.TS36331
open FiveGLean.TS38331 (DrbId)
open FiveGLean.TS36423.EnDc (ueMachine ueRun downlink)
open FiveGLean.TS29274

/-- The state of the UE's RRC with its timers. -/
abbrev UeSt := TState UE T

/-- The UE connected, with security active and the three DRBs. -/
def ueStart : UeSt :=
  (ueRun [.input (.upper .establish), downlink .connectionSetup, downlink .securityModeCommand,
    downlink (.reconfiguration { srb2Add := true, drbToAdd := [5, 6, 7] })]).1

/-- The UE handles an input: new state and uplink messages. -/
def ueInput (u : UeSt) (i : Input) : UeSt × List UlMsg :=
  let r := ueMachine.step u (.input i)
  (r.1, r.2.filterMap fun | .ul m => some m | _ => none)

/-- A downlink RRC message that the UE can comply with. -/
def ueReceive (u : UeSt) (m : DlMsg) : UeSt × List UlMsg := ueInput u (.dl m true)

/-- A running timer of the UE expires. -/
def ueExpire (u : UeSt) (t : T) : UeSt × List UlMsg :=
  let r := (TS36331.machine TS36423.EnDc.ueConfig).handleEvent
    { u with timers := u.timers.stop t } (.expiry t)
  (r.1, r.2.filterMap fun | .ul m => some m | _ => none)

def running (u : UeSt) (t : T) : Bool := u.timers.isRunning t

/-- `RRC_CONNECTED` with no procedure and no handover under way. -/
def settled (u : UeSt) : Bool :=
  u.st.rrc == .connected && u.st.proc == .none && !running u .t304

/-- The DRBs that carry data: none while they are suspended. -/
def activeDrbs (u : UeSt) : List Nat :=
  if u.st.cfg.eutra.suspended then [] else u.st.cfg.eutra.drbs.map (·.val)

def sameSet (a b : List Nat) : Bool := a.all b.contains && b.all a.contains

/-! ## The core network -/

/-- The EPS bearers at the MME and the S-GW, the downlink path and the GTPv2-C transaction layers
of the S11 interface. -/
structure Epc where
  mme : Lifecycle.Ue := [{ lbi := 5, dedicated := [6, 7] }]
  sgw : Lifecycle.Ue := [{ lbi := 5, dedicated := [6, 7] }]
  path : TS36300.SgwPath := {}
  mmeTx : TxState := {}
  sgwTx : TxState := {}
  deriving Repr

/-- N3-REQUESTS and T3-RESPONSE of the S11 interface. -/
def s11Params : ReliabilityParams := { t3Response := 5, n3Requests := 3 }

/-- The Modify Bearer Request: message type, sequence number and the E-RABs that the target
eNodeB did not take over, which the S-GW releases. -/
def modifyBearerRequest (released : List Nat) (seq : Nat) : List UInt8 :=
  34 :: UInt8.ofNat seq :: released.map UInt8.ofNat

/-- The MME starts the path switch. -/
def Epc.startSwitch (e : Epc) (released : List Nat) : Epc × List (List UInt8) :=
  let r := e.mmeTx.sendInitial s11Params 34 false (modifyBearerRequest released)
  ({ e with mmeTx := r.1 },
    r.2.filterMap fun | .send d => some d | _ => none)

/-- The S-GW receives a datagram. A new request switches the path once, releases the listed
bearers and is answered; a retransmission gets the same answer and changes nothing. -/
def Epc.sgwReceive (e : Epc) (d : List UInt8) : Epc × List (List UInt8) :=
  match d with
  | _ :: seq :: released =>
    let r := e.sgwTx.receive 34 seq.toNat d
    if r.2.contains (.deliver seq.toNat) then
      let gone := released.map UInt8.toNat
      let sgw := (Lifecycle.deleteBearer e.sgw (.dedicated gone)).1
      let reply : List UInt8 := [35, seq]
      let a := r.1.respond d seq.toNat 35 true s11Params reply
      ({ e with sgwTx := a.1, sgw := sgw, path := e.path.switch (Lifecycle.ebis sgw) },
        a.2.filterMap fun | .send x => some x | _ => none)
    else ({ e with sgwTx := r.1 }, r.2.filterMap fun | .send x => some x | _ => none)
  | _ => (e, [])

/-- The MME receives the response: the first copy completes the path switch, and the MME releases
the same bearers. -/
def Epc.mmeReceive (e : Epc) (released : List Nat) (d : List UInt8) : Epc × Bool :=
  match d with
  | [_, seq] =>
    let r := e.mmeTx.receive 35 seq.toNat d
    if r.2.contains (.deliver seq.toNat) then
      ({ e with mmeTx := r.1,
                mme := (Lifecycle.deleteBearer e.mme (.dedicated released)).1 }, true)
    else ({ e with mmeTx := r.1 }, false)
  | _ => (e, false)

/-- T3-RESPONSE expires at the MME: the request is sent again, or the MME gives up (`true`). -/
def Epc.expire (e : Epc) : Option (Epc × List (List UInt8) × Bool) :=
  e.mmeTx.pending.head?.map fun p =>
    let r := e.mmeTx.expire p.seq p.msgType
    ({ e with mmeTx := r.1 },
      r.2.filterMap (fun | .send d => some d | _ => none),
      r.2.contains (.failed p.seq))

def Epc.waiting (e : Epc) : Bool := !e.mmeTx.pending.isEmpty

end FiveGLean.E2E.Lte
