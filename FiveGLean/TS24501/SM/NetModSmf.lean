/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetModCommand

/-!
# TS 24.501 clause 6.3.2: the SMF side of the network-requested PDU session modification

The SMF is the initiator: a `TimedMachine` over `SmfTimer`. It covers

* the initiation (clause 6.3.2.2: send the command, start T3591, state PDU SESSION
  MODIFICATION PENDING),
* the receipt of the PDU SESSION MODIFICATION COMPLETE (clause 6.3.2.3: stop T3591, start T3593
  after an SSC mode 3 reactivation request, Port management information container) and of the
  PDU SESSION MODIFICATION COMMAND REJECT (clause 6.3.2.4),
* the abnormal cases of clause 6.3.2.5: T3591 expiry (four retransmissions, abort on the fifth),
  collisions (PDU session release, PDU session modification, PDU session establishment,
  re-establishment of the user-plane resources), the 5G access network that cannot forward the
  message, also due to a handover.

The decisions that the clause leaves to the SMF are parameters of `SmfConfig`.
-/

namespace FiveGLean.TS24501.SM.NetMod

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-- The choices of the SMF. -/
structure SmfConfig where
  /-- T3591 in ticks (table 10.3.2). -/
  t3591 : Nat
  /-- The default value of T3593 in ticks, used unless the PDU session address lifetime is sent. -/
  t3593Default : Nat
  /-- After the abort on the fifth expiry, the SMF initiates the network-requested PDU session
  release procedure (otherwise it continues with the previous configuration). -/
  releaseAfterAbort : Bool := false
  /-- When the SMF continues with the previous configuration it marks the QoS rules, the QoS flow
  descriptions it sent as to be synchronised. -/
  markRules : Bool := true
  markFlows : Bool := true
  /-- The pre-configured number of re-initiations after a handover. -/
  maxHandoverRetries : Nat := 2

/-- The state of the procedure in the SMF. -/
structure SmfSt where
  state : NetState := .pduSessionActive
  /-- The command sent, kept for the retransmissions. -/
  cmd : Option Command := none
  /-- The command was sent for an SSC mode 3 PDU session (with cause #39 when relevant). -/
  ssc3 : Bool := false
  /-- The PDU session address lifetime sent in the command, in ticks. -/
  lifetime : Option Nat := none
  /-- Number of retransmissions done. -/
  retx : Nat := 0
  /-- Authorized QoS rules and flow descriptions marked as to be synchronised with the UE. -/
  rulesToSync : Bool := false
  flowsToSync : Bool := false
  /-- A handover prevented the delivery; the SMF waits to re-initiate. -/
  awaitingHandover : Bool := false
  handoverRetries : Nat := 0
  deriving DecidableEq, Repr

inductive SmfIn where
  /-- The SMF initiates the procedure with this command. -/
  | start (cmd : Command) (ssc3 : Bool)
  /-- The COMPLETE, with the contents of its Port management information container IE, if any. -/
  | complete (portContainer : Option Bytes)
  | commandReject (cause : Nat)
  | releaseRequest (sameSession : Bool)
  | modRequest (sameSession : Bool) (urspReport : Bool)
  | notForwarded (dueToHandover : Bool)
  | handoverEnded
  | upReestablishment
  | establishmentRequest (existing sameSession : Bool)
  deriving DecidableEq, Repr

inductive SmfOut where
  | send (c : Command)
  | resend (c : Command)
  | aborted
  | proceedRelease
  | proceedNetworkRelease
  | proceedModRequest (ursp : Bool)
  | ignoredModRequest
  | proceedEstablishment
  | proceedUpReestablishment
  /-- Handle the contents as specified in TS 23.501 and TS 23.502. -/
  | handlePortContainer (contents : Bytes)
  | markRules
  | markFlows
  | reinitiate
  deriving DecidableEq, Repr

namespace Smf

/-- Leave the state PDU SESSION MODIFICATION PENDING: stop T3591, state PDU SESSION ACTIVE. -/
def abortProc (st : SmfSt) : SmfSt :=
  { st with state := .pduSessionActive, cmd := none, retx := 0 }

/-- The reaction to an input or to the expiry of a timer. -/
@[req "REQ-24501-6.3.2.2-052" "REQ-24501-6.3.2.3-113" "REQ-24501-6.3.2.3-114"
  "REQ-24501-6.3.2.3-115" "REQ-24501-6.3.2.3-116" "REQ-24501-6.3.2.4-040" "REQ-24501-6.3.2.5-001"
  "REQ-24501-6.3.2.5-002" "REQ-24501-6.3.2.5-003" "REQ-24501-6.3.2.5-004" "REQ-24501-6.3.2.5-005"
  "REQ-24501-6.3.2.5-006" "REQ-24501-6.3.2.5-009" "REQ-24501-6.3.2.5-010" "REQ-24501-6.3.2.5-012"
  "REQ-24501-6.3.2.5-013"]
def handle (cfg : SmfConfig) (_ctx : TCtx SmfTimer) (st : SmfSt) :
    TEvent SmfIn SmfTimer → SmfSt × List (TimerCmd SmfTimer) × List SmfOut
  | .input (.start c ssc3) =>
    if st.state == .pduSessionActive then
      ({ st with state := .pduSessionModificationPending, cmd := some c, ssc3 := ssc3,
                 lifetime := c.epco.addressLifetime, retx := 0, rulesToSync := false, flowsToSync := false,
                 awaitingHandover := false },
       [.start .t3591 cfg.t3591], [.send c])
    else (st, [], [])
  | .input (.complete port) =>
    if st.state == .pduSessionModificationPending then
      let t3593 : List (TimerCmd SmfTimer) :=
        if st.ssc3 && (st.cmd.bind (·.cause)) == some Cause.reactivationRequested then
          [.start .t3593 (st.lifetime.getD cfg.t3593Default)] else []
      (abortProc st, .stop .t3591 :: t3593, port.toList.map .handlePortContainer)
    else (st, [], [])
  | .input (.commandReject _) =>
    if st.state == .pduSessionModificationPending then
      (abortProc st, [.stop .t3591], [.aborted])
    else (st, [], [])
  | .input (.releaseRequest same) =>
    if st.state == .pduSessionModificationPending && same then
      (abortProc st, [.stop .t3591], [.aborted, .proceedRelease])
    else (st, [], [])
  | .input (.modRequest same ursp) =>
    if st.state == .pduSessionModificationPending && same then
      (st, [], [.proceedModRequest ursp])
    else (st, [], [])
  | .input (.notForwarded handover) =>
    if st.state == .pduSessionModificationPending then
      ({ abortProc st with awaitingHandover := handover }, [.stop .t3591], [.aborted])
    else (st, [], [])
  | .input .handoverEnded =>
    if st.awaitingHandover && st.state == .pduSessionActive then
      if st.handoverRetries < cfg.maxHandoverRetries then
        ({ st with awaitingHandover := false, handoverRetries := st.handoverRetries + 1 }, [],
         [.reinitiate])
      else ({ st with awaitingHandover := false }, [], [])
    else (st, [], [])
  | .input .upReestablishment =>
    if st.state == .pduSessionModificationPending then
      (abortProc st, [.stop .t3591], [.aborted, .proceedUpReestablishment])
    else (st, [], [])
  | .input (.establishmentRequest existing same) =>
    if st.state == .pduSessionModificationPending && existing && same then
      (abortProc st, [.stop .t3591], [.aborted, .proceedEstablishment])
    else (st, [], [])
  | .expiry .t3591 =>
    if st.state == .pduSessionModificationPending then
      match st.cmd with
      | some c =>
        if st.retx < maxRetransmissions then
          ({ st with retx := st.retx + 1 }, [.start .t3591 cfg.t3591], [.resend c])
        else
          let marks : List SmfOut :=
            if cfg.releaseAfterAbort then [.proceedNetworkRelease]
            else (if cfg.markRules && c.qosRules then [.markRules] else []) ++
                 (if cfg.markFlows && c.qosFlows then [.markFlows] else [])
          ({ abortProc st with
               rulesToSync := !cfg.releaseAfterAbort && cfg.markRules && c.qosRules,
               flowsToSync := !cfg.releaseAfterAbort && cfg.markFlows && c.qosFlows },
           [], .aborted :: marks)
      | none => (abortProc st, [], [.aborted])
    else (st, [], [])
  | .expiry _ => (st, [], [])

/-- The SMF as a timed machine. -/
def machine (cfg : SmfConfig) : TimedMachine SmfSt SmfIn SmfOut SmfTimer where
  init := {}
  handle := handle cfg

end Smf

end FiveGLean.TS24501.SM.NetMod
