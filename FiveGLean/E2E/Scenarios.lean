/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.E2E.Handlers

/-!
# The four end-to-end scenarios and the properties they must satisfy

Each scenario is a start configuration (node states and the first messages). The scenarios are
chained: PDU session establishment starts from the state reached by the initial registration, and
both handovers start from the state reached by the session establishment.

`safe` must hold in every reachable state, and `consistent` in the state reached when no message
is left in flight.
-/

namespace FiveGLean.E2E

open FiveGLean.Core FiveGLean.TS23501
open FiveGLean.TS24501 FiveGLean.TS24501.MM FiveGLean.TS24501.SM

/-- A configuration: node states and messages in flight. -/
abbrev Config := Nodes × List Msg

/-! ## Start configurations -/

/-- The upper layers request the initial registration: the UE sends REGISTRATION REQUEST. -/
def registrationStart : Config :=
  let r := ueMm ue0 (.inr (.register .initial))
  ({ ue := { r.1 with cm := ueCmStep r.1.cm .nasTransmit } }, r.2.map fun n => to .ue .sran (.rrc n))

/-- The schedule that always delivers the first message in flight, for at most `fuel` messages. -/
def drain : Nat → Config → Nodes
  | 0, s => s.1
  | n + 1, s =>
    match s.2 with
    | [] => s.1
    | m :: rest =>
      match recv s.1 m with
      | none => s.1
      | some r => drain n (r.1, rest ++ r.2)

/-- The state after the initial registration. -/
def registered : Nodes := drain 40 registrationStart

/-- The upper layers of the registered UE request a PDU session. -/
def sessionStart : Config :=
  let r := ueSm registered.ue (.start {} ⟨.new, false, .threeGpp⟩ {})
  ({ registered with ue := r.1 },
    r.2.filterMap fun
      | .send q => some (to .ue .sran (.rrc (.establishmentRequest q)))
      | _ => none)

/-- The state after the PDU session establishment. -/
def established : Nodes := drain 40 sessionStart

/-- The source NG-RAN node decides on a handover over Xn. -/
def xnHandoverStart : Config :=
  match Xnap.sourceStepOk established.sran.xnSource (.request Xnap.targetCell .immediate) with
  | some (x, _) =>
    ({ established with sran := { established.sran with handover := true, xnSource := x } },
      [to .sran .tran (.xnHandoverRequest (Xnap.request Ngap.psId) upfTeid)])
  | none => (established, [])

/-- The source NG-RAN node decides on a handover over N2. -/
def n2HandoverStart : Config :=
  match Ngap.gnbStepOk (TS38413.Mobility.onEnv Ngap.mobCfg established.sran.mob
      (.startHandover Ngap.hoStart)) with
  | some (g, some m, _) =>
    ({ established with sran := { established.sran with mob := g } },
      [to .sran .amf (.ngap m none)])
  | _ => (established, [])

/-! ## Properties -/

/-- Downlink data is never sent to an NG-RAN node that cannot serve the UE: the node the UPF sends
to holds the UE context and expects the tunnel identifier the UPF uses. -/
def downlinkHasContext (s : Nodes) : Bool :=
  match s.upf.dl with
  | none => true
  | some (n, t) => (s.ran n).context && (s.ran n).dl == some t

/-- A PDU session that is active in the UE exists in the SMF and the UPF. -/
def sessionKnownToCore (s : Nodes) : Bool :=
  s.ue.sm.state != .pduSessionActive || (s.smf.session.isSome && s.upf.session)

/-- A UE in RM-REGISTERED is registered in the AMF, or the AMF waits for its REGISTRATION
COMPLETE. -/
def registrationAgrees (s : Nodes) : Bool :=
  s.ue.rm != .registered ||
    (s.amf.rm.state == .registered &&
      (s.amf.reg.st == .registered || s.amf.reg.st == .commonProcedureInitiated))

/-- The AMF is in CM-CONNECTED only if the UE is. The converse does not hold in every state: the UE
enters CM-CONNECTED when it sends its initial NAS message, before the AMF receives it. -/
def connectionAgrees (s : Nodes) : Bool :=
  s.amf.cm != .connected || s.ue.cm == .connected

/-- While the PDU session is active in the UE, the NG-RAN node of its cell has a downlink tunnel for
it: the UE only receives the accept together with the radio resources. -/
def userPlaneAtUe (s : Nodes) : Bool :=
  s.ue.sm.state != .pduSessionActive || (s.ran s.ue.cell).dl == some (ranTeid s.ue.cell)

/-- The invariant of every reachable state. -/
def safe (s : Nodes) : Bool :=
  downlinkHasContext s && sessionKnownToCore s && registrationAgrees s && connectionAgrees s &&
  userPlaneAtUe s

/-- An end marker is in flight to the source NG-RAN node, which has already released the UE. -/
def lateEndMarker (s : Config) : Bool :=
  !s.1.sran.context && s.2.any fun m => m.dst == .sran &&
    match m.body with | .endMarker => true | _ => false

/-- The UE and the AMF agree on registration and connection, and no supervision timer or procedure
is left open. -/
def mobilityConsistent (s : Nodes) (cell : Node) : Bool :=
  s.ue.rm == .registered && s.amf.rm.state == .registered &&
  (match s.ue.mm.tg.state with | .registered _ => true | _ => false) &&
  s.amf.reg.st == .registered && s.amf.reg.phase == .idle &&
  s.ue.cm == .connected && s.amf.cm == .connected &&
  s.ue.reg.ongoing == none && s.ue.t3510 == false && s.amf.t3550 == false &&
  s.amf.wait == .idle &&
  s.ue.cell == cell && s.amf.ran == cell && (s.ran cell).context

/-- The UE, the NG-RAN node, the SMF and the UPF agree on the PDU session and its tunnels. -/
def sessionConsistent (s : Nodes) (cell : Node) : Bool :=
  s.ue.sm.state == .pduSessionActive && s.ue.sm.txn == none && s.ue.t3580 == false &&
  s.smf.session.isSome && s.smf.pending == none && s.smf.target == none && s.upf.session &&
  s.upf.dl == some (cell, ranTeid cell) && s.smf.dl == s.upf.dl &&
  (s.ran cell).dl == some (ranTeid cell) && !(s.ran cell).handover

end FiveGLean.E2E
