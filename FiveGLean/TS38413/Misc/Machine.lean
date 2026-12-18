/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Misc.Warning
import FiveGLean.TS38413.Misc.Nrppa
import FiveGLean.TS38413.Misc.Trace
import FiveGLean.TS38413.Misc.Location
import FiveGLean.TS38413.Misc.Ue
import FiveGLean.TS38413.Misc.Mbs
import FiveGLean.TS38413.Misc.Aiot

/-!
# The machines of the miscellaneous NGAP procedures (TS 38.413 8.9 to 8.20)

`gnb cfg` and `amf cfg` are the Mealy machines of the NG-RAN node and of the AMF
(the "A-IoT CN node" of clause 8.20 is on the AMF side). Both are the same
function of the side:

* a message received from the peer is checked against the direction of its
  procedure, against the UE-associated connection table (clauses 8.11.1.1,
  8.14.2.2, 10.6) and against its mandatory IEs (clause 10 has already been
  applied by the receiver: IEs that were not comprehended are dropped before the
  message reaches the machine, see `NgMsg.keep`), then handled by the procedure;
* a trigger from the environment either asks for an initiating message to be sent
  (`Env.initiate`), gives the decision of a received class 1 request
  (`Env.decide`), or reports a lower layer event.

The inputs of a machine are `NgMsg ⊕ Env`, its outputs `NgMsg ⊕ Eff`, so that two
machines are connected with `Machine.connect`.
-/

namespace FiveGLean.TS38413.Misc

open FiveGLean.ASN1 FiveGLean.Core FiveGLean.Spec

/-- Reception of an initiating message (request or indication) addressed to this
side. -/
def requestRx (cfg : Cfg) (side : Side) (st : NodeState) (m : NgMsg) : R :=
  match m.ep with
  | .writeReplaceWarning | .pwsCancel | .pwsRestartIndication | .pwsFailureIndication =>
    warnRx cfg side st m
  | .downlinkUEAssociatedNRPPaTransport | .uplinkUEAssociatedNRPPaTransport
  | .downlinkNonUEAssociatedNRPPaTransport | .uplinkNonUEAssociatedNRPPaTransport =>
    nrppaRx side st m
  | .traceStart | .traceFailureIndication | .deactivateTrace | .cellTrafficTrace =>
    traceRx cfg side st m
  | .locationReportingControl | .locationReportingFailureIndication | .locationReport =>
    locRx cfg side st m
  | .uetnlaBindingRelease | .ueRadioCapabilityInfoIndication | .ueRadioCapabilityCheck
  | .ueRadioCapabilityIDMapping | .secondaryRATDataUsageReport
  | .uplinkRIMInformationTransfer | .downlinkRIMInformationTransfer => ueRx cfg side st m
  | .broadcastSessionSetup | .broadcastSessionModification | .broadcastSessionRelease
  | .broadcastSessionReleaseRequired | .broadcastSessionTransport | .distributionSetup
  | .distributionRelease | .multicastSessionActivation | .multicastSessionDeactivation
  | .multicastSessionUpdate => mbsRx cfg side st m
  | .timingSynchronisationStatus | .timingSynchronisationStatusReport | .inventoryRequest
  | .inventoryReport | .commandRequest | .aiotSessionRelease | .aiotSessionReleaseRequest =>
    aiotRx cfg side st m
  | _ => (st, effs [.unexpected m])

/-- Reception of a response or failure message for a request of this side: it is
matched with the pending request by procedure, UE NGAP IDs and copied IEs; an
unmatched message is unexpected. -/
def responseRx (cfg : Cfg) (side : Side) (st : NodeState) (m : NgMsg) : R :=
  match st.awaiting.find? (·.1 == pendOf m) with
  | none => (st, effs [.unexpected m])
  | some e =>
    let req := e.2
    let st1 := { st with awaiting := dropPend (pendOf m) st.awaiting }
    let r2 := mbsResp cfg side st1 req m
    let r3 := aiotResp r2.1 req m
    (r3.1, effs ([.outcome req m] ++ warnResp cfg req m) ++ r2.2 ++ r3.2)

/-- Reception of any message of the group. -/
def receive (cfg : Cfg) (side : Side) (st : NodeState) (m : NgMsg) : R :=
  match initiatorOf m.ep with
  | none => (st, effs [.unexpected m])
  | some ini =>
    let isRequest := m.kind == .initiating
    if (isRequest && ini == side) || (!isRequest && ini != side) ||
        (m.kind == .unsuccessful && !m.ep.hasFailure) || (!isRequest && m.ep.cls == .class2) then
      (st, effs [.unexpected m])
    else
      match gate cfg side st m with
      | .drop st' es => (st', effs es)
      | .ok st' =>
        if !(missingMandatory m).isEmpty then (st', effs [.ignored m .logicalError])
        else if isRequest then requestRx cfg side st' m else responseRx cfg side st' m

/-- State changes and effects of the decision of the NG-RAN node (or AMF) on a
received request. -/
def commit (cfg : Cfg) (st : NodeState) (req : NgMsg) (accepted : Bool) : R :=
  let r1 := mbsCommit st req accepted
  let r2 := tssCommit r1.1 req accepted
  let r3 := aiotCommit cfg r2.1 req accepted
  (r3.1, r1.2 ++ r2.2 ++ r3.2)

/-- The part of a decision after the response was built: the recorded request is
consumed, the state change of the decision is applied, and the response is sent. -/
def decided (cfg : Cfg) (st : NodeState) (p : Pend) (req resp : NgMsg) (d : Decision) : R :=
  let st1 := { st with serving := dropPend p st.serving }
  let acc := match d with | .accept _ => true | .reject _ _ => false
  let r := commit cfg st1 req acc
  (r.1, [.inl resp] ++ r.2)

/-- The decision of the responder on a received request: the response is built
from the request (copied IEs), the cause and the extra IEs. -/
def decideEnv (cfg : Cfg) (st : NodeState) (p : Pend) (d : Decision) : R :=
  match st.serving.find? (·.1 == p) with
  | none => (st, effs [.refused .noRequest])
  | some e =>
    match mbsDecideCheck cfg e.2 d with
    | some why => (st, effs [.refused why])
    | none =>
      match buildResp e.2 d with
      | .error why => (st, effs [.refused why])
      | .ok resp => decided cfg st p e.2 resp d

/-- Sender-side rules of the procedures. -/
def sendChecks (cfg : Cfg) (side : Side) (st : NodeState) (m : NgMsg) : Option Refusal :=
  match mbsSendCheck cfg st m with
  | some w => some w
  | none =>
    match aiotSendCheck cfg st m with
    | some w => some w
    | none =>
      match m.ep, side with
      | .traceStart, .amf =>
        match traceAct? cfg.decodeOpen m with
        | some ta => if ta.mdt.all (mdtWellFormed cfg) then none else some .senderRule
        | none => some .senderRule
      | _, _ => none

/-- The procedures that apply only to a gNB (A-IoT, clause 8.20). -/
def gnbOnly : EP → Bool
  | .inventoryRequest | .inventoryReport | .commandRequest | .aiotSessionRelease
  | .aiotSessionReleaseRequest => true
  | _ => false

/-- The state after the initiating message `m` was sent. -/
def initiated (cfg : Cfg) (side : Side) (st1 : NodeState) (m : NgMsg) : R :=
  let st2 := aiotSent cfg side st1 m
  let st3 := if m.ep.cls == .class1
    then { st2 with awaiting := st2.awaiting ++ [(pendOf m, m)] } else st2
  (st3, [.inl m])

/-- The upper layer asks for the initiating message `m0` to be sent. The message
is normalised (criticalities and order of the definition). -/
def initiateEnv (cfg : Cfg) (side : Side) (st : NodeState) (m0 : NgMsg) : R :=
  let m := mkMsg m0.ep m0.kind (pairsOf m0) m0.amfUeId m0.ranUeId
  if initiatorOf m.ep != some side || m.kind != .initiating then
    (st, effs [.refused .notInitiable])
  else if !(missingMandatory m).isEmpty then (st, effs [.refused (.missingIEs (missingMandatory m))])
  else if !(unknownIEs m).isEmpty || (gnbOnly m.ep && !cfg.isGnb) then
    (st, effs [.refused .notInitiable])
  else
    match sendChecks cfg side st m with
    | some why => (st, effs [.refused why])
    | none =>
      match sendGate side st m with
      | .error why => (st, effs [.refused why])
      | .ok st1 => initiated cfg side st1 m

def setMember (l : List Nat) (x : Nat) (b : Bool) : List Nat :=
  if b then (if l.contains x then l else l ++ [x]) else l.filter (· != x)

/-- Triggers of the environment. -/
def envStep (cfg : Cfg) (side : Side) (st : NodeState) : Env → R
  | .initiate m => initiateEnv cfg side st m
  | .decide p d => decideEnv cfg st p d
  | .newConn loc rem =>
    ({ st with conns := if st.conns.any (fun c => c.loc == some loc) then st.conns
                        else st.conns ++ [⟨some loc, some rem⟩] }, [])
  | .handover r b => ({ st with handover := setMember st.handover r b }, [])
  | .ueContext r => (ueContextEnv st r, [])
  | .ueCapKnown r b => ({ st with capKnown := setMember st.capKnown r b }, [])
  | .ueCapability r cap => ueCapabilityEnv st r cap
  | .location r uli presence ps => locationEnv st r uli presence ps
  | .locationFailed r c a => locationFailedEnv st r c a
  | .route r known =>
    ({ st with routes := if known then (if st.routes.contains r then st.routes else st.routes ++ [r])
                         else st.routes.filter (· != r) }, [])
  | .ueRoute a r known =>
    ({ st with ueRoutes := if known then (if st.ueRoutes.contains (a, r) then st.ueRoutes
                                           else st.ueRoutes ++ [(a, r)])
                           else st.ueRoutes.filter (· != (a, r)) }, [])
  | .mbsSession s ld => (mbsSessionEnv st s ld, [])
  | .followOnDone id => followOnDoneEnv cfg st id

/-- The machine of one side. -/
def machine (cfg : Cfg) (side : Side) : Machine NodeState (NgMsg ⊕ Env) Out where
  init := {}
  step st
    | .inl m => receive cfg side st m
    | .inr e => envStep cfg side st e

abbrev GnbState := NodeState
abbrev AmfState := NodeState
abbrev GnbEnv := Env
abbrev AmfEnv := Env
abbrev GnbOut := Eff
abbrev AmfOut := Eff

/-- The NG-RAN node. -/
def gnb (cfg : Cfg := {}) : Machine GnbState (NgMsg ⊕ GnbEnv) (NgMsg ⊕ GnbOut) := machine cfg .gnb

/-- The AMF (and the A-IoT CN node). -/
def amf (cfg : Cfg := {}) : Machine AmfState (NgMsg ⊕ AmfEnv) (NgMsg ⊕ AmfOut) := machine cfg .amf

end FiveGLean.TS38413.Misc
