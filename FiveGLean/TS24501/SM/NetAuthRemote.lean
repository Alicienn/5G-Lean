/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetAuthStatus

/-!
# TS 24.501 clause 6.6: protocol configuration options and 5G ProSe remote UE report

* clause 6.6.1: the protocol configuration options travel in the Extended protocol
  configuration options IE;
* clause 6.6.2: a UE acting as a 5G ProSe layer-3 UE-to-network relay reports connected and
  disconnected remote UEs. UE side: `ueStartReport` (6.6.2.1, 6.6.2.2), `ueRxResponse`
  (6.6.2.3), `ueRepExpiry`, `ueRepRelCommand`, `ueRepN1Release` (6.6.2.4); SMF side:
  `smfRxReport` (6.6.2.3, 6.6.2.5).
-/

namespace FiveGLean.TS24501.SM.NetAuth

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-- The name of the IE that carries the protocol configuration options. -/
def pcoIeName : String := "Extended protocol configuration options"

/-- The protocol configuration options are exchanged only via the Extended protocol
configuration options IE. -/
@[req "REQ-24501-6.6.1-001"]
def pcoCarrierOk (ieName : String) : Bool := ieName == pcoIeName

/-- The retransmissions of the REMOTE UE REPORT on T3586 expiry: two, the third expiry aborts. -/
def maxReportRetx : Nat := 2

/-! ## Building the report (clause 6.6.2.2) -/

/-- The security of the 5G ProSe communication via the relay (TS 33.503). -/
inductive SecMode where
  | userPlane
  | controlPlane
  deriving DecidableEq, Repr

/-- What the relay UE knows about one remote UE. -/
structure RemoteUeInfo where
  sec : SecMode
  /-- The RSC is specific for emergency services. -/
  emergencyRsc : Bool := false
  /-- The remote UE is identified by a PEI. -/
  byPei : Bool := false
  /-- The UP-PRUK ID is in 64-bit string format. -/
  up64 : Bool := false
  id : Payload := []
  hplmn : Option Nat := none
  /-- An IPv4 address was allocated to the remote UE. -/
  ipv4Allocated : Bool := false
  /-- UDP usage is enabled, with the port range assigned in the NAT function. -/
  udp : Option (Nat × Nat) := none
  tcp : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- The Remote UE ID: the UP-PRUK ID (user plane security), the CP-PRUK ID (control plane
security), or the PEI if the RSC is specific for emergency services and the remote UE is
identified by a PEI (AMB 24501-SM-NetAuth-4: the PEI case is tried first). -/
@[req "REQ-24501-6.6.2.2-003" "REQ-24501-6.6.2.2-004" "REQ-24501-6.6.2.2-005"
  "REQ-24501-6.6.2.2-006"]
def idKind (i : RemoteUeInfo) : RemoteIdKind :=
  if i.emergencyRsc && i.byPei then .pei
  else match i.sec with
    | .userPlane => .upPruk
    | .controlPlane => .cpPruk

/-- The Remote UE context IE: the HPLMN ID is included for a UP-PRUK ID in 64-bit string
format; the UDP and TCP port ranges are included when an IPv4 address was allocated and the
protocol usage is enabled. -/
@[req "REQ-24501-6.6.2.2-007" "REQ-24501-6.6.2.2-008" "REQ-24501-6.6.2.2-009"]
def remoteCtx (i : RemoteUeInfo) : RemoteUeCtx :=
  { kind := idKind i, id := i.id
    hplmn := if idKind i == .upPruk && i.up64 then i.hplmn else none
    udpRange := if i.ipv4Allocated then i.udp else none
    tcpRange := if i.ipv4Allocated then i.tcp else none }

/-- The REMOTE UE REPORT message: the newly connected remote UEs in the Remote UE context
connected IE, the disconnected ones in the Remote UE context disconnected IE, and the PDU
session ID of the PDU session associated with them. -/
@[req "REQ-24501-6.6.2.2-001" "REQ-24501-6.6.2.2-002" "REQ-24501-6.6.2.2-010"]
def buildReport (psi : Nat) (connected disconnected : List RemoteUeInfo) : Report :=
  { psi := psi, connected := connected.map remoteCtx, disconnected := disconnected.map remoteCtx }

/-! ## UE side -/

/-- A congestion back-off timer (T3396, T3584 or T3585) for the PDU session is running. -/
def reportBlocked (c : Ctx) (t : Table) : Bool :=
  t.any fun e => (e.kind == .t3396 || e.kind == .t3584 || e.kind == .t3585) && e.hits c e.kind

/-- Initiation of the remote UE report procedure: not while T3396, T3584 or T3585 is running
(clause 6.6.2.1); the PDU session must be active and no report in progress. The UE allocates a
PTI currently not used, transports the REMOTE UE REPORT and starts T3586. -/
@[req "REQ-24501-6.6.2.2-001" "REQ-24501-6.6.2.2-011" "REQ-24501-6.6.2.2-012"]
def ueStartReport (cfg : UeConfig) (st : UeSt) (connected disconnected : List RemoteUeInfo)
    (overN1 : Bool) : UeStep :=
  if st.sess != .pduSessionActive || st.rep.isSome || reportBlocked st.ctx st.table ||
      (connected.isEmpty && disconnected.isEmpty) then (st, [], [.refused])
  else
    match allocPti st.used with
    | none => (st, [], [.refused])
    | some pti =>
      let r := buildReport st.psi connected disconnected
      ({ st with rep := some { pti := pti, report := r, overN1 := overN1 }
                 used := pti :: st.used },
       [.start .t3586 (cfg.timers .t3586)], [.sendReport r pti false])

/-- Receipt of the REMOTE UE REPORT RESPONSE: the UE stops T3586 and enters the state
PROCEDURE TRANSACTION INACTIVE. -/
@[req "REQ-24501-6.6.2.3-004"]
def ueRxResponse (st : UeSt) (pti : Nat) (eap : Option Payload) : UeStep :=
  match st.rep with
  | some r =>
    if r.pti == pti then
      ({ st with rep := none, used := st.used.erase pti }, [.stop .t3586], [.reportDone eap])
    else (st, [], [.ignoreMsg])
  | none => (st, [], [.ignoreMsg])

/-- Expiry of T3586: the first two expiries resend the report and restart the timer; the third
aborts the procedure and releases its resources. -/
@[req "REQ-24501-6.6.2.4-001" "REQ-24501-6.6.2.4-002"]
def ueRepExpiry (cfg : UeConfig) (st : UeSt) : UeStep :=
  match st.rep with
  | none => (st, [], [])
  | some r =>
    if r.retx < maxReportRetx then
      ({ st with rep := some { r with retx := r.retx + 1, lastByExpiry := true } },
       [.start .t3586 (cfg.timers .t3586)], [.sendReport r.report r.pti true])
    else
      ({ st with rep := none, used := st.used.erase r.pti }, [], [.reportAborted])

/-- A PDU SESSION RELEASE COMMAND for the PDU session of the report aborts the report and the
network-requested release proceeds. -/
@[req "REQ-24501-6.6.2.4-003"]
def ueRepRelCommand (st : UeSt) (psi : Nat) : UeStep :=
  match st.rep with
  | some r =>
    if psi == r.report.psi then
      ({ st with rep := none, used := st.used.erase r.pti }, [.stop .t3586],
       [.reportAborted, .proceedNetRelease])
    else (st, [], [])
  | none => (st, [], [])

/-- Collision with the release of the N1 NAS signalling connection: the UE may immediately
retransmit and stop, reset and restart T3586, if the report was initiated over an existing N1
NAS signalling connection and the previous transmission was not due to T3586 expiry. -/
@[req "REQ-24501-6.6.2.4-004" "REQ-24501-6.6.2.4-005" "REQ-24501-6.6.2.4-006"]
def ueRepN1Release (cfg : UeConfig) (st : UeSt) : UeStep :=
  match st.rep with
  | some r =>
    if cfg.retxOnN1Release && r.overN1 && !r.lastByExpiry then
      (st, [.stop .t3586, .start .t3586 (cfg.timers .t3586)], [.sendReport r.report r.pti true])
    else (st, [], [])
  | none => (st, [], [])

/-! ## SMF side -/

/-- Receipt of a REMOTE UE REPORT at the SMF. During a network-requested release of the PDU
session: abort the report and proceed with the release. For a PDU session in state PDU SESSION
INACTIVE: 5GSM STATUS #43. Otherwise the REMOTE UE REPORT RESPONSE with the PTI of the report
and the EAP-success or EAP-failure message received from the DN, if any. -/
@[req "REQ-24501-6.6.2.3-001" "REQ-24501-6.6.2.3-002" "REQ-24501-6.6.2.3-003"
  "REQ-24501-6.6.2.5-001" "REQ-24501-6.6.2.5-002"]
def smfRxReport (st : SmfSt) (pti : Nat) (eapFromDn : Option Payload) : SmfStep :=
  if st.sess == .pduSessionInactive then
    (st, [], [.sendStatus st.psi noPti ModRel.Cause.invalidPsi])
  else if st.sess == .pduSessionInactivePending then (st, [], [.abortReport, .proceedRelease])
  else
    (st, [], [.reportResponse st.psi (Gen.ptiToSend .response 0 (.receivedRequest pti)) eapFromDn])

end FiveGLean.TS24501.SM.NetAuth
