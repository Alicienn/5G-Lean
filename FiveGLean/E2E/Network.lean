/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.E2E.Choreography
import FiveGLean.E2E.NgapMobility
import FiveGLean.E2E.Xnap
import FiveGLean.TS23501.RmCm
import FiveGLean.TS24501.MM.RegAmf
import FiveGLean.TS24501.SM.EstUe
import FiveGLean.TS24501.SM.EstSmf

/-!
# The end-to-end network: nodes, messages and handlers

One UE, a source and a target NG-RAN node, an AMF, an SMF and a UPF exchange NAS, RRC, NGAP, XnAP,
service-based, N4 and end marker messages. Each handler reads only the state of its own node.

The nodes run the executable models of the library where one exists: the 5GMM registration
handlers of TS 24.501 (`Reg.ueHandle`, `Reg.Amf.handle`), the 5GSM establishment handlers
(`Est.handleEvent`, `Est.smfAccept`), the RM and CM state machines of TS 23.501 and, for the PDU
session resource setup, the N2 handover and the path switch, the NGAP machines of TS 38.413
(`E2E.Ngap`), and for the Xn handover the XnAP machines of TS 38.423 (`E2E.Xnap`). The other NGAP
messages, the other XnAP messages, RRC, service-based and N4 messages are represented by their names and the few parameters the
properties need (tunnel identifiers). Security procedures are exchanges without cryptography.
Scope and limits are listed in `docs/E2E.md`.
-/

namespace FiveGLean.E2E

open FiveGLean.Core FiveGLean.TS23501
open FiveGLean.TS24501 FiveGLean.TS24501.MM FiveGLean.TS24501.SM

/-- The nodes. -/
inductive Node where
  | ue | sran | tran | amf | smf | upf
  deriving DecidableEq

/-- NAS messages. -/
inductive Nas where
  | registrationRequest (k : Reg.Kind) (ies : (List UInt8))
  | authenticationRequest
  | authenticationResponse
  | securityModeCommand
  | securityModeComplete
  | registrationAccept (v : Reg.AcceptView) (ies : (List UInt8))
  | registrationComplete
  | establishmentRequest (r : Est.Request)
  | establishmentAccept (pti : Nat) (m : Est.AcceptMsg)
  | establishmentReject (pti cause : Nat)
  | releaseRequest (pti : Nat)
  | deregistrationRequest (switchOff : Bool)
  | deregistrationAccept
  /-- The network-initiated deregistration request and the answer of the UE. -/
  | netDeregistrationRequest
  | netDeregistrationAccept
  | releaseCommand (psi pti cause : Nat)
  | releaseComplete (pti : Nat)
  /-- 5GSM STATUS. -/
  | smStatus (cause pti : Nat)

/-- Why the AMF updates the SM context (`Nsmf_PDUSession_UpdateSMContext`). -/
inductive SmUpdate where
  | resourceSetup (dl : Nat)
  | pathSwitch (dl : Nat)
  | handoverRequired
  | handoverRequestAck (dl : Nat)
  | handoverNotify
  | handoverCancelled
  /-- The NG-RAN node did not set up the session, so the accept did not reach the UE. -/
  | setupFailed
  | ueRelease (pti : Nat)
  | resourcesReleased
  | releaseLocally
  | releaseComplete
  | smStatus (cause : Nat)
  /-- The AMF could not send the release command because of an ongoing handover
  (`TEMPORARY_REJECT_HANDOVER_ONGOING`, TS 29.518). -/
  | temporaryReject (psi pti cause : Nat)

/-- Message contents. A tunnel identifier stands for the tunnel information of N3. -/
inductive Body where
  | rrc (n : Nas)
  | rrcReconfiguration (n : Option Nas)
  | rrcReconfigurationComplete
  | initialUeMessage (n : Nas)
  | downlinkNasTransport (n : Nas)
  | uplinkNasTransport (n : Nas)
  | initialContextSetupRequest (n : Nas)
  | initialContextSetupResponse
  /-- An NGAP message of the TS 38.413 machines; `n` is the content of the NAS PDU it carries. -/
  | ngap (m : TS38413.NgMsg) (n : Option Nas)
  | ueContextReleaseCommand
  | ueContextReleaseComplete
  /-- XnAP HANDOVER REQUEST; `ul` is the uplink tunnel identifier it carries. -/
  | xnHandoverRequest (r : TS38423.Ho.Request) (ul : Nat)
  | xnHandoverRequestAck (a : TS38423.Ho.TgtOutput)
  | xnSnStatusTransfer
  | xnUeContextRelease
  | xnHandoverCancel
  /-- The NG-RAN node asks the AMF to release the UE context. -/
  | ueContextReleaseRequest
  | createSmContext (r : Est.Request)
  | createSmContextResponse
  | n1n2MessageTransfer (pti : Nat) (m : Est.AcceptMsg) (ul : Nat)
  | n1n2MessageTransferResponse
  | updateSmContext (u : SmUpdate)
  | updateSmContextResponse (ul : Nat)
  | n4SessionEstablishmentRequest (ul : Nat)
  | n4SessionEstablishmentResponse
  | n4SessionModificationRequest (to : Node) (dl : Nat)
  | n4SessionModificationResponse
  | endMarker
  /-- The SMF rejects the establishment (the AMF sends it in a DL NAS TRANSPORT). -/
  | n1n2RejectTransfer (pti cause : Nat)
  | n4SessionReleaseRequest
  | n4SessionReleaseResponse
  /-- The SMF sends the release command; `n2` asks to release the NG-RAN resources too. -/
  | n1n2ReleaseTransfer (psi pti cause : Nat) (n2 : Bool)
  | smContextReleased
  /-- The SMF does not accept the handover of the session. -/
  | handoverRefused

/-- A message in flight. -/
structure Msg where
  src : Node
  dst : Node
  body : Body

/-- Messages of the same ordered pair of nodes are delivered in order. -/
def Msg.sameLink (a b : Msg) : Bool := a.src == b.src && a.dst == b.dst

/-- The uplink tunnel identifier of the UPF and the downlink identifiers of the NG-RAN nodes. -/
def upfTeid : Nat := 100

/-- The downlink tunnel identifier allocated by an NG-RAN node. -/
def ranTeid : Node → Nat
  | .tran => 2
  | _ => 1

/-! ## Node states -/

/-- The UE. -/
structure UeNode where
  mm : UeMm
  reg : Reg.RegUe := Reg.RegUe.init
  rm : RmState := .deregistered
  cm : CmState := .idle
  sm : Est.UeSt := {}
  /-- The NG-RAN node whose cell serves the UE. -/
  cell : Node := .sran
  /-- T3510 and T3580 running. -/
  t3510 : Bool := false
  t3580 : Bool := false
  deriving DecidableEq

/-- An NG-RAN node. -/
structure RanNode where
  /-- The node holds a UE context. -/
  context : Bool := false
  /-- The uplink tunnel of the PDU session. -/
  ul : Option Nat := none
  /-- The downlink tunnel of the PDU session. -/
  dl : Option Nat := none
  /-- A handover is being prepared or executed. -/
  handover : Bool := false
  /-- The NGAP PDU session machine of the node. -/
  ngap : TS38413.PduSession.GnbState := { ids := Ngap.ids }
  /-- The NGAP mobility machine of the node. -/
  mob : TS38413.Mobility.GnbState := Ngap.mobGnb
  /-- The XnAP source and target machines of the node. -/
  xnSource : TS38423.Ho.Source := {}
  xnTarget : TS38423.Ho.Target := {}
  /-- The setup response held until the UE has reconfigured. -/
  response : Option TS38413.NgMsg := none
  /-- The answer and machine state to use if the reconfiguration fails. -/
  failure : Option (TS38413.PduSession.GnbState × TS38413.NgMsg) := none
  deriving DecidableEq

/-- What the AMF is waiting for. -/
inductive AmfStep where
  | idle
  | authentication
  | securityMode
  | contextSetup
  | sessionSetup
  | pathSwitch
  | handoverPreparation
  | targetAllocation
  | handoverExecution
  | handoverCompletion
  | sourceRelease
  deriving DecidableEq

/-- The AMF. -/
structure AmfNode where
  reg : Reg.Amf.AmfReg := Reg.Amf.init
  rm : AmfRmState := { state := .deregistered, hasValidLocationOrRouting := false }
  cm : CmState := .idle
  /-- The NG-RAN node of the N2 association of the UE. -/
  ran : Node := .sran
  wait : AmfStep := .idle
  /-- T3550 running. -/
  t3550 : Bool := false
  /-- The SMF holding the SM context of the PDU session. -/
  smContext : Bool := false
  /-- The NGAP PDU session machine of the AMF. -/
  ngap : TS38413.PduSession.AmfState := { ids := Ngap.ids }
  /-- The NGAP mobility machines of the connections with the source and with the target. -/
  mobSource : TS38413.Mobility.AmfState := Ngap.mobSource
  mobTarget : TS38413.Mobility.AmfState := Ngap.mobTarget
  deriving DecidableEq

/-- The SMF. -/
structure SmfNode where
  /-- The PDU session ID and PTI of the session. -/
  session : Option (Nat × Nat) := none
  /-- The downlink tunnel given by the NG-RAN. -/
  dl : Option (Node × Nat) := none
  /-- The request waiting for the N4 session establishment. -/
  pending : Option Est.Request := none
  /-- A handover is in progress, with the downlink tunnel of the target. -/
  target : Option (Node × Nat) := none
  deriving DecidableEq

/-- The UPF. -/
structure UpfNode where
  /-- The N4 session exists. -/
  session : Bool := false
  /-- Where downlink packets are sent. -/
  dl : Option (Node × Nat) := none
  deriving DecidableEq

/-- The global state. -/
structure Nodes where
  ue : UeNode
  sran : RanNode := {}
  tran : RanNode := {}
  amf : AmfNode := {}
  smf : SmfNode := {}
  upf : UpfNode := {}
  deriving DecidableEq

/-- The NG-RAN node called `n`. -/
def Nodes.ran (s : Nodes) (n : Node) : RanNode := if n = .tran then s.tran else s.sran

end FiveGLean.E2E
