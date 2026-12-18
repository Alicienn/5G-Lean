/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.SvcReject

/-!
# TS 24.501 clause 5.6.1.8: abnormal cases on the network side of the service request procedure

The AMF side of the procedure as a pure step function over `State` and `Event`: one function
for each abnormal case a) to i) of the clause. The common procedures and the AMF actions are
those of `SvcRequest` (`CommonProc`, `AmfAction`).

* a) lower layer failure: the AMF enters or stays in 5GMM-IDLE (`onLowerLayerFailure`);
* b) protocol error: SERVICE REJECT with #96, #99, #100 or #111 (`onProtocolError`);
* c) a second request before completion: the previous procedure is aborted when an IE differs,
  otherwise the message is ignored (`onRequest`);
* d), e) a REGISTRATION REQUEST before completion (`onRegistrationRequest`,
  `onCommonProcedureSucceeded`);
* f) a CONTROL PLANE SERVICE REQUEST "mobile originating request" after paging is a paging
  response (`onRequest`);
* g), g1), g2), g3) the data of a CONTROL PLANE SERVICE REQUEST that cannot be forwarded
  (`onPayloadIssue`);
* h) a UE that does not support CAG is not rejected with #76 (`onCagReject`);
* i) CIoT user data for an inactive PDU session (`onInactiveCiotData`).
-/

namespace FiveGLean.TS24501.MM.Svc.Amf

open FiveGLean.Core FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Svc
open FiveGLean.TS24501.MM.Svc.Request (CommonProc AmfAction)
open FiveGLean.TS24501.IE.Mm1 (ControlPlaneServiceType)

/-- The 5GMM mode of the AMF for the UE. -/
inductive Mode where
  | idle
  | connected
  deriving DecidableEq, Repr

/-- The 5GS registration types of clause 5.6.1.8 d) and e). -/
inductive RegType where
  | initial
  | emergency
  | mobilityUpdating
  | periodicUpdating
  deriving DecidableEq, Repr

/-- The 5GMM cause values of a protocol error. -/
inductive ProtocolCause where
  | invalidMandatoryInformation
  | informationElementNonExistent
  | conditionalIeError
  | protocolErrorUnspecified
  deriving DecidableEq, Repr

def ProtocolCause.value : ProtocolCause → Nat
  | .invalidMandatoryInformation => 96
  | .informationElementNonExistent => 99
  | .conditionalIeError => 100
  | .protocolErrorUnspecified => 111

/-- The AMF's state for the UE: the mode, the service request procedure that is not completed (its
message), whether a paging procedure was initiated and the REGISTRATION REQUEST waiting for a
common procedure. -/
structure State where
  mode : Mode := .connected
  ongoing : Option Content := none
  pagingOngoing : Bool := false
  pendingReg : Option RegType := none
  /-- The AMF's choice after a successful common procedure: abort the service request procedure and
  progress the REGISTRATION REQUEST ("may"); `false`: the AMF does not. -/
  abortOnRegistration : Bool := true
  deriving DecidableEq, Repr

/-- Why the data of a CONTROL PLANE SERVICE REQUEST cannot be forwarded (cases g to g3). -/
inductive PayloadIssue where
  /-- g: CIoT user data and no PDU session routing context for the PDU session ID and the UE. -/
  | noRoutingContext
  /-- g: the AMF unsuccessfully attempted to forward the CIoT user data container. -/
  | forwardFailed
  /-- g1: SMS and no SMSF address. -/
  | noSmsf
  /-- g1: SMS that cannot be forwarded to the SMSF. -/
  | smsCannotForward
  /-- g1, g2: the UE registered via a satellite NG-RAN cell that is not allowed to operate at the
  present UE location. -/
  | satelliteNotAllowed (sms : Bool)
  /-- g2: location services message that cannot be forwarded to the LMF. -/
  | lmfCannotForward
  /-- g2: PRU related content and no valid PRU subscription information. -/
  | pruNoSubscription
  /-- g3: SMS or location services message with T3447 running, a UE that supports service gap
  control, not configured for high priority access, and the NAS signalling connection not
  triggered by paging. -/
  | serviceGap (t3447Running supportsServiceGap highPriority triggeredByPaging : Bool)
  deriving DecidableEq, Repr

/-- The input events. -/
inductive Event where
  | lowerLayerFailure
  | protocolError (c : ProtocolCause)
  /-- A SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST. -/
  | request (c : Content)
  /-- A REGISTRATION REQUEST while the procedure is not completed; the AMF may initiate a common
  procedure (its choice). -/
  | registrationRequest (t : RegType) (common : Option CommonProc)
  /-- A common procedure completed successfully. -/
  | commonProcedureSucceeded
  /-- A CONTROL PLANE SERVICE REQUEST with data that cannot be forwarded; `choice` is the AMF's
  option to send the data back (g) or to discard the payload container (g1 to g3). -/
  | payloadIssue (i : PayloadIssue) (choice : Bool)
  /-- The AMF rejects a request because of CAG restrictions; `alt` is the cause it uses for a UE that
  does not support CAG. -/
  | cagRejection (ueSupportsCag : Bool) (alt : Nat)
  /-- CIoT user data for a PDU session that is inactive in the network; `active`: the PDU
  sessions that are active in the AMF. -/
  | inactiveCiotData (psi : Nat) (active : List Nat)
  /-- The AMF initiates a paging procedure. -/
  | pagingInitiated
  deriving DecidableEq, Repr

/-- The outputs. -/
inductive Out where
  | sendReject (cause : Nat)
  | abortPrevious
  /-- Progress the (new) service request procedure. -/
  | progress
  /-- Do not treat the message any further. -/
  | ignore
  | action (a : AmfAction)
  | abortProcedure
  | delete5gmmContext
  | indicateSmfContextDeleted
  | progressRegistration (t : RegType)
  | treatAsPagingResponse
  /-- Send the CIoT user data container or the control plane user data back to the UE (clause
  5.4.5.3.1 case l1 or l2). -/
  | sendBackData
  | discardPayload
  | discardCiotData
  /-- A SERVICE ACCEPT with the PDU session status IE listing these active PDU sessions. -/
  | sendAcceptWithPduStatus (active : List Nat)
  deriving DecidableEq, Repr

abbrev Res := State × List Out

/-- Abnormal case a: a lower layer failure before a SERVICE REJECT has been sent or the procedure has
been completed: the AMF enters or stays in 5GMM-IDLE. -/
def onLowerLayerFailure (s : State) : Res :=
  match s.ongoing with
  | some _ => ({ s with mode := .idle, ongoing := none, pendingReg := none }, [])
  | none => (s, [])

/-- Abnormal case b: a request with a protocol error is rejected with the cause; the AMF stays in
the current mode. -/
@[req "REQ-24501-5.6.1.8-001"]
def onProtocolError (s : State) (c : ProtocolCause) : Res := (s, [.sendReject c.value])

/-- Abnormal case c: a second request before completion. A request that differs from the first in an
IE aborts the previous procedure and the new one is progressed; an identical one is not treated any
further. Abnormal case f: a CONTROL PLANE SERVICE REQUEST "mobile originating request" after the AMF
initiated a paging procedure is a paging response, handled as clauses 5.6.1.4 and 5.6.1.5 say. -/
@[req "REQ-24501-5.6.1.8-002" "REQ-24501-5.6.1.8-003" "REQ-24501-5.6.1.8-008"]
def onRequest (s : State) (c : Content) : Res :=
  if s.pagingOngoing && c.cp && c.cpServiceType == some ControlPlaneServiceType.mobileOriginating then
    ({ s with ongoing := some c, pagingOngoing := false }, [.treatAsPagingResponse])
  else
    match s.ongoing with
    | none => ({ s with ongoing := some c }, [.progress])
    | some p =>
      if p != c then ({ s with ongoing := some c }, [.abortPrevious, .progress])
      else (s, [.ignore])

/-- Abnormal cases d and e: a REGISTRATION REQUEST while the service request procedure is not
completed: the AMF may initiate a common procedure, e.g. the primary authentication and key
agreement procedure. -/
@[req "REQ-24501-5.6.1.8-004" "REQ-24501-5.6.1.8-006"]
def onRegistrationRequest (s : State) (t : RegType) (common : Option CommonProc) : Res :=
  match s.ongoing with
  | some _ => ({ s with pendingReg := some t }, (common.map fun p => Out.action (.initiate p)).toList)
  | none => (s, [])

/-- After a successful common procedure the AMF may abort the service request procedure and
progress the new REGISTRATION REQUEST (its choice `abortOnRegistration`); for an initial or
emergency registration it also deletes the 5GMM context and indicates that to the SMF. -/
@[req "REQ-24501-5.6.1.8-005" "REQ-24501-5.6.1.8-007"]
def onCommonProcedureSucceeded (s : State) : Res :=
  match s.ongoing, s.pendingReg with
  | some _, some t =>
    if !s.abortOnRegistration then (s, []) else
    ({ s with ongoing := none, pendingReg := none },
      .abortProcedure ::
        ((if t == .initial || t == .emergency then [Out.delete5gmmContext, .indicateSmfContextDeleted] else [])
          ++ [Out.progressRegistration t]))
  | _, _ => (s, [])

/-- Abnormal cases g, g1, g2 and g3: the data of a CONTROL PLANE SERVICE REQUEST that cannot be
forwarded: the AMF may send CIoT user data back (g), or discard the Payload container IE (g1 to
g3, the last only when its three conditions hold). -/
@[req "REQ-24501-5.6.1.8-009" "REQ-24501-5.6.1.8-010" "REQ-24501-5.6.1.8-011"
  "REQ-24501-5.6.1.8-012"]
def onPayloadIssue (s : State) (i : PayloadIssue) (choice : Bool) : Res :=
  match i with
  | .noRoutingContext | .forwardFailed => (s, if choice then [.sendBackData] else [])
  | .serviceGap t3447 gap hpa paging =>
    (s, if choice && t3447 && gap && !hpa && !paging then [.discardPayload] else [])
  | _ => (s, if choice then [.discardPayload] else [])

/-- Abnormal case h: based on operator policy a service request from a UE that does not support
CAG and is rejected due to CAG restrictions gets a 5GMM cause other than #76. -/
@[req "REQ-24501-5.6.1.8-013"]
def onCagReject (s : State) (ueSupportsCag : Bool) (alt : Nat) : Res :=
  (s, [.sendReject (if ueSupportsCag then 76 else Reject.nonCagCause alt)])

/-- Abnormal case i: CIoT user data for a PDU session that is inactive in the network is discarded
and the SERVICE ACCEPT indicates in the PDU session status IE that the PDU session is inactive. -/
@[req "REQ-24501-5.6.1.8-014" "REQ-24501-5.6.1.8-015"]
def onInactiveCiotData (s : State) (psi : Nat) (active : List Nat) : Res :=
  (s, [.discardCiotData, .sendAcceptWithPduStatus (active.filter (· != psi))])

/-- The AMF step. -/
def step (s : State) : Event → Res
  | .lowerLayerFailure => onLowerLayerFailure s
  | .protocolError c => onProtocolError s c
  | .request c => onRequest s c
  | .registrationRequest t p => onRegistrationRequest s t p
  | .commonProcedureSucceeded => onCommonProcedureSucceeded s
  | .payloadIssue i c => onPayloadIssue s i c
  | .cagRejection u a => onCagReject s u a
  | .inactiveCiotData p a => onInactiveCiotData s p a
  | .pagingInitiated => ({ s with pagingOngoing := true }, [])

/-- Run a list of events. -/
def run (s : State) : List Event → State × List Out
  | [] => (s, [])
  | e :: es =>
    let r := step s e
    let t := run r.1 es
    (t.1, r.2 ++ t.2)

end FiveGLean.TS24501.MM.Svc.Amf
