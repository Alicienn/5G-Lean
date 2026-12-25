/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegCore
import FiveGLean.TS24501.IE.Mm1E
import FiveGLean.TS24501.IE.Mm2D
import FiveGLean.TS24501.IE.Mm3A

/-!
# TS 24.501 clause 5.6.1: service request procedure (UE core)

The UE in 5GMM-REGISTERED sends a SERVICE REQUEST or a CONTROL PLANE SERVICE
REQUEST for one of the cases a) to q) of clause 5.6.1.1 (`Case`), starts T3517
and enters 5GMM-SERVICE-REQUEST-INITIATED. The procedure ends with a SERVICE
ACCEPT (clause 5.6.1.4), a SERVICE REJECT (clause 5.6.1.5) or one of the
abnormal cases of clause 5.6.1.7. This module is the reusable core:

* the triggers (`Case`, `Req`) with the facts of the situation that the start
  conditions of clause 5.6.1.1 and the abnormal cases of clause 5.6.1.7 depend
  on, the message contents (`Content`);
* the start conditions (`refusal`): clause 5.6.1.1 and the timer and barring
  cases of clause 5.6.1.7 (T3346, T3447, T3448, T3525, access barring);
* the UE procedure state (`SvcUe`), the inputs and outputs, `Hooks`, `Config`;
* the handler `ueHandle` and the machine `ue`: timer T3517 (5 s for case h,
  `Config.timers .t3517` otherwise), the service request attempt counter
  (`UeMm.serviceRequestAttempts`, at most 5, T3525 at 5), all the abnormal
  cases of clause 5.6.1.7 and the emergency services and emergency services
  fallback failures of clauses 5.6.1.6 and 5.6.1.6A.

## How to plug in the other clauses

The parts of the procedure that other clauses define are fields of `Hooks`:
`request` (the message contents, clause 5.6.1.2; `SvcRequest.lean` provides
`Svc.Request.requestHook`), `accept` (SERVICE ACCEPT, clause 5.6.1.4), `reject`
(SERVICE REJECT by cause, clause 5.6.1.5, with `RejectKind` telling the core
whether the cause ends the procedure normally, is discarded or is the
abnormal case i) and `authReject`. The core does everything that is common:
stopping T3517, leaving 5GMM-SERVICE-REQUEST-INITIATED, resetting the
counter, the outputs. The network side of clause 5.6.1.8 does not use `Hooks`.

Theorems: `MM/SvcProofs.lean`. Tests: `MM/SvcTests.lean`.
-/

namespace FiveGLean.TS24501.MM.Svc

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg (Barring BarringReaction barringReaction)
open FiveGLean.TS24501.IE.Mm2 (ServiceType)
open FiveGLean.TS24501.IE.Mm1 (ControlPlaneServiceType)
open FiveGLean.TS24501.IE.Mm3 (PagingRestriction)

/-! ## The cases of clause 5.6.1.1 -/

/-- The cases a) to q) of clause 5.6.1.1 in which the UE invokes the service
request procedure (`la` is case la)). -/
inductive Case where
  /-- Paging request in 5GMM-IDLE mode over 3GPP access. -/
  | a
  /-- Notification with access type non-3GPP in 5GMM-CONNECTED mode over 3GPP access. -/
  | b
  /-- Uplink signalling pending in 5GMM-IDLE mode over 3GPP access. -/
  | c
  /-- Uplink user data pending in 5GMM-IDLE mode over 3GPP access. -/
  | d
  /-- User data pending, no user-plane resources, 5GMM-CONNECTED mode. -/
  | e
  /-- 5GMM-IDLE mode over non-3GPP access, access stratum connection established. -/
  | f
  /-- Notification with access type 3GPP in 5GMM-IDLE mode over 3GPP access. -/
  | g
  /-- Emergency services fallback. -/
  | h
  /-- Fallback indication or RRC connection failure, pending NAS procedure. -/
  | i
  /-- Fallback indication or RRC connection failure, pending uplink user data. -/
  | j
  /-- CP CIoT, 5GMM-CONNECTED mode, pending user data for the user plane. -/
  | k
  /-- V2X communication over PC5. -/
  | l
  /-- A2X communication over PC5. -/
  | la
  /-- MUSIM UE removes the paging restriction. -/
  | m
  /-- 5G ProSe direct discovery or communication, or relay trigger. -/
  | n
  /-- MUSIM UE requests the release of the NAS signalling connection. -/
  | o
  /-- MUSIM UE rejects the paging request. -/
  | p
  /-- RAN timing synchronization status change. -/
  | q
  deriving DecidableEq, Repr

/-- The cases in response to paging or notification from the network (a, b, g
and p, which answers a paging). -/
def Case.isPagingOrNotification : Case → Bool
  | .a | .b | .g | .p => true
  | _ => false

/-- The cases that only the high priority access service type overrides
(clause 5.6.1.2.1). -/
def Case.hpaApplies : Case → Bool
  | .c | .d | .e | .f | .i | .j | .l | .la | .m | .n | .q => true
  | _ => false

/-! ## PDU sessions and request facts -/

/-- A PDU session of the UE over the access of the procedure, with the facts
that decide whether it is indicated in the Uplink data status IE and the PDU
session status IE (clause 5.6.1.2.1). -/
structure Pdu where
  id : Nat
  emergency : Bool := false
  /-- A PDU session for LADN. -/
  ladn : Bool := false
  /-- The UE is outside the LADN service area of this PDU session. -/
  outsideLadnArea : Bool := false
  /-- Accepted by the network as an always-on PDU session. -/
  alwaysOn : Bool := false
  upEstablished : Bool := false
  /-- Uplink user data pending, or associated with active multicast MBS sessions. -/
  pendingData : Bool := false
  /-- User-plane resources were active before the fallback indication or
  "RRC Connection failure" (case j). -/
  activeBeforeFallback : Bool := false
  /-- Associated with the access the message is sent over. -/
  sameAccess : Bool := true
  /-- The S-NSSAI can be used here: not (included in the partially allowed
  NSSAI with the current TA not allowed) and not outside its NS-AoS. -/
  nsAllowed : Bool := true
  /-- The UE is inside the NS-AoS of the S-NSSAI of the PDU session (a UE that
  supports S-NSSAI location validity information; clause 5.6.1.1). -/
  inNsAos : Bool := true
  /-- May be indicated in a non-allowed area or outside an allowed area
  (clause 5.3.5.2). -/
  areaAllowed : Bool := true
  controlPlaneOnly : Bool := false
  /-- Not in 5GSM state PDU SESSION INACTIVE. -/
  active : Bool := true
  /-- A multi-access PDU session. -/
  ma : Bool := false
  /-- For an MA PDU session: user-plane resources established or being
  established on this access. -/
  maUpOnThisAccess : Bool := false
  deriving DecidableEq, Repr

/-- A PDU session over the other access, for the Allowed PDU session status IE. -/
structure AltPdu where
  id : Nat
  /-- The S-NSSAI is in the allowed or partially allowed NSSAI for 3GPP access,
  the current TAI is in the allowed TAs and the UE is inside the NS-AoS, if
  the location validity information is available. -/
  allowedOn3gpp : Bool := true
  /-- 3GPP PS data off UE status "activated" and no exempt service in use. -/
  psDataOffBlocks : Bool := false
  areaAllowed : Bool := true
  controlPlaneOnly : Bool := false
  deriving DecidableEq, Repr

/-- The kind of data sent via the control plane. -/
inductive CpKind where
  | ciotUserData
  | sms
  | locationServices
  deriving DecidableEq, Repr

/-- User data, SMS or a location services message to be sent via the control
plane. -/
structure CpData where
  kind : CpKind
  size : Nat := 0
  /-- Downlink data expected (DDX) available. -/
  ddx : Bool := false
  psi : Nat := 0
  /-- Length of the routing information from the location services
  application (0 when none). -/
  routingLen : Nat := 0
  deriving DecidableEq, Repr

/-- The UE request type IE (clause 5.6.1.2). -/
inductive UeRequestType where
  | nasSignallingConnectionRelease
  | rejectionOfPaging
  deriving DecidableEq, Repr

/-- A request of the service request procedure: the case and the facts of the
UE's situation that the message contents (clause 5.6.1.2) and the start and
abnormal conditions depend on. "May" and "should" choices are fields. -/
structure Req where
  kind : Case
  /-- Triggered in 5GMM-IDLE mode (otherwise 5GMM-CONNECTED mode). -/
  idle : Bool := true
  /-- The UE uses 5GS services with control plane CIoT 5GS optimization: a
  CONTROL PLANE SERVICE REQUEST is sent. -/
  cp : Bool := false
  accessCategory : Nat := 0
  /-- Initiated to establish an emergency PDU session. -/
  emergencyPdu : Bool := false
  /-- Triggered by a request for emergency services from the upper layer. -/
  emergencyUpper : Bool := false
  /-- A UE configured for high priority access in the selected PLMN or SNPN. -/
  highPriority : Bool := false
  emergencyPduEstablished : Bool := false
  /-- The uplink signalling pending is to indicate a change of 3GPP PS data off
  UE status (elevated signalling). -/
  elevatedSignalling : Bool := false
  /-- NB-N1 mode: user data of an exceptional event and the UE is allowed to
  use exception data reporting. -/
  exceptionData : Bool := false
  /-- WB-N1 mode (clause 5.6.1.2.2 cases c and h). -/
  wbN1 : Bool := true
  /-- The paging request or notification includes an indication for non-3GPP
  access type. -/
  pagingNonThreeGpp : Bool := false
  /-- A paging with access type non-3GPP while the UE is in
  5GMM-REGISTERED.NORMAL-SERVICE over non-3GPP access and non-3GPP access is
  available: T3346 is stopped and the request is sent (clause 5.6.1.7 c). -/
  pagedOnNonThreeGpp : Bool := false
  /-- The UE in 5GMM-CONNECTED mode receives mobile terminated signalling or downlink
  data over the user plane (T3447 exception). -/
  mtInConnected : Bool := false
  /-- Case i: the pending message is an UL NAS TRANSPORT with Request type
  "initial emergency request" or "existing emergency PDU session". -/
  pendingEmergencyRequestType : Bool := false
  /-- Case i, CONTROL PLANE SERVICE REQUEST: the pending message payload. -/
  pendingPayload : Option CpKind := none
  sessions : List Pdu := []
  altSessions : List AltPdu := []
  /-- User data, SMS or location message to be sent via the control plane. -/
  cpData : Option CpData := none
  /-- The UE has pending user data to be sent via the user plane. -/
  upData : Bool := false
  /-- The UE has uplink user data pending over 3GPP access (cases a, b, f, g). -/
  uplinkDataPending : Bool := false
  /-- The UE needs to send non-cleartext IEs (NAS message container). -/
  nonCleartextIes : Bool := false
  /-- Case m: the UE chooses to request the release of the NAS signalling
  connection at the same time. -/
  releaseRequest : Bool := false
  /-- The UE chooses to include the PDU session status IE. -/
  includePduSessionStatus : Bool := false
  /-- The UE's paging restriction preference, cases o and p (UE's choice). -/
  pagingPreference : Option PagingRestriction := none
  /-- The UE is in a non-allowed area or not in an allowed area (clause 5.3.5). -/
  restrictedArea : Bool := false
  /-- Case c or d: CIoT user data of a PDU session for LADN. -/
  ladnCpData : Bool := false
  /-- PDU session management signalling is to be sent (other than the two
  exceptions below). -/
  smSignalling : Bool := false
  /-- The signalling is a UE-requested PDU session release for a LADN PDU
  session or a modification indicating a change of 3GPP PS data off status. -/
  smException : Bool := false
  /-- The UE has an emergency PDU session over the non-current access. -/
  emergencyOnOtherAccess : Bool := false
  /-- The request performs the handover of an emergency PDU session from the
  non-current access. -/
  handoverEmergency : Bool := false
  /-- NB-N1 mode: number of PDU sessions for which user-plane resources are
  requested. -/
  requestedUp : Nat := 0
  /-- The UE is only using 5GS services with control plane CIoT 5GS optimization
  (T3448 exemption of clause 5.6.1.7 m; `cp` alone only says it uses the
  optimization). -/
  onlyCiotServices : Bool := true
  /-- Implementation choice for case m: the UE configured for high priority access
  uses the service type "high priority access" (the general rule of clause 5.6.1.2.1)
  instead of "signalling" (the sentence for case m). -/
  mHighPriorityAccess : Bool := false
  deriving DecidableEq, Repr

namespace Req

/-- The request is for emergency services. -/
def isEmergency (q : Req) : Bool := q.emergencyPdu || q.emergencyUpper || q.kind == .h

/-- The sessions inside the NS-AoS and not outside their LADN area with pending
data: the ones whose user-plane resources the UE can request. -/
def requestable (q : Req) : List Pdu :=
  q.sessions.filter fun p => p.pendingData && p.nsAllowed && p.inNsAos && !(p.ladn && p.outsideLadnArea)

/-- Pending user data exists only for PDU sessions the UE may not request user-plane
resources for (S-NSSAI outside its NS-AoS). -/
def onlyOutsideNsAos (q : Req) : Bool :=
  !q.kind.isPagingOrNotification && q.sessions.any (fun p => p.pendingData)
    && q.sessions.all (fun p => !p.pendingData || !p.inNsAos)

/-- The service request attempt counter is not incremented (clause 5.6.1.7 a). -/
@[req "REQ-24501-5.6.1.7-003" "REQ-24501-5.6.1.7-004" "REQ-24501-5.6.1.7-005"
  "REQ-24501-5.6.1.7-006" "REQ-24501-5.6.1.7-007" "REQ-24501-5.6.1.7-008"]
def counted (q : Req) : Bool :=
  !(q.emergencyPdu || q.emergencyPduEstablished || q.highPriority || q.kind.isPagingOrNotification
    || q.exceptionData)

/-- The situations in which a request starts although T3346 is running
(clause 5.6.1.7 c, items 1 to 9 except the exception data condition on the
timer, in `exemptT3346`). -/
def exemptT3346 (q : Req) (t3346StartedForExceptionData : Bool) : Bool :=
  q.kind == .a || q.kind == .p || q.pagedOnNonThreeGpp
    || (q.kind == .g) || (q.kind == .b)
    || q.highPriority || q.emergencyPdu || q.emergencyPduEstablished
    || q.kind == .h || q.elevatedSignalling
    || (q.exceptionData && !t3346StartedForExceptionData)
    || q.kind == .o

/-- The situations in which a request starts although T3447 is running
(clause 5.6.1.7 k). -/
def exemptT3447 (q : Req) : Bool :=
  ((q.kind == .a || q.kind == .p) && q.idle) || q.highPriority || q.emergencyPdu
    || q.emergencyPduEstablished || q.kind == .h || (!q.idle && q.mtInConnected)
    || q.elevatedSignalling || q.kind == .o || q.exceptionData

/-- The situations in which a request for the transport of user data via the
control plane starts although T3448 is running (clause 5.6.1.7 m). -/
def exemptT3448 (q : Req) : Bool :=
  q.highPriority || ((q.kind == .a || q.kind == .p) && q.cp && q.onlyCiotServices) || q.exceptionData
    || q.isEmergency

/-- The situations in which a request starts although T3525 is running
(clause 5.6.1.7 a, items 1 to 8). `newNet`: the UE is registered in a new PLMN
or SNPN. -/
def exemptT3525 (q : Req) (newNet : Bool) : Bool :=
  q.kind.isPagingOrNotification || q.highPriority || q.emergencyPdu || q.emergencyPduEstablished
    || q.kind == .h || newNet || q.exceptionData || q.kind == .q

/-- The request was triggered for an MO MMTEL voice call (access category 4), an
MO MMTEL video call (5) or MO IMS registration related signalling (9). -/
def mmtel (q : Req) : Bool := q.accessCategory == 4 || q.accessCategory == 5 || q.accessCategory == 9

/-- Uplink user data or signalling is pending for the request (Follow-on request
indicator, clause 5.5.1.3.2). -/
def hasPendingUplink (q : Req) : Bool :=
  q.upData || q.uplinkDataPending || q.cpData.isSome || q.smSignalling || q.sessions.any (·.pendingData)

/-- The request is for a MUSIM UE requesting the release of the N1 NAS signalling
connection: case o, case p (rejection of paging) and case m with the release
request. -/
def musimRelease (q : Req) : Bool := q.kind == .o || q.kind == .p || (q.kind == .m && q.releaseRequest)

/-- The UE sends a CONTROL PLANE SERVICE REQUEST for case h: it is in WB-N1 mode and
has no PDU session associated with the control plane only indication (clause
5.6.1.2.2). -/
def esFallbackCp (q : Req) : Bool := q.wbN1 && !q.sessions.any (·.controlPlaneOnly)

end Req

/-! ## The PDU sessions of the Uplink data status IE -/

/-- The PDU sessions that the S-NSSAI allows here and the UE is inside the NS-AoS of. -/
def Pdu.nsOk (p : Pdu) : Bool := p.nsAllowed && p.inNsAos

/-- The cases whose Uplink data status IE indicates the pending user data of the
PDU sessions (not cases c, h, i, m, o, p). -/
def Case.indicatesPending : Case → Bool
  | .c | .h | .i | .m | .o | .p => false
  | _ => true

/-- The PDU sessions that the UE may indicate over the access of the message: not
the sessions for LADN when the UE is outside the LADN service area, and, in a
non-allowed area or outside an allowed area, only the sessions allowed there. -/
def usable (q : Req) (p : Pdu) : Bool :=
  p.sameAccess && !(p.ladn && p.outsideLadnArea) && (!q.restrictedArea || p.areaAllowed)

/-- The PDU sessions for which the UE has pending user data (or active multicast
MBS sessions), or, for case j, whose user-plane resources were active before the
fallback indication, that the S-NSSAI allows. -/
def pendingSessions (q : Req) : List Pdu :=
  q.sessions.filter fun p =>
    usable q p && p.nsOk && (p.pendingData || (q.kind == .j && p.activeBeforeFallback))

/-- The active always-on PDU sessions of the access whose user-plane resources are
not established, and whose S-NSSAI allows it. -/
def alwaysOnSessions (q : Req) : List Pdu :=
  q.sessions.filter fun p => usable q p && p.alwaysOn && p.active && !p.upEstablished && p.nsOk

/-- The PDU sessions of the Uplink data status IE of a SERVICE REQUEST (without
the decision to include the IE). No session is indicated for cases h, o and p, for case
m with the release of the NAS signalling connection, and for case c with uplink
signalling for a change of the 3GPP PS data off status in a non-allowed area (the always-on
sessions are not indicated either). -/
@[req "REQ-24501-5.6.1.2.1-007" "REQ-24501-5.6.1.2.1-011" "REQ-24501-5.6.1.2.1-015"
  "REQ-24501-5.6.1.2.1-020" "REQ-24501-5.6.1.2.1-023" "REQ-24501-5.6.1.2.1-026"
  "REQ-24501-5.6.1.2.1-031" "REQ-24501-5.6.1.2.1-045" "REQ-24501-5.6.1.2.1-046"
  "REQ-24501-5.6.1.2.1-047" "REQ-24501-5.6.1.2.1-048" "REQ-24501-5.6.1.2.1-049"
  "REQ-24501-5.6.1.2.1-050"]
def ulSessions (q : Req) : List Pdu :=
  let pending := if q.kind.indicatesPending then pendingSessions q else []
  let noIe := q.kind == .o || q.kind == .p || q.kind == .h || (q.kind == .m && q.releaseRequest)
    || (q.kind == .c && q.restrictedArea && q.elevatedSignalling)
  let always := if noIe then [] else alwaysOnSessions q
  (q.sessions.filter fun p => pending.contains p || always.contains p)

/-- There exists an emergency PDU session indicated in the Uplink data status IE. -/
def emergencyIndicated (q : Req) : Bool :=
  (ulSessions q).any (·.emergency)

/-- The service type of the SERVICE REQUEST is "emergency services" (clause 5.6.1.2.1;
not "emergency services fallback", not "high priority access"). -/
def Req.emergencyServiceType (q : Req) : Bool :=
  match q.kind with
  | .a | .b | .g | .p | .h | .o | .m | .f => false
  | kd =>
    !(q.highPriority && kd.hpaApplies) &&
      (match kd with
        | .c => !(q.restrictedArea && q.elevatedSignalling) && q.emergencyUpper
        | .i => q.pendingEmergencyRequestType
        | _ => emergencyIndicated q)

/-! ## Message contents -/

/-- A container for data sent via the control plane. -/
inductive Container where
  /-- The CIoT small data container IE (data size at most 254 octets and no other
  optional IE): data type, PDU session ID (CIoT user data), DDX, length of the
  additional information (location services). -/
  | small (kind : CpKind) (psi : Option Nat) (ddx : Bool) (additionalLen : Option Nat)
  /-- The payload container with its payload container type; the PDU session ID
  IE for CIoT user data. -/
  | payload (kind : CpKind) (psi : Option Nat) (additionalInfo : Bool)
  deriving DecidableEq, Repr

/-- The contents of a SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST (clause
5.6.1.2): the service type (or control plane service type) and the optional IEs
that the clause tells the UE to include or not. -/
structure Content where
  /-- A CONTROL PLANE SERVICE REQUEST. -/
  cp : Bool := false
  serviceType : Option ServiceType := none
  cpServiceType : Option ControlPlaneServiceType := none
  uplinkDataStatus : Option (List Nat) := none
  allowedPduSessionStatus : Option (List Nat) := none
  pduSessionStatus : Option (List Nat) := none
  ueRequestType : Option UeRequestType := none
  pagingRestriction : Option PagingRestriction := none
  nasMessageContainer : Bool := false
  ciot : Option Container := none
  /-- A valid 5G-S-TMSI is included. -/
  stmsi : Bool := true
  deriving DecidableEq, Repr

/-- The message has the service type or control plane service type "emergency
services fallback". -/
def Content.isEsFallback (c : Content) : Bool :=
  c.serviceType == some .emergencyServicesFallback
    || c.cpServiceType == some .emergencyServicesFallback

/-- The message has the service type or control plane service type "emergency
services" or "emergency services fallback". -/
def Content.isEmergencyType (c : Content) : Bool :=
  c.serviceType == some .emergencyServices || c.cpServiceType == some .emergencyServices
    || c.isEsFallback

/-! ## Start conditions -/

/-- The facts the 5GMM layer provides when it asks the procedure to start: the
timers T3346, T3447 and T3448 (run by the 5GMM layer, as `Upd.StartCtx`), the
position in the TAI list, other procedures, LADN, NB-N1 mode. -/
structure StartCtx where
  t3346Running : Bool := false
  t3447Running : Bool := false
  t3448Running : Bool := false
  /-- T3346 was started when the N1 NAS signalling connection was established with
  RRC establishment cause "mo-ExceptionData". -/
  t3346StartedForExceptionData : Bool := false
  /-- The TAI of the current serving cell is included in the TAI list. -/
  taiInList : Bool := true
  /-- A 5GMM specific procedure is ongoing. -/
  otherProcedureOngoing : Bool := false
  /-- The UE is outside the LADN service area. -/
  outsideLadn : Bool := false
  /-- NB-N1 mode: the Multiple user-plane resources support bit of the 5GMM
  capability IE and the number of PDU sessions with user-plane resources. -/
  nbN1 : Bool := false
  multipleUp : Bool := false
  upEstablished : Nat := 0
  /-- A MUSIM UE registered for emergency services, or with an emergency PDU
  session. -/
  registeredForEmergency : Bool := false
  /-- Within the implementation specific duration after emergency services
  (emergency call back). -/
  emergencyCallbackWindow : Bool := false
  /-- The UE is registered in a new PLMN or SNPN (T3525 exception). -/
  newNet : Bool := false
  /-- The UE is in the same selected PLMN where the last service request was
  attempted. -/
  samePlmn : Bool := true
  /-- The UE camps on an NR or E-UTRA cell connected to 5GCN in the PLMN where
  the last service request was attempted. -/
  campedOn5gcSamePlmn : Bool := true
  /-- A valid 5G-S-TMSI is available. -/
  validStmsi : Bool := true
  /-- The UE attempts to select an E-UTRA cell connected to EPC or 5GCN as described in
  clause 5.6.1.5 (after an AUTHENTICATION REJECT for an emergency services fallback). -/
  eutraSelectionAttempted : Bool := false
  deriving DecidableEq, Repr

/-- The maximum number of user-plane resources in NB-N1 mode, from the
Multiple user-plane resources support bit of the 5GMM capability IE (1 when not
supported, 2 when supported). -/
def maxUpResources (multiple : Bool) : Nat := if multiple then 2 else 1

/-- In NB-N1 mode the procedure is not used to request user-plane resources
beyond the UE's maximum (clause 5.6.1.1). -/
@[req "REQ-24501-5.6.1.1-004" "REQ-24501-5.6.1.1-005" "REQ-24501-5.6.1.1-006"
  "REQ-24501-5.6.1.1-007"]
def nbN1UpAllowed (c : StartCtx) (q : Req) : Bool :=
  !c.nbN1 || c.upEstablished + q.requestedUp ≤ maxUpResources c.multipleUp

/-- Outside the LADN service area, the procedure is not used for CIoT user data via the
control plane (an SMS or a location services message is not CIoT user data, and the
sentence on user data transfer is read together with "via the control plane": user-plane
data is not refused) or for PDU session management signalling other than the two
exceptions (clause 5.6.1.1); nor for CIoT user data of a PDU session for LADN
(`ladnCpData`, clause 5.6.1.2.2). -/
@[req "REQ-24501-5.6.1.1-001" "REQ-24501-5.6.1.1-002" "REQ-24501-5.6.1.1-003"]
def ladnAllowed (c : StartCtx) (q : Req) : Bool :=
  !c.outsideLadn || (!(q.cp && (q.cpData.map (·.kind == .ciotUserData)).getD false) && !q.ladnCpData && (!q.smSignalling || q.smException))

/-- Why a request is not started. -/
inductive Refusal where
  /-- The UE is in 5GMM-SERVICE-REQUEST-INITIATED. -/
  | alreadyInitiated
  /-- The 5GMM state does not allow the procedure. -/
  | stateNotAllowed
  | notUpdated
  | taiNotInList
  | otherProcedureOngoing
  | t3346 | t3447 | t3448 | t3525
  | ladn | nbN1
  | musimEmergency | emergencyCallback
  | nsAos
  | nonAllowedArea
  | otherAccessEmergency
  | noStmsi
  deriving DecidableEq, Repr

/-- The refusals that are lifted by the expiry or stop of a timer, after which the
procedure starts if still needed. -/
def Refusal.waitsForTimer : Refusal → Bool
  | .t3346 | .t3447 | .t3448 | .t3525 => true
  | _ => false

/-- The refusal conditions of a request, in the order they are checked: a request
is refused for the reason of the first condition that holds. -/
def refusalConds (access : Access) (u : UeMm) (ongoing : Bool) (t3525Running : Bool) (c : StartCtx)
    (q : Req) : List (Bool × Refusal) :=
  let d := u.acc access
  [(ongoing || d.state == .serviceRequestInitiated, .alreadyInitiated),
   (!(d.state.mayInitiate access false .serviceRequest), .stateNotAllowed),
   (d.updateStatus != .updated, .notUpdated),
   (!c.taiInList, .taiNotInList),
   (c.otherProcedureOngoing, .otherProcedureOngoing),
   (!c.validStmsi, .noStmsi),
   (!ladnAllowed c q, .ladn),
   (!nbN1UpAllowed c q, .nbN1),
   (q.musimRelease && (c.registeredForEmergency || q.emergencyPduEstablished), .musimEmergency),
   (q.musimRelease && c.emergencyCallbackWindow, .emergencyCallback),
   (q.onlyOutsideNsAos, .nsAos),
   (q.emergencyOnOtherAccess && q.emergencyServiceType && !q.handoverEmergency, .otherAccessEmergency),
   (q.restrictedArea && !(q.isEmergency || q.highPriority || q.kind.isPagingOrNotification
      || q.elevatedSignalling), .nonAllowedArea),
   (c.t3346Running && !q.exemptT3346 c.t3346StartedForExceptionData, .t3346),
   (c.t3447Running && !q.exemptT3447, .t3447),
   (c.t3448Running && q.idle && q.cp && q.cpData.isSome && !q.exemptT3448, .t3448),
   (t3525Running && !q.exemptT3525 c.newNet, .t3525)]

/-- The decision on a request: `none` when the UE starts the procedure, otherwise
the reason why not. Clause 5.6.1.1 (invocation conditions), clause 5.6.1.2
(non-allowed area, emergency PDU session over the other access) and the cases c,
k, m and a of clause 5.6.1.7 (T3346, T3447, T3448, T3525). -/
@[req "REQ-24501-5.6.1.1-010" "REQ-24501-5.6.1.1-011" "REQ-24501-5.6.1.1-012"
  "REQ-24501-5.6.1.1-013" "REQ-24501-5.6.1.1-014" "REQ-24501-5.6.1.1-015" "REQ-24501-5.6.1.1-016"
  "REQ-24501-5.6.1.2.1-019" "REQ-24501-5.6.1.2.1-055" "REQ-24501-5.6.1.2.2-009"
  "REQ-24501-5.6.1.7-012" "REQ-24501-5.6.1.7-013" "REQ-24501-5.6.1.7-014" "REQ-24501-5.6.1.7-015"
  "REQ-24501-5.6.1.7-016" "REQ-24501-5.6.1.7-017" "REQ-24501-5.6.1.7-018" "REQ-24501-5.6.1.7-026"
  "REQ-24501-5.6.1.7-027" "REQ-24501-5.6.1.7-028" "REQ-24501-5.6.1.7-029" "REQ-24501-5.6.1.7-030"
  "REQ-24501-5.6.1.7-031" "REQ-24501-5.6.1.7-032" "REQ-24501-5.6.1.7-033" "REQ-24501-5.6.1.7-034"
  "REQ-24501-5.6.1.7-035" "REQ-24501-5.6.1.7-036" "REQ-24501-5.6.1.7-051" "REQ-24501-5.6.1.7-052"
  "REQ-24501-5.6.1.7-053" "REQ-24501-5.6.1.7-054" "REQ-24501-5.6.1.7-055" "REQ-24501-5.6.1.7-056"
  "REQ-24501-5.6.1.7-057" "REQ-24501-5.6.1.7-058" "REQ-24501-5.6.1.7-059" "REQ-24501-5.6.1.7-062"
  "REQ-24501-5.6.1.7-063" "REQ-24501-5.6.1.7-064" "REQ-24501-5.6.1.7-065" "REQ-24501-5.6.1.7-066"]
def refusal (access : Access) (u : UeMm) (ongoing : Bool) (t3525Running : Bool) (c : StartCtx)
    (q : Req) : Option Refusal :=
  ((refusalConds access u ongoing t3525Running c q).find? (·.1)).map (·.2)

/-! ## Inputs, outputs, state -/

/-- Downlink messages of the procedure (the message layer provides the wire
formats): the IEs of the SERVICE ACCEPT as octets, and a SERVICE REJECT with its
5GMM cause and its IEs. -/
inductive Dl where
  | accept (ies : Bytes)
  | reject (cause : Nat) (ies : Bytes)
  deriving DecidableEq, Repr

/-- Uplink messages: the SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST. -/
inductive Ul where
  | request (c : Content)
  deriving DecidableEq, Repr

/-- The timers whose expiry or stop lifts a refusal of clause 5.6.1.7 (T3346: case c;
T3447: case k; T3448: case m; T3525: case a). -/
inductive WaitTimer where
  | t3346 | t3447 | t3448 | t3525
  deriving DecidableEq, Repr

inductive UeIn where
  /-- A trigger of clause 5.6.1.1 with the start conditions. -/
  | trigger (q : Req) (c : StartCtx := {})
  /-- The 5GMM layer updates the start conditions (T3346, T3447, T3448 stopped or
  expired); `timerEnded` carries a fresh context together with the timer event. The
  expiry of T3525 is also handled by the machine itself, with the stored context of the
  last input (use `timerEnded .t3525` when that context can be stale). -/
  | startConditions (c : StartCtx)
  /-- Clause 5.6.1.7 c, k, m, a: timer `t` expired or was stopped (for T3448 only the
  expiry; for T3525 the expiry with a fresh context), the 5GMM layer gives the start
  conditions now. A blocked request starts if still necessary. -/
  | timerEnded (t : WaitTimer) (c : StartCtx)
  /-- Abnormal cases b and ba: the lower layers indicate that the access attempt
  is barred; `requestSent` when the message has been sent. -/
  | barred (b : Barring) (cat : Nat) (requestSent : Bool)
  /-- The barring is alleviated for the access category of the attempt. -/
  | barringAlleviated
  /-- Case l: lower layer failure, release of the N1 NAS signalling connection, or
  the RRC connection suspended. -/
  | lowerLayerFailure
  /-- Case d: the registration procedure for mobility and periodic registration
  update is triggered. -/
  | registrationTriggered
  /-- Case e: switch off. -/
  | switchOff
  /-- Case f: a DEREGISTRATION REQUEST from the network; `sameAccess` when its
  access type includes the access of the procedure. -/
  | deregistrationRequest (sameAccess : Bool)
  /-- Cases g and h: transmission failure of the request, with (`taiChanged`) or
  without a change of the current TAI; `inList` when the current TAI is in the
  TAI list. -/
  | transmissionFailure (taiChanged : Bool) (inList : Bool)
  /-- Case j: a NOTIFICATION over non-3GPP access with access type 3GPP, in
  5GMM-CONNECTED mode with RRC inactive indication over 3GPP access; the UE
  initiates the request `q` over 3GPP access. -/
  | notificationRrcInactive (q : Req) (c : StartCtx := {})
  /-- Case n: access for localized services in the current SNPN is no longer
  allowed (disabled, or validity information no longer met); `registeredLocalized`
  when the registered SNPN is selected for localized services; `plmnSearch` is
  the UE's choice of 5GMM-REGISTERED.PLMN-SEARCH. -/
  | localizedAccessLost (registeredLocalized : Bool) (plmnSearch : Bool)
  /-- Clause 5.6.1.1: an upper layer request for emergency services or emergency
  services fallback while a request is pending. -/
  | emergencyPreempt (q : Req) (c : StartCtx := {})
  /-- The AUTHENTICATION REJECT message was received (clauses 5.6.1.6 and 5.6.1.6A). -/
  | authenticationReject
  /-- The UE operating in single-registration mode has changed to S1 mode
  (clause 5.6.1.6A). -/
  | changedToS1Mode
  /-- The lower layers indicate that the UE has changed to S1 mode or to E-UTRA
  connected to 5GCN while the request is pending: successful completion of the
  procedure (clauses 5.6.1.4.1 and 5.6.1.4.2). -/
  | changedToS1Success
  /-- Case d: the lower layers indicate that the RRC connection has been released:
  successful completion of the procedure (clause 5.6.1.4.2). -/
  | rrcReleasedCaseD
  /-- The registration procedure for mobility and periodic registration update has
  been successfully completed (resets the attempt counter, clause 5.6.1.1). -/
  | registrationCompleted
  /-- The UE has moved to 5GMM-DEREGISTERED (resets the attempt counter, clause
  5.6.1.1); a pending request ends. -/
  | deregistered
  deriving DecidableEq, Repr

inductive UeOut where
  /-- Release locally any resources allocated for the procedure. -/
  | releaseLocally
  /-- Locally release the N1 NAS signalling connection. -/
  | releaseNasConnection
  /-- The procedure completed (SERVICE ACCEPT). -/
  | accepted
  | rejected (cause : Nat)
  /-- Stay in the current cell and apply normal cell reselection (cases b, ba,
  c, k, m). -/
  | stayInCellReselect
  /-- The upper layers are told that the request was not initiated due to
  congestion (T3346 running; MMTEL voice or video call, IMS registration). -/
  | notInitiatedCongestion
  /-- The upper layers are told that the request was not initiated because T3525
  was started. -/
  | notInitiatedT3525
  /-- The UE may select an E-UTRA cell connected to EPC or any other suitable
  cell of another RAT (T3525 started). -/
  | mayAttemptEutra
  /-- Stop T3346 (paging over non-3GPP access). -/
  | stopT3346
  /-- Perform the registration procedure for mobility and periodic registration
  update (cases d and g). -/
  | performRegistrationUpdate
  /-- With `performRegistrationUpdate` after case d: the interrupted request had
  uplink data or signalling pending, so the Follow-on request indicator of the
  REGISTRATION REQUEST is handled as in clause 5.5.1.3.2 (set when pending). -/
  | followOnRequestPending
  /-- Perform the de-registration procedure (case e). -/
  | performDeregistration
  /-- The DEREGISTRATION REQUEST progresses (case f). -/
  | progressDeregistration
  /-- Transition from 5GMM-CONNECTED mode with RRC inactive indication to
  5GMM-IDLE mode over 3GPP access (case j). -/
  | toIdleMode
  /-- Perform the procedures of clauses 5.4.1.2.2.11, 5.4.1.2.3.1, 5.4.1.2.3A.1
  or 5.4.1.3.5 (AUTHENTICATION REJECT). -/
  | actionsOfAuthenticationReject
  /-- The upper layers are told of the failure of the procedure (clauses 5.6.1.6
  and 5.6.1.6A). -/
  | informUpperLayersFailure
  /-- The upper layers are told of the failure to access the network (abnormal
  case b for an emergency PDU session). -/
  | informFailureToAccess
  /-- De-register locally, if not de-registered already, and attempt initial
  registration for emergency services. -/
  | deregisterAndRegisterEmergency
  /-- The UE may abort and select an E-UTRA cell connected to EPC or 5GCN (clause
  5.6.1.6A). -/
  | selectEutra
  /-- Disable the N1 mode capability for 3GPP access (single-registration mode
  changed to S1 mode). -/
  | disableN1
  /-- Enter 5GMM-REGISTERED.LIMITED-SERVICE or PLMN-SEARCH for SNPN selection
  (case n). -/
  | snpnSelection
  deriving DecidableEq, Repr

/-- How the UE handles failures of an emergency PDU session request after the
abnormal cases a, f, l or an AUTHENTICATION REJECT (clause 5.6.1.6, UE's choice). -/
inductive EmergencyFailure where
  /-- Inform the upper layers of the failure. -/
  | informUpper
  /-- De-register locally and attempt initial registration for emergency services. -/
  | deregisterAndRegister
  deriving DecidableEq, Repr

/-- The UE's procedure state. The service request attempt counter is
`UeMm.serviceRequestAttempts`. -/
structure SvcUe where
  ongoing : Option Req := none
  /-- The contents of the request being run (the PDU sessions of its Uplink data
  status IE are the ones the UE wants user-plane resources for). -/
  sent : Option Content := none
  /-- The state before the procedure, restored when it ends. -/
  before : UeState := .registered .normalService
  /-- The request is waiting for the barring to be alleviated (cases b, ba). -/
  waitingBarring : Option Req := none
  /-- A request not started because T3346, T3447, T3448 or T3525 runs: started, if
  still needed, when the timer expires or is stopped. -/
  blocked : Option Req := none
  startCtx : StartCtx := {}
  /-- Number of re-attempts after a lower layer failure for case m (at most 5). -/
  mRetries : Nat := 0
  deriving DecidableEq, Repr

/-- What the `accept` hook returns: the UE context, timer commands and outputs of
clause 5.6.1.4. The core stops T3517, leaves 5GMM-SERVICE-REQUEST-INITIATED and
resets the attempt counter. -/
structure AcceptResult where
  ue : UeMm
  cmds : List (TimerCmd UeTimer) := []
  outs : List UeOut := []

/-- How a SERVICE REJECT cause is handled (clause 5.6.1.5). -/
inductive RejectKind where
  /-- The message is discarded: the procedure goes on. -/
  | discarded
  /-- The cause handler completed the procedure (the 5GMM-REGISTERED substate or
  other state set by the handler is kept). -/
  | handled
  /-- The abnormal case i of clause 5.6.1.7 (other causes, or causes #11, #15, #22,
  #28, #31, #36, #72 to #78 that are abnormal in clause 5.6.1.5). -/
  | abnormal
  deriving DecidableEq, Repr

/-- What the `reject` hook returns. -/
structure RejectResult where
  ue : UeMm
  kind : RejectKind
  cmds : List (TimerCmd UeTimer) := []
  outs : List UeOut := []

/-- The parts of the procedure given by other clauses.

* `request`: the contents of the SERVICE REQUEST or CONTROL PLANE SERVICE
  REQUEST for a request (clause 5.6.1.2), the updated UE context and extra timer
  commands (usually none). `Svc.Request.requestHook` is the implementation of
  clause 5.6.1.2.
* `accept`: the SERVICE ACCEPT (clause 5.6.1.4) with its IEs as octets; it sees the
  procedure state (`SvcUe.sent` tells which PDU sessions were requested).
* `reject`: the SERVICE REJECT (clause 5.6.1.5) with its cause and IEs.
* `authReject`: the UE context after the AUTHENTICATION REJECT handling of
  clauses 5.4.1.2.2.11 and following. -/
structure Hooks where
  request : UeMm → Req → Content × UeMm × List (TimerCmd UeTimer)
  accept : UeMm → SvcUe → Bytes → AcceptResult
  reject : UeMm → SvcUe → Nat → Bytes → RejectResult
  authReject : UeMm → UeMm := id

/-- Model parameters. -/
structure Config where
  hooks : Hooks
  /-- Timer values in ticks (see `Timers.ueDefaults`). -/
  timers : TimerConfig UeTimer
  /-- The length of a tick in seconds (T3517 of case h is 5 seconds). -/
  tickSeconds : Nat := 1
  access : Access
  /-- Implementation option: abort a pending request triggered in 5GMM-IDLE mode
  with another service type and re-initiate it for emergency services
  (clause 5.6.1.1). -/
  preemptForEmergency : Bool := false
  /-- Case m, lower layer failure: the UE retries (at most 5 times). -/
  retryCaseM : Bool := false
  /-- The UE's choice after the failure of an emergency PDU session request. -/
  emergencyFailure : EmergencyFailure := .informUpper
  /-- Implementation option when T3525 is started, upon an upper layer request. -/
  attemptEutraAtT3525 : Bool := false
  /-- The UE may abort an emergency services fallback and select E-UTRA after the
  abnormal cases other than a and b (clause 5.6.1.6A); the access barred indication of
  case b shall not trigger the selection of a different core network type
  (clause 5.6.1.7 b), so case b never selects E-UTRA. -/
  selectEutraForEsFallback : Bool := true
  /-- The UE operates in single-registration mode (clause 5.6.1.6A). -/
  singleRegistration : Bool := false

/-! ## Basic operations -/

def state (cfg : Config) (u : UeMm) : UeState := (u.acc cfg.access).state

def setState (cfg : Config) (u : UeMm) (s : UeState) : UeMm :=
  u.modAcc cfg.access fun d => { d with state := s }

/-- The events that reset the service request attempt counter (clause 5.6.1.1). -/
inductive CounterReset where
  | registrationCompleted
  | serviceCompleted
  | serviceRejected
  | deregistered
  deriving DecidableEq, Repr

/-- Reset the service request attempt counter. -/
def CounterReset.apply (_ : CounterReset) (u : UeMm) : UeMm := { u with serviceRequestAttempts := 0 }

/-- The value of T3517 in ticks: 5 s for case h, the configured value otherwise
(table 10.2.1). -/
def t3517Ticks (cfg : Config) (kd : Case) : Nat :=
  if kd == .h then secondsToTicks cfg.tickSeconds (some UeTimer.t3517CaseH) else cfg.timers .t3517

/-- The registered state the UE returns to: the substate it had before the
procedure. -/
def registeredAgain (before : UeState) : UeState :=
  match before with
  | .registered sub => .registered sub
  | _ => .registered .normalService

abbrev Step := (UeMm × SvcUe) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut)

/-- Send the request: build it with the `request` hook, start T3517 and enter
5GMM-SERVICE-REQUEST-INITIATED (clauses 5.6.1.2.1 and 5.6.1.2.2). -/
@[req "REQ-24501-5.6.1.2.1-001" "REQ-24501-5.6.1.2.2-001" "REQ-24501-5.6.1.7-038"]
def send (cfg : Config) (u : UeMm) (s : SvcUe) (q : Req) : Step :=
  let x := cfg.hooks.request u q
  let bf := if s.ongoing.isSome then s.before else state cfg u
  let stop3346 : List (Ul ⊕ UeOut) := if q.pagedOnNonThreeGpp then [.inr .stopT3346] else []
  ((setState cfg x.2.1 .serviceRequestInitiated,
      { s with ongoing := some q, sent := some x.1, before := bf, blocked := none, waitingBarring := none }),
    .start .t3517 (t3517Ticks cfg q.kind) :: x.2.2, stop3346 ++ [.inl (.request x.1)])

/-- End the procedure locally: enter 5GMM-REGISTERED (the substate before),
stop T3517 and forget the request. -/
def abort (cfg : Config) (u : UeMm) (s : SvcUe) : UeMm × SvcUe × List (TimerCmd UeTimer) :=
  (setState cfg u (registeredAgain s.before), { s with ongoing := none, sent := none }, [.stop .t3517])

/-! ## Emergency services and emergency services fallback (clauses 5.6.1.6, 5.6.1.6A) -/

/-- The abnormal cases of clause 5.6.1.7 that clauses 5.6.1.6 and 5.6.1.6A refer to. -/
inductive Abn where
  | a | b | f | l | other
  deriving DecidableEq, Repr

/-- The outputs after the failure of a request for an emergency PDU session
(clause 5.6.1.6: abnormal cases a, f, l, AUTHENTICATION REJECT, abnormal case b)
or for an emergency services fallback (clause 5.6.1.6A). -/
@[req "REQ-24501-5.6.1.6-006" "REQ-24501-5.6.1.6-007" "REQ-24501-5.6.1.6-008"
  "REQ-24501-5.6.1.6A-003" "REQ-24501-5.6.1.6A-004"]
def emergencyTail (cfg : Config) (c : StartCtx) (q : Req) (ab : Abn) : List UeOut :=
  if q.emergencyPdu then
    match ab with
    | .b => [.informFailureToAccess]
    | .other => []
    | _ =>
      if c.samePlmn then
        (match cfg.emergencyFailure with
          | .informUpper => [UeOut.informUpperLayersFailure]
          | .deregisterAndRegister => [UeOut.deregisterAndRegisterEmergency])
      else []
  else if q.kind == .h then
    match ab with
    | .a => [.informUpperLayersFailure]
    | .b => []
    | _ => if cfg.selectEutraForEsFallback then [.selectEutra] else []
  else []

/-- The AUTHENTICATION REJECT while a request is pending (clauses 5.6.1.6 and
5.6.1.6A): the procedures of the authentication clauses, then the tail. -/
@[req "REQ-24501-5.6.1.6-002" "REQ-24501-5.6.1.6-003" "REQ-24501-5.6.1.6-004"
  "REQ-24501-5.6.1.6A-002"]
def authRejectOuts (cfg : Config) (c : StartCtx) (q : Req) : List UeOut :=
  UeOut.actionsOfAuthenticationReject ::
    (if q.emergencyPdu then
      (if c.samePlmn then
        (match cfg.emergencyFailure with
          | .informUpper => [UeOut.informUpperLayersFailure]
          | .deregisterAndRegister => [UeOut.deregisterAndRegisterEmergency])
       else [])
    else if q.kind == .h then
      (if c.campedOn5gcSamePlmn && !c.eutraSelectionAttempted then [UeOut.informUpperLayersFailure] else [])
    else [])

/-! ## The events -/

/-- Start a request if the conditions allow, otherwise remember it for later when a
timer is the reason, and notify the upper layers (clause 5.6.1.7 c and a). -/
@[req "REQ-24501-5.6.1.7-037"]
def onTrigger (cfg : Config) (tc : TCtx UeTimer) (u : UeMm) (s : SvcUe) (q : Req) (c : StartCtx) :
    Step :=
  let s1 := { s with startCtx := c }
  match refusal cfg.access u s.ongoing.isSome (tc.timers.isRunning .t3525) c q with
  | none => send cfg u s1 q
  | some r =>
    let s2 := if r.waitsForTimer then { s1 with blocked := some q } else s1
    let outs : List (Ul ⊕ UeOut) :=
      (if r == .t3346 && q.mmtel then [.inr .notInitiatedCongestion] else [])
        ++ (if r == .t3525 && q.mmtel then [.inr .notInitiatedT3525] else [])
        ++ (if r.waitsForTimer && q.idle then [.inr .stayInCellReselect] else [])
    ((u, s2), [], outs)

/-- The 5GMM layer updates the start conditions; a request blocked by a timer
starts when no refusal remains. -/
def onStartConditions (cfg : Config) (tc : TCtx UeTimer) (u : UeMm) (s : SvcUe) (c : StartCtx) : Step :=
  let s1 := { s with startCtx := c }
  match s.blocked with
  | some q =>
    if (refusal cfg.access u s.ongoing.isSome (tc.timers.isRunning .t3525) c q).isNone then send cfg u s1 q
    else ((u, s1), [], [])
  | none => ((u, s1), [], [])

/-- The timer `t` expired or was stopped, `c` being the start conditions now: the flag of
the timer is cleared in `c` and a blocked request starts if still necessary (clause 5.6.1.7
c, k, m, a: "started, if still necessary, when timer T3346 expires or is stopped"). -/
def onTimerEnded (cfg : Config) (tc : TCtx UeTimer) (u : UeMm) (s : SvcUe) (t : WaitTimer) (c : StartCtx) :
    Step :=
  let c1 : StartCtx :=
    match t with
    | .t3346 => { c with t3346Running := false }
    | .t3447 => { c with t3447Running := false }
    | .t3448 => { c with t3448Running := false }
    | .t3525 => c
  onStartConditions cfg tc u s c1

/-- Cases b and ba: the barring indication. -/
@[req "REQ-24501-5.6.1.7-022" "REQ-24501-5.6.1.7-023" "REQ-24501-5.6.1.7-024" "REQ-24501-5.6.1.7-025"]
def onBarred (cfg : Config) (u : UeMm) (s : SvcUe) (b : Barring) (cat : Nat) (sent : Bool) : Step :=
  match s.ongoing with
  | some q =>
    match barringReaction b cat sent with
    | .none => ((u, s), [], [])
    | _ =>
      let x := abort cfg u s
      let tail : List (Ul ⊕ UeOut) := (emergencyTail cfg s.startCtx q .b).map .inr
      ((x.1, { x.2.1 with waitingBarring := some q }), x.2.2, .inr .stayInCellReselect :: tail)
  | none => ((u, s), [], [])

/-- The barring is alleviated: the request starts, if still needed. -/
def onBarringAlleviated (cfg : Config) (tc : TCtx UeTimer) (u : UeMm) (s : SvcUe) : Step :=
  match s.waitingBarring with
  | some q =>
    if (refusal cfg.access u s.ongoing.isSome (tc.timers.isRunning .t3525) s.startCtx q).isNone then
      send cfg u s q
    else ((u, { s with waitingBarring := none }), [], [])
  | none => ((u, s), [], [])

/-- Case l: lower layer failure; for case m a bounded retry. -/
@[req "REQ-24501-5.6.1.7-060" "REQ-24501-5.6.1.7-061"]
def onLowerLayerFailure (cfg : Config) (u : UeMm) (s : SvcUe) : Step :=
  match s.ongoing with
  | some q =>
    if q.kind == .m && cfg.retryCaseM && s.mRetries < 5 then
      send cfg u { s with mRetries := s.mRetries + 1 } q
    else
      let x := abort cfg u s
      let tail : List (Ul ⊕ UeOut) := (emergencyTail cfg s.startCtx q .l).map .inr
      ((x.1, { x.2.1 with mRetries := 0 }), x.2.2, .inr .releaseLocally :: tail)
  | none => ((u, s), [], [])

/-- Case d: the registration for mobility and periodic registration update is
triggered. -/
@[req "REQ-24501-5.6.1.7-039" "REQ-24501-5.6.1.7-040"]
def onRegistrationTriggered (cfg : Config) (u : UeMm) (s : SvcUe) : Step :=
  match s.ongoing with
  | some q =>
    let x := abort cfg u s
    (((x.1, x.2.1)), x.2.2,
      [.inr .releaseLocally] ++ (if q.hasPendingUplink then [.inr .followOnRequestPending] else [])
        ++ [.inr .performRegistrationUpdate])
  | none => ((u, s), [], [])

/-- Case e: switch off in 5GMM-SERVICE-REQUEST-INITIATED. -/
@[req "REQ-24501-5.6.1.7-041"]
def onSwitchOff (cfg : Config) (u : UeMm) (s : SvcUe) : Step :=
  match s.ongoing with
  | some _ =>
    let x := abort cfg u s
    ((x.1, x.2.1), x.2.2, [.inr .performDeregistration])
  | none => ((u, s), [], [])

/-- Case f: the collision with a DEREGISTRATION REQUEST. -/
@[req "REQ-24501-5.6.1.7-042"]
def onDeregistrationRequest (cfg : Config) (u : UeMm) (s : SvcUe) (sameAccess : Bool) : Step :=
  match s.ongoing with
  | some q =>
    if sameAccess then
      let x := abort cfg u s
      let tail : List (Ul ⊕ UeOut) := (emergencyTail cfg s.startCtx q .f).map .inr
      ((x.1, x.2.1), x.2.2, .inr .progressDeregistration :: tail)
    else ((u, s), [], [.inr .progressDeregistration])
  | none => ((u, s), [], [])

/-- Cases g and h: transmission failure of the request. The request is sent again
unless it is for case o or p (then the UE returns to 5GMM-REGISTERED and releases
the N1 NAS signalling connection locally); with a change of TAI outside the TAI
list the registration procedure is performed instead (case g). -/
@[req "REQ-24501-5.6.1.7-043" "REQ-24501-5.6.1.7-044" "REQ-24501-5.6.1.7-045" "REQ-24501-5.6.1.7-046" "REQ-24501-5.6.1.7-047"]
def onTransmissionFailure (cfg : Config) (u : UeMm) (s : SvcUe) (taiChanged inList : Bool) : Step :=
  let s1 := if taiChanged then { s with startCtx := { s.startCtx with taiInList := inList } } else s
  match s.ongoing with
  | some q =>
    if taiChanged && !inList then
      let x := abort cfg u s1
      ((x.1, x.2.1), x.2.2, [.inr .releaseLocally, .inr .performRegistrationUpdate])
    else if q.kind == .o || q.kind == .p then
      let x := abort cfg u s1
      ((x.1, x.2.1), x.2.2, [.inr .releaseNasConnection, .inr .releaseLocally])
    else send cfg u s1 q
  | none => ((u, s1), [], [])

/-- Case n: access for localized services in the current SNPN is no longer
allowed. -/
@[req "REQ-24501-5.6.1.7-067"]
def onLocalizedAccessLost (cfg : Config) (u : UeMm) (s : SvcUe) (registeredLocalized plmnSearch : Bool) :
    Step :=
  match s.ongoing with
  | some q =>
    if q.isEmergency || q.emergencyPduEstablished || !registeredLocalized then ((u, s), [], [])
    else
      let st : UeState := .registered (if plmnSearch then .plmnSearch else .limitedService)
      let u1 := CounterReset.apply .serviceRejected (setState cfg u st)
      ((u1, { s with ongoing := none, sent := none }), [.stop .t3517],
        [.inr .releaseNasConnection, .inr .releaseLocally, .inr .snpnSelection])
  | none => ((u, s), [], [])

/-- Clause 5.6.1.1: the pending request triggered in 5GMM-IDLE mode with another
service type than emergency services or emergency services fallback is aborted and a
new one is started for emergency services or emergency services fallback. -/
@[req "REQ-24501-5.6.1.1-023"]
def onEmergencyPreempt (cfg : Config) (tc : TCtx UeTimer) (u : UeMm) (s : SvcUe) (q : Req) (c : StartCtx) :
    Step :=
  match s.ongoing, s.sent with
  | some old, some content =>
    if cfg.preemptForEmergency && old.idle && !content.isEmergencyType && q.isEmergency && q.idle then
      let x := abort cfg u s
      let y := onTrigger cfg tc x.1 { x.2.1 with startCtx := c } q c
      (y.1, x.2.2 ++ y.2.1, y.2.2)
    else onTrigger cfg tc u s q c
  | _, _ => onTrigger cfg tc u s q c

/-- Case j: the UE goes to 5GMM-IDLE mode over 3GPP access and initiates the
request. -/
@[req "REQ-24501-5.6.1.7-050"]
def onNotificationRrcInactive (cfg : Config) (tc : TCtx UeTimer) (u : UeMm) (s : SvcUe) (q : Req) (c : StartCtx) :
    Step :=
  let y := onTrigger cfg tc u s { q with idle := true } c
  (y.1, y.2.1, .inr .toIdleMode :: y.2.2)

/-- The AUTHENTICATION REJECT while the request is pending. -/
def onAuthenticationReject (cfg : Config) (u : UeMm) (s : SvcUe) : Step :=
  match s.ongoing with
  | some q =>
    let u1 := cfg.hooks.authReject u
    let u2 := if state cfg u1 == .serviceRequestInitiated then setState cfg u1 (.deregistered .noSupi) else u1
    let u3 := match state cfg u2 with
      | .deregistered _ => CounterReset.apply .deregistered u2
      | _ => u2
    ((u3, { s with ongoing := none, sent := none }), [.stop .t3517],
      (authRejectOuts cfg s.startCtx q).map .inr)
  | none => ((u, s), [], [])

/-- The attempt counter after an abnormal case a: incremented (at most to 5) when the
procedure was triggered in 5GMM-IDLE mode, the message was not for emergency services
fallback and none of the exceptions holds. -/
@[req "REQ-24501-5.6.1.1-017"]
def bumpAttempts (u : UeMm) (q : Req) (sentEsFallback : Bool) : UeMm :=
  if q.idle && !sentEsFallback && q.counted && u.serviceRequestAttempts < 5 then
    { u with serviceRequestAttempts := u.serviceRequestAttempts + 1 }
  else u

/-- Abnormal case a: T3517 expired. -/
@[req "REQ-24501-5.6.1.7-001" "REQ-24501-5.6.1.7-002" "REQ-24501-5.6.1.7-009"
  "REQ-24501-5.6.1.7-010" "REQ-24501-5.6.1.7-011" "REQ-24501-5.6.1.7-019" "REQ-24501-5.6.1.7-020"
  "REQ-24501-5.6.1.7-021"]
def onT3517 (cfg : Config) (u : UeMm) (s : SvcUe) : Step :=
  match s.ongoing with
  | some q =>
    let esf := (s.sent.map Content.isEsFallback).getD false
    let u1 := bumpAttempts u q esf
    let x := abort cfg u1 s
    let fiveReached := q.idle && !esf && decide (5 ≤ u1.serviceRequestAttempts)
    let cmds : List (TimerCmd UeTimer) := if fiveReached then [.start .t3525 (cfg.timers .t3525)] else []
    let outs : List UeOut :=
      (if q.idle then [UeOut.releaseLocally] else [])
        ++ (if fiveReached then
              (if q.mmtel then [UeOut.notInitiatedT3525]
               else if cfg.attemptEutraAtT3525 then [UeOut.mayAttemptEutra] else [])
            else [])
        ++ emergencyTail cfg s.startCtx q .a
    ((x.1, x.2.1), cmds ++ x.2.2, outs.map .inr)
  | none => ((u, s), [], [])

/-- The SERVICE ACCEPT (clause 5.6.1.4 through the `accept` hook). For cases other
than h) the procedure completes, T3517 stops and the counter is reset. For case h)
the information elements are processed but the procedure stays ongoing and T3517
keeps running: it completes with the indication of the lower layers
(`onChangedToS1Success`; table 10.2.1). -/
@[req "REQ-24501-5.6.1.1-020" "REQ-24501-5.6.1.4.1-001" "REQ-24501-5.6.1.4.1-002"
  "REQ-24501-5.6.1.4.2-031"]
def onAccept (cfg : Config) (u : UeMm) (s : SvcUe) (ies : Bytes) : Step :=
  match s.ongoing with
  | some q =>
    let r := cfg.hooks.accept u s ies
    if q.kind == .h then
      (({ r.ue with serviceRequestAttempts := u.serviceRequestAttempts }, s), r.cmds, r.outs.map .inr)
    else
      let u1 := CounterReset.apply .serviceCompleted r.ue
      let u2 := if state cfg u1 == .serviceRequestInitiated then setState cfg u1 (registeredAgain s.before) else u1
      ((u2, { s with ongoing := none, sent := none, mRetries := 0 }), .stop .t3517 :: r.cmds,
        .inr .accepted :: r.outs.map .inr)
  | none => ((u, s), [], [])

/-- The SERVICE REJECT (clause 5.6.1.5 through the `reject` hook). A handled cause
completes the procedure; the abnormal case i aborts it. -/
@[req "REQ-24501-5.6.1.1-021" "REQ-24501-5.6.1.5-023" "REQ-24501-5.6.1.5-200"
  "REQ-24501-5.6.1.6-001" "REQ-24501-5.6.1.6A-001" "REQ-24501-5.6.1.7-048" "REQ-24501-5.6.1.7-049"]
def onReject (cfg : Config) (u : UeMm) (s : SvcUe) (cause : Nat) (ies : Bytes) : Step :=
  match s.ongoing with
  | some q =>
    let r := cfg.hooks.reject u s cause ies
    match r.kind with
    | .discarded => ((u, s), [], [])
    | .handled =>
      let u1 := CounterReset.apply .serviceRejected r.ue
      let u2 := if state cfg u1 == .serviceRequestInitiated then setState cfg u1 (registeredAgain s.before) else u1
      ((u2, { s with ongoing := none, sent := none, mRetries := 0 }), .stop .t3517 :: r.cmds,
        .inr (.rejected cause) :: r.outs.map .inr)
    | .abnormal =>
      let u1 := setState cfg (CounterReset.apply .serviceRejected r.ue) (registeredAgain s.before)
      let esf := (s.sent.map Content.isEsFallback).getD false
      let tail : List UeOut := if esf then emergencyTail cfg s.startCtx q .other else []
      ((u1, { s with ongoing := none, sent := none }), .stop .t3517 :: r.cmds,
        .inr (.rejected cause) :: .inr .releaseLocally :: (r.outs ++ tail).map .inr)
  | none => ((u, s), [], [])

/-- The registration procedure for mobility and periodic registration update has
completed: the attempt counter is reset (clause 5.6.1.1). -/
@[req "REQ-24501-5.6.1.1-019"]
def onRegistrationCompleted (u : UeMm) (s : SvcUe) : Step :=
  ((CounterReset.apply .registrationCompleted u, s), [], [])

/-- The UE has moved to 5GMM-DEREGISTERED: the attempt counter is reset (clause 5.6.1.1)
and a pending request ends (T3517 stopped). -/
@[req "REQ-24501-5.6.1.1-022"]
def onDeregistered (u : UeMm) (s : SvcUe) : Step :=
  let u1 := CounterReset.apply .deregistered u
  match s.ongoing with
  | some _ => ((u1, { s with ongoing := none, sent := none, blocked := none, waitingBarring := none, mRetries := 0 }), [.stop .t3517], [])
  | none => ((u1, s), [], [])

/-- Complete the procedure locally (indication from the lower layers): stop T3517, reset
the attempt counter, enter 5GMM-REGISTERED (the substate before). -/
def completeLocally (cfg : Config) (u : UeMm) (s : SvcUe) : Step :=
  match s.ongoing with
  | some _ =>
    ((CounterReset.apply .serviceCompleted (setState cfg u (registeredAgain s.before)),
      { s with ongoing := none, sent := none, mRetries := 0 }), [.stop .t3517], [.inr .accepted])
  | none => ((u, s), [], [])

/-- The indication from the lower layers that the UE has changed to S1 mode or to E-UTRA
connected to 5GCN is successful completion of the procedure; T3517 stops. A UE in
single-registration mode that has changed to S1 mode disables the N1 mode capability for
3GPP access (clauses 5.6.1.4.1 and 5.6.1.4.2). Only for case h: the text is under "For case
h) in clause 5.6.1.1"; for any other case the indication does not complete the procedure. -/
@[req "REQ-24501-5.6.1.4.1-003" "REQ-24501-5.6.1.4.1-004" "REQ-24501-5.6.1.4.2-057"
  "REQ-24501-5.6.1.4.2-058"]
def onChangedToS1Success (cfg : Config) (u : UeMm) (s : SvcUe) : Step :=
  match s.ongoing with
  | some q =>
    if q.kind == .h then
      let x := completeLocally cfg u s
      (x.1, x.2.1, x.2.2 ++ (if cfg.singleRegistration then [.inr .disableN1] else []))
    else ((u, s), [], [])
  | none => ((u, s), [], [])

/-- For case d the indication from the lower layers that the RRC connection has been
released is successful completion of the procedure (clause 5.6.1.4.2). -/
@[req "REQ-24501-5.6.1.4.2-047" "REQ-24501-5.6.1.4.2-048"]
def onRrcReleasedCaseD (cfg : Config) (u : UeMm) (s : SvcUe) : Step :=
  match s.ongoing with
  | some q => if q.kind == .d then completeLocally cfg u s else ((u, s), [], [])
  | none => ((u, s), [], [])

/-- Clause 5.6.1.6A: the UE operating in single-registration mode has changed to S1
mode. -/
@[req "REQ-24501-5.6.1.6A-005"]
def onChangedToS1 (cfg : Config) (u : UeMm) (s : SvcUe) : Step :=
  ((u, s), [], if cfg.singleRegistration then [.inr .disableN1] else [])

/-- The UE handler: dispatches each event to its function above. -/
def ueHandle (cfg : Config) (tc : TCtx UeTimer) (s : UeMm × SvcUe) :
    TEvent (Dl ⊕ UeIn) UeTimer → Step
  | .input (.inr (.trigger q c)) => onTrigger cfg tc s.1 s.2 q c
  | .input (.inr (.startConditions c)) => onStartConditions cfg tc s.1 s.2 c
  | .input (.inr (.barred b cat sent)) => onBarred cfg s.1 s.2 b cat sent
  | .input (.inr (.timerEnded t c)) => onTimerEnded cfg tc s.1 s.2 t c
  | .input (.inr .barringAlleviated) => onBarringAlleviated cfg tc s.1 s.2
  | .input (.inr .lowerLayerFailure) => onLowerLayerFailure cfg s.1 s.2
  | .input (.inr .registrationTriggered) => onRegistrationTriggered cfg s.1 s.2
  | .input (.inr .switchOff) => onSwitchOff cfg s.1 s.2
  | .input (.inr (.deregistrationRequest same)) => onDeregistrationRequest cfg s.1 s.2 same
  | .input (.inr (.transmissionFailure tc' inl)) => onTransmissionFailure cfg s.1 s.2 tc' inl
  | .input (.inr (.notificationRrcInactive q c)) => onNotificationRrcInactive cfg tc s.1 s.2 q c
  | .input (.inr (.localizedAccessLost r p)) => onLocalizedAccessLost cfg s.1 s.2 r p
  | .input (.inr (.emergencyPreempt q c)) => onEmergencyPreempt cfg tc s.1 s.2 q c
  | .input (.inr .authenticationReject) => onAuthenticationReject cfg s.1 s.2
  | .input (.inr .changedToS1Mode) => onChangedToS1 cfg s.1 s.2
  | .input (.inr .changedToS1Success) => onChangedToS1Success cfg s.1 s.2
  | .input (.inr .rrcReleasedCaseD) => onRrcReleasedCaseD cfg s.1 s.2
  | .input (.inr .registrationCompleted) => onRegistrationCompleted s.1 s.2
  | .input (.inr .deregistered) => onDeregistered s.1 s.2
  | .input (.inl (.accept ies)) => onAccept cfg s.1 s.2 ies
  | .input (.inl (.reject cause ies)) => onReject cfg s.1 s.2 cause ies
  | .expiry .t3517 => onT3517 cfg s.1 s.2
  | .expiry .t3525 => onStartConditions cfg tc s.1 s.2 s.2.startCtx
  | .expiry _ => ((s.1, s.2), [], [])

/-- The UE as a timed machine over the UE's 5GMM context and the procedure state. -/
def ue (cfg : Config) (u0 : UeMm) : TimedMachine (UeMm × SvcUe) (Dl ⊕ UeIn) (Ul ⊕ UeOut) UeTimer :=
  { init := (u0, {}), handle := ueHandle cfg }

end FiveGLean.TS24501.MM.Svc
