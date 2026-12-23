/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.SvcCore

/-!
# TS 24.501 clauses 5.6.1.2 and 5.6.1.3: initiation of the service request procedure

* `serviceRequest`: the SERVICE REQUEST of clause 5.6.1.2.1: the service type for
  every case of clause 5.6.1.1, the Uplink data status, Allowed PDU session
  status and PDU session status IEs (with the always-on, LADN, NS-AoS and
  non-allowed area rules), the UE request type and Paging restriction IEs of the
  MUSIM cases, the NAS message container and the 5G-S-TMSI.
* `cpServiceRequest`: the CONTROL PLANE SERVICE REQUEST of clause 5.6.1.2.2: the
  control plane service type, the CIoT small data container or the payload
  container, the Uplink data status and the Allowed PDU session status IEs.
* `requestHook`: the `Hooks.request` implementation of `SvcCore`; the start
  conditions, T3517, T3346 and barring checks are in `SvcCore` (`refusal`,
  `ueHandle`).
* `amfOnRequest`: clause 5.6.1.3, the AMF on receipt of the request.

"May" choices (the PDU session status IE, the paging restriction preference, the
release of the NAS signalling connection of case m) are fields of `Req`.
-/

namespace FiveGLean.TS24501.MM.Svc.Request

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Svc
open FiveGLean.TS24501.IE.Mm2 (ServiceType)
open FiveGLean.TS24501.IE.Mm1 (ControlPlaneServiceType)

/-! ## The IEs of the request -/

/-- The Uplink data status IE of a SERVICE REQUEST: absent for case h, cases o and
p, case m when the release of the NAS signalling connection is requested, and
elevated signalling in a non-allowed area; otherwise present when it indicates a
PDU session. -/
@[req "REQ-24501-5.6.1.2.1-008" "REQ-24501-5.6.1.2.1-012" "REQ-24501-5.6.1.2.1-018"
  "REQ-24501-5.6.1.2.1-027" "REQ-24501-5.6.1.2.1-039" "REQ-24501-5.6.1.2.1-040"
  "REQ-24501-8.2.16.2-001"]
def uplinkDataStatus (q : Req) : Option (List Nat) :=
  if q.kind == .h || q.kind == .o || q.kind == .p || (q.kind == .m && q.releaseRequest)
      || (q.kind == .c && q.restrictedArea && q.elevatedSignalling) then none
  else
    let l := (ulSessions q).map (·.id)
    if l.isEmpty then none else some l

/-- The PDU sessions of the other access that the UE allows to be re-established
over 3GPP access: those whose S-NSSAI is allowed here, not blocked by the PS data off
status, and allowed in the area (clause 5.3.5.2). -/
@[req "REQ-24501-5.6.1.2.1-006" "REQ-24501-5.6.1.2.1-010" "REQ-24501-5.6.1.2.1-013"
  "REQ-24501-5.6.1.2.1-014" "REQ-24501-5.6.1.2.2-006" "REQ-24501-5.6.1.2.2-007"
  "REQ-24501-5.6.1.2.2-008" "REQ-24501-5.6.1.2.2-005"]
def allowedSessions (q : Req) : List Nat :=
  (q.altSessions.filter fun p =>
    p.allowedOn3gpp && !p.psDataOffBlocks && (!q.restrictedArea || p.areaAllowed)).map (·.id)

/-- The Allowed PDU session status IE of a SERVICE REQUEST: case a when the paging
request includes an indication for non-3GPP access, case b always; not for cases o
and p. -/
@[req "REQ-24501-5.6.1.2.1-005" "REQ-24501-5.6.1.2.1-009" "REQ-24501-8.2.16.4-001"]
def allowedStatus (q : Req) : Option (List Nat) :=
  match q.kind with
  | .a => if q.pagingNonThreeGpp then some (allowedSessions q) else none
  | .b => some (allowedSessions q)
  | _ => none

/-- The PDU session status IE (the UE's choice): the single access PDU sessions not in
5GSM state PDU SESSION INACTIVE and the MA PDU sessions with user-plane resources on
this access. -/
@[req "REQ-24501-5.6.1.2.1-051" "REQ-24501-5.6.1.2.1-052" "REQ-24501-5.6.1.2.1-053"
  "REQ-24501-5.6.1.2.2-038" "REQ-24501-8.2.16.3-001" "REQ-24501-8.2.30.6-001"]
def pduSessionStatus (q : Req) : Option (List Nat) :=
  if q.includePduSessionStatus then
    some ((q.sessions.filter fun p => p.sameAccess && p.active && (!p.ma || p.maUpOnThisAccess)).map (·.id))
  else none

/-- The UE request type IE: case o (release), case p (rejection of paging), case m
when the UE requests the release at the same time. -/
@[req "REQ-24501-5.6.1.2.1-038" "REQ-24501-5.6.1.2.1-041" "REQ-24501-5.6.1.2.1-042"
  "REQ-24501-5.6.1.2.2-029" "REQ-24501-5.6.1.2.2-030" "REQ-24501-5.6.1.2.2-034"
  "REQ-24501-8.2.16.6-001" "REQ-24501-8.2.30.12-001"]
def ueRequestType (q : Req) : Option UeRequestType :=
  match q.kind with
  | .o => some .nasSignallingConnectionRelease
  | .p => some .rejectionOfPaging
  | .m => if q.releaseRequest then some .nasSignallingConnectionRelease else none
  | _ => none

/-- The Paging restriction IE: only cases o and p, with the UE's preference; never
for case m. -/
@[req "REQ-24501-5.6.1.2.1-043" "REQ-24501-5.6.1.2.2-031" "REQ-24501-5.6.1.2.1-037"
  "REQ-24501-5.6.1.2.2-033"]
def pagingRestriction (q : Req) : Option FiveGLean.TS24501.IE.Mm3.PagingRestriction :=
  if q.kind == .o || q.kind == .p then q.pagingPreference else none

/-! ## SERVICE REQUEST -/

/-- The service type of a SERVICE REQUEST (clause 5.6.1.2.1), for every case. A
UE configured for high priority access uses "high priority access" for the cases
of the list; case m is listed there but its own sentence says "signalling": the
sentence for case m wins unless `Req.mHighPriorityAccess`. In a non-allowed area the
signalling to indicate a change of the PS data off status is "elevated signalling"
(that sentence has no exception for high priority access). -/
@[req "REQ-24501-5.6.1.2.1-003" "REQ-24501-5.6.1.2.1-004" "REQ-24501-5.6.1.2.1-016"
  "REQ-24501-5.6.1.2.1-017" "REQ-24501-5.6.1.2.1-021" "REQ-24501-5.6.1.2.1-022"
  "REQ-24501-5.6.1.2.1-024" "REQ-24501-5.6.1.2.1-025" "REQ-24501-5.6.1.2.1-028"
  "REQ-24501-5.6.1.2.1-029" "REQ-24501-5.6.1.2.1-030" "REQ-24501-5.6.1.2.1-032"
  "REQ-24501-5.6.1.2.1-033" "REQ-24501-5.6.1.2.1-034" "REQ-24501-5.6.1.2.1-035"
  "REQ-24501-5.6.1.2.1-036"]
def serviceTypeOf (q : Req) : ServiceType :=
  match q.kind with
  | .a | .b | .g | .p => .mobileTerminatedServices
  | .h => .emergencyServicesFallback
  | .o => .signalling
  | kd =>
    if kd == .c && q.restrictedArea && q.elevatedSignalling then .elevatedSignalling
    else if q.highPriority && kd.hpaApplies && (kd != .m || q.mHighPriorityAccess) then .highPriorityAccess
    else
      match kd with
      | .c => if q.emergencyUpper then .emergencyServices else .signalling
      | .d | .e | .j | .k => if emergencyIndicated q then .emergencyServices else .data
      | .f => if (pendingSessions q).isEmpty then .signalling else .data
      | .i => if q.pendingEmergencyRequestType then .emergencyServices else .signalling
      | .m => .signalling
      | _ => if emergencyIndicated q then .emergencyServices else .signalling

/-- The SERVICE REQUEST message (clause 5.6.1.2.1). -/
@[req "REQ-24501-5.6.1.2.1-002" "REQ-24501-5.6.1.2.1-044" "REQ-24501-8.2.16.5-001"]
def serviceRequest (q : Req) : Content :=
  { cp := false
    serviceType := some (serviceTypeOf q)
    uplinkDataStatus := uplinkDataStatus q
    allowedPduSessionStatus := allowedStatus q
    pduSessionStatus := pduSessionStatus q
    ueRequestType := ueRequestType q
    pagingRestriction := pagingRestriction q
    nasMessageContainer := q.idle && q.nonCleartextIes
    stmsi := true }

/-! ## CONTROL PLANE SERVICE REQUEST -/

/-- The sessions of the Uplink data status IE of a CONTROL PLANE SERVICE REQUEST:
the sessions with pending user data via user-plane resources (or active multicast
MBS sessions), no always-on rule. -/
@[req "REQ-24501-5.6.1.2.2-015" "REQ-24501-5.6.1.2.2-019" "REQ-24501-5.6.1.2.2-027"
  "REQ-24501-5.6.1.2.2-036" "REQ-24501-5.6.1.2.2-037"]
def cpUlSessions (q : Req) : List Pdu :=
  q.sessions.filter fun p =>
    usable q p && p.nsOk && (p.pendingData || (q.kind == .j && p.activeBeforeFallback))

/-- The Uplink data status IE of a CONTROL PLANE SERVICE REQUEST: cases a and b with
pending user data via the user plane, cases d, k and j; never for cases h, o, p and
case m with the release request. -/
@[req "REQ-24501-5.6.1.2.2-014" "REQ-24501-5.6.1.2.2-020" "REQ-24501-5.6.1.2.2-028"
  "REQ-24501-5.6.1.2.2-035" "REQ-24501-8.2.30.8-001"]
def cpUplinkDataStatus (q : Req) : Option (List Nat) :=
  let l := (cpUlSessions q).map (·.id)
  match q.kind with
  | .a | .b => if q.upData && !l.isEmpty then some l else none
  | .d | .k | .j => if l.isEmpty then none else some l
  | _ => none

/-- The Allowed PDU session status IE of a CONTROL PLANE SERVICE REQUEST: cases a
and b when the paging request or notification includes an indication for non-3GPP
access type and the UE has a PDU session that is not associated with the control
plane only indication. -/
@[req "REQ-24501-5.6.1.2.2-004"]
def cpAllowedStatus (q : Req) : Option (List Nat) :=
  if (q.kind == .a || q.kind == .b) && q.pagingNonThreeGpp
      && (q.sessions.any (fun p => !p.controlPlaneOnly) || q.altSessions.any (fun p => !p.controlPlaneOnly))
  then some (allowedSessions q) else none

/-- The control plane service type of a CONTROL PLANE SERVICE REQUEST. Case h is only
sent as a CONTROL PLANE SERVICE REQUEST when `Req.esFallbackCp` holds (see `requestOf`).
Clause 5.6.1.2.2 has no sentence for the cases e, f, g, l, la, n and q: the default
"mobile originating request" is a modelling choice. -/
@[req "REQ-24501-5.6.1.2.2-002" "REQ-24501-5.6.1.2.2-010" "REQ-24501-5.6.1.2.2-020" "REQ-24501-5.6.1.2.2-016"
  "REQ-24501-5.6.1.2.2-017" "REQ-24501-5.6.1.2.2-018" "REQ-24501-5.6.1.2.2-021"
  "REQ-24501-5.6.1.2.2-026" "REQ-24501-5.6.1.2.2-032"]
def cpServiceTypeOf (q : Req) : ControlPlaneServiceType :=
  match q.kind with
  | .a | .b | .p => .mobileTerminating
  | .h => .emergencyServicesFallback
  | .c => if q.wbN1 && q.emergencyUpper then .emergencyServices else .mobileOriginating
  | .d | .k => if q.upData && q.sessions.any (fun p => p.emergency && (cpUlSessions q).contains p)
      then .emergencyServices else .mobileOriginating
  | _ => .mobileOriginating

/-- The IEs other than the container: whether the message has another optional IE
(this decides between the CIoT small data container IE and the payload container). -/
def otherOptionalIe (c : Content) : Bool :=
  c.uplinkDataStatus.isSome || c.allowedPduSessionStatus.isSome || c.pduSessionStatus.isSome
    || c.ueRequestType.isSome || c.pagingRestriction.isSome

/-- The container for the data to be sent via the control plane: the CIoT small data
container IE when the data size is at most 254 octets and there is no other optional
IE, otherwise the payload container; the additional information of a location
services message only when the UE has routing information. -/
@[req "REQ-24501-5.6.1.2.2-003" "REQ-24501-5.6.1.2.2-011" "REQ-24501-5.6.1.2.2-012"
  "REQ-24501-5.6.1.2.2-013" "REQ-24501-5.6.1.2.2-022"]
def containerOf (d : CpData) (other : Bool) : Container :=
  let psi : Option Nat := if d.kind == .ciotUserData then some d.psi else none
  if d.size ≤ 254 && !other then
    .small d.kind psi (d.ddx && d.kind != .sms) (if d.kind == .locationServices && d.routingLen > 0 then some d.routingLen else none)
  else .payload d.kind psi (d.kind == .locationServices && d.routingLen > 0)

/-- The CONTROL PLANE SERVICE REQUEST message (clause 5.6.1.2.2). -/
@[req "REQ-24501-5.6.1.2.2-023" "REQ-24501-5.6.1.2.2-024" "REQ-24501-5.6.1.2.2-025"
  "REQ-24501-5.6.1.2.2-022" "REQ-24501-8.2.30.9-001"]
def cpServiceRequest (q : Req) : Content :=
  let base : Content :=
    { cp := true
      cpServiceType := some (cpServiceTypeOf q)
      uplinkDataStatus := cpUplinkDataStatus q
      allowedPduSessionStatus := cpAllowedStatus q
      pduSessionStatus := pduSessionStatus q
      ueRequestType := ueRequestType q
      pagingRestriction := pagingRestriction q
      nasMessageContainer := q.idle && q.nonCleartextIes
      stmsi := true }
  let other := otherOptionalIe base
  match q.kind, q.pendingPayload, q.cpData with
  | .i, none, _ => { base with nasMessageContainer := base.nasMessageContainer || other }
  | .i, some _, some d => { base with ciot := some (containerOf d other) }
  | .i, some _, none => base
  | _, _, some d => { base with ciot := some (containerOf d other) }
  | _, _, none => base

/-- The request of the procedure: a CONTROL PLANE SERVICE REQUEST for a UE using
control plane CIoT 5GS optimization, a SERVICE REQUEST otherwise. For case h the
CONTROL PLANE SERVICE REQUEST is only sent in WB-N1 mode without a PDU session
associated with the control plane only indication (clause 5.6.1.2.2); the text does not
say what the UE sends otherwise, the model sends the SERVICE REQUEST of clause 5.6.1.2.1. -/
def requestOf (q : Req) : Content :=
  if q.cp && (q.kind != .h || q.esFallbackCp) then cpServiceRequest q else serviceRequest q

/-- The `Hooks.request` of `SvcCore`: the contents of the request, the UE context
unchanged, no timer command. -/
def requestHook : UeMm → Req → Content × UeMm × List (TimerCmd UeTimer) :=
  fun u q => (requestOf q, u, [])

/-! ## The AMF (clause 5.6.1.3) -/

/-- The common procedures the AMF may initiate on receipt of the request. -/
inductive CommonProc where
  | akaAuthentication
  | eapAuthentication
  deriving DecidableEq, Repr

inductive AmfAction where
  /-- Process the message obtained from the NAS message container (clause 4.4.6). -/
  | processNasContainer
  | initiate (p : CommonProc)
  deriving DecidableEq, Repr

/-- The AMF on receipt of a SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST: it
processes the message in the NAS message container if there is one, and may
initiate a common procedure (the AMF's choice `choice`). -/
@[req "REQ-24501-5.6.1.3-001" "REQ-24501-5.6.1.2.1-054"]
def amfOnRequest (choice : Option CommonProc) (c : Content) : List AmfAction :=
  (if c.nasMessageContainer then [AmfAction.processNasContainer] else [])
    ++ (match choice with | some p => [AmfAction.initiate p] | none => [])

end FiveGLean.TS24501.MM.Svc.Request
