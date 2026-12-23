/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegReject

/-!
# TS 24.501 clause 5.3.5: service area restrictions

The service area restrictions are an allowed area, or a non-allowed area, but
never both (clause 5.3.5.1). The UE stores them (`Restrictions`), derives from
the current TAI whether it is in 5GMM-REGISTERED.NORMAL-SERVICE or
5GMM-REGISTERED.NON-ALLOWED-SERVICE (`substate`), and in the latter state may
initiate only the procedures of `permitted` (clause 5.3.5.2). Wireline access
(clause 5.3.5.3) has its own, smaller table (`permittedWireline`).

Options of the specification (the UE is a high priority access UE and the
network exempts it) are input flags. TAIs are octet strings.
-/

namespace FiveGLean.TS24501.MM.ServiceArea

open FiveGLean.Core FiveGLean.TS24501.MM

/-- A tracking area identity. -/
abbrev Tai := Bytes

/-- The maximum number of tracking areas of an allowed or non-allowed area. -/
def maxTas : Nat := 16

/-- The Service area list IE as the UE receives it: an allowed area, "all TAIs
of the PLMNs in the registration area are allowed", or a non-allowed area. The
network conveys either an allowed or a non-allowed area, never both. -/
inductive AreaIe where
  | allowed (tais : List Tai)
  | allAllowed
  | nonAllowed (tais : List Tai)
  deriving DecidableEq, Repr

/-- What the UE stores: no list (every tracking area of the registered PLMN,
its equivalent PLMNs in the registration area, or the registered SNPN is
allowed), a list of "allowed tracking areas", or a list of "non-allowed
tracking areas". A single value, so that the two lists are never both stored. -/
inductive Restrictions where
  | none
  | allowed (tais : List Tai)
  | nonAllowed (tais : List Tai)
  deriving DecidableEq, Repr

/-- Receiving a Service area list IE during a registration procedure or a
generic UE configuration update procedure: an allowed area replaces the old
allowed list and deletes the non-allowed list; "all TAIs allowed" deletes both
lists; a non-allowed area replaces the old non-allowed list and deletes the
allowed list. -/
@[req "REQ-24501-5.3.5.2-002" "REQ-24501-5.3.5.2-003" "REQ-24501-5.3.5.2-004"
  "REQ-24501-5.3.5.2-005" "REQ-24501-5.3.5.2-006"]
def onAreaIe : AreaIe → Restrictions
  | .allowed l => .allowed l
  | .allAllowed => .none
  | .nonAllowed l => .nonAllowed l

/-- REGISTRATION ACCEPT: without a Service area list IE every tracking area is
allowed and both stored lists are deleted. -/
@[req "REQ-24501-5.3.5.2-001"]
def onRegistrationAccept : Option AreaIe → Restrictions
  | none => .none
  | some ie => onAreaIe ie

/-- CONFIGURATION UPDATE COMMAND: an absent IE leaves the stored restrictions
unchanged (the specification only says what an IE does). -/
@[req "REQ-24501-5.3.5.2-002" "REQ-24501-5.3.5.2-005"]
def onConfigurationUpdate (old : Restrictions) : Option AreaIe → Restrictions
  | none => old
  | some ie => onAreaIe ie

/-- The network side: an area of at most 16 tracking areas (or all TAIs). -/
def AreaIe.valid : AreaIe → Bool
  | .allowed l => l.length ≤ maxTas
  | .allAllowed => true
  | .nonAllowed l => l.length ≤ maxTas

/-- The restrictions apply to the UE unless it is configured for high priority
access and the network exempts it (HPASE). -/
def enforced (hpUe hpExempt : Bool) : Bool := !(hpUe && hpExempt)

/-- The substate the restrictions require, if they require one: the UE is
camped on a cell of the registration area (`inRegArea`) and the current TAI is
(not) in the list. `none` when the restrictions say nothing (outside the
registration area, or the exempted high priority UE). -/
def substate (hpUe hpExempt : Bool) (r : Restrictions) (tai : Tai) (inRegArea : Bool) :
    Option RegSub :=
  if !enforced hpUe hpExempt then none else
  match r with
  | .none => if inRegArea then some .normalService else none
  | .allowed l =>
    if l.contains tai then some .normalService
    else if inRegArea then some .nonAllowedService else none
  | .nonAllowed l =>
    if l.contains tai then some .nonAllowedService
    else if inRegArea then some .normalService else none

/-- Stay in, or enter, the required 5GMM-REGISTERED substate (only from the
substates NORMAL-SERVICE and NON-ALLOWED-SERVICE; other substates are governed
by their own clauses). -/
def applyState (s : UeState) : Option RegSub → UeState
  | none => s
  | some sub =>
    match s with
    | .registered .normalService => .registered sub
    | .registered .nonAllowedService => .registered sub
    | _ => s

/-- The effect of the stored restrictions on a successfully registered UE: the
substate it stays in or enters, and whether it may initiate any 5GMM and 5GSM
procedure (only in 5GMM-REGISTERED.NORMAL-SERVICE). -/
@[req "REQ-24501-5.3.5.2-007" "REQ-24501-5.3.5.2-008" "REQ-24501-5.3.5.2-053"
  "REQ-24501-5.3.5.2-054"]
def areaStep (hpUe hpExempt : Bool) (r : Restrictions) (tai : Tai) (inRegArea : Bool)
    (s : UeState) : UeState × Bool :=
  let s' := applyState s (substate hpUe hpExempt r tai inRegArea)
  (s', match s' with
    | .registered .normalService => true
    | _ => false)

/-! ## What the UE may initiate in 5GMM-REGISTERED.NON-ALLOWED-SERVICE -/

/-- 5GMM-IDLE mode (also with suspend indication) or 5GMM-CONNECTED mode (also
with RRC inactive indication). -/
inductive Conn where
  | idle
  | connected
  deriving DecidableEq, Repr

/-- Which of the two lists is stored (the allowed area and the non-allowed
area have slightly different exceptions). -/
inductive Kind where
  | allowedList
  | nonAllowedList
  deriving DecidableEq, Repr

/-- The purpose of an initiation. -/
inductive Reason where
  | emergency
  | emergencyFallback
  | paging
  | notificationNon3gpp
  | psDataOff
  | sor
  | uePolicy
  | ueParamsUpdate
  | highPriority
  /-- Any other purpose (ordinary user data or signalling). -/
  | other
  deriving DecidableEq, Repr

/-- The payload of a NAS transport procedure. -/
inductive Payload where
  | gsmUeRequested
  | gsmNetworkRequested
  | sms
  | lpp
  | uppCmi
  | slpp
  | locationServices
  | sor
  | uePolicy
  | ueParamsUpdate
  | ciotUserData
  /-- Anything else (for example an LCS payload not listed). -/
  | other
  deriving DecidableEq, Repr

/-- The UE-initiated actions that clause 5.3.5.2 restricts. -/
inductive Act where
  /-- Registration for mobility and periodic registration update with Uplink
  data status IE. -/
  | regUplinkData
  /-- Registration for mobility and periodic registration update with
  Follow-on request indicator "Follow-on request pending". -/
  | regFollowOn
  /-- Service request, or request to the lower layers to resume a suspended
  connection. -/
  | serviceRequest
  /-- Uplink data status IE in SERVICE REQUEST or CONTROL PLANE SERVICE
  REQUEST. -/
  | srUplinkData
  | fiveGsm
  | nasTransport (p : Payload)
  deriving DecidableEq, Repr

/-- Registration with Uplink data status IE: emergency services only. -/
@[req "REQ-24501-5.3.5.2-009" "REQ-24501-5.3.5.2-029" "REQ-24501-5.3.5.2-055"
  "REQ-24501-5.3.5.2-075"]
def permitRegUplink (s : UeState) (r : Reason) : Bool :=
  match s with
  | .registered .nonAllowedService => r == .emergency
  | _ => true

/-- Registration with "Follow-on request pending" (5GMM-IDLE mode only; in
5GMM-CONNECTED mode the clause adds no restriction). -/
@[req "REQ-24501-5.3.5.2-010" "REQ-24501-5.3.5.2-011" "REQ-24501-5.3.5.2-012"
  "REQ-24501-5.3.5.2-013" "REQ-24501-5.3.5.2-014" "REQ-24501-5.3.5.2-015"
  "REQ-24501-5.3.5.2-056" "REQ-24501-5.3.5.2-057" "REQ-24501-5.3.5.2-058"
  "REQ-24501-5.3.5.2-059" "REQ-24501-5.3.5.2-060" "REQ-24501-5.3.5.2-061"]
def permitFollowOn (s : UeState) (c : Conn) (r : Reason) : Bool :=
  match s, c with
  | .registered .nonAllowedService, .idle =>
    r == .emergency || r == .psDataOff || r == .sor || r == .uePolicy || r == .ueParamsUpdate
  | _, _ => true

/-- Service request, or resuming a suspended connection. -/
@[req "REQ-24501-5.3.5.2-016" "REQ-24501-5.3.5.2-017" "REQ-24501-5.3.5.2-018"
  "REQ-24501-5.3.5.2-019" "REQ-24501-5.3.5.2-020" "REQ-24501-5.3.5.2-021"
  "REQ-24501-5.3.5.2-022" "REQ-24501-5.3.5.2-023" "REQ-24501-5.3.5.2-024"
  "REQ-24501-5.3.5.2-030" "REQ-24501-5.3.5.2-031" "REQ-24501-5.3.5.2-032"
  "REQ-24501-5.3.5.2-033" "REQ-24501-5.3.5.2-062" "REQ-24501-5.3.5.2-063"
  "REQ-24501-5.3.5.2-064" "REQ-24501-5.3.5.2-065" "REQ-24501-5.3.5.2-066"
  "REQ-24501-5.3.5.2-067" "REQ-24501-5.3.5.2-068" "REQ-24501-5.3.5.2-069"
  "REQ-24501-5.3.5.2-070" "REQ-24501-5.3.5.2-076" "REQ-24501-5.3.5.2-077"
  "REQ-24501-5.3.5.2-078" "REQ-24501-5.3.5.2-079"]
def permitServiceRequest (s : UeState) (c : Conn) (r : Reason) : Bool :=
  match s, c with
  | .registered .nonAllowedService, .idle =>
    r == .emergency || r == .emergencyFallback || r == .paging || r == .notificationNon3gpp
      || r == .psDataOff || r == .sor || r == .uePolicy || r == .ueParamsUpdate
  | .registered .nonAllowedService, .connected =>
    r == .emergency || r == .emergencyFallback || r == .paging || r == .notificationNon3gpp
  | _, _ => true

/-- Uplink data status IE in SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST:
emergency services only (for the non-allowed list in 5GMM-CONNECTED mode the
text adds high priority access). -/
@[req "REQ-24501-5.3.5.2-025" "REQ-24501-5.3.5.2-034" "REQ-24501-5.3.5.2-071"
  "REQ-24501-5.3.5.2-080"]
def permitSrUplink (s : UeState) (k : Kind) (c : Conn) (r : Reason) : Bool :=
  match s with
  | .registered .nonAllowedService =>
    r == .emergency || (k == .nonAllowedList && c == .connected && r == .highPriority)
  | _ => true

/-- A PDU session, with whether it is the PDU session for emergency services. -/
structure Pdu where
  id : Nat
  emergency : Bool
  deriving DecidableEq, Repr

/-- The PDU sessions with uplink data pending that the UE indicates: for
emergency services only the PDU session for emergency services. -/
@[req "REQ-24501-5.3.5.2-026" "REQ-24501-5.3.5.2-035" "REQ-24501-5.3.5.2-072"
  "REQ-24501-5.3.5.2-081"]
def uplinkPending (s : UeState) (emergencyService : Bool) (pending : List Pdu) : List Pdu :=
  match s with
  | .registered .nonAllowedService =>
    if emergencyService then pending.filter (·.emergency) else pending
  | _ => pending

/-- 5GSM procedures (5GMM-CONNECTED mode): emergency services and a change of
3GPP PS data off UE status. -/
@[req "REQ-24501-5.3.5.2-036" "REQ-24501-5.3.5.2-037" "REQ-24501-5.3.5.2-038"
  "REQ-24501-5.3.5.2-082" "REQ-24501-5.3.5.2-083" "REQ-24501-5.3.5.2-084"]
def permit5gsm (s : UeState) (c : Conn) (r : Reason) : Bool :=
  match s, c with
  | .registered .nonAllowedService, .connected => r == .emergency || r == .psDataOff
  | _, _ => true

/-- NAS transport (5GMM-CONNECTED mode): the listed payloads only; 5GSM
messages of UE-requested procedures only when the 5GSM procedure is itself
allowed. -/
@[req "REQ-24501-5.3.5.2-039" "REQ-24501-5.3.5.2-040" "REQ-24501-5.3.5.2-041"
  "REQ-24501-5.3.5.2-042" "REQ-24501-5.3.5.2-043" "REQ-24501-5.3.5.2-044"
  "REQ-24501-5.3.5.2-045" "REQ-24501-5.3.5.2-046" "REQ-24501-5.3.5.2-047"
  "REQ-24501-5.3.5.2-048" "REQ-24501-5.3.5.2-049" "REQ-24501-5.3.5.2-050"
  "REQ-24501-5.3.5.2-085" "REQ-24501-5.3.5.2-086" "REQ-24501-5.3.5.2-087"
  "REQ-24501-5.3.5.2-088" "REQ-24501-5.3.5.2-089" "REQ-24501-5.3.5.2-090"
  "REQ-24501-5.3.5.2-091" "REQ-24501-5.3.5.2-092" "REQ-24501-5.3.5.2-093"
  "REQ-24501-5.3.5.2-094" "REQ-24501-5.3.5.2-095" "REQ-24501-5.3.5.2-096"]
def permitTransport (s : UeState) (c : Conn) (p : Payload) (r : Reason) : Bool :=
  match s, c with
  | .registered .nonAllowedService, .connected =>
    match p with
    | .gsmUeRequested => permit5gsm s c r
    | .other => false
    | _ => true
  | _, _ => true

/-- Whether the UE may initiate the action with the reason in the state: the
restrictions bite in 5GMM-REGISTERED.NON-ALLOWED-SERVICE only. -/
def mayInitiate (s : UeState) (k : Kind) (c : Conn) : Act → Reason → Bool
  | .regUplinkData, r => permitRegUplink s r
  | .regFollowOn, r => permitFollowOn s c r
  | .serviceRequest, r => permitServiceRequest s c r
  | .srUplinkData, r => permitSrUplink s k c r
  | .fiveGsm, r => permit5gsm s c r
  | .nasTransport p, r => permitTransport s c p r

/-- The Allowed PDU session status IE is included in SERVICE REQUEST, CONTROL
PLANE SERVICE REQUEST or REGISTRATION REQUEST when the UE responds to a paging
(5GMM-IDLE) or a notification (5GMM-CONNECTED) that includes an indication for non-3GPP access type. -/
@[req "REQ-24501-5.3.5.2-027" "REQ-24501-5.3.5.2-051" "REQ-24501-5.3.5.2-073"
  "REQ-24501-5.3.5.2-097"]
def includeAllowedPduStatus (c : Conn) (r : Reason) (nonThreeGppIndication : Bool) : Bool :=
  nonThreeGppIndication && ((c == .idle && r == .paging) || (c == .connected && r == .notificationNon3gpp))

/-- The re-establishment indication of one PDU session in the Allowed PDU
session status IE: in 5GMM-REGISTERED.NON-ALLOWED-SERVICE, with an emergency PDU
session established the UE indicates the sessions it allows (`ueAllows`) and in
all other cases none is allowed. -/
@[req "REQ-24501-5.3.5.2-028" "REQ-24501-5.3.5.2-052" "REQ-24501-5.3.5.2-074"
  "REQ-24501-5.3.5.2-098"]
def allowedStatus (s : UeState) (hasEmergencyPdu : Bool) (ueAllows : Nat → Bool)
    (p : Pdu) : Bool :=
  match s with
  | .registered .nonAllowedService => hasEmergencyPdu && ueAllows p.id
  | _ => ueAllows p.id

/-! ## Erasing and pruning the lists -/

/-- Events that erase the lists. -/
inductive EraseEvent where
  | switchOff
  | usimRemoved
  /-- An entry of the "list of subscriber data" with the SNPN identity of the
  SNPN is updated. -/
  | subscriberEntryUpdated
  deriving DecidableEq, Repr

/-- Every erase event deletes both lists. -/
@[req "REQ-24501-5.3.5.2-099" "REQ-24501-5.3.5.2-100" "REQ-24501-5.3.5.2-101"]
def erase (_ : EraseEvent) (_ : Restrictions) : Restrictions := .none

/-- A tracking area added to a 5GS forbidden tracking areas list is removed from
the stored allowed or non-allowed list. -/
@[req "REQ-24501-5.3.5.2-102"]
def onForbidden (tai : Tai) : Restrictions → Restrictions
  | .none => .none
  | .allowed l => .allowed (l.filter (· != tai))
  | .nonAllowed l => .nonAllowed (l.filter (· != tai))

/-! ## Wireline access (clause 5.3.5.3) -/

/-- The 5GMM cause #28 "Restricted service area" received over wireline access:
in a SERVICE REJECT, in a DL NAS TRANSPORT with "N1 SM information", or as the
PDU session reactivation result error cause of a REGISTRATION ACCEPT. -/
inductive Trigger where
  | serviceReject (cause : Nat)
  | dlNasTransportN1Sm (cause : Nat)
  | regAcceptReactivationError (cause : Nat)
  deriving DecidableEq, Repr

/-- The 5G-RG or the W-AGF starts enforcing the wireline access service area
restrictions on a trigger with cause #28 received over wireline access and enters
5GMM-REGISTERED.NON-ALLOWED-SERVICE. -/
@[req "REQ-24501-5.3.5.3-001"]
def wirelineStart (overWireline : Bool) (enforcing : Bool) (t : Trigger) : Bool × Option RegSub :=
  if !overWireline then (enforcing, none) else
  match t with
  | .serviceReject 28 => (true, some .nonAllowedService)
  | .dlNasTransportN1Sm 28 => (true, some .nonAllowedService)
  | .regAcceptReactivationError 28 => (true, some .nonAllowedService)
  | _ => (enforcing, none)

/-- Wireline reasons: emergency, emergency services fallback, high priority
access. -/
def wirelineReason (r : Reason) : Bool :=
  r == .emergency || r == .emergencyFallback || r == .highPriority

/-- What the 5G-RG or W-AGF may initiate in NON-ALLOWED-SERVICE over wireline
access. -/
@[req "REQ-24501-5.3.5.3-002" "REQ-24501-5.3.5.3-003" "REQ-24501-5.3.5.3-004"
  "REQ-24501-5.3.5.3-005" "REQ-24501-5.3.5.3-006" "REQ-24501-5.3.5.3-007"
  "REQ-24501-5.3.5.3-008" "REQ-24501-5.3.5.3-009" "REQ-24501-5.3.5.3-010"
  "REQ-24501-5.3.5.3-011" "REQ-24501-5.3.5.3-012" "REQ-24501-5.3.5.3-013"]
def permittedWireline (s : UeState) (c : Conn) (a : Act) (r : Reason) : Bool :=
  match s with
  | .registered .nonAllowedService =>
    match a with
    | .regUplinkData =>
      match c with
      | .idle => r == .emergency || r == .highPriority
      | .connected => wirelineReason r
    | .serviceRequest =>
      match c with
      | .idle => wirelineReason r
      | .connected => r == .emergency || r == .highPriority
    | .fiveGsm =>
      match c with
      | .idle => true
      | .connected => r == .emergency || r == .highPriority
    | _ => true
  | _ => true

/-- Events after which the enforcement stops: switch off, removal of the UICC,
another wireline access network. -/
inductive StopEvent where
  | switchOff
  | usimRemoved
  | otherWirelineAccess
  deriving DecidableEq, Repr

/-- The enforcement stops. -/
@[req "REQ-24501-5.3.5.3-014"]
def wirelineStop (_ : StopEvent) (_ : Bool) : Bool := false

end FiveGLean.TS24501.MM.ServiceArea
