/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.State
import FiveGLean.TS24501.MM.Timers

/-!
# TS 24.501 clause 5.3.1: the N1 NAS signalling connection

The 5GMM mode of the UE (5GMM-IDLE, 5GMM-IDLE with suspend indication,
5GMM-CONNECTED, 5GMM-CONNECTED with RRC inactive indication) is kept per access.
Clause 5.3.1 reacts to indications from the lower layers and to events of the
NAS layer; every such event is an explicit input (`In`, `Lower`, `Rx`, `RunEv`),
and every request to the lower layers or to other 5GMM procedures is an output
(`Out`).

* 5.3.1.1 establishment: `establishmentRequested`, `onRrcEstablished`,
  `onAsEstablishedNon3gpp`, `idForLower` (the identity given to the lower layers
  for the routing of the initial NAS message), `estInds`.
* 5.3.1.2 and 5.3.1.4: the fallback indication (`fallbackAct`), the RRC inactive
  indication (`requestRrcConnected`, `inactiveResumeFailed`, ...).
* 5.3.1.3 release: `startsT3540` (cases a to n), `Case.onExpiry`, `runReaction`
  (the behaviour while T3540 runs), `unavailRelease` and the eCall timers.
* 5.3.1.5 suspend and resume (user plane CIoT 5GS optimization), UE and AMF.

`ue` is the UE as a `TimedMachine` over `St` with the timers of `ConnTimer`.
Theorems: `MM/ConnProofs.lean`. Tests: `MM/ConnTests.lean`.
-/

namespace FiveGLean.TS24501.MM.Conn

open FiveGLean.Core FiveGLean.TS24501.MM

/-! ## Modes -/

/-- The 5GMM mode of the UE over one access. `idleSuspend` is 5GMM-IDLE mode with
suspend indication, `connectedInactive` is 5GMM-CONNECTED mode with RRC inactive
indication (clauses 5.3.1.4 and 5.3.1.5). -/
inductive Mode where
  | idle
  | idleSuspend
  | connected
  | connectedInactive
  deriving DecidableEq, Repr

/-- Is the N1 NAS signalling connection considered established? It is also in
5GMM-IDLE mode with suspend indication (clause 5.3.1.5). -/
def Mode.n1Established : Mode → Bool
  | .idle => false
  | _ => true

/-- The initial NAS messages (clause 5.3.1.1). -/
inductive InitMsg where
  | registration
  | deregistration
  | serviceRequest
  | cpServiceRequest
  deriving DecidableEq, Repr

/-- A SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST message. -/
def InitMsg.isServiceRequest : InitMsg → Bool
  | .serviceRequest => true
  | .cpServiceRequest => true
  | _ => false

/-! ## Clause 5.3.1.1: establishment -/

/-- A UE in 5GMM-IDLE mode over 3GPP access that needs to transmit an initial NAS
message requests the lower layers to establish an RRC connection. -/
@[req "REQ-24501-5.3.1.1-001"]
def establishmentRequested : Mode → Bool
  | .idle => true
  | _ => false

/-- Indication from the lower layers that the RRC connection is established: the
N1 NAS signalling connection over 3GPP access is established and the UE enters
5GMM-CONNECTED mode. -/
@[req "REQ-24501-5.3.1.1-002"]
def onRrcEstablished : Mode → Mode
  | .idle => .connected
  | m => m

/-- Over non-3GPP access, on the indication that the access stratum connection is
established, the UE sends an initial NAS message (the flag) and enters
5GMM-CONNECTED mode. -/
@[req "REQ-24501-5.3.1.1-003"]
def onAsEstablishedNon3gpp : Mode → Mode × Bool
  | .idle => (.connected, true)
  | m => (m, false)

/-- The kind of access an initial NAS message is initiated over, for the
selection of the identity given to the lower layers. -/
inductive IdAccess where
  | threeGpp
  | untrustedNon3gpp
  | trustedNon3gpp
  /-- A 5G-RG over wireline access. -/
  | wireline5gRg
  deriving DecidableEq, Repr

/-- What the rules of clause 5.3.1.1 for the identity of the lower layers read. -/
structure IdCtx where
  msg : InitMsg
  acc : IdAccess := .threeGpp
  /-- Rule a): the registration procedure was triggered by a CONFIGURATION UPDATE
  COMMAND that requested registration with no other parameters, with allowed or
  configured NSSAI, or with a network slicing subscription change. -/
  cfgUpdateTriggered : Bool := false
  /-- The UE holds a 5G-GUTI selected as in clauses 5.5.1.2.2 and 5.5.1.3.2 (and,
  where clause 5.3.1.1 requires it, a 4G-GUTI): when it holds none, neither the
  5G-S-TMSI nor the registered GUAMI is provided (3GPP and untrusted non-3GPP
  access), the SUCI is provided over trusted non-3GPP access. -/
  gutiAvailable : Bool := true
  /-- Rule d): no 5G-GUTI from the same PLMN, and the 4G-GUTI is mapped. -/
  mappedFromEps : Bool := false
  /-- The tracking area of the current cell is in the registration area. -/
  taiInRegArea : Bool := true
  deriving DecidableEq, Repr

/-- The identity the UE NAS layer provides to the lower layers. -/
structure IdProvision where
  sTmsi : Bool := false
  guami : Bool := false
  guti : Bool := false
  suci : Bool := false
  mappedFromEps : Bool := false
  deriving DecidableEq, Repr

/-- The identity provided to the lower layers for the routing of the initial NAS
message (rules a to e of clause 5.3.1.1). Rule a) and the rules b), c) for
non-3GPP access never provide the 5G-S-TMSI. Without a 5G-GUTI neither the
5G-S-TMSI nor the GUAMI is provided, except for a mapping from a 4G-GUTI (rule d)
and the SUCI over trusted non-3GPP access. -/
@[req "REQ-24501-5.3.1.1-004" "REQ-24501-5.3.1.1-005" "REQ-24501-5.3.1.1-006"
  "REQ-24501-5.3.1.1-007" "REQ-24501-5.3.1.1-008" "REQ-24501-5.3.1.1-009"
  "REQ-24501-5.3.1.1-010"]
def idForLower (c : IdCtx) : IdProvision :=
  if c.cfgUpdateTriggered then {}
  else if c.msg.isServiceRequest && c.acc != .threeGpp then
    (if c.gutiAvailable then { guami := true }
     else if c.acc == .trustedNon3gpp then { suci := true } else {})
  else if !c.msg.isServiceRequest && c.acc == .untrustedNon3gpp then
    (if c.gutiAvailable then { guami := true } else {})
  else if !c.msg.isServiceRequest && c.acc == .trustedNon3gpp then
    (if c.gutiAvailable then { guti := true } else { suci := true })
  else if !c.msg.isServiceRequest && c.acc == .wireline5gRg then
    (if c.gutiAvailable then { guami := true } else {})
  else if c.mappedFromEps then { guami := true, mappedFromEps := true }
  else if !c.gutiAvailable then {}
  else if c.taiInRegArea then { sTmsi := true } else { guami := true }

/-- What else the UE NAS layer indicates to the lower layers. -/
structure EstCtx where
  /-- The UE operates as an IAB-node (3GPP access, registration or service
  request). -/
  iabNode : Bool := false
  sharedNetwork : Bool := false
  /-- Initial registration for onboarding services in SNPN, or registered for
  onboarding services. -/
  onboarding : Bool := false
  /-- The UE chooses to provide an NSSAI (clause 4.6.2.3; "may"). -/
  provideNssai : Bool := false
  deriving DecidableEq, Repr

structure EstInds where
  iab : Bool
  choosePlmn : Bool
  nssai : Bool
  onboarding : Bool
  deriving DecidableEq, Repr

/-- Indications to the lower layers at the establishment of the connection. The IAB
indication is given only over 3GPP access for a registration or a service request
procedure. -/
@[req "REQ-24501-5.3.1.1-011" "REQ-24501-5.3.1.1-012" "REQ-24501-5.3.1.1-013"
  "REQ-24501-5.3.1.1-014"]
def estInds (c : EstCtx) (acc : IdAccess) (msg : InitMsg) : EstInds :=
  { iab := c.iabNode && acc == .threeGpp && (msg == .registration || msg.isServiceRequest),
    choosePlmn := c.sharedNetwork, nssai := c.provideNssai,
    onboarding := c.onboarding }

/-! ## Clauses 5.3.1.2 and 5.3.1.4: the fallback indication -/

/-- The pending procedure of the UE when a fallback indication arrives. -/
inductive PendProc where
  | none
  | registration
  | serviceRequest
  | deregistration
  /-- A pending NAS procedure other than the three above. -/
  | otherNas
  deriving DecidableEq, Repr

/-- What the reaction to a fallback indication depends on. -/
structure FbCtx where
  pend : PendProc := .none
  /-- Pending uplink user data for PDU sessions with user-plane resources
  already established. -/
  ulData : Bool := false
  /-- The UE was using network resources for 5G ProSe discovery or
  communication over PC5. -/
  prose : Bool := false
  /-- The UE is in a non-allowed area or not in an allowed area (clause 5.3.5). -/
  notAllowedArea : Bool := false
  signallingPending : Bool := false
  emergencyPdu : Bool := false
  highPriority : Bool := false
  /-- The pending message has the UE request type "NAS signalling connection
  release". -/
  reqTypeRelease : Bool := false
  /-- The UE does not support S-NSSAI location validity information, or has not
  received it, or is inside the NS-AoS of the S-NSSAI. -/
  nssaiLocOk : Bool := true
  /-- The pending procedure is a UE-initiated NAS transport with SMS, location
  services message or CIoT user data to send. -/
  nasTransportData : Bool := false
  deriving DecidableEq, Repr

/-- The procedure the UE initiates after the fallback. -/
inductive FbProc where
  | none
  | mobilityRegistration
  | serviceRequest
  /-- Proceed with the pending registration, service request or de-registration. -/
  | pending
  deriving DecidableEq, Repr

/-- The reaction to a fallback indication. -/
structure FbAct where
  enterIdle : Bool
  proc : FbProc
  /-- Include the Uplink data status IE. -/
  ulDataStatus : Bool
  /-- Include the SMS, location services message or CIoT user data in the CONTROL
  PLANE SERVICE REQUEST message (clause 5.3.1.4 only). -/
  includeData : Bool
  /-- The behaviour is the one of clause 5.3.5. -/
  per535 : Bool
  /-- After the service request procedure completes successfully, proceed with the
  pending NAS procedure (a pending procedure other than registration, service
  request or de-registration). -/
  thenPending : Bool := false
  deriving DecidableEq, Repr

/-- The UE behaviour on a fallback indication received in 5GMM-CONNECTED mode
over 3GPP access (clause 5.3.1.2) or with RRC inactive indication (clause
5.3.1.4, the same cases): the UE always enters 5GMM-IDLE mode and then initiates
the procedure that the pending work requires. -/
@[req "REQ-24501-5.3.1.2-001" "REQ-24501-5.3.1.2-002" "REQ-24501-5.3.1.2-003"
  "REQ-24501-5.3.1.2-004" "REQ-24501-5.3.1.2-005" "REQ-24501-5.3.1.2-006"
  "REQ-24501-5.3.1.2-007" "REQ-24501-5.3.1.2-008" "REQ-24501-5.3.1.2-009"
  "REQ-24501-5.3.1.2-010" "REQ-24501-5.3.1.2-011" "REQ-24501-5.3.1.2-012"
  "REQ-24501-5.3.1.2-013" "REQ-24501-5.3.1.2-014" "REQ-24501-5.3.1.2-015"
  "REQ-24501-5.3.1.2-016" "REQ-24501-5.3.1.2-017" "REQ-24501-5.3.1.2-018"
  "REQ-24501-5.3.1.2-019" "REQ-24501-5.3.1.2-020" "REQ-24501-5.3.1.2-021"
  "REQ-24501-5.3.1.2-022"]
def fallbackAct (c : FbCtx) : FbAct :=
  if c.notAllowedArea && !c.signallingPending then
    { enterIdle := true, proc := .mobilityRegistration,
      ulDataStatus := (c.emergencyPdu || c.highPriority) && c.nssaiLocOk,
      includeData := false, per535 := false }
  else if c.notAllowedArea then
    { enterIdle := true, proc := .none, ulDataStatus := false, includeData := false,
      per535 := true }
  else
    match c.pend with
    | .none =>
      if c.ulData || c.prose then
        { enterIdle := true, proc := .serviceRequest, ulDataStatus := c.nssaiLocOk,
          includeData := false, per535 := false }
      else
        { enterIdle := true, proc := .mobilityRegistration, ulDataStatus := c.nssaiLocOk,
          includeData := false, per535 := false }
    | .registration =>
      { enterIdle := true, proc := .pending,
        ulDataStatus := !c.reqTypeRelease && c.nssaiLocOk, includeData := false,
        per535 := false }
    | .serviceRequest =>
      { enterIdle := true, proc := .pending,
        ulDataStatus := !c.reqTypeRelease && c.nssaiLocOk, includeData := false,
        per535 := false }
    | .deregistration =>
      { enterIdle := true, proc := .pending, ulDataStatus := false, includeData := false,
        per535 := false }
    | .otherNas =>
      { enterIdle := true, proc := .serviceRequest, ulDataStatus := c.nssaiLocOk,
        includeData := false, per535 := false, thenPending := true }

/-- The fallback indication in 5GMM-CONNECTED mode with RRC inactive indication:
as `fallbackAct`, and a CONTROL PLANE SERVICE REQUEST message carries the SMS,
location services message or CIoT user data of the UE-initiated NAS transport
procedure that triggered the request to the lower layers. Clause 5.3.1.4 has no
ProSe case: the `prose` fact is ignored. -/
@[req "REQ-24501-5.3.1.4-018" "REQ-24501-5.3.1.4-019" "REQ-24501-5.3.1.4-020"
  "REQ-24501-5.3.1.4-021" "REQ-24501-5.3.1.4-022" "REQ-24501-5.3.1.4-023"
  "REQ-24501-5.3.1.4-024" "REQ-24501-5.3.1.4-025" "REQ-24501-5.3.1.4-026"
  "REQ-24501-5.3.1.4-027" "REQ-24501-5.3.1.4-028" "REQ-24501-5.3.1.4-029"
  "REQ-24501-5.3.1.4-030" "REQ-24501-5.3.1.4-031" "REQ-24501-5.3.1.4-032"]
def fallbackInactive (c : FbCtx) : FbAct :=
  let a := fallbackAct { c with prose := false }
  { a with includeData := c.nasTransportData && a.proc == .serviceRequest }

/-! ## Clause 5.3.1.4: 5GMM-CONNECTED mode with RRC inactive indication -/

/-- In 5GMM-CONNECTED mode with RRC inactive indication the UE applies the
mobility restrictions and performs the PLMN selection procedures as in
5GMM-IDLE mode. -/
@[req "REQ-24501-5.3.1.4-001" "REQ-24501-5.3.1.4-002"]
def appliesIdleModeRules : Mode → Bool
  | .idle => true
  | .idleSuspend => true
  | .connectedInactive => true
  | .connected => false

/-- The triggers of the request to the lower layers to transition to
RRC_CONNECTED (cases a to e). -/
inductive InactiveTrigger where
  /-- a): a procedure that requires sending a NAS message other than a
  REGISTRATION REQUEST with the NG-RAN-RCU bit set. -/
  | nasMessage
  /-- b): an uplink user data packet for a PDU session with suspended
  user-plane resources. -/
  | ulDataSuspended
  | prose
  | v2x
  | a2x
  deriving DecidableEq, Repr

/-- The S-NSSAI conditions on the PDU session that is the trigger. -/
structure Gate where
  /-- The PDU session is associated with an S-NSSAI of the partially allowed
  NSSAI. -/
  partiallyAllowed : Bool := false
  /-- The current TA is in the list of TAs where the S-NSSAI is allowed. -/
  taAllowed : Bool := true
  /-- The UE supports S-NSSAI location validity information and the S-NSSAI has
  such information. -/
  locValidity : Bool := false
  /-- The current cell (UE) is in the NS-AoS of the S-NSSAI. -/
  inNsAos : Bool := true
  deriving DecidableEq, Repr

/-- Does the UE request the lower layers to transition to RRC_CONNECTED? Cases a
and b only when the S-NSSAI conditions are met. -/
@[req "REQ-24501-5.3.1.4-006" "REQ-24501-5.3.1.4-007" "REQ-24501-5.3.1.4-008"
  "REQ-24501-5.3.1.4-009" "REQ-24501-5.3.1.4-010"]
def requestRrcConnected (t : InactiveTrigger) (g : Gate) : Bool :=
  match t with
  | .nasMessage => (!g.partiallyAllowed || g.taAllowed) && (!g.locValidity || g.inNsAos)
  | .ulDataSuspended => (!g.partiallyAllowed || g.taAllowed) && (!g.locValidity || g.inNsAos)
  | _ => true

/-- Upon the indication that the RRC connection has been suspended, 5GMM-CONNECTED
mode becomes 5GMM-CONNECTED mode with RRC inactive indication, and the UE in that
mode stays in it. -/
@[req "REQ-24501-5.3.1.4-003" "REQ-24501-5.3.1.4-016"]
def onSuspended : Mode → Mode
  | .connected => .connectedInactive
  | m => m

/-- On the suspension indication in 5GMM-CONNECTED mode with RRC inactive
indication, the UE re-initiates a pending procedure that had triggered the request
to the lower layers (if still needed). -/
@[req "REQ-24501-5.3.1.4-017"]
def reinitiateAfterSuspend (m : Mode) (requestPending : Bool) : Bool :=
  m == .connectedInactive && requestPending

/-- Upon the indication that the UE has transitioned to RRC_CONNECTED state. -/
@[req "REQ-24501-5.3.1.4-012"]
def onRrcConnectedState : Mode → Mode
  | .connectedInactive => .connected
  | m => m

/-- Selecting a PLMN or SNPN that is not equivalent to the registered one triggers
the transition to 5GMM-IDLE mode; entering an equivalent one does not. -/
@[req "REQ-24501-5.3.1.4-013" "REQ-24501-5.3.1.4-014"]
def plmnSelected (equivalent : Bool) : Mode → Mode
  | .connectedInactive => if equivalent then .connectedInactive else .idle
  | m => m

/-- A REFRESH command from the UICC (clause 5.4.5.3.3). -/
@[req "REQ-24501-5.3.1.4-015"]
def onUiccRefresh : Mode → Mode
  | .connectedInactive => .idle
  | m => m

/-- A trigger to send a REGISTRATION REQUEST message with the NG-RAN-RCU bit set to
"UE radio capability update needed" moves the UE from 5GMM-CONNECTED mode with RRC
inactive indication (and from 5GMM-IDLE mode with suspend indication, clause
5.3.1.5) to 5GMM-IDLE mode. -/
@[req "REQ-24501-5.3.1.4-011"]
def onRadioCapUpdate : Mode → Mode
  | .connectedInactive => .idle
  | .idleSuspend => .idle
  | m => m

/-- The indications of access barring that the lower layers give when the
resumption of the RRC connection has failed. -/
inductive BarringKind where
  | allExceptCat0And2
  | allExceptCat0
  | other
  deriving DecidableEq, Repr

/-- What the UE does when the resumption of the RRC connection failed in
5GMM-CONNECTED mode with RRC inactive indication. -/
inductive ResumeFailAct where
  | stay
  | idleThen (p : FbProc)
  deriving DecidableEq, Repr

/-- Resume failure with RRC inactive indication: with the two access barring
indications the UE stays; otherwise it enters 5GMM-IDLE mode and recovers the N1
NAS signalling connection by a mobility registration update (no pending uplink
data) or by a service request procedure (pending data or other NAS procedure). -/
@[req "REQ-24501-5.3.1.4-033" "REQ-24501-5.3.1.4-034" "REQ-24501-5.3.1.4-035"
  "REQ-24501-5.3.1.4-036" "REQ-24501-5.3.1.4-037" "REQ-24501-5.3.1.4-038"]
def inactiveResumeFailed (b : BarringKind) (c : FbCtx) : ResumeFailAct :=
  match b with
  | .allExceptCat0And2 => .stay
  | .allExceptCat0 => .stay
  | .other =>
    if c.ulData || c.pend == .otherNas then .idleThen .serviceRequest
    else .idleThen .mobilityRegistration

/-- Transition to 5GMM-IDLE mode on the indication of the transition from
RRC_INACTIVE to RRC_IDLE, or of the cell selection to E-UTRAN or another RAT. -/
@[req "REQ-24501-5.3.1.4-039" "REQ-24501-5.3.1.4-040" "REQ-24501-5.3.1.4-041"]
def onInactiveToIdle : Mode → Mode
  | .connectedInactive => .idle
  | m => m

/-- After the cell selection of a different RAT the UE initiates the registration
procedure for mobility registration update. -/
@[req "REQ-24501-5.3.1.4-042"]
def reselectOtherRatProc : FbProc := .mobilityRegistration

/-- After the transition from RRC_INACTIVE to RRC_IDLE with
5GMM-REGISTERED.LIMITED-SERVICE entered (`armed`, see `St.limitedArmed`), the UE
registers (mobility registration update) upon entering NORMAL-SERVICE if there is
nothing pending. -/
@[req "REQ-24501-5.3.1.4-043"]
def limitedServiceRecovery (armed : Bool) (s : UeState) (nothingPending : Bool) : Bool :=
  armed && s == .registered .normalService && nothingPending

/-- Reaction to RAN paging in 5GMM-CONNECTED mode with RRC inactive indication. A
MUSIM UE that decides not to respond may reject the paging by a service request
with request type "NAS signalling connection release" and may include its paging
restriction preferences (both are options, hence parameters). -/
@[req "REQ-24501-5.3.1.4-044" "REQ-24501-5.3.1.4-045"]
def ranPagingReject (musimDecidesNotToRespond : Bool) (rejectOption : Bool) : Bool :=
  musimDecidesNotToRespond && rejectOption

/-- AMF paging indication: the UE enters 5GMM-IDLE mode and handles the paging as
in clause 5.6.1. -/
@[req "REQ-24501-5.3.1.4-046"]
def onAmfPaging : Mode → Mode
  | .connectedInactive => .idle
  | m => m

/-- A change of the RAN timing synchronization status, for a UE that supports the
reconnection and was requested to reconnect (`St.reconnectRequested`): it requests
the lower layers to transition to RRC_CONNECTED. -/
@[req "REQ-24501-5.3.1.4-047"]
def timingSyncReconnect (supported requestedToReconnect : Bool) : Mode → Bool
  | .connectedInactive => supported && requestedToReconnect
  | _ => false

/-! ## Clause 5.3.1.5: suspend and resume -/

/-- Idle suspend indication: 5GMM-IDLE mode with suspend indication; the N1 NAS
signalling connection is not considered released and the secure exchange of NAS
messages is not terminated. -/
@[req "REQ-24501-5.3.1.5-001"]
def onIdleSuspend : Mode → Mode
  | .connected => .idleSuspend
  | m => m

/-- The pending initial NAS message of the UE. -/
structure PendMsg where
  msg : InitMsg
  /-- SERVICE REQUEST with service type "emergency services fallback". -/
  emergencyFallback : Bool := false
  /-- The NAS message container IE is included. -/
  hasNasContainer : Bool := false
  /-- The CIoT small data container IE is included. -/
  hasCiotData : Bool := false
  deriving DecidableEq, Repr

/-- When the RRC connection is resumed, a pending SERVICE REQUEST (other than
emergency services fallback) without NAS message container, or a pending CONTROL
PLANE SERVICE REQUEST with neither CIoT small data container nor NAS message
container, is not sent. -/
@[req "REQ-24501-5.3.1.5-003" "REQ-24501-5.3.1.5-004" "REQ-24501-5.3.1.5-005"]
def resumeDrops (p : PendMsg) : Bool :=
  match p.msg with
  | .serviceRequest => !p.emergencyFallback && !p.hasNasContainer
  | .cpServiceRequest => !p.hasCiotData && !p.hasNasContainer
  | _ => false

/-- The action upon the trigger of a procedure using an initial NAS message in
5GMM-IDLE mode with suspend indication: for the registration with the NG-RAN-RCU
bit the UE enters 5GMM-IDLE mode without suspend indication; otherwise it
requests the lower layers to resume the RRC connection. -/
@[req "REQ-24501-5.3.1.5-002"]
def triggerInSuspend (rcuRegistration : Bool) : Mode × Bool :=
  if rcuRegistration then (.idle, false) else (.idleSuspend, true)

/-- RRC connection resumed: 5GMM-CONNECTED mode. -/
def onResumed : Mode → Mode
  | .idleSuspend => .connected
  | .connectedInactive => .connected
  | m => m

/-- Fallback at the RRC connection resume: 5GMM-IDLE mode without suspend
indication; the pending initial NAS message is sent as if the RRC connection
establishment had been requested. -/
@[req "REQ-24501-5.3.1.5-006"]
def onResumeFallback : Mode → Mode
  | .idleSuspend => .idle
  | m => m

/-- The RRC connection resume has failed: 5GMM-IDLE mode with suspend indication if
the lower layers indicate that the connection is suspended, without otherwise; the
ongoing NAS procedure is restarted if required. -/
@[req "REQ-24501-5.3.1.5-007" "REQ-24501-5.3.1.5-008"]
def onResumeFailed (lowerSuspended : Bool) : Mode → Mode
  | .idleSuspend => if lowerSuspended then .idleSuspend else .idle
  | m => m

/-- The mode of the AMF over an access (clause 5.3.1.5, network side). -/
inductive AmfMode where
  | idle
  | idleSuspend
  | connected
  deriving DecidableEq, Repr

/-- Idle suspend indication at the AMF: 5GMM-IDLE mode with suspend indication, the
N1 NAS signalling connection is not considered released. -/
@[req "REQ-24501-5.3.1.5-009"]
def AmfMode.onIdleSuspend : AmfMode → AmfMode
  | .connected => .idleSuspend
  | m => m

/-- The AMF is informed of an NGAP UE context resume request or path switch request
while in 5GMM-IDLE mode with suspend indication: 5GMM-CONNECTED mode. -/
@[req "REQ-24501-5.3.1.5-010"]
def AmfMode.onResume : AmfMode → AmfMode
  | .idleSuspend => .connected
  | m => m

/-- Is the N1 NAS signalling connection of the AMF considered established? -/
def AmfMode.n1Established : AmfMode → Bool
  | .idle => false
  | _ => true

/-! ## Clause 5.3.1.3: release, and the timer T3540 -/

/-- The timers of the machine of clause 5.3.1: T3540, and the timers started or
restarted when the connection is released or suspended: T3444 (eCall over IMS),
T3445 (test or terminal reconfiguration call) and T3447 (service gap control,
clause 5.3.17). -/
inductive ConnTimer where
  | t3540
  | t3444
  | t3445
  | t3447
  deriving DecidableEq, Repr

instance : Enum ConnTimer where
  all := [.t3540, .t3444, .t3445, .t3447]
  complete t := by cases t <;> simp
  nodup := by decide

/-- The cases a) to n) of clause 5.3.1.3 in which the UE starts T3540 to allow the
network to release the N1 NAS signalling connection. -/
inductive Case where
  | a | a1 | b | b1 | c | d | e | f | g | h | i | j | k | l | m | n
  deriving DecidableEq, Repr

/-- What the UE does when T3540 expires. -/
inductive ExpiryAct where
  /-- Locally release the established N1 NAS signalling connection. -/
  | release
  /-- Release, then initiate the registration procedure (cases c and d; clause
  5.5.1.3 or 5.6.1.5). -/
  | releaseThenRegistration
  /-- Release and perform a new registration procedure (case e, clause 5.5.1.3.2). -/
  | releaseThenNewRegistration
  /-- Release and initiate the registration procedure of clause 5.5.1.2.2 (case l). -/
  | releaseThenInitialRegistration
  deriving DecidableEq, Repr

/-- The action upon expiry of T3540, by case. -/
@[req "REQ-24501-5.3.1.3-054" "REQ-24501-5.3.1.3-055" "REQ-24501-5.3.1.3-056"
  "REQ-24501-5.3.1.3-057"]
def Case.onExpiry : Case → ExpiryAct
  | .c => .releaseThenRegistration
  | .d => .releaseThenRegistration
  | .e => .releaseThenNewRegistration
  | .l => .releaseThenInitialRegistration
  | _ => .release

/-- The 5GMM cause values of case a). -/
@[req "REQ-24501-5.3.1.3-005"]
def causeStartsT3540 (cause : Nat) (abnormal : Bool) : Bool :=
  [7, 11, 12, 13, 15, 27, 31, 62, 72, 73, 74, 75, 76, 78, 80].contains cause && !abnormal

/-- Facts of the REGISTRATION ACCEPT and of the REGISTRATION REQUEST that case b)
reads. -/
structure RegAcceptFacts where
  /-- The accept includes the Pending NSSAI IE or the UE radio capability ID
  deletion indication IE. -/
  pendingNssaiOrRcidDel : Bool := false
  followOnNone : Bool := true
  ulDataIncluded : Bool := false
  /-- The accept indicates that user-plane resources of PDU sessions are to be
  re-established. -/
  acceptReestablishes : Bool := false
  allowedPsiIncluded : Bool := false
  idleInitiated : Bool := true
  reqTypeRelease : Bool := false
  nwSupportsRelease : Bool := false
  /-- The user-plane resources for PDU sessions have been set up. -/
  upSetUp : Bool := false
  needV2x : Bool := false
  needProse : Bool := false
  needA2x : Bool := false
  deriving DecidableEq, Repr

/-- Case b): all ten conditions on the REGISTRATION ACCEPT hold (UE in 3GPP
access). -/
@[req "REQ-24501-5.3.1.3-007" "REQ-24501-5.3.1.3-008" "REQ-24501-5.3.1.3-009"
  "REQ-24501-5.3.1.3-010" "REQ-24501-5.3.1.3-011" "REQ-24501-5.3.1.3-012"
  "REQ-24501-5.3.1.3-013" "REQ-24501-5.3.1.3-014" "REQ-24501-5.3.1.3-015"
  "REQ-24501-5.3.1.3-016" "REQ-24501-5.3.1.3-017"]
def caseB (f : RegAcceptFacts) : Bool :=
  !f.pendingNssaiOrRcidDel && f.followOnNone
  && (!f.ulDataIncluded || !f.acceptReestablishes)
  && (!f.allowedPsiIncluded || !f.acceptReestablishes)
  && (f.idleInitiated || (f.reqTypeRelease && f.nwSupportsRelease))
  && (!f.upSetUp || (f.reqTypeRelease && f.nwSupportsRelease))
  && !f.needV2x && !f.needProse && !f.needA2x

/-- Facts of the SERVICE ACCEPT and of the service request that case f) reads. -/
structure SvcAcceptFacts where
  /-- A CONTROL PLANE SERVICE REQUEST message (otherwise SERVICE REQUEST). -/
  controlPlane : Bool := false
  /-- Service type "signalling" or "high priority access" (SERVICE REQUEST), or
  control plane service type "emergency services fallback". -/
  signallingOrFallbackType : Bool := false
  ulDataIncluded : Bool := false
  acceptReestablishes : Bool := false
  allowedPsiIncluded : Bool := false
  idleInitiated : Bool := true
  upSetUp : Bool := false
  needV2x : Bool := false
  needProse : Bool := false
  needA2x : Bool := false
  deriving DecidableEq, Repr

/-- Case f): the SERVICE ACCEPT conditions (UE in 3GPP access). -/
@[req "REQ-24501-5.3.1.3-024" "REQ-24501-5.3.1.3-025" "REQ-24501-5.3.1.3-026"
  "REQ-24501-5.3.1.3-027" "REQ-24501-5.3.1.3-028" "REQ-24501-5.3.1.3-029"
  "REQ-24501-5.3.1.3-030" "REQ-24501-5.3.1.3-031" "REQ-24501-5.3.1.3-032"
  "REQ-24501-5.3.1.3-033"]
def caseF (f : SvcAcceptFacts) : Bool :=
  !f.signallingOrFallbackType
  && (!f.ulDataIncluded || !f.acceptReestablishes)
  && (!f.allowedPsiIncluded || !f.acceptReestablishes)
  && f.idleInitiated && !f.upSetUp && !f.needV2x && !f.needProse && !f.needA2x

/-- Facts of a CONFIGURATION UPDATE COMMAND (case e). -/
structure CuFacts where
  /-- The Configuration update indication IE has the Registration bit set to
  "registration requested". -/
  registrationRequested : Bool := false
  newNssai : Bool := false
  slicingSubscriptionChange : Bool := false
  noOtherIes : Bool := false
  upSetUp : Bool := false
  deriving DecidableEq, Repr

/-- Case e): registration requested with new NSSAI information, a network slicing
subscription change or no other IE, and no user-plane resources. -/
@[req "REQ-24501-5.3.1.3-021" "REQ-24501-5.3.1.3-022" "REQ-24501-5.3.1.3-023"]
def caseE (f : CuFacts) : Bool :=
  f.registrationRequested && (f.newNssai || f.slicingSubscriptionChange || f.noOtherIes)
  && !f.upSetUp

/-- Facts for case h): CAG cell handling at the completion of a configuration
update or registration procedure. -/
structure CagFacts where
  hasEmergencyPdu : Bool := false
  /-- Camping on a CAG cell and none of its CAG-IDs is authorized. -/
  cagCellNotAuthorized : Bool := false
  /-- Camping on a non-CAG cell and the entry for the PLMN indicates CAG-only
  access. -/
  nonCagCellCagOnly : Bool := false
  /-- A CONFIGURATION UPDATE COMMAND received on a CAG cell with no entry for the
  current PLMN in the CAG information list. -/
  cagCellNoEntry : Bool := false
  deriving DecidableEq, Repr

/-- Case h). -/
@[req "REQ-24501-5.3.1.3-035" "REQ-24501-5.3.1.3-036" "REQ-24501-5.3.1.3-037"
  "REQ-24501-5.3.1.3-038"]
def caseH (f : CagFacts) : Bool :=
  !f.hasEmergencyPdu && (f.cagCellNotAuthorized || f.nonCagCellCagOnly || f.cagCellNoEntry)

/-- Facts for case i): service accept after a request type of release or
rejection of paging. -/
structure CaseIFacts where
  reqTypeRelease : Bool := false
  reqTypeRejectPaging : Bool := false
  cuCommandReceived : Bool := false
  deriving DecidableEq, Repr

/-- Case i) (3GPP access, SERVICE ACCEPT received). -/
@[req "REQ-24501-5.3.1.3-039" "REQ-24501-5.3.1.3-040" "REQ-24501-5.3.1.3-041"
  "REQ-24501-5.3.1.3-042"]
def caseI (f : CaseIFacts) : Bool :=
  f.reqTypeRelease || (f.reqTypeRejectPaging && f.cuCommandReceived)

/-- Cause #22 with a T3346 value that is neither zero nor deactivated. -/
@[req "REQ-24501-5.3.1.3-043" "REQ-24501-5.3.1.3-044" "REQ-24501-5.3.1.3-045"]
def caseJ (cause : Nat) (t3346Running : Bool) (inServiceReject : Bool) (idleInitiated : Bool) :
    Bool :=
  cause == 22 && t3346Running && (!inServiceReject || idleInitiated)

/-- Case m): a T3448 value IE with the UE starting T3448. -/
@[req "REQ-24501-5.3.1.3-048" "REQ-24501-5.3.1.3-049" "REQ-24501-5.3.1.3-050"]
def caseM (isServiceMsg : Bool) (idleInitiated : Bool) (t3448Started : Bool) : Bool :=
  t3448Started && (!isServiceMsg || idleInitiated)

/-- Case n) (an option for a UE using control plane CIoT 5GS optimization): the
release assistance indication says that no further data is expected. -/
@[req "REQ-24501-5.3.1.3-051" "REQ-24501-5.3.1.3-052" "REQ-24501-5.3.1.3-053"]
def caseN (ciotCp : Bool) (ddxNoFurther : Bool) (optionTaken : Bool) : Bool :=
  ciotCp && ddxNoFurther && optionTaken

/-- Options of the UE ("may start the timer T3540"). -/
structure Cfg where
  t3540 : Nat := 10
  t3444 : Nat := 10
  t3445 : Nat := 10
  /-- The UE is configured for eCall only mode (TS 31.102). -/
  eCallOnly : Bool := false
  /-- Case b1): start T3540 at the completion of a registration with unavailability
  information. -/
  startOnUnavail : Bool := false
  /-- Case g): start T3540 on the 5GMM cause #3 or #6 or an AUTHENTICATION REJECT. -/
  startOnIllegal : Bool := false
  /-- Case n). -/
  startOnCiotRai : Bool := false
  /-- The UE may release the connection on entering PLMN-SEARCH when T3540 is not
  running. -/
  releaseOnPlmnSearch : Bool := false
  /-- The UE may release the connection after a follow-on request that cannot be
  sent. -/
  releaseOnFollowOn : Bool := false
  /-- A MUSIM UE rejects RAN paging. -/
  musimRejectsRanPaging : Bool := false
  /-- The rejection of the RAN paging includes the paging restriction preferences
  (an option). -/
  includePagingRestriction : Bool := false
  /-- The UE supports the reconnection on RAN timing synchronization change. -/
  reconnectOnTimingSync : Bool := false
  deriving DecidableEq, Repr

/-- The events of the NAS layer that may start T3540. -/
inductive Rx where
  | regReject (cause : Nat) (abnormal : Bool) (t3346Active : Bool)
  | svcReject (cause : Nat) (abnormal : Bool) (emergencyPdu : Bool) (caseI : Bool)
      (idleInitiated : Bool) (t3346Active : Bool) (t3448Started : Bool)
  | authReject
  | regAccept (f : RegAcceptFacts) (t3448Started : Bool) (unavailNoStart : Bool)
  | svcAccept (f : SvcAcceptFacts) (i : CaseIFacts) (t3448Started : Bool) (ciotRai : Bool)
  | cuCommand (e : CuFacts) (h : CagFacts)
  | regAcceptCag (h : CagFacts)
  | deregAccept
  | deregRequest (reRegistrationRequired : Bool)
  | otherCause22 (t3346Active : Bool)
  | ulNasTransport (ddxNoFurther : Bool)
  deriving DecidableEq, Repr

/-- The cases whose condition holds, in the order of the clause. -/
def selCases (l : List (Bool × Case)) : List Case :=
  l.filterMap fun p => if p.1 then some p.2 else none

/-- Cases b, f, h and i apply to a UE in 3GPP access only. -/
def Case.threeGppOnly : Case → Bool
  | .b => true
  | .f => true
  | .h => true
  | .i => true
  | _ => false

/-- All the cases of clause 5.3.1.3 in which the reception of a message starts
T3540, in the order of the clause. A message may match several cases (for example a
REGISTRATION ACCEPT matching b) and m), a SERVICE ACCEPT matching f), i), m) and n),
or a CONFIGURATION UPDATE COMMAND matching e) and h)): all of them are returned. -/
@[req "REQ-24501-5.3.1.3-006" "REQ-24501-5.3.1.3-018" "REQ-24501-5.3.1.3-019"
  "REQ-24501-5.3.1.3-020" "REQ-24501-5.3.1.3-034" "REQ-24501-5.3.1.3-046"
  "REQ-24501-5.3.1.3-047"]
def startsT3540All (cfg : Cfg) : Rx → List Case
  | .regReject cause abnormal t3346 =>
    selCases [(causeStartsT3540 cause abnormal, .a), (cause == 9 || cause == 10, .c),
      (cfg.startOnIllegal && (cause == 3 || cause == 6), .g),
      (caseJ cause t3346 false true, .j)]
  | .svcReject cause abnormal emergencyPdu caseI idleInit t3346 t3448 =>
    selCases [(caseI && idleInit, .a1), (causeStartsT3540 cause abnormal, .a),
      (cause == 9 || cause == 10 || (cause == 28 && !emergencyPdu), .d),
      (cfg.startOnIllegal && (cause == 3 || cause == 6), .g),
      (caseJ cause t3346 true idleInit, .j), (caseM true idleInit t3448, .m)]
  | .authReject => selCases [(cfg.startOnIllegal, .g)]
  | .regAccept f t3448 unavail =>
    selCases [(caseB f, .b), (caseM false true t3448, .m), (cfg.startOnUnavail && unavail, .b1)]
  | .svcAccept f i t3448 rai =>
    selCases [(caseF f, .f), (caseI i, .i), (caseM true f.idleInitiated t3448, .m),
      (caseN true rai cfg.startOnCiotRai, .n)]
  | .cuCommand e h => selCases [(caseE e, .e), (caseH h, .h)]
  | .regAcceptCag h => selCases [(caseH h, .h)]
  | .deregAccept => [.k]
  | .deregRequest reReg => selCases [(reReg, .l)]
  | .otherCause22 t3346 => selCases [(caseJ 22 t3346 false true, .j)]
  | .ulNasTransport ddx => selCases [(caseN true ddx cfg.startOnCiotRai, .n)]

/-- The cases that start T3540 on reception over the access `a`: the cases b, f, h
and i only over 3GPP access. -/
def startsT3540On (cfg : Cfg) (a : Access) (r : Rx) : List Case :=
  (startsT3540All cfg r).filter fun cse => a == .threeGpp || !cse.threeGppOnly

/-- The first case (in the order of the clause) in which the reception of a message
starts T3540, if any. -/
def startsT3540 (cfg : Cfg) (r : Rx) : Option Case := (startsT3540All cfg r).head?

/-- The events during which T3540 runs. -/
inductive RunEv where
  /-- Upper layers request emergency services fallback or the establishment of an
  emergency PDU session; the flag is "user-plane resources established". -/
  | emergencyRequest (upEstablished : Bool)
  /-- A request of upper layers for other services, with no user-plane resources. -/
  | otherServiceRequest
  | userPlaneSetUp
  | deregistrationRequest
  /-- A message of a network-initiated 5GMM common procedure (clause 5.4); the flag
  is "a CONFIGURATION UPDATE COMMAND without request for acknowledgement or a 5GMM
  STATUS message". -/
  | commonProcedure (exempt : Bool)
  | dlNasTransport
  | notification
  | mobilityRegistrationInitiated
  | asReleased
  | ciotNasSignalling
  | ciotUserData
  | exceptionData (allowed : Bool)
  deriving DecidableEq, Repr

/-- What the UE does in reaction to an event while T3540 runs. -/
structure Reaction where
  stop : Bool := false
  release : Bool := false
  /-- The UE may release (an option). -/
  mayRelease : Bool := false
  /-- Send uplink signalling via the existing N1 NAS signalling connection. -/
  sendUplink : Bool := false
  maySendUplink : Bool := false
  /-- Respond to the network-initiated procedure via the existing connection. -/
  respond : Bool := false
  /-- Wait for the release or the stopping of T3540 before initiating NAS
  signalling. -/
  waitForT3540 : Bool := false
  newRegistration : Bool := false
  blockCiotUserData : Bool := false
  deriving DecidableEq, Repr

/-- The union of two reactions (both cases of a message that matched several
cases apply). -/
def Reaction.merge (a b : Reaction) : Reaction :=
  { stop := a.stop || b.stop, release := a.release || b.release,
    mayRelease := a.mayRelease || b.mayRelease, sendUplink := a.sendUplink || b.sendUplink,
    maySendUplink := a.maySendUplink || b.maySendUplink, respond := a.respond || b.respond,
    waitForT3540 := a.waitForT3540 || b.waitForT3540,
    newRegistration := a.newRegistration || b.newRegistration,
    blockCiotUserData := a.blockCiotUserData || b.blockCiotUserData }

/-- The behaviour while T3540 runs, by case (the "In case ..." lists of clause
5.3.1.3). `none`: nothing specific. -/
@[req "REQ-24501-5.3.1.3-058" "REQ-24501-5.3.1.3-059" "REQ-24501-5.3.1.3-060"
  "REQ-24501-5.3.1.3-061" "REQ-24501-5.3.1.3-062" "REQ-24501-5.3.1.3-063"
  "REQ-24501-5.3.1.3-064" "REQ-24501-5.3.1.3-065" "REQ-24501-5.3.1.3-066"
  "REQ-24501-5.3.1.3-067" "REQ-24501-5.3.1.3-068" "REQ-24501-5.3.1.3-069"
  "REQ-24501-5.3.1.3-070" "REQ-24501-5.3.1.3-071" "REQ-24501-5.3.1.3-072"
  "REQ-24501-5.3.1.3-073" "REQ-24501-5.3.1.3-074" "REQ-24501-5.3.1.3-075"
  "REQ-24501-5.3.1.3-076"]
def runReaction (cs : Case) : RunEv → Option Reaction
  | .emergencyRequest up =>
    match cs with
    | .a => some { stop := true, release := true }
    | .m => some { stop := true, release := true }
    | .c => some { stop := true, release := true }
    | .d => some { stop := true, release := true }
    | .e => some { stop := true, release := true }
    | .a1 => some { mayRelease := true }
    | .b => if up then some { stop := true, sendUplink := true }
            else some { stop := true, release := true }
    | .f => if up then some { stop := true, sendUplink := true }
            else some { stop := true, release := true }
    | .i => if up then none else some { stop := true, release := true }
    | _ => none
  | .otherServiceRequest =>
    match cs with
    | .b => some { waitForT3540 := true }
    | .f => some { waitForT3540 := true }
    | .i => some { waitForT3540 := true }
    | _ => none
  | .userPlaneSetUp =>
    match cs with
    | .b => some { stop := true, maySendUplink := true }
    | .f => some { stop := true, maySendUplink := true }
    | .e => some { stop := true }
    | .m => some { stop := true }
    | _ => none
  | .deregistrationRequest =>
    match cs with
    | .b => some { stop := true, respond := true }
    | .f => some { stop := true, respond := true }
    | .i => some { stop := true, respond := true }
    | _ => none
  | .commonProcedure exempt =>
    if exempt then none else
    match cs with
    | .b => some { stop := true, respond := true }
    | .f => some { stop := true, respond := true }
    | .i => some { stop := true, respond := true }
    | _ => none
  | .dlNasTransport =>
    match cs with
    | .b => some { stop := true, maySendUplink := true }
    | .f => some { stop := true, maySendUplink := true }
    | .i => some { stop := true, maySendUplink := true }
    | _ => none
  | .notification =>
    match cs with
    | .b => some { stop := true, sendUplink := true }
    | .f => some { stop := true, sendUplink := true }
    | .i => some { stop := true, sendUplink := true }
    | _ => none
  | .mobilityRegistrationInitiated =>
    match cs with
    | .b => some { stop := true }
    | .f => some { stop := true }
    | .i => some { stop := true }
    | _ => none
  | .asReleased =>
    match cs with
    | .c => some { stop := true, newRegistration := true }
    | .d => some { stop := true, newRegistration := true }
    | .e => some { stop := true, newRegistration := true }
    | _ => none
  | .ciotNasSignalling =>
    match cs with
    | .m => some { stop := true }
    | _ => none
  | .ciotUserData =>
    match cs with
    | .m => some { blockCiotUserData := true }
    | _ => none
  | .exceptionData allowed =>
    match cs with
    | .b => if allowed then some { mayRelease := true } else none
    | .j => if allowed then some { mayRelease := true } else none
    | .m => if allowed then some { mayRelease := true } else none
    | _ => none

/-- The reaction when T3540 was started by several cases: the union of the reactions
of each case. -/
def runReactionAll (cs : List Case) (e : RunEv) : Option Reaction :=
  cs.foldl (fun acc cse =>
    match acc, runReaction cse e with
    | none, r => r
    | some a, none => some a
    | some a, some b => some (a.merge b)) none

/-- The action at the expiry of T3540 when it was started by several cases: the
first action other than a plain release, else a release. -/
def expiryActAll (cs : List Case) : ExpiryAct :=
  match cs.map Case.onExpiry |>.filter (· != .release) with
  | a :: _ => a
  | [] => .release

/-- A follow-on request that cannot be sent (new service area restrictions, or the
network does not support the feature): the Follow-on request pending indication was
set (`followOnPending`) and the pending signalling cannot be sent (`cannotSend`);
with nothing else pending and no user-plane resources, the UE may release the
connection at the completion of the registration procedure. This is an option of
the UE. -/
@[req "REQ-24501-5.3.1.3-077"]
def followOnRelease (option : Bool) (followOnPending : Bool) (cannotSend : Bool)
    (nothingPending : Bool) (upSetUp : Bool) : Bool :=
  option && followOnPending && cannotSend && nothingPending && !upSetUp

/-- Entering PLMN-SEARCH while T3540 is not running: the UE may release the
connection locally (an option). -/
@[req "REQ-24501-5.3.1.3-078"]
def plmnSearchRelease (option : Bool) (t3540Running : Bool) : Bool :=
  option && !t3540Running

/-- The completed procedures after which the connection is released when
unavailability information was included. -/
inductive Completed where
  | deregistration
  | registration
  deriving DecidableEq, Repr

/-- If T3540 is not running and the UE included unavailability information without
the start of the unavailability period, at the completion of the procedure the UE
releases the connection and enters NO-CELL-AVAILABLE. -/
@[req "REQ-24501-5.3.1.3-079" "REQ-24501-5.3.1.3-080"]
def unavailRelease (t3540Running : Bool) (unavailNoStart : Bool) : Completed → Option UeState
  | .deregistration =>
    if !t3540Running && unavailNoStart then some (.deregistered .noCellAvailable) else none
  | .registration =>
    if !t3540Running && unavailNoStart then some (.registered .noCellAvailable) else none

/-- Release of the connection with eCall timers: in eCall only mode the release of
a connection established for eCall over IMS stops and restarts T3444, and for a
test or terminal reconfiguration call T3445; when the connection is suspended to
RRC inactive the timers are stopped, reset and started likewise. -/
inductive ECall where
  | ecallOverIms
  | testCall
  deriving DecidableEq, Repr

/-- The timer commands of the eCall rules (clauses 5.3.1.3 and 5.3.1.4). -/
@[req "REQ-24501-5.3.1.3-002" "REQ-24501-5.3.1.3-003" "REQ-24501-5.3.1.4-004"
  "REQ-24501-5.3.1.4-005"]
def ecallCmds (cfg : Cfg) : Option ECall → List (TimerCmd ConnTimer)
  | some .ecallOverIms =>
    if cfg.eCallOnly then [.stop .t3444, .start .t3444 cfg.t3444] else []
  | some .testCall =>
    if cfg.eCallOnly then [.stop .t3445, .start .t3445 cfg.t3445] else []
  | none => []

/-! ## The UE machine -/

/-- The state of the 5GMM mode machine of the UE. -/
structure St where
  m3 : Mode := .idle
  mN : Mode := .idle
  case3540 : Option Case := none
  /-- The other cases of clause 5.3.1.3 that started the running T3540 (a message may
  match several cases); `case3540` is the first. -/
  others3540 : List Case := []
  /-- The UE was requested to reconnect upon a change of the RAN timing
  synchronization status (RecReq bit "Reconnection requested"). -/
  reconnectRequested : Bool := false
  /-- The transition from RRC_INACTIVE to RRC_IDLE was received with
  5GMM-REGISTERED.LIMITED-SERVICE entered: the registration for N1 NAS signalling
  connection recovery is due upon entering NORMAL-SERVICE. -/
  limitedArmed : Bool := false
  /-- The pending initial NAS message. -/
  pend : Option PendMsg := none
  /-- The N1 NAS signalling connection is for an eCall or a test call. -/
  eCall : Option ECall := none
  /-- The value (ticks) of T3447 when service gap control is active. -/
  t3447Value : Option Nat := none
  /-- A request to the lower layers to transition to RRC_CONNECTED is pending. -/
  rrcReqPending : Bool := false
  deriving DecidableEq, Repr

/-- The mode of an access. -/
def St.mode (s : St) : Access → Mode
  | .threeGpp => s.m3
  | .nonThreeGpp => s.mN

/-- Set the mode of an access. -/
def St.setMode (s : St) : Access → Mode → St
  | .threeGpp, m => { s with m3 := m }
  | .nonThreeGpp, m => { s with mN := m }

/-- Inputs of the machine: events of the NAS layer and indications of the lower
layers. -/
inductive Lower where
  | rrcEstablished
  | asEstablished
  | asReleased
  | rrcSuspended
  | rrcResumed
  | fallback (c : FbCtx)
  | idleSuspend
  | resumeFallback
  | resumeFailed (lowerSuspended : Bool)
  | inactiveResumeFailed (b : BarringKind) (c : FbCtx)
  | inactiveToIdle
  /-- As `inactiveToIdle`, with 5GMM-REGISTERED.LIMITED-SERVICE entered. -/
  | inactiveToIdleLimited
  | reselectOtherRat
  | ranPaging
  | amfPaging
  | ranTimingSyncChange
  /-- The RAN timing synchronization IE with RecReq "Reconnection requested" was
  received (REGISTRATION ACCEPT or CONFIGURATION UPDATE COMMAND). -/
  | reconnectRequested
  deriving DecidableEq, Repr

/-- What the completion of a registration or de-registration procedure reads. -/
structure Completion where
  /-- The Follow-on request pending indication was set. -/
  followOnPending : Bool := false
  /-- The pending signalling cannot be sent (new restrictions, or no network
  support). -/
  followOnCannotSend : Bool := false
  nothingPending : Bool := true
  upSetUp : Bool := false
  /-- Unavailability information was included without the start of the
  unavailability period. -/
  unavailNoStart : Bool := false
  deriving DecidableEq, Repr

inductive In where
  /-- A procedure using an initial NAS message is triggered (with the
  radio-capability-update flag). -/
  | initialNas (a : Access) (id : IdCtx) (est : EstCtx) (p : PendMsg) (rcu : Bool)
  | lower (a : Access) (i : Lower)
  | rx (r : Rx)
  /-- A message received over a given access (`rx r` is over 3GPP access). -/
  | rxOn (a : Access) (r : Rx)
  | run (e : RunEv)
  /-- A registration or de-registration procedure completed. -/
  | completed (c : Completed) (f : Completion)
  /-- The UE entered a 5GMM state (the flag: nothing is pending). -/
  | enteredState (st : UeState) (nothingPending : Bool)
  | plmnSelected (equivalent : Bool)
  | uiccRefresh
  | requestRrc (t : InactiveTrigger) (g : Gate)
  /-- The UE enters PLMN-SEARCH. -/
  | plmnSearch
  /-- The connection was established for an eCall or a test call. -/
  | setECall (e : Option ECall)
  deriving DecidableEq, Repr

inductive Out where
  | requestEstablish
  | requestResume
  | requestRrcConnected
  | provideIdentity (p : IdProvision) (e : EstInds)
  | sendInitial (m : InitMsg)
  | dropPending
  | cipherAndSend (m : InitMsg)
  | released (a : Access)
  | fallbackDone (a : FbAct)
  | expiry (a : ExpiryAct)
  | react (r : Reaction)
  | newRegistration
  | reinitiatePending
  | restartProcedure
  | resumeFailAct (a : ResumeFailAct)
  | mobilityRegistration
  | handleAmfPaging
  /-- Reject the RAN paging by a service request with request type "NAS signalling
  connection release"; the flag: the paging restriction preferences are included. -/
  | rejectRanPaging (pagingRestriction : Bool)
  /-- The UE enters the 5GMM state (after a local release). -/
  | enterState (st : UeState)
  deriving DecidableEq, Repr

/-- The timer commands at the release of the connection: the eCall timers and
T3447 (started if not already running, when service gap control applies). -/
@[req "REQ-24501-5.3.1.3-004"]
def releaseCmds (cfg : Cfg) (ctx : TCtx ConnTimer) (s : St) : List (TimerCmd ConnTimer) :=
  ecallCmds cfg s.eCall ++
  (match s.t3447Value with
   | some v => if ctx.timers.isRunning .t3447 then [] else [.start .t3447 v]
   | none => [])

/-- Is a pending initial NAS message present? -/
def St.pendOut (s : St) : List Out :=
  match s.pend with
  | some p => [.sendInitial p.msg]
  | none => []

/-- The release of the N1 NAS signalling connection over 3GPP access on the
indication that the access stratum connection has been released: 5GMM-IDLE mode.
T3540 is stopped, and the cases c, d and e perform a new registration. -/
@[req "REQ-24501-5.3.1.3-001"]
def onAsReleased (cfg : Cfg) (ctx : TCtx ConnTimer) (s : St) :
    St × List (TimerCmd ConnTimer) × List Out :=
  let newReg : List Out :=
    if (s.case3540.toList ++ s.others3540).any fun cse => cse == .c || cse == .d || cse == .e
    then [.newRegistration] else []
  ({ s.setMode .threeGpp .idle with case3540 := none, others3540 := [], rrcReqPending := false },
   [.stop .t3540] ++ releaseCmds cfg ctx s, [.released .threeGpp] ++ newReg)

/-- The local release of the established N1 NAS signalling connection over 3GPP
access: 5GMM-IDLE mode, T3540 cleared (and stopped if `stopT3540`), and the timers of
the release (T3444, T3445, T3447). -/
def releaseLocal (cfg : Cfg) (ctx : TCtx ConnTimer) (s : St) (stopT3540 : Bool) :
    St × List (TimerCmd ConnTimer) :=
  ({ s with m3 := .idle, case3540 := none, others3540 := [], rrcReqPending := false },
   (if stopT3540 then [.stop .t3540] else []) ++ releaseCmds cfg ctx s)

/-- Handler for an indication of the lower layers over 3GPP access. -/
def lowerThreeGpp (cfg : Cfg) (ctx : TCtx ConnTimer) (s : St) (i : Lower) :
    St × List (TimerCmd ConnTimer) × List Out :=
  match i with
  | .rrcEstablished =>
    ({ s with m3 := onRrcEstablished s.m3, pend := if s.m3 == .idle then none else s.pend },
     [], if s.m3 == .idle then s.pendOut else [])
  | .asEstablished => (s, [], [])
  | .asReleased => onAsReleased cfg ctx s
  | .rrcSuspended =>
    ({ s with m3 := onSuspended s.m3 },
     if s.m3 == .connected then ecallCmds cfg s.eCall else [],
     if reinitiateAfterSuspend s.m3 s.rrcReqPending then [.reinitiatePending] else [])
  | .rrcResumed =>
    match s.m3 with
    | .idleSuspend =>
      match s.pend with
      | some p =>
        if resumeDrops p then ({ s with m3 := .connected, pend := none }, [], [.dropPending])
        else ({ s with m3 := .connected, pend := none }, [], [.cipherAndSend p.msg])
      | none => ({ s with m3 := .connected }, [], [])
    | _ => ({ s with m3 := onRrcConnectedState s.m3, rrcReqPending := false }, [], [])
  | .fallback c =>
    match s.m3 with
    | .connected =>
      ({ s with m3 := .idle, rrcReqPending := false }, [], [.fallbackDone (fallbackAct c)])
    | .connectedInactive =>
      ({ s with m3 := .idle, rrcReqPending := false }, [], [.fallbackDone (fallbackInactive c)])
    | _ => (s, [], [])
  | .idleSuspend => ({ s with m3 := onIdleSuspend s.m3 }, [], [])
  | .resumeFallback =>
    ({ s with m3 := onResumeFallback s.m3, pend := none }, [],
     if s.m3 == .idleSuspend then s.pendOut ++ [.requestEstablish] else [])
  | .resumeFailed susp =>
    ({ s with m3 := onResumeFailed susp s.m3 }, [],
     if s.m3 == .idleSuspend then [.restartProcedure] else [])
  | .inactiveResumeFailed b c =>
    if s.m3 == .connectedInactive then
      match inactiveResumeFailed b c with
      | .stay => (s, [], [.resumeFailAct .stay])
      | .idleThen p => ({ s with m3 := .idle, rrcReqPending := false }, [],
          [.resumeFailAct (.idleThen p)])
    else (s, [], [])
  | .inactiveToIdle => ({ s with m3 := onInactiveToIdle s.m3 }, [], [])
  | .inactiveToIdleLimited =>
    ({ s with m3 := onInactiveToIdle s.m3,
              limitedArmed := s.limitedArmed || s.m3 == .connectedInactive }, [], [])
  | .reselectOtherRat =>
    ({ s with m3 := onInactiveToIdle s.m3 }, [],
     if s.m3 == .connectedInactive then [.mobilityRegistration] else [])
  | .ranPaging =>
    (s, [], if s.m3 == .connectedInactive && ranPagingReject true cfg.musimRejectsRanPaging
            then [.rejectRanPaging cfg.includePagingRestriction] else [])
  | .amfPaging =>
    ({ s with m3 := onAmfPaging s.m3 }, [],
     if s.m3 == .connectedInactive then [.handleAmfPaging] else [])
  | .ranTimingSyncChange =>
    (s, [], if timingSyncReconnect cfg.reconnectOnTimingSync s.reconnectRequested s.m3
            then [.requestRrcConnected] else [])
  | .reconnectRequested =>
    ({ s with reconnectRequested := cfg.reconnectOnTimingSync }, [], [])

/-- Handler for an indication of the lower layers over non-3GPP access. -/
def lowerNonThreeGpp (s : St) (i : Lower) :
    St × List (TimerCmd ConnTimer) × List Out :=
  match i with
  | .asEstablished =>
    let r := onAsEstablishedNon3gpp s.mN
    ({ s with mN := r.1, pend := if r.2 then none else s.pend },
     [], if r.2 then s.pendOut else [])
  | .asReleased =>
    ({ s with mN := .idle }, [], [.released .nonThreeGpp])
  | _ => (s, [], [])

/-- The reception of a message over the access `a`: T3540 is started by the matching
cases. -/
def rxStart (cfg : Cfg) (s : St) (a : Access) (r : Rx) :
    St × List (TimerCmd ConnTimer) × List Out :=
  match startsT3540On cfg a r with
  | cse :: rest => ({ s with case3540 := some cse, others3540 := rest }, [.start .t3540 cfg.t3540], [])
  | [] => (s, [], [])

/-- The handler of the machine. -/
def handle (cfg : Cfg) (ctx : TCtx ConnTimer) (s : St) :
    TEvent In ConnTimer → St × List (TimerCmd ConnTimer) × List Out
  | .input (.initialNas a id est p rcu) =>
    let idOut : List Out := [.provideIdentity (idForLower id) (estInds est id.acc id.msg)]
    match a, s.mode a with
    | .threeGpp, .idle =>
      ({ s with pend := some p }, [], idOut ++ [.requestEstablish])
    | .threeGpp, .idleSuspend =>
      if rcu && p.msg == .registration then
        ({ s with m3 := onRadioCapUpdate s.m3, pend := some p }, [], idOut ++ [.requestEstablish])
      else ({ s with pend := some p }, [], [.requestResume])
    | .threeGpp, .connectedInactive =>
      if rcu && p.msg == .registration then
        ({ s with m3 := onRadioCapUpdate s.m3, pend := some p }, [], idOut ++ [.requestEstablish])
      else ({ s with rrcReqPending := true }, [], [.requestRrcConnected])
    | .threeGpp, .connected => (s, [], [.sendInitial p.msg])
    | .nonThreeGpp, .idle => ({ s with pend := some p }, [], idOut)
    | .nonThreeGpp, _ => (s, [], [.sendInitial p.msg])
  | .input (.lower a i) =>
    match a with
    | .threeGpp => lowerThreeGpp cfg ctx s i
    | .nonThreeGpp => lowerNonThreeGpp s i
  | .input (.rx r) => rxStart cfg s .threeGpp r
  | .input (.rxOn a r) => rxStart cfg s a r
  | .input (.run e) =>
    match s.case3540 with
    | none => (s, [], [])
    | some cs =>
      match runReactionAll (cs :: s.others3540) e with
      | none => (s, [], [])
      | some r =>
        let s1 := if r.stop then { s with case3540 := none, others3540 := [] } else s
        let s2 := if r.release then { s1 with m3 := .idle } else s1
        (s2, (if r.stop then [.stop .t3540] else []) ++
             (if r.release then releaseCmds cfg ctx s else []),
         (if r.release then [.released .threeGpp] else []) ++
         (if r.newRegistration then [.newRegistration] else []) ++ [.react r])
  | .input (.completed c f) =>
    match unavailRelease (ctx.timers.isRunning .t3540) f.unavailNoStart c with
    | some st =>
      let r := releaseLocal cfg ctx s false
      (r.1, r.2, [.released .threeGpp, .enterState st])
    | none =>
      if c == .registration && s.m3.n1Established
          && followOnRelease cfg.releaseOnFollowOn f.followOnPending f.followOnCannotSend
               f.nothingPending f.upSetUp then
        let r := releaseLocal cfg ctx s true
        (r.1, r.2, [.released .threeGpp])
      else (s, [], [])
  | .input (.enteredState st nothingPending) =>
    if limitedServiceRecovery s.limitedArmed st nothingPending then
      ({ s with limitedArmed := false }, [], [.mobilityRegistration])
    else (s, [], [])
  | .input (.plmnSelected eq) => ({ s with m3 := plmnSelected eq s.m3 }, [], [])
  | .input .uiccRefresh => ({ s with m3 := onUiccRefresh s.m3 }, [], [])
  | .input (.requestRrc t g) =>
    if s.m3 == .connectedInactive && requestRrcConnected t g then
      ({ s with rrcReqPending := true }, [], [.requestRrcConnected])
    else (s, [], [])
  | .input .plmnSearch =>
    if plmnSearchRelease cfg.releaseOnPlmnSearch (ctx.timers.isRunning .t3540) then
      let r := releaseLocal cfg ctx s false
      (r.1, r.2, [.released .threeGpp])
    else (s, [], [])
  | .input (.setECall e) => ({ s with eCall := e }, [], [])
  | .expiry .t3540 =>
    match s.case3540 with
    | some cs =>
      let r := releaseLocal cfg ctx s false
      (r.1, r.2, [.released .threeGpp, .expiry (expiryActAll (cs :: s.others3540))])
    | none => (s, [], [])
  | .expiry _ => (s, [], [])

/-- The UE machine of clause 5.3.1. -/
def ue (cfg : Cfg) (init : St := {}) : TimedMachine St In Out ConnTimer where
  init := init
  handle := fun ctx s e => handle cfg ctx s e

end FiveGLean.TS24501.MM.Conn
