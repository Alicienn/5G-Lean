/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.EstablishmentCause
import FiveGLean.TS24301.Detach
import FiveGLean.TS24301.EsmInformationElements

/-!
# TS 24.301 clause 5.3.1: NAS signalling connection

Computable model of the establishment of the NAS signalling connection (5.3.1.1), its release and
timer T3440 (5.3.1.2) and its suspension and resumption (5.3.1.3). Every `@[req]` declaration
cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Conn

open FiveGLean.Spec
open FiveGLean.TS24301.RrcCause (Procedure Selection)

/-! ## 5.3.1.1 Establishment -/

/-- EMM connection mode. -/
inductive Mode where
  | idle
  | idleSuspended
  | connected
  deriving DecidableEq, Repr

/-- Initial NAS messages. -/
inductive InitialMessage where
  | attachRequest
  | detachRequest
  | tauRequest
  | serviceRequest
  | extendedServiceRequest
  | controlPlaneServiceRequest
  | emmTransport
  deriving DecidableEq, Repr

/-- What the UE NAS asks of the lower layers to send an initial message. -/
inductive LowerRequest where
  /-- Establish an RRC connection, with cause and call type and possibly the message. -/
  | establish (selection : Selection) (message : Option InitialMessage)
  /-- Behaviour of the suspended connection (5.3.1.3). -/
  | suspendedBehaviour
  deriving DecidableEq, Repr

/-- The request made to transmit an initial message. `mustCarry` is the case of 5.6.1.2.2 and
5.6.1.2.3 in which the message has to be given to the lower layers; otherwise it may be. -/
@[req "REQ-24301-5.3.1.1-001", req "REQ-24301-5.3.1.1-002", req "REQ-24301-5.3.1.1-003"]
def requestFor (mode : Mode) (p : Procedure) (m : InitialMessage) (mustCarry mayCarry : Bool) :
    Option LowerRequest :=
  match mode with
  | .idle =>
    some (.establish (RrcCause.select p) (if mustCarry || mayCarry then some m else none))
  | .idleSuspended => some .suspendedBehaviour
  | .connected => none

/-- Identity given to the lower layers to route the initial message. -/
inductive Routing where
  | sTmsi
  /-- MME identifier part of the valid GUTI, indicated as a native GUMMEI. -/
  | nativeGummei
  /-- MME identifier part of the GUTI mapped from the 5G-GUTI, indicated as a native GUMMEI and
  as mapped from 5GS. -/
  | nativeGummeiMappedFrom5gs
  | mappedGummeiFromPtmsi
  | none
  deriving DecidableEq, Repr

/-- Temporary identity used in next update (TIN). -/
inductive Tin where
  | guti
  | ratRelated
  | ptmsi
  | unavailable
  deriving DecidableEq, Repr

/-- Facts that decide the routing identity. -/
structure RoutingInput where
  /-- "interworking without N26 interface not supported" was received. -/
  n26Required : Bool := false
  has5gGuti : Bool := false
  /-- The initial NAS message being sent. -/
  message : InitialMessage := .attachRequest
  /-- The procedure follows an inter-system change from N1 mode to S1 mode. -/
  interSystemFromN1 : Bool := false
  /-- The UE was registered in N1 mode before entering 5GMM-DEREGISTERED. -/
  wasRegisteredInN1 : Bool := false
  tin : Tin := .unavailable
  validGuti : Bool := false
  validPtmsiRai : Bool := false
  loadBalancingTau : Bool := false
  currentTaInList : Bool := false

/-- An initial attach or tracking area update after a change from N1 mode to S1 mode, or an
initial attach of a UE that was registered in N1 mode before 5GMM-DEREGISTERED. -/
def RoutingInput.comesFromN1 (i : RoutingInput) : Bool :=
  (i.interSystemFromN1 && (i.message == .attachRequest || i.message == .tauRequest)) ||
    (i.wasRegisteredInN1 && i.message == .attachRequest)

/-- The TIN lets the UE use its GUTI. -/
def Tin.allowsGuti (t : Tin) : Bool := t == .guti || t == .ratRelated || t == .unavailable

/-- The routing identity, rules of clause 5.3.1.1 in order. -/
@[req "REQ-24301-5.3.1.1-004", req "REQ-24301-5.3.1.1-008"]
def routing (i : RoutingInput) : Routing :=
  if i.n26Required && i.has5gGuti && i.comesFromN1 then .nativeGummeiMappedFrom5gs
  else if i.tin.allowsGuti && i.validGuti then
    if i.loadBalancingTau then .none
    else if i.currentTaInList then .sTmsi
    else .nativeGummei
  else if (i.tin = .ptmsi || i.tin = .unavailable) && i.validPtmsiRai then .mappedGummeiFromPtmsi
  else .none

/-- With a usable valid GUTI, outside the 5G-GUTI rule, a tracking area update for load
balancing gets neither S-TMSI nor registered MME identifier. -/
@[req "REQ-24301-5.3.1.1-005"]
theorem routing_loadBalancing (i : RoutingInput)
    (h5 : (i.n26Required && i.has5gGuti && i.comesFromN1) = false)
    (ht : i.tin.allowsGuti = true) (hg : i.validGuti = true) (hl : i.loadBalancingTau = true) :
    routing i = .none := by
  unfold routing
  simp [h5, ht, hg, hl]

/-- Otherwise, with the current tracking area in the TAI list: the S-TMSI and not the registered
MME identifier. -/
@[req "REQ-24301-5.3.1.1-006"]
theorem routing_inTaiList (i : RoutingInput)
    (h5 : (i.n26Required && i.has5gGuti && i.comesFromN1) = false)
    (ht : i.tin.allowsGuti = true) (hg : i.validGuti = true) (hl : i.loadBalancingTau = false)
    (hc : i.currentTaInList = true) : routing i = .sTmsi := by
  unfold routing
  simp [h5, ht, hg, hl, hc]

/-- With the current tracking area outside the TAI list: the registered MME identifier. -/
@[req "REQ-24301-5.3.1.1-007"]
theorem routing_outsideTaiList (i : RoutingInput)
    (h5 : (i.n26Required && i.has5gGuti && i.comesFromN1) = false)
    (ht : i.tin.allowsGuti = true) (hg : i.validGuti = true) (hl : i.loadBalancingTau = false)
    (hc : i.currentTaInList = false) : routing i = .nativeGummei := by
  unfold routing
  simp [h5, ht, hg, hl, hc]

/-- In a shared network the UE chooses one of the broadcast PLMN identities (TS 23.122 gives the
choice; the model takes the preferred one, else the first). -/
@[req "REQ-24301-5.3.1.1-009"]
def selectPlmn (preferred : Nat) (broadcast : List Nat) : Option Nat :=
  if broadcast.contains preferred then some preferred else broadcast.head?

/-- The DCN-ID goes with an ATTACH REQUEST, or a TRACKING AREA UPDATE REQUEST sent while the
current TAI is not in the TAI list: the one of the selected PLMN, else the default one. -/
@[req "REQ-24301-5.3.1.1-010", req "REQ-24301-5.3.1.1-011"]
def dcnId (message : InitialMessage) (currentTaiInList : Bool) (forPlmn dflt : Option Nat) :
    Option Nat :=
  if message == .attachRequest || (message == .tauRequest && !currentTaiInList) then
    forPlmn.or dflt
  else none

/-- What kind of UE or service the lower layers are told about. -/
inductive Indication where
  | relayNode
  | iabNode
  | disasterRoaming
  deriving DecidableEq, Repr

/-- NAS procedures that carry an indication. -/
inductive Kind where
  | attach
  | tau
  | service
  deriving DecidableEq, Repr

structure UeRole where
  relayNode : Bool := false
  iabNode : Bool := false
  /-- Attaching or attached for disaster roaming services. -/
  disasterRoaming : Bool := false
  /-- An emergency PDN connection exists or is being requested. -/
  emergencyPdn : Bool := false

/-- Indications to the lower layers. -/
@[req "REQ-24301-5.3.1.1-012", req "REQ-24301-5.3.1.1-013", req "REQ-24301-5.3.1.1-016"]
def indications (r : UeRole) (k : Kind) : List Indication :=
  (if r.relayNode && k == .attach then [.relayNode] else []) ++
    (if r.iabNode then [.iabNode] else []) ++
    (if r.disasterRoaming && !r.emergencyPdn then [.disasterRoaming] else [])

/-- What the lower layers report when a connection comes up. -/
inductive LowerUp where
  | rrcConnectionEstablished
  | hrpdTunnelResourcesAvailable
  deriving DecidableEq, Repr

/-- What the lower layers report when a connection goes down. -/
inductive LowerDown where
  | rrcConnectionReleased
  | hrpdRadioConnectionReleased
  deriving DecidableEq, Repr

/-- The NAS signalling connection as the UE considers it. -/
structure Signalling where
  mode : Mode
  established : Bool
  deriving DecidableEq, Repr

/-- A successful RRC connection (S1 mode) or available HRPD resources for tunnelled signalling
(S101 mode) establish the NAS signalling connection. -/
@[req "REQ-24301-5.3.1.1-014", req "REQ-24301-5.3.1.1-015"]
def onLowerUp (s101 : Bool) (e : LowerUp) (s : Signalling) : Signalling :=
  match s101, e with
  | false, .rrcConnectionEstablished => { mode := .connected, established := true }
  | true, .hrpdTunnelResourcesAvailable => { mode := .connected, established := true }
  | _, _ => s

/-! ## 5.3.1.2 Release and timer T3440 -/

/-- The release of the RRC connection (S1 mode) or of the HRPD radio access connection (S101
mode) releases the NAS signalling connection. -/
@[req "REQ-24301-5.3.1.2.1-001", req "REQ-24301-5.3.1.2.1-059"]
def onLowerDown (s101 : Bool) (e : LowerDown) (s : Signalling) : Signalling :=
  match s101, e with
  | false, .rrcConnectionReleased => { mode := .idle, established := false }
  | true, .hrpdRadioConnectionReleased => { mode := .idle, established := false }
  | _, _ => s

/-- Timers started by the release of the NAS signalling connection. -/
structure Release where
  restartT3444 : Bool := false
  restartT3445 : Bool := false
  /-- Value with which T3447 is started. -/
  startT3447 : Option Nat := .none
  deriving DecidableEq, Repr

structure ReleaseInput where
  ecallOnly : Bool := false
  forEcall : Bool := false
  forTestCall : Bool := false
  sgcSupported : Bool := false
  serviceGap : Option Nat := .none
  forMoUplinkData : Bool := false

/-- Effects of the release in the UE. -/
def onRelease (i : ReleaseInput) : Release :=
  { restartT3444 := i.ecallOnly && i.forEcall
    restartT3445 := i.ecallOnly && i.forTestCall
    startT3447 :=
      if i.sgcSupported && i.forMoUplinkData then i.serviceGap.filter (· != 0) else .none }

@[req "REQ-24301-5.3.1.2.1-002", req "REQ-24301-5.3.1.2.1-003"]
theorem release_ecall_timers (i : ReleaseInput) (h : i.ecallOnly = true) :
    (i.forEcall = true → (onRelease i).restartT3444 = true) ∧
      (i.forTestCall = true → (onRelease i).restartT3445 = true) := by
  refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> simp [onRelease, h, h']

/-- T3447 is started with the available service gap value exactly when SGC is supported, the
value is not zero and the connection was for mobile originated uplink data. -/
@[req "REQ-24301-5.3.1.2.1-004", req "REQ-24301-5.3.1.2.1-005", req "REQ-24301-5.3.1.2.1-006"]
theorem release_t3447 (i : ReleaseInput) (g : Nat) :
    (onRelease i).startT3447 = some g ↔
      i.sgcSupported = true ∧ i.serviceGap = some g ∧ g ≠ 0 ∧ i.forMoUplinkData = true := by
  cases hs : i.sgcSupported <;> cases hm : i.forMoUplinkData <;>
    simp [onRelease, hs, hm, Option.filter_eq_some_iff]

/-- "Extended wait time" from the lower layers is ignored while no attach, tracking area
updating or service request procedure is ongoing. -/
@[req "REQ-24301-5.3.1.2.1-007"]
def extendedWaitTime (ongoing : Option Kind) (value : Nat) : Option Nat :=
  ongoing.map fun _ => value

/-! ### The cases that start T3440 -/

/-- Items a) to p) of clause 5.3.1.2.1. -/
inductive Case where
  | a | a1 | b | b1 | c | d | e | f | g | h | i | j | k | l | m | n | o | p
  deriving DecidableEq, Repr

/-- Whether the case obliges the UE or only allows it. -/
inductive Start where
  | no
  | may
  | shall
  deriving DecidableEq, Repr

/-- The message from the network that a case is about. -/
inductive Received where
  | attachAccept
  | tauAccept
  | tauReject
  | serviceAccept
  | serviceReject
  | authenticationReject
  | detachAccept
  | detachRequest
  deriving DecidableEq, Repr

/-- a) EMM causes, #14 only outside the service request procedure. -/
@[req "REQ-24301-5.3.1.2.1-008"]
def caseA (cause : Nat) (serviceRequest : Bool) : Start :=
  if [11, 12, 13, 15, 25, 31, 35, 42, 78].contains cause || (cause == 14 && !serviceRequest) then
    .shall else .no

/-- a1) SERVICE REJECT in case e) of 5.6.1.6 for a procedure started in idle mode. -/
@[req "REQ-24301-5.3.1.2.1-009"]
def caseA1 (rejectCaseE startedIdle : Bool) : Start :=
  if rejectCaseE && startedIdle then .may else .no

/-- A TRACKING AREA UPDATE ACCEPT with what the UE had set in its request. -/
structure TauAccept where
  radioCapabilityIdDeletion : Bool := false
  activeFlag : Bool := false
  signallingActive : Bool := false
  startedIdle : Bool := false
  releaseRequested : Bool := false
  releaseSupported : Bool := false
  bearersSetUp : Bool := false

/-- b) the accept carries no deletion indication and neither active flag was set. -/
def quietTauAccept (t : TauAccept) : Bool :=
  !t.radioCapabilityIdDeletion && !t.activeFlag && !t.signallingActive

/-- b) started in idle mode, or a NAS signalling connection release that the network supports. -/
def idleOrRelease (t : TauAccept) : Bool :=
  t.startedIdle || (t.releaseRequested && t.releaseSupported)

/-- b) all the conditions, with no user plane radio bearer set up. -/
@[req "REQ-24301-5.3.1.2.1-010", req "REQ-24301-5.3.1.2.1-015"]
def caseB (t : TauAccept) : Start :=
  if quietTauAccept t && idleOrRelease t && !t.bearersSetUp then .shall else .no

/-- Item b) obliges the UE exactly when every one of its conditions holds. -/
@[req "REQ-24301-5.3.1.2.1-011", req "REQ-24301-5.3.1.2.1-012", req "REQ-24301-5.3.1.2.1-013",
  req "REQ-24301-5.3.1.2.1-014"]
theorem caseB_shall_iff (t : TauAccept) :
    caseB t = .shall ↔
      t.radioCapabilityIdDeletion = false ∧ t.activeFlag = false ∧ t.signallingActive = false ∧
        (t.startedIdle = true ∨ t.releaseRequested = true ∧ t.releaseSupported = true) ∧
        t.bearersSetUp = false := by
  simp [caseB, quietTauAccept, idleOrRelease, Bool.and_eq_true, Bool.or_eq_true, and_assoc]

/-- b1) at completion of a tracking area update that announced an unavailability without the
start of the period. -/
@[req "REQ-24301-5.3.1.2.1-016"]
def caseB1 (tauCompleted includedInformation includedStart : Bool) : Start :=
  if tauCompleted && includedInformation && !includedStart then .may else .no

/-- c) DETACH ACCEPT for an IMSI detach with no user plane radio bearer. -/
@[req "REQ-24301-5.3.1.2.1-017"]
def caseC (m : Received) (sent : Detach.UeDetachType) (bearersSetUp : Bool) : Start :=
  if m == .detachAccept && sent == .imsiDetach && !bearersSetUp then .shall else .no

/-- d) TRACKING AREA UPDATE REJECT with #9 or #10 and no CS fallback call, or #40 not caused by
CS fallback paging and no such call. -/
@[req "REQ-24301-5.3.1.2.1-018", req "REQ-24301-5.3.1.2.1-019", req "REQ-24301-5.3.1.2.1-020"]
def caseD (m : Received) (cause : Nat) (csfbCallPending pagedForCsfb : Bool) : Start :=
  if m == .tauReject && (((cause == 9 || cause == 10) && !csfbCallPending) ||
      (cause == 40 && !pagedForCsfb && !csfbCallPending)) then .shall else .no

/-- e) SERVICE REJECT #9, #10 or #40 answering a SERVICE REQUEST, CONTROL PLANE SERVICE REQUEST,
EXTENDED SERVICE REQUEST for packet services via S1 or EMM TRANSPORT. -/
@[req "REQ-24301-5.3.1.2.1-021"]
def caseE (m : Received) (cause : Nat) (request : InitialMessage) (packetViaS1 : Bool) : Start :=
  if m == .serviceReject && (cause == 9 || cause == 10 || cause == 40) &&
      (request == .serviceRequest || request == .controlPlaneServiceRequest ||
        (request == .extendedServiceRequest && packetViaS1) || request == .emmTransport) then
    .shall else .no

/-- f) #3, #6, #7, #8 or an AUTHENTICATION REJECT. -/
@[req "REQ-24301-5.3.1.2.1-022"]
def caseF (m : Received) (cause : Option Nat) : Start :=
  if cause.any ([3, 6, 7, 8].contains ·) || m == .authenticationReject then .may else .no

/-- g) SERVICE REJECT #39 to an extended service request started in idle mode. -/
@[req "REQ-24301-5.3.1.2.1-023"]
def caseG (m : Received) (cause : Nat) (extendedFromIdle bearersSetUp : Bool) : Start :=
  if m == .serviceReject && cause == 39 && extendedFromIdle && !bearersSetUp then .shall
  else .no

/-- h) a T3448 value that the UE starts; a service message counts only if the service request
procedure began in idle mode. -/
@[req "REQ-24301-5.3.1.2.1-024", req "REQ-24301-5.3.1.2.1-025", req "REQ-24301-5.3.1.2.1-026"]
def caseH (m : Received) (carriesT3448 startsT3448 serviceRequestFromIdle : Bool) : Start :=
  if carriesT3448 && startsT3448 &&
      (((m == .serviceReject || m == .serviceAccept) && serviceRequestFromIdle) ||
        m == .attachAccept || m == .tauAccept) then .shall else .no

/-- i) #22 with a running T3346 value. -/
@[req "REQ-24301-5.3.1.2.1-027"]
def caseI (cause : Nat) (t3346NonZeroAndActive : Bool) : Start :=
  if cause == 22 && t3346NonZeroAndActive then .shall else .no

/-- Request type values of the UE request type IE. -/
inductive UeRequest where
  | signallingConnectionRelease
  | rejectionOfPaging
  deriving DecidableEq, Repr

/-- j) SERVICE ACCEPT answering an extended or control plane service request that asked for a
release or rejected a paging. -/
@[req "REQ-24301-5.3.1.2.1-028"]
def caseJ (m : Received) (sent : InitialMessage) (request : Option UeRequest) : Start :=
  if m == .serviceAccept &&
      (sent == .extendedServiceRequest || sent == .controlPlaneServiceRequest) &&
      request.isSome then .shall else .no

/-- k) SERVICE ACCEPT to a mobile terminating control plane service request without the active
flag, sent in idle mode, with no user plane radio bearer. -/
@[req "REQ-24301-5.3.1.2.1-029"]
def caseK (m : Received) (mobileTerminating activeFlag bearersSetUp sentFromIdle : Bool) : Start :=
  if m == .serviceAccept && mobileTerminating && !activeFlag && !bearersSetUp && sentFromIdle then
    .shall else .no

/-- l) DETACH ACCEPT for an EPS or combined detach. -/
@[req "REQ-24301-5.3.1.2.1-030"]
def caseL (m : Received) (sent : Detach.UeDetachType) : Start :=
  if m == .detachAccept && (sent == .epsDetach || sent == .combinedEpsImsi) then .shall else .no

/-- m) after the completion of a detach that the network asked with "re-attach required". -/
@[req "REQ-24301-5.3.1.2.1-031"]
def caseM (m : Received) (type : Detach.NetDetachType) (detachCompleted : Bool) : Start :=
  if m == .detachRequest && type == .reattachRequired && detachCompleted then .shall else .no

/-- n) #83 in a store and forward satellite cell. -/
@[req "REQ-24301-5.3.1.2.1-032"]
def caseN (cause : Nat) (storeAndForwardCell : Bool) : Start :=
  if cause == 83 && storeAndForwardCell then .may else .no

/-- o) an ESM DATA TRANSPORT whose release assistance indication announces no further data. -/
@[req "REQ-24301-5.3.1.2.1-033"]
def caseO (cpCiot sendsEsmDataTransport : Bool) (releaseAssistance : Option EsmIe.Ddx) : Start :=
  if cpCiot && sendsEsmDataTransport && releaseAssistance == some .noFurther then .may else .no

/-- p) with overhead reduction, an EMM TRANSPORT whose Data container announces no further
data. -/
@[req "REQ-24301-5.3.1.2.1-034"]
def caseP (cpCiot overheadReduction sendsEmmTransport : Bool) (ddx : EsmIe.Ddx) : Start :=
  if cpCiot && overheadReduction && sendsEmmTransport && ddx == .noFurther then .may else .no

/-! ### Expiry and events while T3440 runs -/

/-- Actions of the UE. -/
structure Action where
  stopT3440 : Bool := false
  mayRestartT3440 : Bool := false
  localRelease : Bool := false
  attach : Bool := false
  /-- Wait for the local release at expiry or stop before proceeding. -/
  wait : Bool := false
  maySendOnExisting : Bool := false
  mustSendOnExisting : Bool := false
  mayUseUserPlane : Bool := false
  respondToDetach : Bool := false
  deriving DecidableEq, Repr

/-- Actions at the expiry of T3440. -/
def onExpiry (item : Case) : Action :=
  { localRelease := item != .g && item != .k
    attach := item == .d || item == .e || item == .m }

/-- Local release in cases a, a1, b, b1, c, f, h, i, j, l, n, o and p. -/
@[req "REQ-24301-5.3.1.2.1-035"]
theorem expiry_releases (item : Case)
    (h : item ∈ [Case.a, .a1, .b, .b1, .c, .f, .h, .i, .j, .l, .n, .o, .p]) :
    onExpiry item = { localRelease := true } := by
  cases item <;> simp_all [onExpiry]

/-- Release and new attach in cases d, e and m. -/
@[req "REQ-24301-5.3.1.2.1-036", req "REQ-24301-5.3.1.2.1-037"]
theorem expiry_reattaches :
    onExpiry .d = { localRelease := true, attach := true } ∧
      onExpiry .e = { localRelease := true, attach := true } ∧
      onExpiry .m = { localRelease := true, attach := true } := by decide

/-- What the upper layers may ask to establish in case a1). -/
inductive MoRequest where
  | csEmergencyCall
  | emergencyPdn
  | mmtelVoiceCall
  | moSms
  | imsRegistrationSignalling
  deriving DecidableEq, Repr

/-- a1): for an emergency call or emergency PDN connection, and for MMTEL voice, SMS or IMS
registration signalling that the SERVICE REJECT did not reject, the UE may stop T3440 and
release the connection locally; `takesOption` is the UE's choice to do so. -/
@[req "REQ-24301-5.3.1.2.1-038"]
def mayStopForMoRequest (item : Case) (request : MoRequest) (rejected takesOption : Bool) :
    Action :=
  let permitted := item == .a1 &&
    match request with
    | .csEmergencyCall | .emergencyPdn => true
    | _ => !rejected
  if permitted && takesOption then { stopT3440 := true, localRelease := true } else {}

/-- What the upper layers ask for. -/
inductive Upper where
  /-- NAS signalling not tied to an emergency call or emergency PDN connection. -/
  | ordinarySignalling
  /-- A CS emergency call. -/
  | csEmergencyCall
  /-- A PDN connection for emergency bearer services. -/
  | emergencyPdn
  deriving DecidableEq, Repr

/-- b, c, g: the lower layers set up the user plane radio bearers. Uplink signalling may use the
existing connection and user data the bearers; signalling for an emergency call or emergency PDN
connection has to use the existing connection. -/
@[req "REQ-24301-5.3.1.2.1-039", req "REQ-24301-5.3.1.2.1-040"]
def onBearersSetUp (item : Case) (uplink : Upper) : Action :=
  if item = .b || item = .c || item = .g then
    { stopT3440 := true, maySendOnExisting := true, mayUseUserPlane := true,
      mustSendOnExisting := uplink != .ordinarySignalling }
  else {}

/-- b, c, g, j: a network DETACH REQUEST stops T3440 and is answered. -/
@[req "REQ-24301-5.3.1.2.1-041"]
def onDetachRequest (item : Case) : Action :=
  if item = .b || item = .c || item = .g || item = .j then
    { stopT3440 := true, respondToDetach := true }
  else {}

/-- Upper layer requests while T3440 runs. Cases b, j, k and g wait for ordinary signalling and
stop for emergencies; case c waits unless an emergency PDN connection is asked. -/
def onUpperRequest (item : Case) (u : Upper) : Action :=
  let stop : Action := { stopT3440 := true, localRelease := true }
  match item, u with
  | .b, .ordinarySignalling | .j, .ordinarySignalling | .k, .ordinarySignalling
  | .g, .ordinarySignalling => { wait := true }
  | .b, _ | .j, _ | .k, _ | .g, _ => stop
  | .c, .emergencyPdn => stop
  | .c, _ => { wait := true }
  | .a, .emergencyPdn | .f, .emergencyPdn | .d, .emergencyPdn | .e, .emergencyPdn => stop
  | _, _ => {}

/-- Cases b, j and k. -/
@[req "REQ-24301-5.3.1.2.1-042", req "REQ-24301-5.3.1.2.1-043"]
theorem upper_bjk (item : Case) (h : item = .b ∨ item = .j ∨ item = .k) :
    onUpperRequest item .ordinarySignalling = { wait := true } ∧
      (∀ u, u ≠ .ordinarySignalling →
        onUpperRequest item u = { stopT3440 := true, localRelease := true }) := by
  refine ⟨?_, fun u hu => ?_⟩
  · rcases h with rfl | rfl | rfl <;> rfl
  · rcases h with rfl | rfl | rfl <;> cases u <;> first | rfl | exact absurd rfl hu

/-- Case c: any signalling other than for an emergency PDN connection waits, a CS emergency call
included. -/
@[req "REQ-24301-5.3.1.2.1-048", req "REQ-24301-5.3.1.2.1-049"]
theorem upper_c :
    (∀ u, u ≠ .emergencyPdn → onUpperRequest .c u = { wait := true }) ∧
      onUpperRequest .c .emergencyPdn = { stopT3440 := true, localRelease := true } := by
  refine ⟨fun u hu => ?_, rfl⟩
  cases u <;> first | rfl | exact absurd rfl hu

/-- Cases d, e: emergency PDN request. -/
@[req "REQ-24301-5.3.1.2.1-051"]
theorem upper_de :
    onUpperRequest .d .emergencyPdn = { stopT3440 := true, localRelease := true } ∧
      onUpperRequest .e .emergencyPdn = { stopT3440 := true, localRelease := true } := by decide

/-- Cases a, f: emergency PDN request. -/
@[req "REQ-24301-5.3.1.2.1-052"]
theorem upper_af :
    onUpperRequest .a .emergencyPdn = { stopT3440 := true, localRelease := true } ∧
      onUpperRequest .f .emergencyPdn = { stopT3440 := true, localRelease := true } := by decide

/-- Case g. -/
@[req "REQ-24301-5.3.1.2.1-053", req "REQ-24301-5.3.1.2.1-054"]
theorem upper_g :
    onUpperRequest .g .ordinarySignalling = { wait := true } ∧
      onUpperRequest .g .csEmergencyCall = { stopT3440 := true, localRelease := true } ∧
      onUpperRequest .g .emergencyPdn = { stopT3440 := true, localRelease := true } := by decide

/-- Downlink messages received while T3440 runs, in cases b, j and k. -/
inductive Downlink where
  /-- ESM DATA TRANSPORT or EMM TRANSPORT. -/
  | dataTransport
  /-- DOWNLINK NAS TRANSPORT or DOWNLINK GENERIC NAS TRANSPORT. -/
  | nasTransport
  /-- Activate default, modify or deactivate EPS bearer context request. -/
  | bearerContextRequest
  deriving DecidableEq, Repr

/-- b, j, k: data transport may restart T3440; a NAS transport stops it for a UE registered
without PDN connection; with control plane CIoT the bearer context requests and NAS transports
stop it. -/
@[req "REQ-24301-5.3.1.2.1-044", req "REQ-24301-5.3.1.2.1-045", req "REQ-24301-5.3.1.2.1-046"]
def onDownlink (item : Case) (msg : Downlink) (registeredWithoutPdn cpCiot : Bool) : Action :=
  if item = .b || item = .j || item = .k then
    match msg with
    | .dataTransport => { mayRestartT3440 := true }
    | .nasTransport =>
      if registeredWithoutPdn || cpCiot then { stopT3440 := true, maySendOnExisting := true }
      else {}
    | .bearerContextRequest =>
      if cpCiot then { stopT3440 := true, maySendOnExisting := true } else {}
  else {}

/-- A tracking area update started because the current TAI is not in the list stops T3440, in the
cases the sentence names: e, i, j and a. -/
@[req "REQ-24301-5.3.1.2.1-047"]
def onTauForNewTai (item : Case) (taiNotInList : Bool) : Action :=
  if taiNotInList && (item = .a || item = .e || item = .i || item = .j) then { stopT3440 := true }
  else {}

/-- d, e: release of the RRC connection stops T3440 and triggers a new attach. -/
@[req "REQ-24301-5.3.1.2.1-050"]
def onRrcReleaseWhileRunning (item : Case) : Action :=
  if item = .d || item = .e then { stopT3440 := true, attach := true } else {}

/-- h: bearers set up, or a request for other NAS signalling, stop T3440. -/
@[req "REQ-24301-5.3.1.2.1-055"]
def onCaseHEvent (item : Case) (bearersSetUp otherSignalling : Bool) : Action :=
  if item = .h && (bearersSetUp || otherSignalling) then { stopT3440 := true } else {}

/-- h: no data transport until T3440 expires or is stopped. -/
@[req "REQ-24301-5.3.1.2.1-056"]
def mayUseDataTransport (item : Case) (t3440Running : Bool) : Bool := !(item == .h && t3440Running)

/-- b, h, i, k: on a request for exceptional event data, with exception reporting allowed, the UE
may stop T3440 and release the connection locally; `takesOption` is the UE's choice to do so. -/
@[req "REQ-24301-5.3.1.2.1-057"]
def mayStopForException (item : Case)
    (exceptionDataRequested exceptionReportingAllowed takesOption : Bool) : Action :=
  let permitted := exceptionDataRequested && exceptionReportingAllowed &&
    (item == .b || item == .h || item == .i || item == .k)
  if permitted && takesOption then { stopT3440 := true, localRelease := true } else {}

/-- In connected mode, a CS SERVICE NOTIFICATION that starts a service request stops T3440. -/
@[req "REQ-24301-5.3.1.2.1-058"]
def onCsServiceNotification (mode : Mode) (movesToServiceRequestInitiated : Bool) : Action :=
  if mode == .connected && movesToServiceRequestInitiated then { stopT3440 := true } else {}

/-- PLMN search with T3440 not running: the UE may release locally. -/
@[req "REQ-24301-5.3.1.2.1-060"]
def mayReleaseInPlmnSearch (t3440Running plmnSearch : Bool) : Bool := !t3440Running && plmnSearch

/-- EMM state after a TAU with unavailability information and no start of the period. -/
inductive AfterTau where
  | unchanged
  | releasedNoCellAvailable
  deriving DecidableEq, Repr

/-- With T3440 not running, completion of such a tracking area update releases the connection and
leads to EMM-REGISTERED.NO-CELL-AVAILABLE. -/
@[req "REQ-24301-5.3.1.2.1-061"]
def afterTauCompletion (t3440Running tauCompleted includedInformation includedStart : Bool) :
    AfterTau :=
  if !t3440Running && tauCompleted && includedInformation && !includedStart then
    .releasedNoCellAvailable
  else .unchanged

/-- The MME releases the connection on the ESM request unless it has downlink data or signalling
pending. -/
@[req "REQ-24301-5.3.1.2.2-001"]
def mmeReleases (esmRequestsRelease pendingDownlink : Bool) : Bool :=
  esmRequestsRelease && !pendingDownlink

/-! ## 5.3.1.3 Suspend and resume (user plane CIoT EPS optimization) -/

/-- View of one side of the connection. -/
structure Side where
  mode : Mode := .connected
  connectionEstablished : Bool := true
  secureExchange : Bool := true
  deriving DecidableEq, Repr

/-- With user plane CIoT EPS optimization, suspension keeps the connection and the secure
exchange, in the UE and in the network. -/
@[req "REQ-24301-5.3.1.3-001", req "REQ-24301-5.3.1.3-011"]
def suspend (userPlaneCiot : Bool) (s : Side) : Side :=
  if userPlaneCiot then { s with mode := .idleSuspended } else s

/-- On resumption from EMM-IDLE mode with suspend indication, the UE and the network enter
EMM-CONNECTED mode. -/
@[req "REQ-24301-5.3.1.3-005", req "REQ-24301-5.3.1.3-012"]
def resume (s : Side) : Side :=
  if s.mode = .idleSuspended then { s with mode := .connected } else s

theorem suspend_keeps (userPlaneCiot : Bool) (s : Side) (h : userPlaneCiot = true) :
    (suspend userPlaneCiot s).mode = .idleSuspended ∧
      (suspend userPlaneCiot s).connectionEstablished = s.connectionEstablished ∧
      (suspend userPlaneCiot s).secureExchange = s.secureExchange := by
  subst h
  exact ⟨rfl, rfl, rfl⟩

theorem resume_connects (s : Side) (h : s.mode = .idleSuspended) :
    (resume s).mode = .connected := by
  simp [resume, h]

/-- With user plane CIoT EPS optimization, further indications of the lower layers update the
suspend indication of EMM-IDLE mode. -/
@[req "REQ-24301-5.3.1.3-002"]
def updateSuspendIndication (userPlaneCiot suspended : Bool) (m : Mode) : Mode :=
  match userPlaneCiot, m with
  | false, _ => m
  | true, .connected => .connected
  | true, _ => if suspended then .idleSuspended else .idle

/-- Action for a procedure triggered while suspended. -/
inductive SuspendedTrigger where
  | leaveSuspendAndUpdate
  | requestResume (selection : Selection)
  deriving DecidableEq, Repr

/-- In EMM-IDLE mode with suspend indication, a TAU with a UE radio capability information update
needed leaves the suspension; any other initial message asks for resumption with the cause and
call type of annex D. Nothing of this applies in another mode. -/
@[req "REQ-24301-5.3.1.3-003", req "REQ-24301-5.3.1.3-004"]
def triggerWhileSuspended (mode : Mode) (p : Procedure) (tauWithRadioCapabilityUpdate : Bool) :
    Option SuspendedTrigger :=
  if mode ≠ .idleSuspended then none
  else if tauWithRadioCapabilityUpdate then some .leaveSuspendAndUpdate
  else some (.requestResume (RrcCause.select p))

/-- The pending message at resumption, with the information elements it carries. -/
structure Pending where
  message : InitialMessage
  esmMessageContainer : Bool := false
  nasMessageContainer : Bool := false
  bearerContextStatus : Bool := false
  ueRequestType : Bool := false
  dataContainer : Bool := false
  /-- For an extended service request: service type "packet services via S1". -/
  packetViaS1 : Bool := false

/-- A message that the resumption itself replaces is not sent. -/
def isRedundant (p : Pending) : Bool :=
  match p.message with
  | .serviceRequest => true
  | .controlPlaneServiceRequest =>
    !p.esmMessageContainer && !p.nasMessageContainer && !p.bearerContextStatus && !p.ueRequestType
  | .extendedServiceRequest => p.packetViaS1 && !p.bearerContextStatus && !p.ueRequestType
  | .emmTransport => !p.dataContainer
  | _ => false

/-- A NAS message handed to the lower layers. -/
structure Transmission where
  message : InitialMessage
  ciphered : Bool
  deriving DecidableEq, Repr

/-- What is sent on entering EMM-CONNECTED mode after a resumption: nothing for a redundant
message, any other one ciphered. -/
@[req "REQ-24301-5.3.1.3-006", req "REQ-24301-5.3.1.3-007"]
def sentOnResume (p : Pending) : Option Transmission :=
  if isRedundant p then none else some { message := p.message, ciphered := true }

/-- What the UE does on a fallback indication. -/
structure Fallback where
  mode : Mode
  send : Option InitialMessage := none
  /-- The UE proceeds as if RRC connection establishment had been requested. -/
  asEstablishmentRequested : Bool := false
  deriving DecidableEq, Repr

/-- Fallback at RRC connection resume while idle with suspend indication: idle without that
indication, the pending message goes as for a connection establishment. -/
@[req "REQ-24301-5.3.1.3-008"]
def onFallback (mode : Mode) (pending : Option InitialMessage) : Fallback :=
  if mode = .idleSuspended then
    { mode := .idle, send := pending, asEstablishmentRequested := true }
  else { mode := mode }

/-- After a failed resumption: the mode, and whether the ongoing NAS procedure is restarted. -/
structure ResumeFailure where
  mode : Mode
  restartOngoingProcedure : Bool
  deriving DecidableEq, Repr

/-- Failed resumption: stay suspended or not as the lower layers say, and restart the ongoing
procedure if required. -/
@[req "REQ-24301-5.3.1.3-009", req "REQ-24301-5.3.1.3-010"]
def onResumeFailure (stillSuspended restartRequired : Bool) : ResumeFailure :=
  { mode := if stillSuspended then .idleSuspended else .idle
    restartOngoingProcedure := restartRequired }

end FiveGLean.TS24301.Conn
