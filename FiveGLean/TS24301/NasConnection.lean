/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.EstablishmentCause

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
  | registeredGummei
  | mappedGummeiFrom5gs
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
  if i.n26Required && i.has5gGuti && i.comesFromN1 then .mappedGummeiFrom5gs
  else if i.tin.allowsGuti && i.validGuti then
    if i.loadBalancingTau then .none
    else if i.currentTaInList then .sTmsi
    else .registeredGummei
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
    (hc : i.currentTaInList = false) : routing i = .registeredGummei := by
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

/-- A successful RRC connection (S1) or available tunnelling resources (S101) establish the NAS
signalling connection. -/
@[req "REQ-24301-5.3.1.1-014"]
def onEstablished (_s101 : Bool) : Mode × Bool := (.connected, true)

/-! ## 5.3.1.2 Release and timer T3440 -/

/-- State changes at the release of the lower connection (RRC in S1, cdma2000 in S101). -/
structure Release where
  mode : Mode := .idle
  restartT3444 : Bool := false
  restartT3445 : Bool := false
  startT3447 : Bool := false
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
    startT3447 := i.sgcSupported && (i.serviceGap.any (· != 0)) && i.forMoUplinkData }

@[req "REQ-24301-5.3.1.2.1-001", req "REQ-24301-5.3.1.2.1-059"]
theorem release_enters_idle (i : ReleaseInput) : (onRelease i).mode = .idle := rfl

@[req "REQ-24301-5.3.1.2.1-002", req "REQ-24301-5.3.1.2.1-003"]
theorem release_ecall_timers (i : ReleaseInput) (h : i.ecallOnly = true) :
    (i.forEcall = true → (onRelease i).restartT3444 = true) ∧
      (i.forTestCall = true → (onRelease i).restartT3445 = true) := by
  refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> simp [onRelease, h, h']

/-- T3447 starts if SGC is supported with a non zero gap and the connection was for mobile
originated uplink data. -/
@[req "REQ-24301-5.3.1.2.1-004", req "REQ-24301-5.3.1.2.1-005", req "REQ-24301-5.3.1.2.1-006"]
theorem release_t3447 (i : ReleaseInput) :
    (onRelease i).startT3447 = true ↔
      i.sgcSupported = true ∧ (∃ g, i.serviceGap = some g ∧ g ≠ 0) ∧ i.forMoUplinkData = true := by
  cases h : i.serviceGap <;> simp [onRelease, h, Bool.and_eq_true, and_assoc]

/-- "Extended wait time" from the lower layers is ignored without an ongoing attach, TAU or
service request. -/
@[req "REQ-24301-5.3.1.2.1-007"]
def extendedWaitTime (procedureOngoing : Bool) (value : Nat) : Option Nat :=
  if procedureOngoing then some value else none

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

/-- a) EMM causes, #14 only outside the service request procedure. -/
@[req "REQ-24301-5.3.1.2.1-008"]
def caseA (cause : Nat) (serviceRequest : Bool) : Start :=
  if [11, 12, 13, 15, 25, 31, 35, 42, 78].contains cause || (cause == 14 && !serviceRequest) then
    .shall else .no

/-- a1) SERVICE REJECT in case e) of 5.6.1.6 for a procedure started in idle mode. -/
@[req "REQ-24301-5.3.1.2.1-009"]
def caseA1 (rejectCaseE startedIdle : Bool) : Start :=
  if rejectCaseE && startedIdle then .may else .no

structure TauAccept where
  radioCapabilityIdDeletion : Bool := false
  activeFlag : Bool := false
  signallingActive : Bool := false
  startedIdle : Bool := false
  releaseRequested : Bool := false
  releaseSupported : Bool := false
  bearersSetUp : Bool := false

/-- b) the accept carries no deletion indication and neither active flag was set. -/
@[req "REQ-24301-5.3.1.2.1-011", req "REQ-24301-5.3.1.2.1-012", req "REQ-24301-5.3.1.2.1-013"]
def quietTauAccept (t : TauAccept) : Bool :=
  !t.radioCapabilityIdDeletion && !t.activeFlag && !t.signallingActive

/-- b) started in idle mode, or a NAS signalling connection release that the network supports. -/
@[req "REQ-24301-5.3.1.2.1-014"]
def idleOrRelease (t : TauAccept) : Bool :=
  t.startedIdle || (t.releaseRequested && t.releaseSupported)

/-- b) all the conditions, with no user plane radio bearer set up. -/
@[req "REQ-24301-5.3.1.2.1-010", req "REQ-24301-5.3.1.2.1-015"]
def caseB (t : TauAccept) : Start :=
  if quietTauAccept t && idleOrRelease t && !t.bearersSetUp then .shall else .no

/-- b1) and c). -/
@[req "REQ-24301-5.3.1.2.1-016"]
def caseB1 (unavailabilityWithoutStart : Bool) : Start :=
  if unavailabilityWithoutStart then .may else .no

@[req "REQ-24301-5.3.1.2.1-017"]
def caseC (imsiDetach bearersSetUp : Bool) : Start :=
  if imsiDetach && !bearersSetUp then .shall else .no

/-- d) TRACKING AREA UPDATE REJECT with #9 or #10 and no CS fallback call, or #40 not caused by
CS fallback paging and no such call. -/
@[req "REQ-24301-5.3.1.2.1-018", req "REQ-24301-5.3.1.2.1-019", req "REQ-24301-5.3.1.2.1-020"]
def caseD (cause : Nat) (csfbCallPending pagedForCsfb : Bool) : Start :=
  if ((cause == 9 || cause == 10) && !csfbCallPending) ||
      (cause == 40 && !pagedForCsfb && !csfbCallPending) then .shall else .no

/-- e) SERVICE REJECT for a packet service or EMM TRANSPORT request. -/
@[req "REQ-24301-5.3.1.2.1-021"]
def caseE (cause : Nat) (packetServiceRequest : Bool) : Start :=
  if (cause == 9 || cause == 10 || cause == 40) && packetServiceRequest then .shall else .no

@[req "REQ-24301-5.3.1.2.1-022"]
def caseF (cause : Option Nat) (authenticationReject : Bool) : Start :=
  if cause.any ([3, 6, 7, 8].contains ·) || authenticationReject then .may else .no

@[req "REQ-24301-5.3.1.2.1-023"]
def caseG (cause : Nat) (extendedFromIdle bearersSetUp : Bool) : Start :=
  if cause == 39 && extendedFromIdle && !bearersSetUp then .shall else .no

/-- The message that carried a T3448 value. -/
inductive T3448Carrier where
  | serviceRejectOrAccept
  | attachOrTauAccept
  deriving DecidableEq, Repr

/-- h) a T3448 value that the UE starts; a service message counts only if the procedure began in
idle mode. -/
@[req "REQ-24301-5.3.1.2.1-024", req "REQ-24301-5.3.1.2.1-025", req "REQ-24301-5.3.1.2.1-026"]
def caseH (carrier : T3448Carrier) (started startedIdle : Bool) : Start :=
  match carrier with
  | .serviceRejectOrAccept => if started && startedIdle then .shall else .no
  | .attachOrTauAccept => if started then .shall else .no

/-- i) #22 with a running T3346 value. -/
@[req "REQ-24301-5.3.1.2.1-027"]
def caseI (cause : Nat) (t3346NonZeroAndActive : Bool) : Start :=
  if cause == 22 && t3346NonZeroAndActive then .shall else .no

@[req "REQ-24301-5.3.1.2.1-028"]
def caseJ (releaseOrRejectPagingRequested : Bool) : Start :=
  if releaseOrRejectPagingRequested then .shall else .no

@[req "REQ-24301-5.3.1.2.1-029"]
def caseK (mtRequestWithoutActive bearersSetUp sentFromIdle : Bool) : Start :=
  if mtRequestWithoutActive && !bearersSetUp && sentFromIdle then .shall else .no

/-- l) DETACH ACCEPT for an EPS or combined detach; m) DETACH REQUEST "re-attach required". -/
@[req "REQ-24301-5.3.1.2.1-030", req "REQ-24301-5.3.1.2.1-031"]
def caseLM (epsOrCombinedDetach reattachRequired : Bool) : Start × Start :=
  (if epsOrCombinedDetach then .shall else .no, if reattachRequired then .shall else .no)

@[req "REQ-24301-5.3.1.2.1-032"]
def caseN (cause : Nat) (storeAndForwardCell : Bool) : Start :=
  if cause == 83 && storeAndForwardCell then .may else .no

/-- o) and p): control plane data sent with "no further uplink and no further downlink". -/
@[req "REQ-24301-5.3.1.2.1-033", req "REQ-24301-5.3.1.2.1-034"]
def caseOP (cpCiot overheadReduction noFurtherData : Bool) : Start × Start :=
  (if cpCiot && noFurtherData then .may else .no,
    if cpCiot && overheadReduction && noFurtherData then .may else .no)

/-! ### Expiry and events while T3440 runs -/

/-- Actions of the UE. -/
structure Action where
  stopT3440 : Bool := false
  restartT3440 : Bool := false
  localRelease : Bool := false
  attach : Bool := false
  /-- Wait for the local release at expiry or stop before proceeding. -/
  wait : Bool := false
  sendOnExisting : Bool := false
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

/-- a1): for an emergency call or PDN connection, MO MMTEL voice, MO SMS or IMS registration that
was not rejected, the UE may stop T3440 and release. -/
@[req "REQ-24301-5.3.1.2.1-038"]
def mayStopForMoRequest (item : Case) (emergencyOrAllowedMo : Bool) : Bool :=
  item == .a1 && emergencyOrAllowedMo

/-- b, c, g: user plane bearers set up stop T3440; emergency signalling uses the existing
connection. -/
@[req "REQ-24301-5.3.1.2.1-039", req "REQ-24301-5.3.1.2.1-040"]
def onBearersSetUp (item : Case) (emergencySignalling : Bool) : Action :=
  if item = .b || item = .c || item = .g then
    { stopT3440 := true, sendOnExisting := emergencySignalling }
  else {}

/-- b, c, g, j: a network DETACH REQUEST stops T3440. -/
@[req "REQ-24301-5.3.1.2.1-041"]
def onDetachRequest (item : Case) : Action :=
  if item = .b || item = .c || item = .g || item = .j then { stopT3440 := true } else {}

/-- What the upper layers ask for. -/
inductive Upper where
  /-- NAS signalling not tied to an emergency call or emergency PDN connection. -/
  | ordinarySignalling
  /-- A CS emergency call. -/
  | csEmergencyCall
  /-- A PDN connection for emergency bearer services. -/
  | emergencyPdn
  deriving DecidableEq, Repr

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

/-- Case c. -/
@[req "REQ-24301-5.3.1.2.1-048", req "REQ-24301-5.3.1.2.1-049"]
theorem upper_c :
    onUpperRequest .c .ordinarySignalling = { wait := true } ∧
      onUpperRequest .c .emergencyPdn = { stopT3440 := true, localRelease := true } := by decide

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
  | dataTransport
  | nasTransport
  | bearerContextRequest
  deriving DecidableEq, Repr

/-- ESM DATA TRANSPORT or EMM TRANSPORT may restart T3440; DOWNLINK NAS TRANSPORT stops it
without PDN connection; with control plane CIoT the bearer context requests and transports stop
it. -/
@[req "REQ-24301-5.3.1.2.1-044", req "REQ-24301-5.3.1.2.1-045", req "REQ-24301-5.3.1.2.1-046"]
def onDownlink (msg : Downlink) (withoutPdn cpCiot restartOption : Bool) : Action :=
  match msg with
  | .dataTransport => { restartT3440 := restartOption }
  | .nasTransport =>
    if withoutPdn || cpCiot then { stopT3440 := true, sendOnExisting := true } else {}
  | .bearerContextRequest =>
    if cpCiot then { stopT3440 := true, sendOnExisting := true } else {}

/-- A TAU started because the current TAI is not in the list stops T3440. -/
@[req "REQ-24301-5.3.1.2.1-047"]
def onTauForNewTai (taiNotInList : Bool) : Action :=
  if taiNotInList then { stopT3440 := true } else {}

/-- d, e: release of the RRC connection stops T3440 and triggers a new attach. -/
@[req "REQ-24301-5.3.1.2.1-050"]
def onRrcReleaseWhileRunning (item : Case) : Action :=
  if item = .d || item = .e then { stopT3440 := true, attach := true } else {}

/-- h: bearers set up, or a request for other NAS signalling, stop T3440; data transport waits
for its expiry or stop. -/
@[req "REQ-24301-5.3.1.2.1-055"]
def onCaseHEvent (bearersSetUp otherSignalling : Bool) : Action :=
  if bearersSetUp || otherSignalling then { stopT3440 := true } else {}

@[req "REQ-24301-5.3.1.2.1-056"]
def mayUseDataTransport (item : Case) (t3440Running : Bool) : Bool := !(item == .h && t3440Running)

/-- b, h, i, k: exceptional event data, if exception reporting is allowed. -/
@[req "REQ-24301-5.3.1.2.1-057"]
def mayStopForException (item : Case) (exceptionReportingAllowed : Bool) : Bool :=
  exceptionReportingAllowed && (item == .b || item == .h || item == .i || item == .k)

/-- A CS SERVICE NOTIFICATION that starts a service request stops T3440. -/
@[req "REQ-24301-5.3.1.2.1-058"]
def onCsServiceNotification (movesToServiceRequestInitiated : Bool) : Action :=
  if movesToServiceRequestInitiated then { stopT3440 := true } else {}

/-- PLMN search with T3440 not running: the UE may release locally. -/
@[req "REQ-24301-5.3.1.2.1-060"]
def mayReleaseInPlmnSearch (t3440Running plmnSearch : Bool) : Bool := !t3440Running && plmnSearch

/-- EMM state after a TAU with unavailability information and no start of the period. -/
inductive AfterTau where
  | unchanged
  | releasedNoCellAvailable
  deriving DecidableEq, Repr

@[req "REQ-24301-5.3.1.2.1-061"]
def afterTauCompletion (t3440Running unavailabilityWithoutStart : Bool) : AfterTau :=
  if !t3440Running && unavailabilityWithoutStart then .releasedNoCellAvailable else .unchanged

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

/-- Suspension keeps the connection and the secure exchange, in the UE and in the network. -/
def suspend (s : Side) : Side := { s with mode := .idleSuspended }

/-- Resumption from the suspended state. -/
def resume (s : Side) : Side :=
  if s.mode = .idleSuspended then { s with mode := .connected } else s

@[req "REQ-24301-5.3.1.3-001", req "REQ-24301-5.3.1.3-011"]
theorem suspend_keeps (s : Side) :
    (suspend s).mode = .idleSuspended ∧
      (suspend s).connectionEstablished = s.connectionEstablished ∧
      (suspend s).secureExchange = s.secureExchange := ⟨rfl, rfl, rfl⟩

@[req "REQ-24301-5.3.1.3-005", req "REQ-24301-5.3.1.3-012"]
theorem resume_connects (s : Side) (h : s.mode = .idleSuspended) :
    (resume s).mode = .connected := by
  simp [resume, h]

/-- Further indications of the lower layers update the suspend indication. -/
@[req "REQ-24301-5.3.1.3-002"]
def updateSuspendIndication (suspended : Bool) (m : Mode) : Mode :=
  match m with
  | .connected => .connected
  | _ => if suspended then .idleSuspended else .idle

/-- Action for a procedure triggered while suspended. -/
inductive SuspendedTrigger where
  | leaveSuspendAndUpdate
  | requestResume (selection : Selection)
  deriving DecidableEq, Repr

/-- A TAU with a UE radio capability information update needed leaves the suspension; any other
initial message asks for resumption with the cause and call type of annex D. -/
@[req "REQ-24301-5.3.1.3-003", req "REQ-24301-5.3.1.3-004"]
def triggerWhileSuspended (p : Procedure) (tauWithRadioCapabilityUpdate : Bool) :
    SuspendedTrigger :=
  if tauWithRadioCapabilityUpdate then .leaveSuspendAndUpdate
  else .requestResume (RrcCause.select p)

/-- The pending message at resumption, with the information it carries. -/
structure Pending where
  message : InitialMessage
  /-- It carries an element that the network needs: an ESM or NAS container, bearer context
  status, UE request type or data container. -/
  carriesData : Bool := false
  /-- For an extended service request: service type "packet services via S1". -/
  packetViaS1 : Bool := false

/-- A message that the resumption itself replaces is not sent. -/
def isRedundant (p : Pending) : Bool :=
  match p.message with
  | .serviceRequest => true
  | .controlPlaneServiceRequest | .emmTransport => !p.carriesData
  | .extendedServiceRequest => p.packetViaS1 && !p.carriesData
  | _ => false

/-- The redundant message is dropped; any other one is ciphered and sent on entering
EMM-CONNECTED mode. -/
@[req "REQ-24301-5.3.1.3-006", req "REQ-24301-5.3.1.3-007"]
def sentOnResume (p : Pending) : Option InitialMessage :=
  if isRedundant p then none else some p.message

/-- Fallback at resumption: idle without suspend indication, the pending message goes as if a
connection establishment had been requested. -/
@[req "REQ-24301-5.3.1.3-008"]
def onFallback (pending : Option InitialMessage) : Mode × Option InitialMessage :=
  (.idle, pending)

/-- Failed resumption: stay suspended or not as the lower layers say, and restart the ongoing
procedure if needed. -/
@[req "REQ-24301-5.3.1.3-009", req "REQ-24301-5.3.1.3-010"]
def onResumeFailure (stillSuspended restartNeeded : Bool) : Mode × Bool :=
  (if stillSuspended then .idleSuspended else .idle, restartNeeded)

end FiveGLean.TS24301.Conn
