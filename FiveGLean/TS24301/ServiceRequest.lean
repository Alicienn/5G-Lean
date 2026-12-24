/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachCombined

/-!
# TS 24.301 clauses 5.6.1.1 to 5.6.1.4.3: service request, initiation and accepted procedure

Computable model of the triggers of the service request procedure (cases a to q), its
preconditions and the service request attempt counter, the choice of the request message and its
content for the three kinds of UE (without, with control plane CIoT EPS optimization, and with
overhead reduction), the common procedures, and the completion on the UE and MME sides for each
kind. The abnormal cases and the reject are in `ServiceRequestAbnormal`. Every `@[req]`
declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.ServiceRequest

open FiveGLean.Spec
open FiveGLean.TS24301.AttachAccept

/-- Cases a to q of clause 5.6.1.1 in which the UE invokes the service request procedure. -/
inductive SrCase where
  | a | b | c | d | e | f | g | h | i | j | k | l | m | n | o | p | q
  deriving DecidableEq, Repr

/-- A UE in EMM-IDLE mode paged with its S-TMSI and CN domain "PS" invokes the procedure (case a). -/
@[req "REQ-24301-5.6.1.1-002"]
def invokesOnPsPaging (idle sTmsi cnDomainPs : Bool) : Option SrCase :=
  if idle && sTmsi && cnDomainPs then some .a else none

/-- The UE may initiate the procedure only in EU1 UPDATED with the current TAI in the TAI list and
no EMM specific procedure ongoing. -/
@[req "REQ-24301-5.6.1.1-003" "REQ-24301-5.6.1.1-004" "REQ-24301-5.6.1.1-005"]
def mayInitiate (eu1Updated taiInList emmProcedureOngoing : Bool) : Bool :=
  eu1Updated && taiInList && !emmProcedureOngoing

/-- A MUSIM UE does not request the release of the NAS signalling connection when attached for
emergency bearer services, with an emergency PDN connection, or for an implementation specific
time after emergency bearer services. -/
@[req "REQ-24301-5.6.1.1-006" "REQ-24301-5.6.1.1-007"]
def musimMayRequestRelease (attachedForEmergency emergencyPdn withinCallbackTime : Bool) : Bool :=
  !attachedForEmergency && !emergencyPdn && !withinCallbackTime

/-- Events that reset the service request attempt counter. -/
inductive CounterResetEvent where
  | tauCompleted
  | serviceRequestCompleted
  | serviceRequestRejected
  | movedToDeregistered
  deriving DecidableEq, Repr

/-- A completed tracking area update resets the attempt counter. -/
@[req "REQ-24301-5.6.1.1-010"]
def counterAfter (counter : Nat) (e : Option CounterResetEvent) : Nat :=
  match e with
  | some .tauCompleted | some .serviceRequestCompleted => 0
  | _ => counter

/-- A successfully completed service request for packet services resets the attempt counter. -/
@[req "REQ-24301-5.6.1.1-011"]
def counterAfterServiceRequest (counter : Nat) (forPacketServices successful : Bool) : Nat :=
  if forPacketServices && successful then 0 else counter

/-- A rejected request and the move to EMM-DEREGISTERED reset the counter. -/
@[req "REQ-24301-5.6.1.1-012" "REQ-24301-5.6.1.1-013"]
def counterResetByRejectOrDereg (counter : Nat) (e : CounterResetEvent) : Nat :=
  match e with
  | .serviceRequestRejected | .movedToDeregistered => 0
  | _ => counter

/-- What a service request is initiated for. -/
inductive SrReason where
  | csfbEmergencyCall
  | onexEmergencyCall
  | emergencyPdnConnection
  | other
  deriving DecidableEq, Repr

def SrReason.isEmergency : SrReason → Bool
  | .other => false
  | _ => true

/-- Kind of UE for the initiation clause. -/
inductive SrUeKind where
  | withoutCp
  | cpCiot
  | cpCiotOverheadReduction
  deriving DecidableEq, Repr

/-- Message that starts the procedure. -/
inductive SrMessage where
  | serviceRequest
  | extendedServiceRequestPacket
  | extendedServiceRequest
  | controlPlaneServiceRequest
  | emmTransport
  deriving DecidableEq, Repr

/-- Timers started with the request. -/
inductive SrTimer where
  | t3417
  | t3417ext
  | t3417extMt
  | none
  deriving DecidableEq, Repr

/-- The pending procedure is aborted: its running timer stops and a new request starts. -/
structure Restart where
  stoppedTimer : SrTimer
  newRequest : SrReason
  deriving DecidableEq, Repr

/-- As an implementation option the UE may abort a pending request that is not for an emergency, to
request one for an emergency call or emergency PDN connection. -/
@[req "REQ-24301-5.6.1.1-014"]
def abortPendingFor (pending new : SrReason) (running : SrTimer) (implementationAborts : Bool) :
    Option Restart :=
  if implementationAborts && !pending.isEmergency && new.isEmergency then some ⟨running, new⟩
  else none

/-- The clause to follow (1: 5.6.1.2.1, 2: 5.6.1.2.2, 3: 5.6.1.2.3) per kind of UE. -/
@[req "REQ-24301-5.6.1.2.0A-001" "REQ-24301-5.6.1.2.0A-002" "REQ-24301-5.6.1.2.0A-003"]
def initiationClauses (k : SrUeKind) : List Nat :=
  match k with
  | .withoutCp => [1]
  | .cpCiot => [2]
  | .cpCiotOverheadReduction => [2, 3]

/-- Cases a, b, c, h, k, l and o. -/
def SrCase.sendsServiceRequest (sc : SrCase) : Bool :=
  [SrCase.a, .b, .c, .h, .k, .l, .o].contains sc

/-- For these cases a UE of NAS signalling low priority sends EXTENDED SERVICE REQUEST when the
network supports it for packet services, and SERVICE REQUEST when it does not. -/
@[req "REQ-24301-5.6.1.2.1-001" "REQ-24301-5.6.1.2.1-002"]
def packetRequestMessage (sc : SrCase) (lowPriority networkSupportsExtended : Bool) :
    Option SrMessage :=
  if sc.sendsServiceRequest then
    some (if lowPriority && networkSupportsExtended then .extendedServiceRequestPacket
      else .serviceRequest)
  else none

/-- EMM state after sending or ending a request. -/
inductive SrState where
  | serviceRequestInitiated
  | registeredNormalService
  | registeredNoCellAvailable
  deriving DecidableEq, Repr

/-- CSFB response IE. -/
inductive CsfbResponse where
  | accepted
  | rejected
  deriving DecidableEq, Repr

/-- Timer started and state entered after sending. -/
structure AfterSend where
  timer : SrTimer
  state : SrState
  deriving DecidableEq, Repr

/-- After SERVICE REQUEST or the EXTENDED SERVICE REQUEST for packet services the UE starts T3417
and enters EMM-SERVICE-REQUEST-INITIATED. -/
@[req "REQ-24301-5.6.1.2.1-003"]
def afterPacketRequest (sc : SrCase) (sent : SrMessage) : Option AfterSend :=
  if sc.sendsServiceRequest &&
      (sent = .serviceRequest || sent = .extendedServiceRequestPacket) then
    some ⟨.t3417, .serviceRequestInitiated⟩
  else none

/-- A message sent with the timer started and the state entered. -/
structure Sending where
  message : SrMessage
  timer : SrTimer
  state : SrState
  csfbResponse : Option CsfbResponse := none
  deriving DecidableEq, Repr

/-- Case d. -/
@[req "REQ-24301-5.6.1.2.1-004"]
def caseDRequest (sc : SrCase) : Option Sending :=
  if sc = .d then some ⟨.extendedServiceRequest, .t3417ext, .serviceRequestInitiated, none⟩
  else none

/-- Case e: in EMM-IDLE mode T3417ext-mt is started; in EMM-CONNECTED mode the CSFB response tells
whether the UE accepts the paging. -/
@[req "REQ-24301-5.6.1.2.1-005" "REQ-24301-5.6.1.2.1-006" "REQ-24301-5.6.1.2.1-007"]
def caseERequest (sc : SrCase) (idle acceptsPaging : Bool) : Option Sending :=
  if sc ≠ .e then none
  else if idle then
    some ⟨.extendedServiceRequest, .t3417extMt, .serviceRequestInitiated, none⟩
  else if acceptsPaging then
    some ⟨.extendedServiceRequest, .t3417extMt, .serviceRequestInitiated, some .accepted⟩
  else some ⟨.extendedServiceRequest, .none, .registeredNormalService, some .rejected⟩

/-- Cases f, g, i and j. -/
@[req "REQ-24301-5.6.1.2.1-009"]
def onexRequest (sc : SrCase) : Option Sending :=
  if sc = .f || sc = .g || sc = .i || sc = .j then
    some ⟨.extendedServiceRequest, .t3417, .serviceRequestInitiated, none⟩
  else none

/-- Service type of an EXTENDED SERVICE REQUEST. -/
inductive ServiceType where
  | packetServicesViaS1
  | mtCsfbOr1xCsfb
  deriving DecidableEq, Repr

/-- Request type of the UE request type IE. -/
inductive UeRequestType where
  | releaseNasConnection
  | rejectPaging
  deriving DecidableEq, Repr

/-- Contents of an EXTENDED SERVICE REQUEST of a MUSIM UE. -/
structure ExtendedRequest where
  serviceType : ServiceType
  requestType : Option UeRequestType
  pagingRestriction : Option Nat
  csfbResponse : Option CsfbResponse
  deriving DecidableEq, Repr

/-- Case o: the UE may send a request that removes the paging restriction and asks for the release of
the NAS signalling connection; it carries no Paging restriction IE. -/
@[req "REQ-24301-5.6.1.2.1-010" "REQ-24301-5.6.1.2.1-012"]
def caseORequest (sc : SrCase) (ueChoosesToSend : Bool) : Option ExtendedRequest :=
  if sc = .o && ueChoosesToSend then
    some ⟨.packetServicesViaS1, some .releaseNasConnection, none, none⟩
  else none

/-- In case o the UE starts T3417 and enters EMM-SERVICE-REQUEST-INITIATED. -/
@[req "REQ-24301-5.6.1.2.1-011"]
def caseOAfterSend (sc : SrCase) (sent : Bool) : Option AfterSend :=
  if sc = .o && sent then some ⟨.t3417, .serviceRequestInitiated⟩ else none

structure PqSending where
  request : ExtendedRequest
  timer : SrTimer
  state : SrState
  deriving DecidableEq, Repr

/-- Cases p and q: release of the connection or rejection of PS or CS paging; T3417 starts and the
paging restriction preference is optional. -/
@[req "REQ-24301-5.6.1.2.1-013" "REQ-24301-5.6.1.2.1-014" "REQ-24301-5.6.1.2.1-015" "REQ-24301-5.6.1.2.1-016"]
def casePqSending (sc : SrCase) (rejectsCsPaging : Bool) (preference : Option Nat) :
    Option PqSending :=
  let send (r : ExtendedRequest) : Option PqSending :=
    some ⟨r, .t3417, .serviceRequestInitiated⟩
  match sc with
  | .p => send ⟨.packetServicesViaS1, some .releaseNasConnection, preference, none⟩
  | .q =>
    if rejectsCsPaging then
      send ⟨.mtCsfbOr1xCsfb, some .rejectPaging, preference, some .rejected⟩
    else send ⟨.packetServicesViaS1, some .rejectPaging, preference, none⟩
  | _ => none

/-! ### Control plane CIoT EPS optimization (5.6.1.2.2 and 5.6.1.2.3) -/

/-- A UE using control plane CIoT EPS optimization sends CONTROL PLANE SERVICE REQUEST, starts T3417
and enters EMM-SERVICE-REQUEST-INITIATED. -/
@[req "REQ-24301-5.6.1.2.2-001"]
def cpSending (kind : SrUeKind) : Option Sending :=
  if kind = .withoutCp then none
  else some ⟨.controlPlaneServiceRequest, .t3417, .serviceRequestInitiated, none⟩

/-- Control plane service type. -/
inductive CpServiceType where
  | mobileTerminating
  | mobileOriginating
  deriving DecidableEq, Repr

/-- Case a indicates "mobile terminating request". -/
@[req "REQ-24301-5.6.1.2.2-002"]
def cpCaseAType (sc : SrCase) : Option CpServiceType :=
  if sc = .a then some .mobileTerminating else none

/-- Contents of a CONTROL PLANE SERVICE REQUEST. -/
structure CpRequest where
  serviceType : CpServiceType
  activeFlag : Bool := false
  /-- An ESM DATA TRANSPORT message in the ESM message container. -/
  esmContainer : Option Nat := none
  /-- The NAS message container, used for SMS. -/
  nasContainer : Option Nat := none
  requestType : Option UeRequestType := none
  pagingRestriction : Option Nat := none
  /-- The message is handed to the lower layer in the NAS request (CP-EDT). -/
  inNasRequest : Bool := false
  deriving DecidableEq, Repr

/-- Case b with data on the control plane: the request carries ESM DATA TRANSPORT and, with CP-EDT,
goes in the NAS request. -/
@[req "REQ-24301-5.6.1.2.2-005" "REQ-24301-5.6.1.2.2-006" "REQ-24301-5.6.1.2.2-007"]
def cpCaseBControlPlane (sc : SrCase) (dataViaControlPlane supportsCpEdt : Bool)
    (esmDataTransport : Nat) : Option CpRequest :=
  if sc = .b && dataViaControlPlane then
    some { serviceType := .mobileOriginating, esmContainer := some esmDataTransport,
           inNasRequest := supportsCpEdt }
  else none

/-- Cases b and m with data on the user plane: the "active" flag is 1 and there is no container. -/
@[req "REQ-24301-5.6.1.2.2-008" "REQ-24301-5.6.1.2.2-009"]
def cpCaseBmUserPlane (sc : SrCase) (dataViaUserPlane : Bool) : Option CpRequest :=
  if (sc = .b || sc = .m) && dataViaUserPlane then
    some { serviceType := .mobileOriginating, activeFlag := true }
  else none

/-- Case c: SMS goes in the NAS message container without an ESM container; other signalling has no
container. -/
@[req "REQ-24301-5.6.1.2.2-010" "REQ-24301-5.6.1.2.2-011" "REQ-24301-5.6.1.2.2-012"]
def cpCaseC (sc : SrCase) (sms : Option Nat) : Option CpRequest :=
  if sc = .c then some { serviceType := .mobileOriginating, nasContainer := sms } else none

/-- Cases p and q: request type and service type, optional paging restriction preference, no
containers. -/
@[req "REQ-24301-5.6.1.2.2-013" "REQ-24301-5.6.1.2.2-014"]
def cpCasePq (sc : SrCase) (preference : Option Nat) : Option CpRequest :=
  match sc with
  | .p => some { serviceType := .mobileOriginating, requestType := some .releaseNasConnection,
                 pagingRestriction := preference }
  | .q => some { serviceType := .mobileTerminating, requestType := some .rejectPaging,
                 pagingRestriction := preference }
  | _ => none

/-- Case o: no Paging restriction IE, an optional release request, and no container when releasing. -/
@[req "REQ-24301-5.6.1.2.2-015" "REQ-24301-5.6.1.2.2-016" "REQ-24301-5.6.1.2.2-017" "REQ-24301-5.6.1.2.2-018"]
def cpCaseORequest (sc : SrCase) (releaseRequested : Bool) (esm nas : Option Nat) :
    Option CpRequest :=
  if sc = .o then
    some { serviceType := .mobileOriginating,
           esmContainer := if releaseRequested then none else esm,
           nasContainer := if releaseRequested then none else nas,
           requestType := if releaseRequested then some .releaseNasConnection else none }
  else none

/-- With overhead reduction the UE sends EMM TRANSPORT, starts T3417 and enters
EMM-SERVICE-REQUEST-INITIATED. -/
@[req "REQ-24301-5.6.1.2.3-001"]
def transportSending (kind : SrUeKind) : Option Sending :=
  if kind = .cpCiotOverheadReduction then
    some ⟨.emmTransport, .t3417, .serviceRequestInitiated, none⟩
  else none

inductive TransportPurpose where
  | pagingResponse
  | userData
  | sms
  | lcs
  | other
  deriving DecidableEq, Repr

/-- The UE may use EMM TRANSPORT to respond to paging and to send user data, SMS or LCS messages. -/
@[req "REQ-24301-5.6.1.2.3-002"]
def mayUseEmmTransport (kind : SrUeKind) (purpose : TransportPurpose) : Bool :=
  kind = .cpCiotOverheadReduction && purpose ≠ .other

/-- Case a may carry the Data container IE. -/
@[req "REQ-24301-5.6.1.2.3-003"]
def emmTransportMayCarryData (sc : SrCase) : Bool := sc == .a

/-- Data type field of the Data container IE. -/
inductive DataType where
  | controlPlaneUserData
  | sms
  | locationServices
  deriving DecidableEq, Repr

/-- Data container IE of an EMM TRANSPORT message. -/
structure DataContainer where
  dataType : DataType
  payload : Nat
  bearerIdentity : Option Nat := none
  ddx : Option Nat := none
  additionalInfo : Option Nat := none
  deriving DecidableEq, Repr

/-- Case b: pending user data with its bearer identity and DDX. -/
@[req "REQ-24301-5.6.1.2.3-004"]
def caseBContainer (sc : SrCase) (userData bearerIdentity : Nat) (ddx : Option Nat) :
    Option DataContainer :=
  if sc = .b then
    some ⟨.controlPlaneUserData, userData, some bearerIdentity, ddx, none⟩
  else none

/-- Case b with CP-EDT: the message goes in the NAS request to the lower layer. -/
@[req "REQ-24301-5.6.1.2.3-005"]
def transportInNasRequest (sc : SrCase) (supportsCpEdt : Bool) : Bool := sc = .b && supportsCpEdt

inductive CaseCContent where
  | sms (message : Nat)
  | lcs (message : Nat) (additionalInfo ddx : Option Nat)
  deriving DecidableEq, Repr

/-- Case c: the SMS or LCS message is the payload of the Data container. -/
@[req "REQ-24301-5.6.1.2.3-006" "REQ-24301-5.6.1.2.3-007"]
def caseCContainer (sc : SrCase) (content : CaseCContent) : Option DataContainer :=
  if sc ≠ .c then none
  else match content with
    | .sms message => some ⟨.sms, message, none, none, none⟩
    | .lcs message info ddx => some ⟨.locationServices, message, none, ddx, info⟩

/-- The MME may initiate EMM common procedures on receipt of any of the request messages. -/
def mayInitiateCommonProcedures (requestReceived : Bool) : Bool := requestReceived

/-! ### Completion for a UE without control plane CIoT optimization (5.6.1.4.1) -/

/-- UE state after a successful completion. -/
structure UeAfterService where
  counter : Nat
  t3417Running : Bool
  registered : Bool
  noCellAvailable : Bool := false
  deriving DecidableEq, Repr

def completed : UeAfterService := { counter := 0, t3417Running := false, registered := true }

def SrMessage.isPacketRequest (m : SrMessage) : Bool :=
  m = .serviceRequest || m = .extendedServiceRequestPacket

/-- Cases a, b, c and o. -/
def SrCase.abco (sc : SrCase) : Bool := sc = .a || sc = .b || sc = .c || sc = .o

/-- With EMM-REGISTERED without PDN connection and no active bearer contexts the MME answers cases a,
b, c and o with SERVICE ACCEPT. -/
@[req "REQ-24301-5.6.1.4.1-001"]
def mmeSendsAcceptWithoutBearers (supportedByBoth noActiveBearers : Bool) (sc : SrCase)
    (received : SrMessage) (commonProceduresDone : Bool) : Bool :=
  supportedByBoth && noActiveBearers && sc.abco && received.isPacketRequest &&
    commonProceduresDone

/-- The UE treats that SERVICE ACCEPT as successful completion. -/
@[req "REQ-24301-5.6.1.4.1-002"]
def ueCompletionOnAccept (supportedByBoth noActiveBearers : Bool) (sc : SrCase)
    (acceptReceived : Bool) : Option UeAfterService :=
  if supportedByBoth && noActiveBearers && sc.abco && acceptReceived then some completed
  else none

/-- Otherwise, for cases a, b, c, h, k, l and o the indication that the user plane radio bearer is set
up completes the procedure: counter reset, T3417 stopped, EMM-REGISTERED. -/
@[req "REQ-24301-5.6.1.4.1-003" "REQ-24301-5.6.1.4.1-004"]
def completionByRadioBearer (sc : SrCase) (bearerSetUp : Bool) : Option UeAfterService :=
  if bearerSetUp && [SrCase.a, .b, .c, .h, .k, .l, .o].contains sc then some completed else none

/-- Contexts active in the network that the UE indicates as inactive. -/
def mmeLocalDeactivation (activeInNetwork activeInUe : List Nat) : List Nat :=
  activeInNetwork.filter (fun b => !activeInUe.contains b)

/-- With an EPS bearer context status IE in the request the network deactivates locally the contexts
that the UE indicates as inactive. -/
@[req "REQ-24301-5.6.1.4.1-005"]
def mmeDeactivationFromStatus (activeInNetwork : List Nat) (status : Option (List Nat)) :
    List Nat :=
  match status with
  | some activeInUe => mmeLocalDeactivation activeInNetwork activeInUe
  | none => []

/-- A default bearer marked inactive makes the MME deactivate locally all contexts of the PDN
connection, also the last one when EMM-REGISTERED without PDN connection is supported. -/
@[req "REQ-24301-5.6.1.4.1-006" "REQ-24301-5.6.1.4.1-007"]
def mmeReleasesPdnConnection (defaultMarkedInactive lastPdn emmRegWithoutPdnSupported : Bool) :
    Bool :=
  defaultMarkedInactive && (!lastPdn || emmRegWithoutPdnSupported)

/-- An MA PDU session without non-3GPP user plane resources is released locally when its default
bearer is deactivated. -/
@[req "REQ-24301-5.5.3.2.4-051" "REQ-24301-5.5.3.2.4-128" "REQ-24301-5.6.1.4.1-008"]
def releasesMaPduSession (defaultDeactivated noNon3gppResources : Bool) : Bool :=
  defaultDeactivated && noNon3gppResources

structure CsgOutcome where
  accepted : Bool
  deactivated : List Nat
  deriving DecidableEq, Repr

/-- With an expired CSG subscription and an emergency PDN connection the request is accepted and only
the non-emergency bearers (second component false) are deactivated. -/
@[req "REQ-24301-5.6.1.4.1-009" "REQ-24301-5.6.1.4.1-010"]
def csgExpiredHandling (sentInCsgCell subscriptionExpiredOrRemoved emergencyPdn : Bool)
    (received : SrMessage) (bearers : List (Nat × Bool)) : Option CsgOutcome :=
  if sentInCsgCell && subscriptionExpiredOrRemoved && emergencyPdn && received.isPacketRequest then
    some ⟨true, (bearers.filter (fun b => !b.2)).map (·.1)⟩
  else none

structure CsfbCompleted where
  stoppedTimer : SrTimer
  state : SrState
  mmToldSuccess : Bool
  deriving DecidableEq, Repr

/-- Case d, and case e with "CS fallback accepted": the inter-system change completes the procedure,
the MM sublayer is told, the timer stops and EMM-REGISTERED.NO-CELL-AVAILABLE is entered. -/
@[req "REQ-24301-5.6.1.4.1-011" "REQ-24301-5.6.1.4.1-012" "REQ-24301-5.6.1.4.1-013"]
def csfbCompletion (sc : SrCase) (accepted interSystemChangeDone : Bool) : Option CsfbCompleted :=
  if interSystemChangeDone && sc = .d then
    some ⟨.t3417ext, .registeredNoCellAvailable, true⟩
  else if interSystemChangeDone && sc = .e && accepted then
    some ⟨.t3417extMt, .registeredNoCellAvailable, true⟩
  else none

/-- Events from cdma2000 1x during 1xCS fallback. -/
inductive OnexEvent where
  | redirectionOrChange
  | dualRxTxRedirection
  | rejection
  deriving DecidableEq, Repr

/-- How the service request ends. -/
structure OnexEnd where
  successful : Bool
  t3417Running : Bool
  state : SrState
  selects1x : Bool
  deriving DecidableEq, Repr

/-- Cases f and g: redirection or change to cdma2000 1x, dual Rx/Tx redirection and rejection. -/
@[req "REQ-24301-5.6.1.4.1-014" "REQ-24301-5.6.1.4.1-015" "REQ-24301-5.6.1.4.1-016"]
def onexOutcome (sc : SrCase) (event : OnexEvent) : Option OnexEnd :=
  if sc = .f || sc = .g then
    match event with
    | .redirectionOrChange => some ⟨true, false, .registeredNoCellAvailable, false⟩
    | .dualRxTxRedirection => some ⟨true, false, .registeredNormalService, true⟩
    | .rejection => some ⟨false, false, .registeredNormalService, false⟩
  else none

/-- Cases i and j: a release of the signalling connection completes the procedure. -/
@[req "REQ-24301-5.6.1.4.1-017"]
def casesIJRelease (sc : SrCase) (released : Bool) : Option OnexEnd :=
  if released && (sc = .i || sc = .j) then
    some ⟨true, false, .registeredNoCellAvailable, false⟩
  else none

/-- MUSIM release or paging rejection requests complete with SERVICE ACCEPT. -/
@[req "REQ-24301-5.6.1.4.1-018"]
def musimCompletion (sc : SrCase) (releaseOrReject accepted : Bool) : Option UeAfterService :=
  if accepted && releaseOrReject && (sc == .o || sc == .p || sc == .q) then some completed else none

/-- After a successful packet services request the UE deactivates locally the contexts without user
plane radio bearer (second component false), except for MUSIM release or rejection requests. -/
@[req "REQ-24301-5.6.1.4.1-019"]
def ueDeactivationAfterPacketService (bearers : List (Nat × Bool)) (sent : SrMessage)
    (successful musimReleaseOrReject : Bool) : List Nat :=
  if sent.isPacketRequest && successful && !musimReleaseOrReject then
    (bearers.filter (fun b => !b.2)).map (·.1)
  else []

/-- For CS fallback or 1xCS fallback with radio bearer establishment the same happens on the lower
layer indication. -/
@[req "REQ-24301-5.6.1.4.1-020"]
def ueDeactivationAfterCsfbEstablishment (bearers : List (Nat × Bool))
    (forCsfb bearerEstablishmentIndicated : Bool) : List Nat :=
  if forCsfb && bearerEstablishmentIndicated then (bearers.filter (fun b => !b.2)).map (·.1)
  else []

/-- The address or identifier given by the lower layer differs, or none is given. -/
def addressMismatch (provided : Option Nat) (stored : Nat) : Bool :=
  match provided with
  | some a => a != stored
  | none => true

structure LipaOutcome where
  deactivated : List Nat
  accepted : Bool
  deriving DecidableEq, Repr

/-- A UE with a LIPA PDN connection outside its L-GW: the LIPA contexts are deactivated locally and
the request is not accepted when no active context remains. -/
@[req "REQ-24301-5.6.1.4.1-021" "REQ-24301-5.6.1.4.1-022"]
def lipaHandling (providedGw : Option Nat) (lipaPgw : Nat) (lipaBearers otherBearers : List Nat) :
    Option LipaOutcome :=
  if !lipaBearers.isEmpty && addressMismatch providedGw lipaPgw then
    some ⟨lipaBearers, !otherBearers.isEmpty⟩
  else none

/-- A SIPTO at the local network PDN connection with what the lower layer provides. -/
inductive SiptoConnection where
  | standalone (storedLhnId : Nat) (providedLhnId : Option Nat)
  | collocated (pgw : Nat) (providedLgw : Option Nat)
  deriving DecidableEq, Repr

def SiptoConnection.leftLocalNetwork : SiptoConnection → Bool
  | .standalone stored provided => addressMismatch provided stored
  | .collocated pgw provided => addressMismatch provided pgw

/-- When all remaining PDN connections are SIPTO at the local network the request is not accepted. -/
@[req "REQ-24301-5.6.1.4.1-023"]
def siptoRejects (c : SiptoConnection) (allRemainingSipto : Bool) : Bool :=
  c.leftLocalNetwork && allRemainingSipto

structure EsmDeactivation where
  bearer : Nat
  cause : Nat
  deriving DecidableEq, Repr

/-- Otherwise, after the S1 bearers are set up, the default bearer of each such connection is
deactivated with ESM cause #39. -/
@[req "REQ-24301-5.6.1.4.1-024"]
def siptoReactivations (c : SiptoConnection) (otherRemains setsUpBearers s1SetUpDone : Bool)
    (siptoDefaultBearers : List Nat) : List EsmDeactivation :=
  if c.leftLocalNetwork && otherRemains && setsUpBearers && s1SetUpDone then
    siptoDefaultBearers.map (⟨·, 39⟩)
  else []

/-- The MME deletes any stored paging restriction when the SERVICE REQUEST or the EXTENDED SERVICE
REQUEST of a MUSIM UE carries none. -/
@[req "REQ-24301-5.6.1.4.1-025" "REQ-24301-5.6.1.4.1-026"]
def storedPagingRestrictionAfter (_stored received : Option Nat) (serviceRequestOnly : Bool) : Option Nat :=
  if serviceRequestOnly then none else received

/-- The MME accepts or rejects a requested paging restriction and tells the UE; a rejected one is
discarded. -/
inductive PagingDecision where
  | accepted
  | rejected
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.4.1-027" "REQ-24301-5.6.1.4.1-029"]
def pagingRestrictionDecision (requested : Option Nat) (acceptable : Bool) :
    Option PagingDecision × Option Nat :=
  match requested with
  | none => (none, none)
  | some r => if acceptable then (some .accepted, some r) else (some .rejected, none)

/-- Radio bearers that E-UTRAN fails to establish lead to local deactivation of the bearer contexts. -/
def failedRadioBearerDeactivation (failedBearers : List Nat) : List Nat := failedBearers

/-- The network considers the procedure completed (cases for a UE not using control plane CIoT). -/
def networkCompletes (notUsingCpCiot : Bool) : Bool := notUsingCpCiot

/-! ### Completion for a UE using control plane CIoT optimization (5.6.1.4.2) -/

/-- Why the MME may have to answer case a with SERVICE ACCEPT. -/
structure CpAcceptNeeds where
  syncForCpOnlyContext : Bool := false
  syncForOtherContext : Bool := false
  downlinkUserPlanePending : Bool := false
  activeFlag : Bool := false
  backoffStored : Bool := false
  decidesToDeactivate : Bool := false
  forbiddenTais : Bool := false
  sfParameters : Bool := false
  deriving DecidableEq, Repr

def CpAcceptNeeds.syncRequired (n : CpAcceptNeeds) : Bool :=
  n.syncForCpOnlyContext ||
    (n.syncForOtherContext && !n.downlinkUserPlanePending && !n.activeFlag)

/-- Case a. -/
@[req "REQ-24301-5.6.1.4.2-005"]
def mmeCaseAMustAccept (sc : SrCase) (type : CpServiceType) (commonProceduresDone : Bool)
    (n : CpAcceptNeeds) : Bool :=
  sc = .a && type = .mobileTerminating && commonProceduresDone &&
    (n.syncRequired || (n.backoffStored && n.decidesToDeactivate) || n.forbiddenTais ||
      n.sfParameters)

def cpCaseBReceived (sc : SrCase) (type : CpServiceType) (commonProceduresDone : Bool) : Bool :=
  sc = .b && type = .mobileOriginating && commonProceduresDone

inductive MmeOption where
  | releaseConnection
  | setUpUserPlane
  | sendEsmData
  | sendNasSignalling
  deriving DecidableEq, Repr

structure MmeCaseBState where
  esmReleaseIndication : Bool := false
  downlinkUserDataPending : Bool := false
  downlinkSignallingPending : Bool := false
  userPlaneDataPending : Bool := false
  activeFlag : Bool := false
  controlPlaneDataPending : Bool := false
  securityModeControlInitiated : Bool := false
  acceptSentForSync : Bool := false
  otherActionInitiated : Bool := false
  deriving DecidableEq, Repr

/-- What the MME may do in case b. -/
@[req "REQ-24301-5.6.1.4.2-007" "REQ-24301-5.6.1.4.2-008" "REQ-24301-5.6.1.4.2-009" "REQ-24301-5.6.1.4.2-010"]
def mmeCaseBMay (sc : SrCase) (type : CpServiceType) (commonProceduresDone : Bool)
    (st : MmeCaseBState) (action : MmeOption) : Bool :=
  cpCaseBReceived sc type commonProceduresDone &&
    match action with
    | .releaseConnection =>
      st.esmReleaseIndication && !st.downlinkUserDataPending && !st.downlinkSignallingPending
    | .setUpUserPlane => st.userPlaneDataPending || st.activeFlag
    | .sendEsmData => st.controlPlaneDataPending
    | .sendNasSignalling => st.downlinkSignallingPending

/-- The MME may complete with SERVICE ACCEPT when it did none of the other things. -/
@[req "REQ-24301-5.6.1.4.2-011"]
def mmeCaseBMaySendAccept (sc : SrCase) (type : CpServiceType) (commonProceduresDone : Bool)
    (st : MmeCaseBState) : Bool :=
  cpCaseBReceived sc type commonProceduresDone && !st.securityModeControlInitiated &&
    !st.acceptSentForSync && !st.otherActionInitiated

structure BearerContext where
  identity : Nat
  active : Bool
  sgiPdn : Bool
  controlPlaneOnly : Bool
  deriving DecidableEq, Repr

inductive CaseMAnswer where
  | setUp (bearers : List Nat)
  | serviceAccept
  deriving DecidableEq, Repr

/-- Case m: the user plane is set up for the active SGi contexts without control plane only
indication, or else SERVICE ACCEPT completes. -/
@[req "REQ-24301-5.6.1.4.2-012" "REQ-24301-5.6.1.4.2-013"]
def mmeCaseM (sc : SrCase) (type : CpServiceType) (activeFlag accepts : Bool)
    (bearers : List BearerContext) : Option CaseMAnswer :=
  if sc = .m && type = .mobileOriginating && activeFlag then
    some (if accepts then
      .setUp ((bearers.filter (fun b => b.active && b.sgiPdn && !b.controlPlaneOnly)).map
        (·.identity))
    else .serviceAccept)
  else none

/-- Without a Paging restriction IE the stored restriction is deleted; otherwise accepted or
rejected with the decision in EPS additional request result. -/
@[req "REQ-24301-5.6.1.4.2-020" "REQ-24301-5.6.1.4.2-021" "REQ-24301-5.6.1.4.2-023"]
def cpPagingRestriction (requested : Option Nat) (acceptable : Bool) : Option PagingDecision × Option Nat :=
  pagingRestrictionDecision requested acceptable

/-- Cases p and q: a rejected restriction also deletes the stored one. -/
@[req "REQ-24301-5.6.1.4.2-024"]
def storedRestrictionAfterRejection (sc : SrCase) (requestType : Option UeRequestType)
    (requested : Option Nat) (acceptable : Bool) (stored : Option Nat) : Option Nat :=
  if (sc = .p || sc = .q) && requestType.isSome && requested.isSome && !acceptable then none
  else stored

/-- Cases p and q: the NAS signalling connection is released after completion. -/
@[req "REQ-24301-5.6.1.4.2-025"]
def releasesConnectionAfter (sc : SrCase) (requestType : Option UeRequestType)
    (requested : Option Nat) (procedureCompleted : Bool) : Bool :=
  (sc = .p || sc = .q) && requestType.isSome && requested.isSome && procedureCompleted

/-- In NB-S1 mode the MME checks the multiple DRB support of the UE before setting up additional user
plane radio bearers. -/
@[req "REQ-24301-5.6.1.4.2-026"]
def mmeChecksDrbSupport (nbS1 : Bool) (sc : SrCase) (needsSetUp ueMultipleDrb : Bool) :
    Option Bool :=
  if nbS1 && (sc = .a || sc = .b || sc = .c || sc = .m) && needsSetUp then some ueMultipleDrb
  else none

/-- Cases a, b and c. -/
def SrCase.abc (sc : SrCase) : Bool := sc = .a || sc = .b || sc = .c

/-- EPS bearer context status in a CONTROL PLANE SERVICE REQUEST of cases a, b and c. -/
@[req "REQ-24301-5.6.1.4.2-027"]
def cpDeactivationFromStatus (sc : SrCase) (activeInNetwork : List Nat)
    (status : Option (List Nat)) : List Nat :=
  if sc.abc then mmeDeactivationFromStatus activeInNetwork status else []

/-- A default bearer marked inactive in that IE. -/
@[req "REQ-24301-5.6.1.4.2-028" "REQ-24301-5.6.1.4.2-029"]
def cpReleasesPdnConnection (markedInactiveInCpRequest lastPdn emmRegWithoutPdn : Bool) : Bool :=
  mmeReleasesPdnConnection markedInactiveInCpRequest lastPdn emmRegWithoutPdn

/-- The SERVICE ACCEPT includes the MME's EPS bearer context status when the request had one,
except when no EPS bearer context exists; the MME may also include it to synchronise. -/
@[req "REQ-24301-5.5.3.2.4-052" "REQ-24301-5.6.1.4.2-030" "REQ-24301-5.6.1.4.2-031"]
def acceptIncludesBearerStatus (requestHadStatus noContextExists needsSync : Bool) : Bool :=
  (requestHadStatus && !noContextExists) || needsSync

/-- T3448 goes in the SERVICE ACCEPT when the request had ESM DATA TRANSPORT and announced no further
data, the UE supports the back-off timer and the MME activates congestion control. -/
@[req "REQ-24301-5.6.1.4.2-032"]
def cpIncludesT3448 (withEsmDataTransport noFurtherData ueSupportsBackoff decidesToActivate :
    Bool) : Bool :=
  withEsmDataTransport && noFurtherData && ueSupportsBackoff && decidesToActivate

structure CcDeactivated where
  storedBackoff : Option Nat
  includesT3448 : Bool
  deriving DecidableEq, Repr

/-- Deactivating congestion control deletes the stored back-off time and leaves T3448 out. -/
@[req "REQ-24301-5.6.1.4.2-033"]
def onDeactivateCongestionControl (sendsAccept decidesToDeactivate : Bool) : Option CcDeactivated :=
  if sendsAccept && decidesToDeactivate then some ⟨none, false⟩ else none

/-- S&F satellite operation parameters may be included for a UE supporting S&F with the MME in S&F
mode. Their content is `SfParams`. -/
@[req "REQ-24301-5.6.1.4.2-034" "REQ-24301-5.6.1.4.2-035" "REQ-24301-5.6.1.4.2-036" "REQ-24301-5.6.1.4.2-037"]
def cpMayIncludeSf (ueSf mmeSfMode mmeIncludes : Bool) (p : SfParams) : Option SfParams :=
  mayIncludeSfParams ueSf mmeSfMode mmeIncludes p

/-- With a bearer context status in the request or a needed synchronisation the MME is done when it
sends SERVICE ACCEPT. -/
@[req "REQ-24301-5.6.1.4.2-040"]
def mmeCpCompletedOnAccept (sc : SrCase) (statusIncluded needsSync sendsAccept : Bool) : Bool :=
  (sc = .a || sc = .b || sc = .c || sc = .m) && (statusIncluded || needsSync) && sendsAccept

structure IdleCompletion where
  acceptSentOrReleaseDecided : Bool
  integrityOk : Bool
  containersDeciphered : Bool
  bearerSetupRequired : Bool
  downlinkPending : Bool
  deriving DecidableEq, Repr

def IdleCompletion.holds (i : IdleCompletion) : Bool :=
  i.acceptSentOrReleaseDecided && i.integrityOk && i.containersDeciphered &&
    !i.bearerSetupRequired && !i.downlinkPending

/-- Without them, sending SERVICE ACCEPT or deciding the release completes when the request passed
integrity and deciphering, no bearer is needed and nothing is pending. -/
@[req "REQ-24301-5.6.1.4.2-042"]
def mmeCpCompletedIdle (statusIncluded needsSync : Bool) (i : IdleCompletion) : Bool :=
  !statusIncluded && !needsSync && i.holds

inductive Forwarded where
  | toEsmLayer (contents : Nat)
  | nasContainer (contents : Nat)
  deriving DecidableEq, Repr

/-- On completion the MME forwards the ESM and NAS message container contents. -/
@[req "REQ-24301-5.6.1.4.2-043" "REQ-24301-5.6.1.4.2-044" "REQ-24301-5.6.1.4.2-045"]
def mmeForwardsContainers (completed : Bool) (esm nas : Option Nat) : List Forwarded :=
  if completed then esm.toList.map .toEsmLayer ++ nas.toList.map .nasContainer else []

/-- What the UE receives while it waits. -/
inductive UeEvent where
  | securityModeCommand
  | protectedEmm (serviceReject commonProcedure : Bool)
  | protectedEsm
  | userPlaneSetUp
  deriving DecidableEq, Repr

def UeEvent.completes : UeEvent → Bool
  | .protectedEmm serviceReject commonProcedure => !serviceReject && !commonProcedure
  | _ => true

/-- Cases a, b and c: these receipts are successful completion. -/
@[req "REQ-24301-5.6.1.4.2-046" "REQ-24301-5.6.1.4.2-047" "REQ-24301-5.6.1.4.2-048" "REQ-24301-5.6.1.4.2-049"]
def cpUeCompletionEvent (sc : SrCase) (e : UeEvent) : Bool := sc.abc && e.completes

/-- The bearer set up indication completes: counter reset, T3417 stopped, EMM-REGISTERED. -/
@[req "REQ-24301-5.6.1.4.2-050" "REQ-24301-5.6.1.4.2-051"]
def cpUeCompletionByRadioBearer (sc : SrCase) (bearerSetUp : Bool) : Option UeAfterService :=
  if sc.abc && bearerSetUp then some completed else none

/-- With the "active" flag the UE deactivates locally the contexts without user plane radio bearer,
except for MUSIM release or rejection requests. -/
@[req "REQ-24301-5.6.1.4.2-052"]
def cpLocalDeactivation (radioBearerRequested successful musimReleaseOrReject : Bool)
    (bearers : List (Nat × Bool)) : List Nat :=
  if radioBearerRequested && successful && !musimReleaseOrReject then
    (bearers.filter (fun b => !b.2)).map (·.1)
  else []

/-- Case m: the bearer indication or a SERVICE ACCEPT completes. -/
@[req "REQ-24301-5.6.1.4.2-053" "REQ-24301-5.6.1.4.2-054" "REQ-24301-5.6.1.4.2-055"]
def cpCaseMCompletion (sc : SrCase) (bearerSetUp acceptReceived : Bool) : Option UeAfterService :=
  if sc = .m && (bearerSetUp || acceptReceived) then some completed else none

/-- Effect of the lower layer indication that the RRC connection is released. -/
inductive RrcReleaseEffect where
  | completes (after : UeAfterService)
  | abnormalCaseItemB
  deriving DecidableEq, Repr

/-- Case b completes; cases a, c and m follow 5.6.1.6 item b. -/
@[req "REQ-24301-5.6.1.4.2-056" "REQ-24301-5.6.1.4.2-057" "REQ-24301-5.6.1.4.2-058"]
def cpRrcRelease (sc : SrCase) : Option RrcReleaseEffect :=
  if sc = .b then some (.completes completed)
  else if sc = .a || sc = .c || sc = .m then some .abnormalCaseItemB
  else none

structure PqCompleted where
  after : UeAfterService
  deactivated : List Nat
  deriving DecidableEq, Repr

/-- Cases p and q: SERVICE ACCEPT completes and no bearer context is deactivated. -/
@[req "REQ-24301-5.6.1.4.2-059"]
def cpPqCompletion (sc : SrCase) (requestType : Option UeRequestType) (acceptReceived : Bool) :
    Option PqCompleted :=
  if (sc = .p || sc = .q) && requestType.isSome && acceptReceived then some ⟨completed, []⟩
  else none

/-- Case o completes with SERVICE ACCEPT. -/
@[req "REQ-24301-5.6.1.4.2-060" "REQ-24301-5.6.1.4.2-061"]
def cpMusimCompletion (sc : SrCase) (accepted : Bool) : Option UeAfterService :=
  if accepted && (sc == .o || sc == .p || sc == .q) then some completed else none

/-- T3449 bookkeeping. -/
structure T3449State where
  running : Bool
  deriving DecidableEq, Repr

/-- Start on SECURITY MODE COMMAND or bearer indication, stop on a protected message. -/
def t3449Update (running securityModeOrBearer protectedMessage : Bool) : Bool :=
  if protectedMessage then false else if securityModeOrBearer then true else running

/-- Cases a, b and c: T3449 starts on SECURITY MODE COMMAND or the bearer indication and stops on a
protected ESM message or EMM message outside common procedures. -/
@[req "REQ-24301-5.6.1.4.2-062" "REQ-24301-5.6.1.4.2-063"]
def cpT3449 (sc : SrCase) (running : Bool) (e : UeEvent) : Bool :=
  if sc.abc then
    match e with
    | .securityModeCommand | .userPlaneSetUp => true
    | .protectedEsm => false
    | .protectedEmm _ commonProcedure => commonProcedure && running
  else running

structure AcceptHandling where
  treated : Bool
  t3449Running : Bool
  returnsEmmStatus : Bool
  deriving DecidableEq, Repr

def acceptHandling (inInitiated t3449Running : Bool) : AcceptHandling :=
  if !inInitiated && !t3449Running then ⟨false, false, true⟩ else ⟨true, false, false⟩

/-- A SERVICE ACCEPT while T3449 runs or in EMM-SERVICE-REQUEST-INITIATED is treated and stops T3449;
otherwise it is a protocol error answered with EMM STATUS. -/
@[req "REQ-24301-5.6.1.4.2-064" "REQ-24301-5.6.1.4.2-065"]
def cpOnServiceAccept (inInitiated t3449Running : Bool) : AcceptHandling :=
  acceptHandling inInitiated t3449Running

/-- Contexts active in the UE that the MME indicates as inactive. -/
def ueDeactivationFromAccept (activeInUe activeInMme : List Nat) : List Nat :=
  activeInUe.filter (fun b => !activeInMme.contains b)

/-- A treated SERVICE ACCEPT with an EPS bearer context status. -/
@[req "REQ-24301-5.6.1.4.2-066"]
def cpUeDeactivationFromAccept (sc : SrCase) (treated : Bool) (activeInUe : List Nat)
    (status : Option (List Nat)) : List Nat :=
  match status with
  | some activeInMme =>
    if sc.abc && treated then ueDeactivationFromAccept activeInUe activeInMme else []
  | none => []

/-- A default bearer marked inactive in the SERVICE ACCEPT makes the UE deactivate the whole PDN
connection. -/
@[req "REQ-24301-5.6.1.4.2-067" "REQ-24301-5.6.1.4.2-068"]
def ueReleasesPdnConnection (defaultMarkedInactive lastPdn emmRegWithoutPdnSupported : Bool) :
    Bool :=
  defaultMarkedInactive && (!lastPdn || emmRegWithoutPdnSupported)

/-- T3448 after a SERVICE ACCEPT: the timer value it runs with, and whether the transport of user
data via the control plane counts as successful. -/
structure T3448Outcome where
  running : Option Nat
  transportSuccessful : Bool
  deriving DecidableEq, Repr

/-- A T3448 value stops T3448, counts the control plane transport as successful and starts T3448;
a zero or deactivated value for a CP CIoT UE is treated as absent. -/
@[req "REQ-24301-5.6.1.4.2-069" "REQ-24301-5.6.1.4.2-070" "REQ-24301-5.6.1.4.2-071" "REQ-24301-5.6.1.4.2-072"]
def ueT3448FromAccept (running received : Option Nat) (deactivated cpCiot : Bool) : T3448Outcome :=
  { running := ueT3448After running received deactivated cpCiot,
    transportSuccessful :=
      received.any fun v => !(cpCiot && (v == 0 || deactivated)) }

/-- A CP CIoT UE proceeds as if a zero or deactivated T3448 value were absent. -/
@[req "REQ-24301-5.6.1.4.2-073"]
def ueT3448Effective (usingCpCiot : Bool) (received : Option Nat) (deactivated : Bool) :
    Option Nat :=
  match received with
  | some v => if usingCpCiot && (v == 0 || deactivated) then none else some v
  | none => none

/-- An idle mode request answered without a T3448 value stops a running T3448. -/
@[req "REQ-24301-5.6.1.4.2-074"]
def t3448StopsWhenAbsent (idleControlPlaneRequest absent running : Bool) : Bool :=
  idleControlPlaneRequest && absent && running

/-- Forbidden TAIs from the satellite E-UTRAN. -/
@[req "REQ-24301-5.6.1.4.2-075" "REQ-24301-5.6.1.4.2-076" "REQ-24301-5.6.1.4.2-077" "REQ-24301-5.6.1.4.2-078"]
def cpForbiddenTaiReport (fromSatellite : Bool) (tais : List Nat)
    (forRoaming forRegional : Nat → Bool) : Option ForbiddenTais :=
  mmeForbiddenTaiReport fromSatellite tais forRoaming forRegional

@[req "REQ-24301-5.6.1.4.2-079" "REQ-24301-5.6.1.4.2-080"]
def cpStoresForbiddenTais (stored received : List (Nat × Nat)) (plmns : List Nat) : List (Nat × Nat) :=
  ueForbiddenTaiStore stored received plmns

@[req "REQ-24301-5.6.1.4.2-081"]
def cpSfWaitTime (s : SfUeTimers) (wait : Option Nat) : SfUeTimers := ueSfWaitTime s wait

/-! ### Completion for a UE with overhead reduction (5.6.1.4.3) -/

inductive TransportOption where
  | sendNasSignalling
  | releaseConnection
  | sendServiceAccept
  deriving DecidableEq, Repr

structure TransportState where
  downlinkSignallingPending : Bool := false
  dataContainerHasUserData : Bool := false
  noFurtherData : Bool := false
  additionalDownlinkPending : Bool := false
  securityModeControlInitiated : Bool := false
  acceptSentForSync : Bool := false
  otherActionInitiated : Bool := false
  deriving DecidableEq, Repr

/-- What the MME may do after EMM TRANSPORT. -/
@[req "REQ-24301-5.6.1.4.3-005" "REQ-24301-5.6.1.4.3-006" "REQ-24301-5.6.1.4.3-007"]
def transportMmeMay (sc : SrCase) (received : SrMessage) (commonProceduresDone : Bool)
    (st : TransportState) (action : TransportOption) : Bool :=
  sc.abc && received = .emmTransport && commonProceduresDone &&
    match action with
    | .sendNasSignalling => st.downlinkSignallingPending
    | .releaseConnection =>
      st.dataContainerHasUserData && st.noFurtherData && !st.additionalDownlinkPending
    | .sendServiceAccept =>
      !st.securityModeControlInitiated && !st.acceptSentForSync && !st.otherActionInitiated

/-- The MME deletes a stored paging restriction. -/
@[req "REQ-24301-5.6.1.4.3-008"]
def transportStoredRestriction (received : SrMessage) (stored : Option Nat) : Option Nat :=
  if received = .emmTransport then none else stored

/-- In NB-S1 mode the MME checks the multiple DRB support before setting up user plane radio bearers. -/
@[req "REQ-24301-5.6.1.4.3-009"]
def transportChecksDrbSupport (nbS1 needsSetUp ueMultipleDrb : Bool) : Option Bool :=
  if nbS1 && needsSetUp then some ueMultipleDrb else none

/-- A needed synchronisation puts the EPS bearer context status in SERVICE ACCEPT. -/
@[req "REQ-24301-5.6.1.4.3-010"]
def transportAcceptStatus (needsSync : Bool) (activeInMme : List Nat) : Option (List Nat) :=
  if needsSync then some activeInMme else none

/-- T3448 goes in the SERVICE ACCEPT under these four conditions. -/
@[req "REQ-24301-5.6.1.4.3-011"]
def transportIncludesT3448 (uponEmmTransport noFurtherData ueSupportsBackoff
    decidesToActivate : Bool) : Bool :=
  uponEmmTransport && noFurtherData && ueSupportsBackoff && decidesToActivate

/-- Deactivating congestion control with a SERVICE ACCEPT. -/
@[req "REQ-24301-5.6.1.4.3-012"]
def transportDeactivateCongestionControl (sendsAccept decidesToDeactivate : Bool) :
    Option CcDeactivated :=
  onDeactivateCongestionControl sendsAccept decidesToDeactivate

@[req "REQ-24301-5.6.1.4.3-013" "REQ-24301-5.6.1.4.3-014" "REQ-24301-5.6.1.4.3-015" "REQ-24301-5.6.1.4.3-016"]
def transportMayIncludeSf (ueSf mmeSfMode mmeIncludes : Bool) (p : SfParams) : Option SfParams :=
  mayIncludeSfParams ueSf mmeSfMode mmeIncludes p

@[req "REQ-24301-5.6.1.4.3-019"]
def mmeTransportCompletes (needsSync sentAccept integrityAndDeciphered : Bool) : Bool :=
  if needsSync then sentAccept else integrityAndDeciphered

/-- Without a synchronisation, sending SERVICE ACCEPT or deciding the release completes under the
same conditions as for CONTROL PLANE SERVICE REQUEST. -/
@[req "REQ-24301-5.6.1.4.3-021"]
def mmeTransportCompletedIdle (needsSync : Bool) (i : IdleCompletion) : Bool :=
  !needsSync && i.holds

inductive Destination where
  | esmLayer
  | smsEntity
  | locationServices
  deriving DecidableEq, Repr

/-- On completion the contents of the Data container go to the ESM layer, the SMS entity or the
location services application. -/
@[req "REQ-24301-5.6.1.4.3-022"]
def mmeTransportForwards (completed : Bool) (c : DataContainer) : Option (Destination × Nat) :=
  if completed then
    some (match c.dataType with
      | .controlPlaneUserData => (.esmLayer, c.payload)
      | .sms => (.smsEntity, c.payload)
      | .locationServices => (.locationServices, c.payload))
  else none

/-- These receipts are successful completion. -/
@[req "REQ-24301-5.6.1.4.3-023" "REQ-24301-5.6.1.4.3-024" "REQ-24301-5.6.1.4.3-025" "REQ-24301-5.6.1.4.3-026"]
def transportUeCompletionEvent (e : UeEvent) : Bool := e.completes

/-- The bearer set up indication is one of them. -/
@[req "REQ-24301-5.6.1.4.3-027"]
def transportCompletesOnBearerSetUp (e : UeEvent) : Bool := e = .userPlaneSetUp && e.completes

/-- Case b: an RRC release also completes. -/
@[req "REQ-24301-5.6.1.4.3-028"]
def transportUeCompletion (sc : SrCase) (rrcReleased : Bool) : Option UeAfterService :=
  if rrcReleased && sc == .b then some completed else none

/-- Cases a and c: an RRC release follows 5.6.1.6 item b. -/
@[req "REQ-24301-5.6.1.4.3-029"]
def transportRrcReleaseAbnormal (sc : SrCase) : Option RrcReleaseEffect :=
  if sc = .a || sc = .c then some .abnormalCaseItemB else none

/-- Cases a, b and c after success: counter reset, T3417 stopped, EMM-REGISTERED. -/
@[req "REQ-24301-5.6.1.4.3-030"]
def transportAfterSuccess (sc : SrCase) (successful : Bool) : Option UeAfterService :=
  if sc.abc && successful then some completed else none

@[req "REQ-24301-5.6.1.4.3-031" "REQ-24301-5.6.1.4.3-032"]
def transportT3449 (running securityModeOrBearer protectedMessage : Bool) : Bool :=
  t3449Update running securityModeOrBearer protectedMessage

/-- A SERVICE ACCEPT is treated and stops T3449, or is a protocol error. -/
@[req "REQ-24301-5.6.1.4.3-033" "REQ-24301-5.6.1.4.3-034"]
def transportOnServiceAccept (inInitiated t3449Running : Bool) : AcceptHandling :=
  acceptHandling inInitiated t3449Running

/-- A treated SERVICE ACCEPT with an EPS bearer context status. -/
@[req "REQ-24301-5.6.1.4.3-035"]
def transportDeactivationFromAccept (treated : Bool) (activeInUe : List Nat)
    (status : Option (List Nat)) : List Nat :=
  match status with
  | some activeInMme =>
    if treated then ueDeactivationFromAccept activeInUe activeInMme else []
  | none => []

/-- A default bearer marked inactive in that IE. -/
@[req "REQ-24301-5.6.1.4.3-036" "REQ-24301-5.6.1.4.3-037"]
def transportReleasesPdnConnection (defaultMarkedInactive lastPdn emmRegWithoutPdn : Bool) :
    Bool :=
  ueReleasesPdnConnection defaultMarkedInactive lastPdn emmRegWithoutPdn

/-- A zero or deactivated T3448 value is treated as absent. -/
@[req "REQ-24301-5.6.1.4.3-042"]
def transportT3448Effective (received : Option Nat) (deactivated : Bool) : Option Nat :=
  ueT3448Effective true received deactivated

/-- An idle mode EMM TRANSPORT answered without a T3448 value stops a running T3448. -/
@[req "REQ-24301-5.6.1.4.3-043"]
def transportT3448StopsWhenAbsent (idleTransportRequest : Bool) (effective : Option Nat)
    (running : Bool) : Bool :=
  idleTransportRequest && effective.isNone && running

@[req "REQ-24301-5.6.1.4.3-044" "REQ-24301-5.6.1.4.3-045" "REQ-24301-5.6.1.4.3-046" "REQ-24301-5.6.1.4.3-047"]
def transportForbiddenTaiReport (fromSatellite : Bool) (tais : List Nat)
    (forRoaming forRegional : Nat → Bool) : Option ForbiddenTais :=
  mmeForbiddenTaiReport fromSatellite tais forRoaming forRegional

@[req "REQ-24301-5.6.1.4.3-048" "REQ-24301-5.6.1.4.3-049"]
def transportStoresForbiddenTais (stored received : List (Nat × Nat)) (plmns : List Nat) : List (Nat × Nat) :=
  ueForbiddenTaiStore stored received plmns

@[req "REQ-24301-5.6.1.4.3-050"]
def transportSfWaitTime (s : SfUeTimers) (wait : Option Nat) : SfUeTimers := ueSfWaitTime s wait

end FiveGLean.TS24301.ServiceRequest
