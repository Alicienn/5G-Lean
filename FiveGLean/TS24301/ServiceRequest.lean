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

/-- Paging with S-TMSI and CN domain "PS" received in EMM-IDLE mode triggers case a. -/
@[req "REQ-24301-5.6.1.1-001" "REQ-24301-5.6.1.1-002"]
def invokesOnPsPaging (idle : Bool) (cnDomainPs : Bool) : Option SrCase :=
  if idle && cnDomainPs then some .a else none

/-- The UE may initiate the procedure only in EU1 UPDATED with the current TAI in the TAI list and
no EMM specific procedure ongoing. -/
@[req "REQ-24301-5.6.1.1-003" "REQ-24301-5.6.1.1-004" "REQ-24301-5.6.1.1-005"]
def mayInitiate (eu1Updated taiInList emmProcedureOngoing : Bool) : Bool :=
  eu1Updated && taiInList && !emmProcedureOngoing

/-- A MUSIM UE does not request the release of the NAS signalling connection with an emergency
attach or PDN connection, nor for an implementation specific time after emergency bearer services. -/
@[req "REQ-24301-5.6.1.1-006" "REQ-24301-5.6.1.1-007"]
def musimMayRequestRelease (emergencyAttachOrPdn withinCallbackTime : Bool) : Bool :=
  !emergencyAttachOrPdn && !withinCallbackTime

/-- Events that reset the service request attempt counter. -/
inductive CounterResetEvent where
  | tauCompleted
  | serviceRequestCompleted
  | serviceRequestRejected
  | movedToDeregistered
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.1-008" "REQ-24301-5.6.1.1-009" "REQ-24301-5.6.1.1-010" "REQ-24301-5.6.1.1-011"]
def counterAfter (counter : Nat) (e : Option CounterResetEvent) : Nat :=
  match e with
  | some .tauCompleted | some .serviceRequestCompleted => 0
  | _ => counter

@[req "REQ-24301-5.6.1.1-012" "REQ-24301-5.6.1.1-013"]
def counterResetByRejectOrDereg (counter : Nat) (e : CounterResetEvent) : Nat :=
  match e with
  | .serviceRequestRejected | .movedToDeregistered => 0
  | _ => counter

/-- A pending service request for another reason may be aborted for an emergency CS fallback or
emergency PDN connection request. -/
@[req "REQ-24301-5.6.1.1-014"]
def mayAbortPendingForEmergency (pendingForOtherReason newEmergencyRequest : Bool) : Bool :=
  pendingForOtherReason && newEmergencyRequest

/-- Kind of UE for the initiation clause. -/
inductive SrUeKind where
  | withoutCp
  | cpCiot
  | cpCiotOverheadReduction
  deriving DecidableEq, Repr

/-- The clause to follow (1: 5.6.1.2.1, 2: 5.6.1.2.2, 3: 5.6.1.2.3) per kind of UE. -/
@[req "REQ-24301-5.6.1.2.0A-001" "REQ-24301-5.6.1.2.0A-002" "REQ-24301-5.6.1.2.0A-003"]
def initiationClauses (k : SrUeKind) : List Nat :=
  match k with
  | .withoutCp => [1]
  | .cpCiot => [2]
  | .cpCiotOverheadReduction => [2, 3]

/-- Message sent by a UE without control plane CIoT optimization. -/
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

/-- Packet services with NAS signalling low priority use EXTENDED SERVICE REQUEST when the network
supports it, else SERVICE REQUEST. -/
@[req "REQ-24301-5.6.1.2.1-001" "REQ-24301-5.6.1.2.1-002"]
def packetRequestMessage (lowPriority networkSupportsExtended : Bool) : SrMessage :=
  if lowPriority && networkSupportsExtended then .extendedServiceRequestPacket else .serviceRequest

/-- After the request for cases a, b, c, h, k, l, o T3417 starts and the UE enters
EMM-SERVICE-REQUEST-INITIATED; case d sends EXTENDED SERVICE REQUEST with T3417ext. -/
@[req "REQ-24301-5.6.1.2.1-003" "REQ-24301-5.6.1.2.1-004"]
def timerAfterRequest (sc : SrCase) : SrTimer :=
  match sc with
  | .a | .b | .c | .h | .k | .l | .o => .t3417
  | .d => .t3417ext
  | _ => .none

/-- Case e: in EMM-IDLE mode EXTENDED SERVICE REQUEST with T3417ext-mt; in EMM-CONNECTED mode
accept or reject the paging through the CSFB response IE. -/
inductive CsfbResponse where
  | accepted
  | rejected
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.2.1-005" "REQ-24301-5.6.1.2.1-006" "REQ-24301-5.6.1.2.1-007"]
def caseEAction (idle acceptsPaging : Bool) : SrTimer × Option CsfbResponse :=
  if idle then (.t3417extMt, none)
  else if acceptsPaging then (.t3417extMt, some .accepted) else (.none, some .rejected)

/-- Without CS fallback support the network does not initiate CS fallback procedures. -/
@[req "REQ-24301-5.6.1.2.1-008"]
def networkInitiatesCsfb (_supported : Bool) : Bool := false

/-- Cases f, g, i and j send EXTENDED SERVICE REQUEST and start T3417. -/
@[req "REQ-24301-5.6.1.2.1-009"]
def timerForOnexCases (sc : SrCase) : SrTimer :=
  match sc with
  | .f | .g | .i | .j => .t3417
  | _ => .none

/-- Case o may carry "NAS signalling connection release" in the UE request type IE, starts T3417
and never includes the Paging restriction IE. -/
@[req "REQ-24301-5.6.1.2.1-010" "REQ-24301-5.6.1.2.1-011" "REQ-24301-5.6.1.2.1-012"]
def caseOExtended (releaseRequested : Bool) : Bool × SrTimer × Bool :=
  (releaseRequested, .t3417, false)

/-- Cases p and q: PS paging is rejected with service type "packet services via S1", CS paging with
"mobile terminating CS fallback or 1xCS fallback" and CSFB response "CS fallback rejected"; the
paging restriction preference is optional. -/
@[req "REQ-24301-5.6.1.2.1-013" "REQ-24301-5.6.1.2.1-014" "REQ-24301-5.6.1.2.1-015" "REQ-24301-5.6.1.2.1-016"]
def casePqExtended (rejectsPsPaging : Bool) (preference : Option Nat) :
    String × Option CsfbResponse × Option Nat :=
  (if rejectsPsPaging then "packet services via S1" else "mobile terminating CS fallback or 1xCS fallback",
   if rejectsPsPaging then none else some .rejected, preference)

/-- A UE using control plane CIoT optimization sends CONTROL PLANE SERVICE REQUEST, starts T3417
and enters EMM-SERVICE-REQUEST-INITIATED; case a indicates "mobile terminating request". -/
inductive CpServiceType where
  | mobileTerminating
  | mobileOriginating
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.2.2-001" "REQ-24301-5.6.1.2.2-002"]
def cpRequestForCaseA : SrMessage × SrTimer × CpServiceType :=
  (.controlPlaneServiceRequest, .t3417, .mobileTerminating)

/-- Case a: only an ESM DATA TRANSPORT message may be included. -/
@[req "REQ-24301-5.6.1.2.2-003" "REQ-24301-5.6.1.2.2-004"]
def cpCaseAMayInclude (isEsmDataTransport : Bool) : Bool := isEsmDataTransport

/-- Case b with data on control plane radio bearers: mobile originating request carrying the ESM
DATA TRANSPORT in the ESM message container; with CP-EDT it goes into the NAS request. -/
@[req "REQ-24301-5.6.1.2.2-005" "REQ-24301-5.6.1.2.2-006" "REQ-24301-5.6.1.2.2-007"]
def cpCaseBControlPlane (supportsCpEdt : Bool) : CpServiceType × Bool × Bool :=
  (.mobileOriginating, true, supportsCpEdt)

/-- Case b with data on user plane radio bearers: "mobile originating request", "active" flag 1,
no ESM or NAS message container. -/
@[req "REQ-24301-5.6.1.2.2-008" "REQ-24301-5.6.1.2.2-009"]
def cpCaseBUserPlane : CpServiceType × Bool × Bool := (.mobileOriginating, true, false)

/-- Case c: mobile originating request; SMS goes in the NAS message container without an ESM
container, other signalling has no container. -/
@[req "REQ-24301-5.6.1.2.2-010" "REQ-24301-5.6.1.2.2-011" "REQ-24301-5.6.1.2.2-012"]
def cpCaseC (sendingSms : Bool) : CpServiceType × Bool × Bool := (.mobileOriginating, sendingSms, false)

/-- Cases p and q: no containers, paging restriction preference optional. -/
@[req "REQ-24301-5.6.1.2.2-013" "REQ-24301-5.6.1.2.2-014"]
def cpCasePq (preference : Option Nat) : Option Nat × Bool := (preference, false)

/-- Case o: mobile originating request, no Paging restriction IE, optional release request and no
containers when releasing. -/
@[req "REQ-24301-5.6.1.2.2-015" "REQ-24301-5.6.1.2.2-016" "REQ-24301-5.6.1.2.2-017" "REQ-24301-5.6.1.2.2-018"]
def cpCaseO (releaseRequested : Bool) : CpServiceType × Bool × Bool × Bool :=
  (.mobileOriginating, false, releaseRequested, !releaseRequested)

/-- Overhead reduction: EMM TRANSPORT starts T3417 and enters EMM-SERVICE-REQUEST-INITIATED. -/
@[req "REQ-24301-5.6.1.2.3-001" "REQ-24301-5.6.1.2.3-002"]
def emmTransportRequest : SrMessage × SrTimer := (.emmTransport, .t3417)

/-- Case a may carry the Data container IE. -/
@[req "REQ-24301-5.6.1.2.3-003"]
def emmTransportMayCarryData (sc : SrCase) : Bool := sc == .a

/-- Data container content: user data on the control plane (type "Control plane user data"), SMS
(type "SMS") or LCS (type "Location services message container"); CP-EDT uses the NAS request. -/
inductive DataType where
  | controlPlaneUserData
  | sms
  | locationServices
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.2.3-004" "REQ-24301-5.6.1.2.3-005"]
def dataContainerForUserData (supportsCpEdt : Bool) : DataType × Bool := (.controlPlaneUserData, supportsCpEdt)

@[req "REQ-24301-5.6.1.2.3-006" "REQ-24301-5.6.1.2.3-007"]
def dataContainerType (sendsSms : Bool) : DataType := if sendsSms then .sms else .locationServices

/-- The MME may initiate EMM common procedures on receipt of any of the request messages. -/
@[req "REQ-24301-5.6.1.3-001"]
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

/-- With EMM-REGISTERED without PDN connection on both sides and no active bearer contexts, the MME
accepts cases a, b, c, o with a SERVICE ACCEPT, which the UE treats as completion. -/
@[req "REQ-24301-5.6.1.4.1-001" "REQ-24301-5.6.1.4.1-002"]
def acceptWithoutBearers (emmRegWithoutPdn noActiveBearers : Bool) (sc : SrCase) : Bool :=
  emmRegWithoutPdn && noActiveBearers && (sc == .a || sc == .b || sc == .c || sc == .o)

/-- Otherwise, for cases a, b, c, h, k, l and o the indication that the user plane radio bearer is set
up completes the procedure: counter reset, T3417 stopped, EMM-REGISTERED. -/
@[req "REQ-24301-5.6.1.4.1-003" "REQ-24301-5.6.1.4.1-004"]
def completionByRadioBearer (sc : SrCase) (bearerSetUp : Bool) : Option UeAfterService :=
  if bearerSetUp && [SrCase.a, .b, .c, .h, .k, .l, .o].contains sc then some completed else none

/-- The network deactivates locally the bearer contexts that the UE marks inactive in the EPS bearer
context status. -/
@[req "REQ-24301-5.6.1.4.1-005"]
def mmeLocalDeactivation (activeInNetwork activeInUe : List Nat) : List Nat :=
  activeInNetwork.filter (fun b => !activeInUe.contains b)

/-- An inactive default bearer leads to local deactivation of the whole PDN connection, unless it is
the last PDN connection and EMM-REGISTERED without PDN connection is not supported by both. -/
@[req "REQ-24301-5.6.1.4.1-006" "REQ-24301-5.6.1.4.1-007"]
def deactivatesPdnConnection (lastPdn emmRegWithoutPdn : Bool) : Bool := !lastPdn || emmRegWithoutPdn

/-- An MA PDU session without non-3GPP user plane resources is released locally when its default
bearer is deactivated. -/
@[req "REQ-24301-5.6.1.4.1-008"]
def releasesMaPduSession (defaultDeactivated noNon3gppResources : Bool) : Bool :=
  defaultDeactivated && noNon3gppResources

/-- In a CSG cell with expired subscription and an emergency PDN connection, the request is accepted
and only the non-emergency bearers are deactivated. -/
@[req "REQ-24301-5.6.1.4.1-009" "REQ-24301-5.6.1.4.1-010"]
def csgExpiredDeactivation (bearers : List (Nat × Bool)) : List Nat :=
  (bearers.filter (fun b => !b.2)).map (·.1)

/-- Case d, and case e with "CS fallback accepted": the inter-system change completes the
procedure, the MM sublayer is told, T3417ext or T3417ext-mt stops and EMM-REGISTERED.NO-CELL-AVAILABLE
is entered. -/
@[req "REQ-24301-5.6.1.4.1-011" "REQ-24301-5.6.1.4.1-012" "REQ-24301-5.6.1.4.1-013"]
def csfbCompletion (sc : SrCase) (accepted interSystemChangeDone : Bool) : Option UeAfterService :=
  if interSystemChangeDone && (sc == .d || (sc == .e && accepted))
  then some { completed with noCellAvailable := true, registered := false } else none

/-- 1xCS fallback: redirection or change to cdma2000 completes the procedure, dual Rx/Tx selects
cdma2000 1x and completes, a rejection from cdma2000 aborts it; T3417 stops. -/
inductive OnexEvent where
  | redirectionOrChange
  | dualRxTxRedirection
  | rejection
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.4.1-014" "REQ-24301-5.6.1.4.1-015" "REQ-24301-5.6.1.4.1-016"]
def onexOutcome (e : OnexEvent) : Bool × Bool :=
  match e with
  | .redirectionOrChange => (true, true)
  | .dualRxTxRedirection => (true, true)
  | .rejection => (false, true)

/-- Cases i and j: a release of the signalling connection completes the procedure with
EMM-REGISTERED.NO-CELL-AVAILABLE. -/
@[req "REQ-24301-5.6.1.4.1-017"]
def casesIJRelease (sc : SrCase) (released : Bool) : Bool := released && (sc == .i || sc == .j)

/-- MUSIM release or paging rejection requests complete with SERVICE ACCEPT. -/
@[req "REQ-24301-5.6.1.4.1-018"]
def musimCompletion (sc : SrCase) (releaseOrReject accepted : Bool) : Option UeAfterService :=
  if accepted && releaseOrReject && (sc == .o || sc == .p || sc == .q) then some completed else none

/-- The UE locally deactivates the bearer contexts without a user plane radio bearer after a
successful completion (also for CS fallback once radio bearers are established), except for the
MUSIM release or rejection requests. -/
@[req "REQ-24301-5.6.1.4.1-019" "REQ-24301-5.6.1.4.1-020"]
def ueLocalDeactivationAfterService (bearers : List (Nat × Bool)) (musimReleaseOrReject : Bool) :
    List Nat :=
  if musimReleaseOrReject then [] else (bearers.filter (fun b => !b.2)).map (·.1)

/-- LIPA PDN connections are deactivated locally; with no active bearer contexts left the request is
rejected, as with only SIPTO at the local network PDN connections. -/
@[req "REQ-24301-5.6.1.4.1-021" "REQ-24301-5.6.1.4.1-022" "REQ-24301-5.6.1.4.1-023"]
def lipaHandling (activeAfterLipa : Nat) (onlySiptoLocalRemain : Bool) : Bool :=
  activeAfterLipa == 0 || onlySiptoLocalRemain

/-- Otherwise, after the S1 bearers are set up, the default bearer of each SIPTO at the local
network PDN connection is deactivated with ESM cause #39. -/
@[req "REQ-24301-5.6.1.4.1-024"]
def siptoDeactivationCause : Nat := 39

/-- Paging restriction: the MME deletes any stored restriction when the SERVICE REQUEST or the
EXTENDED SERVICE REQUEST of a MUSIM UE carries none. -/
@[req "REQ-24301-5.6.1.4.1-025" "REQ-24301-5.6.1.4.1-026"]
def storedPagingRestrictionAfter (_stored received : Option Nat) (serviceRequestOnly : Bool) : Option Nat :=
  if serviceRequestOnly then none else received

/-- The MME accepts or rejects a requested paging restriction and tells the UE; a rejected one is
discarded. -/
inductive PagingDecision where
  | accepted
  | rejected
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.4.1-027" "REQ-24301-5.6.1.4.1-028" "REQ-24301-5.6.1.4.1-029"]
def pagingRestrictionDecision (requested : Option Nat) (acceptable : Bool) :
    Option PagingDecision × Option Nat :=
  match requested with
  | none => (none, none)
  | some r => if acceptable then (some .accepted, some r) else (some .rejected, none)

/-- With a release request the MME deletes the stored restriction and releases the NAS signalling
connection after the procedure. -/
@[req "REQ-24301-5.6.1.4.1-030" "REQ-24301-5.6.1.4.1-031"]
def mmeOnReleaseRequest (releaseRequested : Bool) : Bool × Bool := (releaseRequested, releaseRequested)

/-- Radio bearers that E-UTRAN fails to establish lead to local deactivation of the bearer contexts. -/
@[req "REQ-24301-5.6.1.4.1-032"]
def failedRadioBearerDeactivation (failedBearers : List Nat) : List Nat := failedBearers

/-- The network considers the procedure completed (cases for a UE not using control plane CIoT). -/
@[req "REQ-24301-5.6.1.4.1-033"]
def networkCompletes (notUsingCpCiot : Bool) : Bool := notUsingCpCiot

/-! ### Completion for a UE using control plane CIoT optimization (5.6.1.4.2) -/

/-- MME actions after a CONTROL PLANE SERVICE REQUEST: SERVICE ACCEPT, with optional transport of
user data or downlink signalling. -/
@[req "REQ-24301-5.6.1.4.2-001" "REQ-24301-5.6.1.4.2-002" "REQ-24301-5.6.1.4.2-003" "REQ-24301-5.6.1.4.2-004"]
def mmeAcceptsCpRequest (accepts : Bool) : Bool := accepts

@[req "REQ-24301-5.6.1.4.2-005" "REQ-24301-5.6.1.4.2-006" "REQ-24301-5.6.1.4.2-007" "REQ-24301-5.6.1.4.2-008"]
def mmeCpOptionalActionsA (releaseIndicationFromEsm additionalPending : Bool) : Bool :=
  releaseIndicationFromEsm && !additionalPending

@[req "REQ-24301-5.6.1.4.2-009" "REQ-24301-5.6.1.4.2-010" "REQ-24301-5.6.1.4.2-011"]
def mmeCpOptionalActionsB (userDataPending signallingPending noOtherAction : Bool) : Bool :=
  userDataPending || signallingPending || noOtherAction

/-- The MME sets up user plane radio bearers for the active bearer contexts of SGi PDN connections
without control plane only indication, else it sends SERVICE ACCEPT. -/
@[req "REQ-24301-5.6.1.4.2-012" "REQ-24301-5.6.1.4.2-013"]
def setsUpUserPlane (accepts : Bool) (bearers : List (Nat × Bool)) : List Nat :=
  if accepts then (bearers.filter (fun b => !b.2)).map (·.1) else []

@[req "REQ-24301-5.6.1.4.2-014" "REQ-24301-5.6.1.4.2-015" "REQ-24301-5.6.1.4.2-016" "REQ-24301-5.6.1.4.2-017"]
def mmeCpAcceptActions (acceptsAndSends : Bool) : Bool := acceptsAndSends

@[req "REQ-24301-5.6.1.4.2-018" "REQ-24301-5.6.1.4.2-019"]
def mmeCpDownlinkSignalling (signallingPending : Bool) : Bool := signallingPending

/-- Without a Paging restriction IE the stored restriction is deleted; otherwise accepted or
rejected with the decision in EPS additional request result. -/
@[req "REQ-24301-5.6.1.4.2-020" "REQ-24301-5.6.1.4.2-021" "REQ-24301-5.6.1.4.2-022" "REQ-24301-5.6.1.4.2-023"]
def cpPagingRestriction (requested : Option Nat) (acceptable : Bool) : Option PagingDecision × Option Nat :=
  pagingRestrictionDecision requested acceptable

@[req "REQ-24301-5.6.1.4.2-024" "REQ-24301-5.6.1.4.2-025"]
def cpMmeOnRelease (releaseRequested : Bool) : Bool × Bool := mmeOnReleaseRequest releaseRequested

/-- In NB-S1 mode the MME checks the UE's multiple DRB support before setting up additional user
plane radio bearers (cases a, b, c, m). -/
@[req "REQ-24301-5.6.1.4.2-026"]
def checksMultipleDrb (nbS1 : Bool) (sc : SrCase) : Bool :=
  nbS1 && (sc == .a || sc == .b || sc == .c || sc == .m)

/-- EPS bearer context status handling in a CONTROL PLANE SERVICE REQUEST. -/
@[req "REQ-24301-5.6.1.4.2-027" "REQ-24301-5.6.1.4.2-028" "REQ-24301-5.6.1.4.2-029"]
def cpBearerStatusDeactivation (activeInNetwork activeInUe : List Nat) : List Nat :=
  mmeLocalDeactivation activeInNetwork activeInUe

/-- The SERVICE ACCEPT includes the MME's EPS bearer context status when the request had one,
except when no EPS bearer context exists; the MME may also include it to synchronise. -/
@[req "REQ-24301-5.6.1.4.2-030" "REQ-24301-5.6.1.4.2-031"]
def acceptIncludesBearerStatus (requestHadStatus noContextExists needsSync : Bool) : Bool :=
  (requestHadStatus && !noContextExists) || needsSync

/-- T3448 is included when control plane congestion control is active and deleted when it is
deactivated. -/
@[req "REQ-24301-5.6.1.4.2-032" "REQ-24301-5.6.1.4.2-033"]
def acceptT3448 (congestionControlActive : Bool) (backoff : Option Nat) : Option Nat :=
  if congestionControlActive then backoff else none

/-- S&F satellite operation parameters may be included for a UE supporting S&F with the MME in S&F
mode. -/
@[req "REQ-24301-5.6.1.4.2-034" "REQ-24301-5.6.1.4.2-035" "REQ-24301-5.6.1.4.2-036" "REQ-24301-5.6.1.4.2-037"]
def cpMayIncludeSf (ueSf mmeSfMode : Bool) : Bool := mayIncludeSfParams ueSf mmeSfMode

@[req "REQ-24301-5.6.1.4.2-038" "REQ-24301-5.6.1.4.2-039"]
def cpSfCombination (deleteList anyOther : Bool) : Bool := deleteList || anyOther

/-- The MME considers the procedure completed on sending SERVICE ACCEPT when a bearer status
synchronisation is needed; otherwise when the message was integrity checked and the containers
were forwarded. -/
@[req "REQ-24301-5.6.1.4.2-040" "REQ-24301-5.6.1.4.2-041" "REQ-24301-5.6.1.4.2-042"]
def mmeCpCompletes (statusOrSync sentAccept integrityOk : Bool) : Bool :=
  if statusOrSync then sentAccept else integrityOk

/-- On completion the MME forwards the ESM and NAS message containers. -/
@[req "REQ-24301-5.6.1.4.2-043" "REQ-24301-5.6.1.4.2-044" "REQ-24301-5.6.1.4.2-045"]
def mmeForwardsContainers (completed : Bool) (esm nas : Option Nat) : Option Nat × Option Nat :=
  if completed then (esm, nas) else (none, none)

/-- Cases a, b, c: the UE treats a SECURITY MODE COMMAND, a protected EMM message other than
SERVICE REJECT or an EMM common procedure, a protected ESM message or the user plane radio bearer
indication as successful completion. -/
@[req "REQ-24301-5.6.1.4.2-046" "REQ-24301-5.6.1.4.2-047" "REQ-24301-5.6.1.4.2-048" "REQ-24301-5.6.1.4.2-049"]
def cpUeCompletionEvent (securityModeCommand protectedEmm protectedEsm : Bool) : Bool :=
  securityModeCommand || protectedEmm || protectedEsm

@[req "REQ-24301-5.6.1.4.2-050" "REQ-24301-5.6.1.4.2-051"]
def cpUeCompletionByRadioBearer (bearerSetUp : Bool) : Option UeAfterService :=
  if bearerSetUp then some completed else none

/-- With the "active" flag the UE deactivates locally the bearer contexts without user plane
radio bearer. -/
@[req "REQ-24301-5.6.1.4.2-052"]
def cpLocalDeactivation (activeFlag : Bool) (bearers : List (Nat × Bool)) : List Nat :=
  if activeFlag then (bearers.filter (fun b => !b.2)).map (·.1) else []

/-- Case m: the radio bearer indication completes; a SERVICE ACCEPT completes without user plane
bearers; the counter is reset, T3417 stopped, EMM-REGISTERED. -/
@[req "REQ-24301-5.6.1.4.2-053" "REQ-24301-5.6.1.4.2-054" "REQ-24301-5.6.1.4.2-055"]
def cpCaseMCompletion (bearerSetUp acceptReceived : Bool) : Option UeAfterService :=
  if bearerSetUp || acceptReceived then some completed else none

/-- Case b: an RRC connection release also completes; for a, c and m it is an abnormal case. -/
@[req "REQ-24301-5.6.1.4.2-056" "REQ-24301-5.6.1.4.2-057" "REQ-24301-5.6.1.4.2-058"]
def cpRrcRelease (sc : SrCase) : Option Bool :=
  if sc == .b then some true else if sc == .a || sc == .c || sc == .m then some false else none

/-- MUSIM release or paging rejection (p, q) and case o complete with SERVICE ACCEPT. -/
@[req "REQ-24301-5.6.1.4.2-059" "REQ-24301-5.6.1.4.2-060" "REQ-24301-5.6.1.4.2-061"]
def cpMusimCompletion (sc : SrCase) (accepted : Bool) : Option UeAfterService :=
  if accepted && (sc == .o || sc == .p || sc == .q) then some completed else none

/-- T3449: started on SECURITY MODE COMMAND or radio bearer indication, stopped on a protected ESM
or EMM message; a SERVICE ACCEPT outside the procedure with T3449 stopped is a protocol error. -/
structure T3449State where
  running : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.4.2-062" "REQ-24301-5.6.1.4.2-063"]
def t3449Update (running securityModeOrBearer protectedMessage : Bool) : Bool :=
  if protectedMessage then false else if securityModeOrBearer then true else running

@[req "REQ-24301-5.6.1.4.2-064" "REQ-24301-5.6.1.4.2-065"]
def serviceAcceptAction (inInitiated t3449Running : Bool) : Bool × Bool :=
  (inInitiated || t3449Running, !(inInitiated || t3449Running))

/-- A SERVICE ACCEPT with an EPS bearer context status makes the UE deactivate locally the bearer
contexts that the MME marks inactive, with the default bearer rules. -/
@[req "REQ-24301-5.6.1.4.2-066" "REQ-24301-5.6.1.4.2-067" "REQ-24301-5.6.1.4.2-068"]
def ueDeactivationFromAccept (activeInUe activeInMme : List Nat) : List Nat :=
  activeInUe.filter (fun b => !activeInMme.contains b)

/-- A T3448 value stops T3448, counts the control plane transport as successful and starts T3448;
a zero or deactivated value for a CP CIoT UE is treated as absent. -/
@[req "REQ-24301-5.6.1.4.2-069" "REQ-24301-5.6.1.4.2-070" "REQ-24301-5.6.1.4.2-071" "REQ-24301-5.6.1.4.2-072"]
def ueT3448FromAccept (received : Option Nat) (deactivated cpCiot : Bool) : Option Nat :=
  ueT3448After received deactivated cpCiot

@[req "REQ-24301-5.6.1.4.2-073" "REQ-24301-5.6.1.4.2-074"]
def t3448StopsWhenAbsent (idleControlPlaneRequest absent running : Bool) : Bool :=
  idleControlPlaneRequest && absent && running

/-- Forbidden TAIs from the satellite E-UTRAN. -/
@[req "REQ-24301-5.6.1.4.2-075" "REQ-24301-5.6.1.4.2-076" "REQ-24301-5.6.1.4.2-077" "REQ-24301-5.6.1.4.2-078"]
def cpForbiddenTaiReport (tais : List Nat) (forRoaming forRegional : Nat → Bool) : Option ForbiddenTais :=
  mmeForbiddenTaiReport tais forRoaming forRegional

@[req "REQ-24301-5.6.1.4.2-079" "REQ-24301-5.6.1.4.2-080"]
def cpStoresForbiddenTais (stored received : List (Nat × Nat)) (plmns : List Nat) : List (Nat × Nat) :=
  ueForbiddenTaiStore stored received plmns

@[req "REQ-24301-5.6.1.4.2-081" "REQ-24301-5.6.1.4.2-082"]
def cpSfWaitTime (wait : Option Nat) : Option Nat := ueSfWaitTime wait

/-! ### Completion for a UE with overhead reduction (5.6.1.4.3) -/

@[req "REQ-24301-5.6.1.4.3-001" "REQ-24301-5.6.1.4.3-002" "REQ-24301-5.6.1.4.3-003" "REQ-24301-5.6.1.4.3-004"]
def mmeAcceptsTransport (accepts : Bool) : Bool := accepts

@[req "REQ-24301-5.6.1.4.3-005" "REQ-24301-5.6.1.4.3-006" "REQ-24301-5.6.1.4.3-007"]
def mmeTransportActions (signallingPending releaseByDdx noOtherAction : Bool) : Bool :=
  signallingPending || releaseByDdx || noOtherAction

@[req "REQ-24301-5.6.1.4.3-008" "REQ-24301-5.6.1.4.3-009" "REQ-24301-5.6.1.4.3-010"]
def transportPagingAndDrb (_storedRestriction : Option Nat) (nbS1 needsBearerSetup needsSync : Bool) :
    Option Nat × Bool × Bool :=
  (none, nbS1 && needsBearerSetup, needsSync)

@[req "REQ-24301-5.6.1.4.3-011" "REQ-24301-5.6.1.4.3-012"]
def transportT3448 (congestionControlActive : Bool) (backoff : Option Nat) : Option Nat :=
  acceptT3448 congestionControlActive backoff

@[req "REQ-24301-5.6.1.4.3-013" "REQ-24301-5.6.1.4.3-014" "REQ-24301-5.6.1.4.3-015" "REQ-24301-5.6.1.4.3-016"]
def transportMayIncludeSf (ueSf mmeSfMode : Bool) : Bool := mayIncludeSfParams ueSf mmeSfMode

@[req "REQ-24301-5.6.1.4.3-017" "REQ-24301-5.6.1.4.3-018"]
def transportSfCombination (deleteList anyOther : Bool) : Bool := deleteList || anyOther

@[req "REQ-24301-5.6.1.4.3-019" "REQ-24301-5.6.1.4.3-020" "REQ-24301-5.6.1.4.3-021" "REQ-24301-5.6.1.4.3-022"]
def mmeTransportCompletes (needsSync sentAccept integrityAndDeciphered : Bool) : Bool :=
  if needsSync then sentAccept else integrityAndDeciphered

/-- The UE treats the same events as successful completion; for case b an RRC release also, for
a and c it is an abnormal case. -/
@[req "REQ-24301-5.6.1.4.3-023" "REQ-24301-5.6.1.4.3-024" "REQ-24301-5.6.1.4.3-025" "REQ-24301-5.6.1.4.3-026"]
def transportUeCompletionEvent (securityModeCommand protectedEmm protectedEsm bearerSetUp : Bool) : Bool :=
  securityModeCommand || protectedEmm || protectedEsm || bearerSetUp

@[req "REQ-24301-5.6.1.4.3-027" "REQ-24301-5.6.1.4.3-028" "REQ-24301-5.6.1.4.3-029" "REQ-24301-5.6.1.4.3-030"]
def transportUeCompletion (sc : SrCase) (rrcReleased : Bool) : Option UeAfterService :=
  if rrcReleased && sc == .b then some completed else none

@[req "REQ-24301-5.6.1.4.3-031" "REQ-24301-5.6.1.4.3-032" "REQ-24301-5.6.1.4.3-033" "REQ-24301-5.6.1.4.3-034"]
def transportT3449 (running securityModeOrBearer protectedMessage : Bool) : Bool :=
  t3449Update running securityModeOrBearer protectedMessage

@[req "REQ-24301-5.6.1.4.3-035" "REQ-24301-5.6.1.4.3-036" "REQ-24301-5.6.1.4.3-037"]
def transportUeDeactivation (activeInUe activeInMme : List Nat) : List Nat :=
  ueDeactivationFromAccept activeInUe activeInMme

@[req "REQ-24301-5.6.1.4.3-038" "REQ-24301-5.6.1.4.3-039" "REQ-24301-5.6.1.4.3-040" "REQ-24301-5.6.1.4.3-041"]
def transportT3448FromAccept (received : Option Nat) : Option Nat := received

@[req "REQ-24301-5.6.1.4.3-042" "REQ-24301-5.6.1.4.3-043"]
def transportT3448Abnormal (received : Option Nat) (deactivated : Bool) (idleTransportRequest running : Bool) :
    Option Nat × Bool :=
  (match received with
   | some v => if v == 0 || deactivated then none else some v
   | none => none,
   idleTransportRequest && received.isNone && running)

@[req "REQ-24301-5.6.1.4.3-044" "REQ-24301-5.6.1.4.3-045" "REQ-24301-5.6.1.4.3-046" "REQ-24301-5.6.1.4.3-047"]
def transportForbiddenTaiReport (tais : List Nat) (forRoaming forRegional : Nat → Bool) : Option ForbiddenTais :=
  mmeForbiddenTaiReport tais forRoaming forRegional

@[req "REQ-24301-5.6.1.4.3-048" "REQ-24301-5.6.1.4.3-049"]
def transportStoresForbiddenTais (stored received : List (Nat × Nat)) (plmns : List Nat) : List (Nat × Nat) :=
  ueForbiddenTaiStore stored received plmns

@[req "REQ-24301-5.6.1.4.3-050" "REQ-24301-5.6.1.4.3-051"]
def transportSfWaitTime (wait : Option Nat) : Option Nat := ueSfWaitTime wait

end FiveGLean.TS24301.ServiceRequest
