/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.State

/-!
# TS 24.501 clauses 5.1.3, 5.1.4 and 5.2: behaviour in the 5GMM states

`State.lean` defines the states and the coarse permission table
`UeState.mayInitiate`. This module adds what the UE shall, may and shall not do
in each substate of 5GMM-DEREGISTERED and 5GMM-REGISTERED (clauses 5.2.2 and
5.2.3), how the substate is chosen at power on and when returning to
5GMM-DEREGISTERED, the interworking states of a UE in single-registration mode
(clause 5.1.4), and the network side states (clause 5.1.3.2.3).

The behaviour of a substate is a function from an environment (`Env`: timers
that run, forbidden lists, UE configuration) and an event (`Ev`) to the list of
`Reaction`s of the UE. A reaction is an obligation (`Obl.shall`) or an option
(`Obl.may`) to perform an `Act`. An empty list means that the clause requires
and allows nothing for this event. "May" options that the clause leaves to the
implementation are only offered when the clause conditions hold.
-/

namespace FiveGLean.TS24501.MM.Behaviour

open FiveGLean.Core FiveGLean.TS24501.MM

/-! ## Network side (clause 5.1.3.2.3) -/

/-- The network may answer an initial registration only in 5GMM-DEREGISTERED
(this is the one closed rule of the clause). -/
def _root_.FiveGLean.TS24501.MM.AmfState.mayAnswerInitialRegistration : AmfState → Bool
  | .deregistered => true
  | _ => false

/-- The network may also answer a de-registration procedure initiated by the UE
(in 5GMM-DEREGISTERED the network answers with a DEREGISTRATION ACCEPT, for
instance after an implicit de-registration). The clause does not exclude other
states, so this predicate only tells where the answer is explicitly described;
`false` means "not stated by the clause", not "forbidden". -/
def _root_.FiveGLean.TS24501.MM.AmfState.mayAnswerUeDeregistration : AmfState → Bool
  | .deregistered => true
  | _ => false

/-- One or more PDU sessions may be established at the network in
5GMM-REGISTERED. The clause does not exclude other states; `false` means "not
stated by the clause", not "forbidden". -/
@[req "REQ-24501-5.1.3.2.3.4-001"]
def _root_.FiveGLean.TS24501.MM.AmfState.pduSessionMayExist : AmfState → Bool
  | .registered => true
  | _ => false

/-- One or more PDU sessions may be established at the UE in 5GMM-REGISTERED
(`false` means "not stated by the clause", not "forbidden"). -/
@[req "REQ-24501-5.1.3.2.1.2.4-001"]
def _root_.FiveGLean.TS24501.MM.UeState.pduSessionMayExist : UeState → Bool
  | .registered _ => true
  | _ => false

/-- No user data is sent in 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE or in
5GMM-REGISTERED.UPDATE-NEEDED. -/
@[req "REQ-24501-5.2.3.2.7-001"]
def userDataAllowed : UeState → Bool
  | .registered .updateNeeded => false
  | s => s.dataAllowed

/-- In 5GMM-REGISTERED.UPDATE-NEEDED signalling is only sent as a service
request response to paging, or for emergency services or emergency services
fallback. The service request machine does not apply this restriction yet, so the
sentence is not linked. -/
def updateNeededMaySignal (pagingResponse emergency : Bool) : Bool :=
  pagingResponse || emergency

/-- UE-initiated procedures allowed in a state, refining `UeState.mayInitiate`
for 5GMM-REGISTERED.UPDATE-NEEDED: only the registration procedure for mobility
and periodic registration update, the service request procedure as a response
to paging or notification, and the de-registration procedure. -/
@[req "REQ-24501-5.1.3.2.1.4.8-001"]
def _root_.FiveGLean.TS24501.MM.UeState.mayInitiateRefined (s : UeState) (a : Access) (mico pagingOrNotification : Bool)
    (p : UeProc) : Bool :=
  match s, p with
  | .registered .updateNeeded, .mobilityRegistration => true
  | .registered .updateNeeded, .periodicRegistration => a == .threeGpp
  | .registered .updateNeeded, .serviceRequest => pagingOrNotification
  | .registered .updateNeeded, .deregistration => true
  | .registered .updateNeeded, _ => false
  | _, _ => UeState.mayInitiate s a mico p

/-! ## Interworking with EPS in single-registration mode (clause 5.1.4) -/

/-- The EMM states used by the interworking rules. -/
inductive EmmState where
  | deregistered
  | registeredNormalService
  | registeredNoCellAvailable
  deriving DecidableEq, Repr

/-- Procedures started by the UE after a change of system. -/
inductive IwProc where
  | mobilityRegistrationUpdating
  | initialRegistrationEmergency
  | epsAttach
  | trackingAreaUpdating
  /-- EPS attach carrying a PDN CONNECTIVITY REQUEST with request type "handover". -/
  | epsAttachHandover
  deriving DecidableEq, Repr

/-- The result of an interworking rule: the 5GMM state, the EMM state, which
attempt counters are reset, and the procedure to initiate. -/
structure IwOutcome where
  ue : UeState
  emm : EmmState
  resetRegistrationAttempts : Bool := false
  resetEpsAttempts : Bool := false
  next : Option IwProc := none
  /-- The EMM-DEREGISTERED substate is NORMAL-SERVICE. -/
  emmNormalService : Bool := false
  deriving DecidableEq, Repr

/-- A UE with both 5GMM and EMM enabled that operates in single-registration
mode maintains one common registration for 5GMM over 3GPP access and EMM. -/
def commonRegistration (fiveGmmEnabled emmEnabled singleRegistration : Bool) : Bool :=
  fiveGmmEnabled && emmEnabled && singleRegistration

/-- The "shall" of clause 5.1.4.1: when a common registration is maintained, the
UE is 5GMM-REGISTERED for 3GPP access exactly when it is EMM-REGISTERED. -/
@[req "REQ-24501-5.1.4.1-001"]
def commonRegistrationHolds (fiveGmmEnabled emmEnabled singleRegistration : Bool)
    (ue : UeState) (emm : EmmState) : Bool :=
  !commonRegistration fiveGmmEnabled emmEnabled singleRegistration
    || ((match ue with | .registered _ => true | _ => false) == (emm != .deregistered))

/-- A UE in single-registration mode that is not registered over 3GPP access
is in 5GMM-DEREGISTERED for 3GPP access and in EMM-DEREGISTERED. -/
@[req "REQ-24501-5.1.4.2-001" "REQ-24501-5.1.4.3-001"]
def notRegisteredConsistent (registered3gpp : Bool) (ue : UeState) (emm : EmmState) : Bool :=
  registered3gpp || (match ue with | .deregistered _ => true | _ => false) && emm == .deregistered

/-- Successful registration over 3GPP access in N1 mode: 5GMM-REGISTERED
NORMAL-SERVICE or NON-ALLOWED-SERVICE (clause 5.3.5.2) and EMM-REGISTERED.NO-CELL-AVAILABLE;
the registration attempt counter and the attach attempt counter are reset. -/
@[req "REQ-24501-5.1.4.2-002" "REQ-24501-5.1.4.2-003" "REQ-24501-5.1.4.3-002"]
def afterN1Registration (nonAllowedArea : Bool) : IwOutcome :=
  { ue := .registered (if nonAllowedArea then .nonAllowedService else .normalService),
    emm := .registeredNoCellAvailable, resetRegistrationAttempts := true, resetEpsAttempts := true }

/-- Inter-system change from S1 mode to N1 mode: the same states, and a
registration procedure for mobility and periodic registration update
indicating "mobility registration updating". -/
@[req "REQ-24501-5.1.4.2-004"]
def iscS1ToN1 (nonAllowedArea : Bool) : IwOutcome :=
  { ue := .registered (if nonAllowedArea then .nonAllowedService else .normalService),
    emm := .registeredNoCellAvailable, next := some .mobilityRegistrationUpdating }

/-- Successful attach or tracking area updating in S1 mode:
5GMM-REGISTERED.NO-CELL-AVAILABLE and EMM-REGISTERED.NORMAL-SERVICE, with the
registration attempt counter and the attach or tracking area updating attempt
counter reset. -/
@[req "REQ-24501-5.1.4.2-005" "REQ-24501-5.1.4.2-006" "REQ-24501-5.1.4.3-004"]
def afterS1Success : IwOutcome :=
  { ue := .registered .noCellAvailable, emm := .registeredNormalService,
    resetRegistrationAttempts := true, resetEpsAttempts := true }

/-- Inter-system change from N1 mode to S1 mode (clause 5.1.4.2; for
5GMM-IDLE mode see `iscN1ToS1Idle`). With an active PDU session for which
interworking is supported, or when EMM-REGISTERED without PDN connection is
supported by the UE and the MME, the UE performs tracking area updating;
otherwise it is de-registered in both systems and attaches. The clause does not
name the substate of 5GMM-DEREGISTERED, so it is the parameter `deregSub`. -/
@[req "REQ-24501-5.1.4.2-007" "REQ-24501-5.1.4.2-008" "REQ-24501-5.1.4.2-009"]
def iscN1ToS1 (activeInterworkingPdu emmWithoutPdnSupported : Bool) (deregSub : DeregSub) :
    IwOutcome :=
  if activeInterworkingPdu || emmWithoutPdnSupported then
    { ue := .registered .noCellAvailable, emm := .registeredNormalService,
      next := some .trackingAreaUpdating }
  else
    { ue := .deregistered deregSub, emm := .deregistered, next := some .epsAttach }

/-- Inter-system change from N1 mode to S1 mode in 5GMM-IDLE mode (clause
4.8.2.3, first part, to which clause 5.1.4.3 refers). `pduTypeSupported` tells
that at least one active PDU session has a type that the UE supports in S1 mode
(items a to e of 4.8.2.3.1). If so and the UE supports the attach with request
type "handover" and has received the "interworking without N26 interface
supported" indication, the UE enters 5GMM-DEREGISTERED.NO-CELL-AVAILABLE and
EMM-DEREGISTERED.NORMAL-SERVICE and attaches with a handover request; otherwise it enters
5GMM-REGISTERED.NO-CELL-AVAILABLE and EMM-REGISTERED.NORMAL-SERVICE and
performs tracking area updating. Without a supported PDU session type the UE
enters 5GMM-DEREGISTERED.NO-CELL-AVAILABLE and EMM-DEREGISTERED.NORMAL-SERVICE
and attaches. -/
@[req "REQ-24501-5.1.4.3-003" "REQ-24501-4.8.2.3.1-003" "REQ-24501-4.8.2.3.1-007"]
def iscN1ToS1Idle (pduTypeSupported attachHandoverSupported noN26Indication : Bool) : IwOutcome :=
  if !pduTypeSupported then
    { ue := .deregistered .noCellAvailable, emm := .deregistered, next := some .epsAttach,
      emmNormalService := true }
  else if attachHandoverSupported && noN26Indication then
    { ue := .deregistered .noCellAvailable, emm := .deregistered, next := some .epsAttachHandover,
      emmNormalService := true }
  else
    { ue := .registered .noCellAvailable, emm := .registeredNormalService,
      next := some .trackingAreaUpdating }

/-- Inter-system change from S1 mode to N1 mode in 5GMM-IDLE mode: a UE
registered for normal service in S1 mode enters 5GMM-REGISTERED.NORMAL-SERVICE
and EMM-REGISTERED.NO-CELL-AVAILABLE and starts mobility registration updating;
a UE registered for emergency bearer services starts the initial registration
for emergency services. The clause gives no states for the latter, so the
5GMM-DEREGISTERED substate is the parameter `deregSub`. -/
@[req "REQ-24501-5.1.4.3-005" "REQ-24501-5.1.4.3-006"]
def iscS1ToN1Idle (emergencyBearer : Bool) (deregSub : DeregSub) : IwOutcome :=
  if emergencyBearer then
    { ue := .deregistered deregSub, emm := .deregistered,
      next := some .initialRegistrationEmergency }
  else
    { ue := .registered .normalService, emm := .registeredNoCellAvailable,
      next := some .mobilityRegistrationUpdating }

/-! ## Environment, events and reactions of the UE -/

/-- Timers that the behaviour rules refer to. -/
inductive Tmr where
  | t3502
  | t3511
  | t3346
  /-- The discontinuous coverage maximum time offset timer. -/
  | dcMaxOffset
  | t3444
  | t3445
  deriving DecidableEq, Repr

/-- Obligation level of a reaction. -/
inductive Obl where
  | shall
  | may
  deriving DecidableEq, Repr

/-- What the UE does. -/
inductive Act where
  /-- Initial registration; `true` for emergency services. -/
  | initialRegistration (emergency : Bool)
  | mobilityRegistration
  | serviceRequestForPaging
  | respondToPaging
  | deregistrationSignalling (switchOff : Bool)
  /-- De-registration locally followed by initial registration for emergency
  services. -/
  | localDeregistrationEmergencyRegistration
  | eCallInactivityProcedure
  | authenticationAsProSeRelay
  | cellSelection
  | plmnOrSnpnSelection
  | resetRegistrationAttempts
  /-- One optional action: initiate the registration (initial if the flag is
  true, mobility otherwise) and increment the counter of attempts to stop T3511. -/
  | registerAndIncrementShortCounter (initial : Bool)
  /-- One optional action: re-enable the N1 mode capability, initiate the
  registration and increment the counter of attempts to register while T3502
  runs. -/
  | reEnableRegisterAndIncrementLongCounter (initial : Bool)
  /-- De-register locally (without emergency registration). -/
  | localDeregistration
  /-- Behave as specified in clause 5.3.5 (non-allowed area). -/
  | nonAllowedAreaRules
  /-- Enter the substate given by the new situation. -/
  | enterNewSubstate
  deriving DecidableEq, Repr

/-- An obligation or option to perform an act. -/
structure Reaction where
  obl : Obl
  act : Act
  deriving DecidableEq, Repr

/-- Events of the UE. -/
inductive Ev where
  | expiry (t : Tmr)
  /-- The UE has to perform an initial registration (reason is known). -/
  | registrationNeeded
  | enterNormalServiceCell
  | enterNewNetwork
  | taiChanged
  | emergencyRegistration
  | highPriorityRegistration
  | emergencyPduRequest
  | emergencyFallbackRequest
  | highPriorityPduRequest
  | pagingOrNotification3gpp
  | mmtelRequest
  | exceptionDataRequest
  | ranTimingSyncChange
  | shortTimerEvent
  | longTimerEvent
  | updateStatusCheck
  | upperLayerDeregistration (normal : Bool)
  | mobilityOrPeriodicUpdateDue (periodic : Bool)
  | serviceNeeded
  | pagingOrNotification
  | proSeAuthenticationDue
  | newNetworkSelected
  | cellFound
  | barringAlleviated
  | plmnOrSnpnSelectionNeeded
  | cellEvent
  deriving DecidableEq, Repr

/-- The conditions of the UE: running timers, lists, configuration. -/
structure Env where
  t3346Running : Bool := false
  t3502Running : Bool := false
  t3511Running : Bool := false
  t3447Running : Bool := false
  /-- T3346 is running for "MO exception data". -/
  t3346ExceptionDataRunning : Bool := false
  status : UpdateStatus := .updated
  highPriorityPlmn : Bool := false
  highPrioritySnpn : Bool := false
  /-- The new PLMN or SNPN is equivalent to the one where T3346 was started. -/
  equivalentToT3346Net : Bool := false
  /-- The PLMN identity of the new cell is in a forbidden PLMN list. -/
  plmnForbidden : Bool := false
  /-- The SNPN conditions on forbidden SNPN lists fail. -/
  snpnForbidden : Bool := false
  /-- The current TAI is in a list of 5GS forbidden tracking areas. -/
  taForbidden : Bool := false
  nbN1Mode : Bool := false
  exceptionDataAllowed : Bool := false
  ranTimingSyncSupported : Bool := false
  /-- The UE is configured with fast service recovery. -/
  fasterRecovery : Bool := false
  /-- The entry into the substate was caused by abnormal case d1 or e of clause
  5.5.1.2.7 (resp. the corresponding case of 5.5.1.3.7). -/
  entryByAbnormalCase : Bool := false
  /-- UPDATE-NEEDED: the registration procedure for mobility and periodic
  registration update is still needed when the barring is alleviated. -/
  updateStillNeeded : Bool := false
  /-- UPDATE-NEEDED: a de-registration is still pending (`some switchOff`). -/
  pendingDeregistration : Option Bool := none
  shortTimerCounterBelowMax : Bool := false
  longTimerCounterBelowMax : Bool := false
  /-- The UE has a list of non-allowed tracking areas and the current TAI is in it. -/
  taiInNonAllowedList : Bool := false
  /-- The UE has a list of allowed tracking areas, camps in the registration area
  and the current TAI is not in it. -/
  taiOutsideAllowedList : Bool := false
  taiInTaiList : Bool := false
  eCallOnly : Bool := false
  relayUe : Bool := false
  /-- The selected cell cannot provide normal service. -/
  cellLimited : Bool := false
  /-- The UE supports access to an SNPN using credentials from a credentials
  holder. -/
  credentialsHolderSupported : Bool := false
  /-- The last registered SNPN and the newly selected SNPN are equivalent. -/
  snpnsEquivalent : Bool := false
  /-- The last registered SNPN and the newly selected SNPN are both identified by
  globally-unique SNPN identities. -/
  snpnIdsGloballyUnique : Bool := false
  newIsSnpn : Bool := false
  deriving DecidableEq, Repr

namespace Reaction
def shall (a : Act) : Reaction := ⟨.shall, a⟩
def may (a : Act) : Reaction := ⟨.may, a⟩
end Reaction

namespace Env

/-- The fast service recovery conditions: configured and the entry into the
substate was caused by the abnormal case. -/
def fasterRecoveryActive (e : Env) : Bool := e.fasterRecovery && e.entryByAbnormalCase

/-- No timer among T3511, T3502 and T3346 is running. -/
def noRetryTimers (e : Env) : Bool := !e.t3511Running && !e.t3502Running && !e.t3346Running

/-- Registration is required because the 5GS update status is 5U2 NOT UPDATED
and none of T3511, T3502, T3346 runs. -/
def notUpdatedIdle (e : Env) : Bool := e.status == .notUpdated && e.noRetryTimers

/-- Registration on a change of TAI: T3346 is not running, the new cell is in no
forbidden PLMN or SNPN list and the TAI is not forbidden. -/
@[req "REQ-24501-5.2.3.2.3-005"]
def taiChangeAllowed (e : Env) : Bool :=
  !e.t3346Running && !e.plmnForbidden && !e.snpnForbidden && !e.taForbidden

/-- Entering a new network does not trigger a registration when T3346 runs and
the network is equivalent to the one where it was started (both accesses), nor,
for 3GPP access, when the PLMN, SNPN or tracking area is forbidden. -/
def newNetworkBlocked (e : Env) (a : Access) : Bool :=
  (e.t3346Running && e.equivalentToT3346Net)
    || (a == .threeGpp && (e.plmnForbidden || e.snpnForbidden || e.taForbidden))

/-- Registration for mobility on entering a new network while T3346 runs
(5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE, item c): the network is not
equivalent to the one of T3346, the PLMN is in no forbidden PLMN list and the
TAI is not forbidden (the clause names no SNPN list here). -/
def newNetworkUpdateAllowed (e : Env) : Bool :=
  e.t3346Running && !e.equivalentToT3346Net && !e.plmnForbidden && !e.taForbidden

end Env

def isRetryTimer (t : Tmr) : Bool := t == .t3502 || t == .t3511 || t == .t3346

def sh (a : Act) : List Reaction := [Reaction.shall a]
def mayDo (a : Act) : List Reaction := [Reaction.may a]
def whenDo (b : Bool) (r : List Reaction) : List Reaction := if b then r else []

def eCallExpiry (e : Env) (t : Tmr) : List Reaction :=
  whenDo (e.eCallOnly && (t == .t3444 || t == .t3445)) (sh .eCallInactivityProcedure)

/-! ## 5GMM-DEREGISTERED (clause 5.2.2) -/

/-- Selection of the substate after PLMN-SEARCH following power on. -/
structure Selection where
  cellSelected : Bool := true
  snpnAccessMode : Bool := false
  /-- No USIM is present, or it is considered invalid. -/
  usimInvalid : Bool := false
  /-- SNPN access operation mode: the selected entry has no subscription
  identifier and no valid USIM exists, or there is no valid entry. -/
  noSubscription : Bool := false
  suitableCell : Bool := true
  /-- The PLMN or SNPN of the cell and the tracking area are in no forbidden
  list (conditions d1 to d4 and tracking area). -/
  networkAllowed : Bool := true
  cellLimited : Bool := false
  manualNoCell : Bool := false
  eCallOnly : Bool := false
  deriving DecidableEq, Repr

/-- When the UE is switched on, the substate is PLMN-SEARCH if the USIM is
available and valid or there are valid entries in the list of subscriber data;
otherwise the clause gives no substate (`none`; the rule of NO-SUPI applies
after the search). -/
@[req "REQ-24501-5.2.2.2.1-001"]
def powerOnSubstate (usimOrEntryValid : Bool) : Option DeregSub :=
  if usimOrEntryValid then some .plmnSearch else none

/-- The substate chosen after PLMN-SEARCH following power on. -/
@[req "REQ-24501-5.2.2.2.1-002" "REQ-24501-5.2.2.2.1-003" "REQ-24501-5.2.2.2.1-004"
  "REQ-24501-5.2.2.2.1-005" "REQ-24501-5.2.2.2.1-006" "REQ-24501-5.2.2.2.1-007"
  "REQ-24501-5.2.2.2.1-008"]
def afterPlmnSearchSubstate (s : Selection) : DeregSub :=
  if !s.cellSelected then .noCellAvailable
  else if s.eCallOnly then .eCallInactive
  else if !s.snpnAccessMode && s.usimInvalid then .noSupi
  else if s.snpnAccessMode && s.noSubscription then .noSupi
  else if s.manualNoCell then .noCellAvailable
  else if s.cellLimited then .limitedService
  else if s.suitableCell && s.networkAllowed then .normalService
  else .limitedService

/-- Situation when returning to 5GMM-DEREGISTERED. -/
structure Return where
  cellFound : Bool := true
  usimInvalid : Bool := false
  suitableCellAllowed : Bool := true
  initialRegistrationRequired : Bool := false
  plmnReselectionNeeded : Bool := false
  cellLimited : Bool := false
  eCallOnly : Bool := false
  t3444T3445Idle : Bool := false
  deriving DecidableEq, Repr

/-- When returning to 5GMM-DEREGISTERED the UE selects a cell, and the substate
depends on the result. -/
def returnActions : List Reaction := sh .cellSelection

/-- The substate when returning to 5GMM-DEREGISTERED. eCALL-INACTIVE has
priority over NORMAL-SERVICE (as in `afterPlmnSearchSubstate`). The final
LIMITED-SERVICE (no suitable allowed cell, not known to be limited) is a total
function completion that the clause does not state. -/
@[req "REQ-24501-5.2.2.4-002" "REQ-24501-5.2.2.4-003" "REQ-24501-5.2.2.4-004"
  "REQ-24501-5.2.2.4-005" "REQ-24501-5.2.2.4-006" "REQ-24501-5.2.2.4-007"]
def returnSubstate (r : Return) : DeregSub :=
  if !r.cellFound then .noCellAvailable
  else if r.usimInvalid then .noSupi
  else if r.initialRegistrationRequired then .attemptingRegistration
  else if r.plmnReselectionNeeded then .plmnSearch
  else if r.eCallOnly && r.t3444T3445Idle then .eCallInactive
  else if r.cellLimited then .limitedService
  else if r.suitableCellAllowed then .normalService
  else .limitedService

/-- 5GMM-DEREGISTERED.NORMAL-SERVICE: initial registration if T3346 is not
running, on expiry of T3346, and, as an option, for emergency services or for a
UE configured for high priority access even if T3346 runs. -/
@[req "REQ-24501-5.2.2.3.1-001" "REQ-24501-5.2.2.3.1-002" "REQ-24501-5.2.2.3.1-003"]
def deregNormalService (e : Env) : Ev → List Reaction
  | .registrationNeeded => whenDo (!e.t3346Running) (sh (.initialRegistration false))
  | .expiry .t3346 => sh (.initialRegistration false)
  | .emergencyRegistration => mayDo (.initialRegistration true)
  | .highPriorityRegistration =>
      whenDo (e.highPriorityPlmn || e.highPrioritySnpn) (mayDo (.initialRegistration false))
  | _ => []

/-- 5GMM-DEREGISTERED.LIMITED-SERVICE: initial registration when entering a cell
that provides normal service; as an option for emergency services. -/
@[req "REQ-24501-5.2.2.3.2-001" "REQ-24501-5.2.2.3.2-002"]
def deregLimitedService : Ev → List Reaction
  | .enterNormalServiceCell => sh (.initialRegistration false)
  | .emergencyRegistration => mayDo (.initialRegistration true)
  | _ => []

/-- 5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION, for 3GPP access (items a to h)
and for non-3GPP access. -/
@[req "REQ-24501-5.2.2.3.3-001" "REQ-24501-5.2.2.3.3-002" "REQ-24501-5.2.2.3.3-003"
  "REQ-24501-5.2.2.3.3-004" "REQ-24501-5.2.2.3.3-005" "REQ-24501-5.2.2.3.3-006"
  "REQ-24501-5.2.2.3.3-007" "REQ-24501-5.2.2.3.3-008" "REQ-24501-5.2.2.3.3-009"
  "REQ-24501-5.2.2.3.3-010" "REQ-24501-5.2.2.3.3-011" "REQ-24501-5.2.2.3.3-012"
  "REQ-24501-5.2.2.3.3-013" "REQ-24501-5.2.2.3.3-014" "REQ-24501-5.2.2.3.3-015"
  "REQ-24501-5.2.2.3.3-016" "REQ-24501-5.2.2.3.3-017" "REQ-24501-5.2.2.3.3-018"
  "REQ-24501-5.2.2.3.3-019"]
def deregAttempting (a : Access) (e : Env) : Ev → List Reaction
  | .expiry t => whenDo (isRetryTimer t) (sh (.initialRegistration false))
  | .emergencyRegistration => mayDo (.initialRegistration true)
  | .highPriorityRegistration =>
      whenDo (e.highPriorityPlmn || (a == .threeGpp && e.highPrioritySnpn))
        (mayDo (.initialRegistration false))
  | .enterNewNetwork => whenDo (!e.newNetworkBlocked a) (sh (.initialRegistration false))
  | .taiChanged => whenDo (a == .threeGpp && e.taiChangeAllowed) (sh (.initialRegistration false))
  | .updateStatusCheck => whenDo e.notUpdatedIdle (sh (.initialRegistration false))
  | .exceptionDataRequest =>
      whenDo (a == .threeGpp && e.nbN1Mode && e.exceptionDataAllowed && !e.t3346ExceptionDataRunning)
        (mayDo (.initialRegistration false))
  | .emergencyPduRequest => mayDo (.initialRegistration false)
  | .shortTimerEvent =>
      whenDo (a == .threeGpp && e.fasterRecoveryActive && e.t3511Running && e.shortTimerCounterBelowMax)
        (mayDo (.registerAndIncrementShortCounter true))
  | .longTimerEvent =>
      whenDo (a == .threeGpp && e.fasterRecoveryActive && e.t3502Running && e.longTimerCounterBelowMax)
        (mayDo (.reEnableRegisterAndIncrementLongCounter true))
  | _ => []

/-- 5GMM-DEREGISTERED.PLMN-SEARCH: PLMN or SNPN selection; a new network resets
the registration attempt counter and starts initial registration; if the cell of
a new PLMN (not of a new SNPN) cannot provide normal service, initial
registration for emergency services is an option. -/
@[req "REQ-24501-5.2.2.3.4-001" "REQ-24501-5.2.2.3.4-002" "REQ-24501-5.2.2.3.4-003"]
def deregPlmnSearch (e : Env) : Ev → List Reaction
  | .plmnOrSnpnSelectionNeeded => sh .plmnOrSnpnSelection
  | .newNetworkSelected =>
      sh .resetRegistrationAttempts ++ sh (.initialRegistration false)
        ++ whenDo (!e.newIsSnpn && e.cellLimited) (mayDo (.initialRegistration true))
  | _ => []

/-- 5GMM-DEREGISTERED.NO-SUPI: initial registration for emergency services is an
option. -/
@[req "REQ-24501-5.2.2.3.5-001"]
def deregNoSupi : Ev → List Reaction
  | .emergencyRegistration => mayDo (.initialRegistration true)
  | _ => []

/-- 5GMM-DEREGISTERED.NO-CELL-AVAILABLE: cell selection, whatever the event;
when a cell is found the substate is chosen by `returnSubstate`. -/
@[req "REQ-24501-5.2.2.3.6-001"]
def deregNoCell (ev : Ev) : List Reaction :=
  sh .cellSelection ++ whenDo (ev == .cellFound) (sh .enterNewSubstate)

/-- Events that make the UE leave 5GMM-DEREGISTERED.eCALL-INACTIVE. -/
inductive EcallExit where
  | usimRemoved
  | coverageLost
  | deactivated
  | eCallOrImsEmergencyRequest
  | testOrReconfigurationCallRequest
  | other
  deriving DecidableEq, Repr

/-- The UE leaves 5GMM-DEREGISTERED.eCALL-INACTIVE only on the listed events;
the result is `none` when it stays. -/
@[req "REQ-24501-5.2.2.3.7-001"]
def eCallInactiveExit : EcallExit → Option UeState
  | .usimRemoved => some (.deregistered .noSupi)
  | .coverageLost => some (.deregistered .plmnSearch)
  | .deactivated => some .null
  | .eCallOrImsEmergencyRequest => some (.deregistered .attemptingRegistration)
  | .testOrReconfigurationCallRequest => some (.deregistered .attemptingRegistration)
  | .other => none

/-- After the exit on a request for an eCall over IMS or an IMS emergency
session, the UE uses 5GMM and 5GSM procedures at the earliest opportunity; for
the test or reconfiguration call, once the registration procedure is
completed. The boolean of the result tells whether the call is set up
immediately. -/
def eCallCallSetupAfterExit : EcallExit → Option Bool
  | .eCallOrImsEmergencyRequest => some true
  | .testOrReconfigurationCallRequest => some false
  | _ => none

/-- 5GMM-DEREGISTERED.INITIAL-REGISTRATION-NEEDED: initial registration, if
still needed, as soon as access is allowed; emergency services as an option. -/
@[req "REQ-24501-5.2.2.3.8-001" "REQ-24501-5.2.2.3.8-002"]
def deregInitialRegistrationNeeded (stillNeeded : Bool) : Ev → List Reaction
  | .barringAlleviated => whenDo stillNeeded (sh (.initialRegistration false))
  | .emergencyRegistration => mayDo (.initialRegistration true)
  | _ => []

/-- In state 5GMM-DEREGISTERED the UE behaves according to the substate. -/
@[req "REQ-24501-5.2.2.1-001"]
def deregBehaviour (sub : DeregSub) (a : Access) (e : Env) (stillNeeded : Bool := true)
    (ev : Ev) : List Reaction :=
  match sub with
  | .normalService => deregNormalService e ev
  | .limitedService => deregLimitedService ev
  | .attemptingRegistration => deregAttempting a e ev
  | .plmnSearch => deregPlmnSearch e ev
  | .noSupi => deregNoSupi ev
  | .noCellAvailable => deregNoCell ev
  | .eCallInactive => []
  | .initialRegistrationNeeded => deregInitialRegistrationNeeded stillNeeded ev

/-! ## 5GMM-REGISTERED (clause 5.2.3) -/

/-- 5GMM-REGISTERED.NORMAL-SERVICE. The periodic registration update is not
initiated over non-3GPP access. -/
@[req "REQ-24501-5.2.3.2.1-001" "REQ-24501-5.2.3.2.1-002" "REQ-24501-5.2.3.2.1-003"
  "REQ-24501-5.2.3.2.1-004" "REQ-24501-5.2.3.2.1-005" "REQ-24501-5.2.3.2.1-006"]
def regNormalService (a : Access) (e : Env) : Ev → List Reaction
  | .mobilityOrPeriodicUpdateDue periodic =>
      whenDo (!(periodic && a == .nonThreeGpp)) (sh .mobilityRegistration)
  | .serviceNeeded => sh .serviceRequestForPaging
  | .pagingOrNotification => sh .respondToPaging
  | .expiry .t3511 => sh .mobilityRegistration
  | .expiry t => eCallExpiry e t
  | .proSeAuthenticationDue => whenDo e.relayUe (sh .authenticationAsProSeRelay)
  | _ => []

/-- 5GMM-REGISTERED.NON-ALLOWED-SERVICE: behave as in clause 5.3.5; the eCall
inactivity procedure at expiry of T3444 or T3445. -/
@[req "REQ-24501-5.2.3.2.2-001" "REQ-24501-5.2.3.2.2-002"]
def regNonAllowedService (e : Env) : Ev → List Reaction
  | .expiry t => whenDo (e.eCallOnly && (t == .t3444 || t == .t3445)) (sh .eCallInactivityProcedure)
  | _ => sh .nonAllowedAreaRules

/-- The reactions of 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE for 3GPP
access, items a to o. -/
@[req "REQ-24501-5.2.3.2.3-002" "REQ-24501-5.2.3.2.3-003" "REQ-24501-5.2.3.2.3-009"
  "REQ-24501-5.2.3.2.3-010" "REQ-24501-5.2.3.2.3-011" "REQ-24501-5.2.3.2.3-012"
  "REQ-24501-5.2.3.2.3-013" "REQ-24501-5.2.3.2.3-014" "REQ-24501-5.2.3.2.3-015"
  "REQ-24501-5.2.3.2.3-016" "REQ-24501-5.2.3.2.3-017" "REQ-24501-5.2.3.2.3-018"
  "REQ-24501-5.2.3.2.3-019" "REQ-24501-5.2.3.2.3-020" "REQ-24501-5.2.3.2.3-021"
  "REQ-24501-5.2.3.2.3-022" "REQ-24501-5.2.3.2.3-023" "REQ-24501-5.2.3.2.3-024"
  "REQ-24501-5.2.3.2.3-025"]
def regAttempting3gpp (e : Env) : Ev → List Reaction
  | .expiry t =>
      if isRetryTimer t || t == .dcMaxOffset then sh .mobilityRegistration else eCallExpiry e t
  | .enterNewNetwork => whenDo e.newNetworkUpdateAllowed (sh .mobilityRegistration)
  | .taiChanged => whenDo e.taiChangeAllowed (sh .mobilityRegistration)
  | .emergencyPduRequest => mayDo .mobilityRegistration
  | .emergencyFallbackRequest => mayDo .mobilityRegistration
  | .highPriorityPduRequest =>
      whenDo (e.highPriorityPlmn || e.highPrioritySnpn) (mayDo .mobilityRegistration)
  | .emergencyRegistration => mayDo .localDeregistrationEmergencyRegistration
  | .pagingOrNotification3gpp => sh .mobilityRegistration
  | .mmtelRequest =>
      whenDo (!e.t3346Running && !e.taiInNonAllowedList && !e.taiOutsideAllowedList)
        (mayDo .mobilityRegistration)
  | .updateStatusCheck => whenDo e.notUpdatedIdle (sh .mobilityRegistration)
  | .exceptionDataRequest =>
      whenDo (e.nbN1Mode && e.exceptionDataAllowed && !e.t3346ExceptionDataRunning)
        (mayDo .mobilityRegistration)
  | .upperLayerDeregistration true =>
      whenDo e.taiInTaiList (mayDo (.deregistrationSignalling false))
  | .upperLayerDeregistration false => mayDo (.deregistrationSignalling true)
  | .ranTimingSyncChange => whenDo e.ranTimingSyncSupported (sh .mobilityRegistration)
  | .shortTimerEvent =>
      whenDo (e.fasterRecoveryActive && e.t3511Running && e.shortTimerCounterBelowMax)
        (mayDo (.registerAndIncrementShortCounter false))
  | .longTimerEvent =>
      whenDo (e.fasterRecoveryActive && e.t3502Running && e.longTimerCounterBelowMax)
        (mayDo (.reEnableRegisterAndIncrementLongCounter false))
  | _ => []

/-- The reactions of 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE for
non-3GPP access, items a to g. De-registration signalling is initiated only
while T3346 is running. -/
@[req "REQ-24501-5.2.3.2.3-027" "REQ-24501-5.2.3.2.3-028" "REQ-24501-5.2.3.2.3-029"
  "REQ-24501-5.2.3.2.3-030" "REQ-24501-5.2.3.2.3-031" "REQ-24501-5.2.3.2.3-032"
  "REQ-24501-5.2.3.2.3-033"]
def regAttemptingNon3gpp (e : Env) : Ev → List Reaction
  | .expiry t => whenDo (isRetryTimer t) (sh .mobilityRegistration)
  | .emergencyPduRequest => mayDo .mobilityRegistration
  | .highPriorityPduRequest => whenDo e.highPriorityPlmn (mayDo .mobilityRegistration)
  | .emergencyRegistration => mayDo .localDeregistrationEmergencyRegistration
  | .mmtelRequest => whenDo (!e.t3346Running) (mayDo .mobilityRegistration)
  | .updateStatusCheck => whenDo e.notUpdatedIdle (sh .mobilityRegistration)
  | .upperLayerDeregistration normal =>
      whenDo e.t3346Running (mayDo (.deregistrationSignalling (!normal)))
  | _ => []

/-- 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE for an access. -/
def regAttempting (a : Access) (e : Env) (ev : Ev) : List Reaction :=
  match a with
  | .threeGpp => regAttempting3gpp e ev
  | .nonThreeGpp => regAttemptingNon3gpp e ev

/-- 5GMM-REGISTERED.LIMITED-SERVICE: cell selection or reselection; as an option
local de-registration and initial registration for emergency services; the eCall
inactivity procedure. -/
@[req "REQ-24501-5.2.3.2.4-001" "REQ-24501-5.2.3.2.4-002" "REQ-24501-5.2.3.2.4-003"]
def regLimitedService (e : Env) : Ev → List Reaction
  | .cellEvent => sh .cellSelection
  | .emergencyRegistration => mayDo .localDeregistrationEmergencyRegistration
  | .expiry t => eCallExpiry e t
  | _ => []

/-- 5GMM-REGISTERED.PLMN-SEARCH: PLMN or SNPN selection; a new PLMN resets the
registration attempt counter and starts mobility registration update; a new SNPN
does so if the conditions of clause 5.2.3.2.5 hold, otherwise the UE may
de-register locally and shall initiate an initial registration; for a cell of a
new PLMN that cannot provide normal service, local de-registration with
emergency registration is an option. -/
@[req "REQ-24501-5.2.3.2.5-001" "REQ-24501-5.2.3.2.5-002" "REQ-24501-5.2.3.2.5-003"
  "REQ-24501-5.2.3.2.5-004"]
def regPlmnSearch (e : Env) : Ev → List Reaction
  | .plmnOrSnpnSelectionNeeded => sh .plmnOrSnpnSelection
  | .newNetworkSelected =>
      (if !e.newIsSnpn
          || ((e.credentialsHolderSupported || e.snpnsEquivalent) && e.snpnIdsGloballyUnique) then
        sh .resetRegistrationAttempts ++ sh .mobilityRegistration
      else mayDo .localDeregistration ++ sh (.initialRegistration false))
        ++ whenDo (!e.newIsSnpn && e.cellLimited)
          (mayDo .localDeregistrationEmergencyRegistration)
  | _ => []

/-- 5GMM-REGISTERED.NO-CELL-AVAILABLE: cell selection, whatever the event; a new
substate is chosen when a cell is found. -/
@[req "REQ-24501-5.2.3.2.6-001"]
def regNoCell (ev : Ev) : List Reaction :=
  sh .cellSelection ++ whenDo (ev == .cellFound) (sh .enterNewSubstate)

/-- 5GMM-REGISTERED.UPDATE-NEEDED: cell selection or reselection; the new
substate is entered as soon as the lower layers indicate that the barring is
alleviated (the event `barringAlleviated` stands for the alleviation for the
access category of the blocked attempt), and the pending registration
(`Env.updateStillNeeded`) or de-registration (`Env.pendingDeregistration`) is
then started if still needed; the eCall inactivity procedure. -/
@[req "REQ-24501-5.2.3.2.7-003" "REQ-24501-5.2.3.2.7-004" "REQ-24501-5.2.3.2.7-005"]
def regUpdateNeeded (e : Env) : Ev → List Reaction
  | .cellEvent => sh .cellSelection
  | .barringAlleviated =>
      sh .enterNewSubstate ++ whenDo e.updateStillNeeded (sh .mobilityRegistration)
        ++ (match e.pendingDeregistration with
            | some switchOff => sh (.deregistrationSignalling switchOff)
            | none => [])
  | .expiry t => eCallExpiry e t
  | _ => []

/-- In state 5GMM-REGISTERED the UE behaves according to the substate. -/
@[req "REQ-24501-5.2.3.1-001"]
def regBehaviour (sub : RegSub) (a : Access) (e : Env) (ev : Ev) : List Reaction :=
  match sub with
  | .normalService => regNormalService a e ev
  | .nonAllowedService => regNonAllowedService e ev
  | .attemptingRegistrationUpdate => regAttempting a e ev
  | .limitedService => regLimitedService e ev
  | .plmnSearch => regPlmnSearch e ev
  | .noCellAvailable => regNoCell ev
  | .updateNeeded => regUpdateNeeded e ev

end FiveGLean.TS24501.MM.Behaviour
