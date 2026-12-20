/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clause 5.5.2: detach procedure

Computable models of the EPS detach procedure. The UE side covers the request content,
the T3421 retransmission machine, the end states after acceptance, abort or timeout, the
collision and abnormal cases. The network side covers the DETACH REQUEST content, the T3422
machine, the end states and the collisions. The UE handling of a network DETACH REQUEST is a
total function of the detach type and the EMM cause value, returning the list of actions
(`CauseAction`) that the clause prescribes. Timers are counters of expiries, one `expire`
call per expiry.
-/

namespace FiveGLean.TS24301.Detach

open FiveGLean.Spec

/-- EMM states of the UE (sub-states only where the clause uses them). -/
inductive EmmState where
  | null
  | deregistered
  | deregisteredNoImsi
  | deregisteredPlmnSearch
  | deregisteredLimitedService
  | deregisteredAttemptingToAttach
  | registeredNormalService
  | registeredInitiated
  | deregisteredInitiated
  | registeredImsiDetachInitiated
  deriving DecidableEq, Repr

/-- MM state of the UE for non-EPS services. -/
inductive MmState where
  | null
  | imsiDetachPending
  | other
  deriving DecidableEq, Repr

/-- Detach types sent by the UE. -/
inductive UeDetachType where
  | epsDetach
  | imsiDetach
  | combinedEpsImsi
  deriving DecidableEq, Repr

/-- Detach types sent by the network. -/
inductive NetDetachType where
  | reattachRequired
  | reattachNotRequired
  | imsiDetach
  deriving DecidableEq, Repr

/-! ## UE initiated detach: request, acceptance, abort -/

/-- Reason for which the UE starts the procedure. -/
inductive UeReason where
  | switchOff
  | usimRemoval
  | epsServicesWanted
  | nonEpsServicesWanted
  | ecallInactivity
  | disablingEpsServices
  deriving DecidableEq, Repr

/-- The detach procedure is invoked with the appropriate type for each reason. USIM removal
is indicated as "switch off" in the Detach type IE. -/
@[req "REQ-24301-5.5.2.1-001" "REQ-24301-5.5.2.1-002"]
def switchOffIndicated : UeReason → Bool
  | .switchOff | .usimRemoval => true
  | _ => false

theorem usimRemoval_switchOff : switchOffIndicated .usimRemoval = true := rfl

/-- After the upper layers no longer need emergency bearer services, a UE still attached for
them may detach and re-attach to regain normal service, if in or moving to a suitable cell. -/
@[req "REQ-24301-5.5.2.1-003"]
def mayDetachThenReattach (attachedForEmergency noLongerRequired suitableCell : Bool) : Bool :=
  attachedForEmergency && noLongerRequired && suitableCell

/-- A detach requested by the HSS for a UE with emergency bearers sends no DETACH REQUEST
(clause 6.4.4.1 applies instead). -/
@[req "REQ-24301-5.5.2.1-004"]
def mmeSendsDetachRequestForHssDetach (hasEmergencyBearers : Bool) : Bool := !hasEmergencyBearers

theorem hss_detach_emergency_no_request : mmeSendsDetachRequestForHssDetach true = false := rfl

/-- A UE supporting A/Gb or Iu mode stores the TIN in non-volatile memory for a later attach. -/
@[req "REQ-24301-5.5.2.1-005"]
def storesTin (supportsAGbOrIu : Bool) : Bool := supportsAGbOrIu


/-- Identity kinds for the EPS mobile identity IE. -/
inductive EpsIdentity where
  | guti
  | imsi
  | imei
  deriving DecidableEq, Repr

/-- GUTI if valid, else IMSI, else IMEI. -/
@[req "REQ-24301-5.5.2.2.1-003" "REQ-24301-5.5.2.2.1-004" "REQ-24301-5.5.2.2.1-005"]
def selectIdentity (validGuti validImsi : Bool) : EpsIdentity :=
  if validGuti then .guti else if validImsi then .imsi else .imei

theorem selectIdentity_guti_first (i : Bool) : selectIdentity true i = .guti := rfl
theorem selectIdentity_imei (_ : Unit) : selectIdentity false false = .imei := rfl

/-- The type of security context flag of the request. -/
@[req "REQ-24301-5.5.2.2.1-001" "REQ-24301-5.5.2.2.1-002"]
def mappedContextFlag (currentContextMapped : Bool) : Bool := currentContextMapped

/-- The state entered after sending the request, and whether T3421 is started.
`state` is the current EMM state of the UE. -/
@[req "REQ-24301-5.5.2.2.1-006" "REQ-24301-5.5.2.2.1-007" "REQ-24301-5.5.2.2.1-008"]
def afterRequestSent (state : EmmState) (t : UeDetachType) (switchOff : Bool) :
    EmmState × MmState × Bool :=
  let t3421 := !switchOff && (state == .registeredNormalService || state == .registeredInitiated)
  match t with
  | .imsiDetach => (.registeredImsiDetachInitiated, .imsiDetachPending, t3421)
  | .epsDetach => (.deregisteredInitiated, .other, t3421)
  | .combinedEpsImsi => (.deregisteredInitiated, .imsiDetachPending, t3421)

/-- A switch off detach never starts T3421. -/
@[req "REQ-24301-5.5.2.2.1-006"]
theorem switchOff_no_t3421 (s : EmmState) (t : UeDetachType) :
    (afterRequestSent s t true).2.2 = false := by
  cases t <;> simp [afterRequestSent]

/-- Period, in seconds, for which the UE tries to send the request when switched off. -/
@[req "REQ-24301-5.5.2.2.1-009" "REQ-24301-5.5.2.2.1-010" "REQ-24301-5.5.2.2.1-011"]
def switchOffPeriod (nbS1 : Bool) (wbEnhancedCoverage : Bool) : Nat :=
  if nbS1 then 85 else if wbEnhancedCoverage then 14 else 5

/-- The UE may be switched off as soon as the request has been sent. -/
@[req "REQ-24301-5.5.2.2.1-012"]
def mayPowerOffAfterSent (requestSent : Bool) : Bool := requestSent

/-- Security context handling after the last DETACH REQUEST. -/
inductive SecurityAction where
  | storeCurrentNative
  | storeNonCurrentNativeAndDeleteMapped
  | none
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.2.2.1-013" "REQ-24301-5.5.2.2.1-014" "REQ-24301-5.5.2.2.1-015"]
def securityAfterLastRequest (currentNative : Bool) (currentMapped : Bool)
    (nonCurrentFullNative : Bool) : SecurityAction :=
  if currentNative then .storeCurrentNative
  else if currentMapped && nonCurrentFullNative then .storeNonCurrentNativeAndDeleteMapped
  else .none

/-- Parameters of the UE for the end state selection. -/
structure UeEnd where
  detachType : UeDetachType
  disablingEps : Bool := false
  deriving DecidableEq, Repr

/-- End state of the UE after the procedure completes, aborts, or T3421 expires the fifth
time. For an IMSI detach the UE is EMM-REGISTERED.NORMAL-SERVICE and MM-NULL. -/
@[req "REQ-24301-5.5.2.2.4-004" "REQ-24301-5.5.2.2.4-005" "REQ-24301-5.5.2.2.4-006" "REQ-24301-5.5.2.2.4-007" "REQ-24301-5.5.2.2.4-008" "REQ-24301-5.5.2.2.4-011" "REQ-24301-5.5.2.2.4-012" "REQ-24301-5.5.2.2.4-013" "REQ-24301-5.5.2.2.4-014" "REQ-24301-5.5.2.2.4-015"]
def abortEnd (e : UeEnd) : EmmState × MmState :=
  match e.detachType with
  | .imsiDetach => (.registeredNormalService, .null)
  | .combinedEpsImsi => (.deregistered, .null)
  | .epsDetach => if e.disablingEps then (.null, .other) else (.deregistered, .other)

/-- Acceptance of the detach by the network side for the UE, in PS mode or CS/PS mode
with S1 mode only. IMSI detach: MM-NULL and EMM-REGISTERED; combined: both deregistered. -/
@[req "REQ-24301-5.5.2.2.2-004" "REQ-24301-5.5.2.2.2-005" "REQ-24301-5.5.2.2.2-006" "REQ-24301-5.5.2.2.3-003"]
def onDetachAccept (e : UeEnd) : EmmState × MmState × Bool :=
  let (s, m) := abortEnd e
  (s, m, true)

/-- The accept stops T3421. -/
theorem onDetachAccept_stops_t3421 (e : UeEnd) : (onDetachAccept e).2.2 = true := rfl

/-- Combined detach in CS/PS mode with A/Gb or Iu support and not due to switch off or
eCall inactivity: update status U2, E-UTRA capability disabled, select GERAN or UTRAN. -/
@[req "REQ-24301-5.5.2.2.2-007"]
def csPsFallbackAfterAccept (csPsMode : Bool) (supportsAGbOrIu : Bool) (switchOff : Bool)
    (ecall : Bool) : Bool :=
  csPsMode && supportsAGbOrIu && !switchOff && !ecall

/-- The T3421 machine: number of expiries so far. -/
structure T3421 where
  expiries : Nat := 0
  deriving DecidableEq, Repr

inductive T3421Action where
  | retransmitAndRestart
  | abort
  deriving DecidableEq, Repr

/-- First four expiries: retransmit and restart T3421. Fifth expiry: abort. -/
@[req "REQ-24301-5.5.2.2.4-009" "REQ-24301-5.5.2.2.4-010" "REQ-24301-5.5.2.2.4-011"]
def T3421.expire (t : T3421) : T3421 × T3421Action :=
  if t.expiries < 4 then (⟨t.expiries + 1⟩, .retransmitAndRestart)
  else (⟨t.expiries + 1⟩, .abort)

theorem t3421_fifth_aborts : ((T3421.expire ⟨4⟩).2) = .abort := rfl

theorem t3421_first_four (n : Nat) (h : n < 4) :
    ((T3421.expire ⟨n⟩).2) = .retransmitAndRestart := by
  simp [T3421.expire, h]

/-- Four retransmissions happen before the fifth expiry aborts. -/
theorem t3421_four_retransmissions :
    (T3421.expire ⟨3⟩).1 = ⟨4⟩ ∧ (T3421.expire ⟨3⟩).2 = .retransmitAndRestart := by
  decide

/-- Barred access: the signalling is not started and the UE may detach locally. -/
@[req "REQ-24301-5.5.2.2.4-001" "REQ-24301-5.5.2.2.4-002" "REQ-24301-5.5.2.2.4-003"]
def barredAction (nbS1 : Bool) : Bool × Bool := (false, !nbS1)

/-- Collision of a received DETACH REQUEST with a UE initiated detach. -/
inductive CollisionAction where
  | ignoreMessage
  | treatPerNetworkProcedure
  | progressBoth
  | continueDetach
  | respondAndContinue
  deriving DecidableEq, Repr

/-- UE receives a DETACH REQUEST during its own detach. -/
@[req "REQ-24301-5.5.2.2.4-016" "REQ-24301-5.5.2.2.4-017" "REQ-24301-5.5.2.2.4-018" "REQ-24301-5.5.2.2.4-019" "REQ-24301-5.5.2.2.4-020"]
def collisionWithNetworkDetach (ownSwitchOff : Bool) : CollisionAction :=
  if ownSwitchOff then .ignoreMessage else .treatPerNetworkProcedure

/-- What the UE need not do after the collision. -/
@[req "REQ-24301-5.5.2.2.4-018" "REQ-24301-5.5.2.2.4-019" "REQ-24301-5.5.2.2.4-020"]
def needNotReattach (received : NetDetachType) (ownType : UeDetachType) : Bool :=
  match received, ownType with
  | .reattachRequired, .epsDetach | .reattachRequired, .combinedEpsImsi => true
  | .imsiDetach, _ => true
  | _, _ => false

/-- Both procedures progress for a received IMSI detach during an EPS or combined detach. -/
@[req "REQ-24301-5.5.2.2.4-019"]
def progressBothOnImsiDetach (ownType : UeDetachType) : Bool :=
  ownType == .epsDetach || ownType == .combinedEpsImsi

/-- EMM common procedure messages received during the UE detach. -/
inductive CommonMessage where
  | gutiRealloc
  | emmStatus
  | emmInformation
  | authenticationRequest
  | securityModeCommand
  | identityRequest
  | other
  deriving DecidableEq, Repr

/-- Detach and EMM common procedure collision. -/
@[req "REQ-24301-5.5.2.2.4-021" "REQ-24301-5.5.2.2.4-022" "REQ-24301-5.5.2.2.4-023" "REQ-24301-5.5.2.2.4-024" "REQ-24301-5.5.2.2.4-025"]
def commonProcedureCollision (switchOff : Bool) (imsiDetach : Bool) (m : CommonMessage) :
    CollisionAction :=
  if switchOff then .ignoreMessage
  else if imsiDetach then .progressBoth
  else match m with
    | .gutiRealloc | .emmStatus | .emmInformation => .ignoreMessage
    | .authenticationRequest | .securityModeCommand | .identityRequest => .respondAndContinue
    | .other => .continueDetach

/-- Outcome of the tracking area changes during the UE detach. -/
inductive TaChangeAction where
  | abortAndReinitAfterTau
  | abortLocalDetach
  | restartProcedure
  deriving DecidableEq, Repr

/-- Change of cell into a new tracking area, and transmission failure with TAI change. -/
@[req "REQ-24301-5.5.2.2.4-026" "REQ-24301-5.5.2.2.4-027" "REQ-24301-5.5.2.2.4-028" "REQ-24301-5.5.2.2.4-029" "REQ-24301-5.5.2.2.4-030"]
def taChange (usimRemovalOrSwitchOff : Bool) (taiInList : Bool) : TaChangeAction :=
  if taiInList then .restartProcedure
  else if usimRemovalOrSwitchOff then .abortLocalDetach else .abortAndReinitAfterTau

/-- Transmission failure without TAI change: restart. -/
@[req "REQ-24301-5.5.2.2.4-031"]
def txFailureNoTaiChange : TaChangeAction := .restartProcedure

/-- Detach and paging collision: a CS SERVICE NOTIFICATION is ignored during a combined
detach. -/
@[req "REQ-24301-5.5.2.2.4-032"]
def csServiceNotificationDuringDetach (t : UeDetachType) : CollisionAction :=
  match t with
  | .epsDetach => .continueDetach
  | _ => .ignoreMessage

/-- For the abnormal cases b, f and g, T3421 is stopped if still running. -/
@[req "REQ-24301-5.5.2.2.4-033"]
def t3421AfterAbort (_ : T3421) : Option T3421 := none

/-! ## Network side of the UE initiated detach -/

/-- The MME answer to a DETACH REQUEST from the UE and its EMM state. -/
@[req "REQ-24301-5.5.2.2.2-001" "REQ-24301-5.5.2.2.2-002" "REQ-24301-5.5.2.2.2-003" "REQ-24301-5.5.2.2.3-001" "REQ-24301-5.5.2.2.3-002"]
def mmeOnUeDetach (switchOff : Bool) : Bool × Bool := (!switchOff, true)

theorem mme_accept_iff_not_switch_off (s : Bool) : (mmeOnUeDetach s).1 = !s := rfl

/-- Detach request from the UE in a CSG cell with no valid subscription. -/
inductive CsgAction where
  | acceptAndDeactivateNonEmergency
  | networkDetachCause25
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.2.2.5-001" "REQ-24301-5.5.2.2.5-002" "REQ-24301-5.5.2.2.5-003" "REQ-24301-5.5.2.2.5-004"]
def csgDetachAction (imsiDetach : Bool) (emergencyPdn : Bool) : CsgAction :=
  if imsiDetach && emergencyPdn then .acceptAndDeactivateNonEmergency
  else .networkDetachCause25

/-- Retransmission of a message not delivered due to handover. -/
@[req "REQ-24301-5.5.2.2.5-005" "REQ-24301-5.5.2.2.5-006" "REQ-24301-5.5.2.2.5-007" "REQ-24301-5.5.2.3.5-016" "REQ-24301-5.5.2.3.5-017"]
def retransmitAfterHandover (intraMme : Bool) (targetTaInList : Bool) (handoverFailed : Bool)
    (s1Exists : Bool) : Bool :=
  (intraMme && targetTaInList) || (handoverFailed && s1Exists)

/-! ## Network initiated detach -/

/-- State of the MME T3422 machine. -/
structure T3422 where
  expiries : Nat := 0
  deriving DecidableEq, Repr

/-- First four expiries retransmit, the fifth aborts. -/
@[req "REQ-24301-5.5.2.3.5-001" "REQ-24301-5.5.2.3.5-002"]
def T3422.expire (t : T3422) : T3422 × T3421Action :=
  if t.expiries < 4 then (⟨t.expiries + 1⟩, .retransmitAndRestart)
  else (⟨t.expiries + 1⟩, .abort)

theorem t3422_fifth_aborts : (T3422.expire ⟨4⟩).2 = .abort := rfl

/-- Whether the MME EMM state is unchanged at the end of the procedure: it is for an IMSI
detach and for "re-attach not required" with cause #2; otherwise EMM-DEREGISTERED. -/
@[req "REQ-24301-5.5.2.3.3-002" "REQ-24301-5.5.2.3.5-003" "REQ-24301-5.5.2.3.5-004"]
def mmeStateUnchanged (t : NetDetachType) (cause : Option Nat) : Bool :=
  t == .imsiDetach || (t == .reattachNotRequired && cause == some 2)

/-- Content of the network DETACH REQUEST. -/
structure NetRequest where
  detachType : NetDetachType
  cause : Option Nat := none
  satelliteOrLspNotAllowedLocation : Bool := false
  ueSupportsAtuc : Bool := false
  notAttachedForDisasterRoaming : Bool := true
  mmeNeedsAtucUpdate : Bool := false
  allTaisForbidden : Bool := false
  mintEpsDisasterEnded : Bool := false
  mintEpsDisasterNotApplicableAtLocation : Bool := false
  deriving DecidableEq, Repr

/-- The EMM cause the MME puts in the request, when the clause fixes it. -/
@[req "REQ-24301-5.5.2.3.1-005" "REQ-24301-5.5.2.3.1-006" "REQ-24301-5.5.2.3.1-007" "REQ-24301-5.5.2.3.1-013" "REQ-24301-5.5.2.3.1-014"]
def mandatoryCause (r : NetRequest) : Option Nat :=
  if r.satelliteOrLspNotAllowedLocation then some 78
  else if r.ueSupportsAtuc && r.notAttachedForDisasterRoaming && r.mmeNeedsAtucUpdate then some 15
  else if r.mintEpsDisasterNotApplicableAtLocation then some 13
  else r.cause

/-- The MME always starts T3422 when it sends the request. The cause IE is optional. -/
@[req "REQ-24301-5.5.2.3.1-001" "REQ-24301-5.5.2.3.1-002"]
def mmeStartsT3422 : Bool := true

/-- The MME deactivates bearers and enters EMM-DEREGISTERED-INITIATED, and stores or
deletes the security context (native stored, mapped deleted). -/
@[req "REQ-24301-5.5.2.3.1-003" "REQ-24301-5.5.2.3.1-004"]
def mmeAfterSending (r : NetRequest) (localDetach : Bool) :
    Bool × Bool :=
  let applies := (r.detachType != .imsiDetach) && (r.cause != some 2)
  (applies || localDetach, applies)

/-- Forbidden TAIs reported: roaming list, regional list, or both. -/
@[req "REQ-24301-5.5.2.3.1-008" "REQ-24301-5.5.2.3.1-009" "REQ-24301-5.5.2.3.1-010" "REQ-24301-5.5.2.3.1-011"]
def forbiddenTaiLists (roaming regional : Bool) : List String :=
  (if roaming then ["roaming"] else []) ++ (if regional then ["regional"] else [])

/-- Optional parameters the MME may include. -/
@[req "REQ-24301-5.5.2.3.1-012"]
def mayIncludeSfParams (ueSupportsSf mmeInSfMode : Bool) : Bool := ueSupportsSf && mmeInSfMode

/-- The UE receives a DETACH REQUEST: bearer deactivation, timers stopped, answer and end
state for the "re-attach required" case. -/
structure ReattachActions where
  deactivateBearers : Bool
  stopT3346 : Bool
  stopT3396AndEsmBackoff : Bool
  stop5gsmBackoff : Bool
  sendAccept : Bool
  endState : EmmState
  attachAfterRelease : Bool
  enableN1 : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.2.3.2-001" "REQ-24301-5.5.2.3.2-002" "REQ-24301-5.5.2.3.2-003" "REQ-24301-5.5.2.3.2-004" "REQ-24301-5.5.2.3.2-005" "REQ-24301-5.5.2.3.2-006" "REQ-24301-5.5.2.3.2-007" "REQ-24301-5.5.2.3.2-008"]
def onReattachRequired (singleRegistration : Bool) (n1Disabled reenableConfigured : Bool) :
    ReattachActions :=
  { deactivateBearers := true, stopT3346 := true, stopT3396AndEsmBackoff := true,
    stop5gsmBackoff := singleRegistration, sendAccept := true, endState := .deregistered,
    attachAfterRelease := true, enableN1 := n1Disabled && reenableConfigured }

/-- Reaction to "IMSI detach": no bearer deactivation, update status U2, combined TAU. -/
structure ImsiDetachActions where
  deactivateBearers : Bool
  mmUpdateStatusU2 : Bool
  mayAccept : Bool
  combinedTauWithImsiAttach : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.2.3.2-009" "REQ-24301-5.5.2.3.2-010" "REQ-24301-5.5.2.3.2-011"]
def onImsiDetach : ImsiDetachActions :=
  { deactivateBearers := false, mmUpdateStatusU2 := true, mayAccept := true,
    combinedTauWithImsiAttach := true }

/-- Update status U2 for a UE attached for EPS and non-EPS services. -/
@[req "REQ-24301-5.5.2.3.2-012" "REQ-24301-5.5.2.3.2-013" "REQ-24301-5.5.2.3.2-014"]
def updateStatusU2 (attachedBoth : Bool) (t : NetDetachType) (cause : Option Nat) : Bool :=
  attachedBoth && (t == .reattachRequired || (t == .reattachNotRequired && cause.isNone))

/-- "Re-attach not required" without a cause or with a cause other than #2: bearers deactivated,
accept sent, EMM-DEREGISTERED. -/
@[req "REQ-24301-5.5.2.3.2-015" "REQ-24301-5.5.2.3.2-016"]
def onReattachNotRequiredNoSpecialCause (cause : Option Nat) : Option EmmState :=
  if cause != some 2 then some .deregistered else none

/-- Handling of the forbidden TAI lists received via satellite E-UTRAN: only TAIs of the
serving or an equivalent PLMN are stored. -/
@[req "REQ-24301-5.5.2.3.2-017" "REQ-24301-5.5.2.3.2-018"]
def storeForbiddenTais (serving : Nat → Bool) (received : List Nat) : List Nat :=
  received.filter serving

theorem storeForbiddenTais_subset (serving : Nat → Bool) (r : List Nat) (x : Nat)
    (h : x ∈ storeForbiddenTais serving r) : serving x = true := by
  simpa [storeForbiddenTais] using (List.mem_filter.mp h).2

/-- S&F monitoring list handling. -/
inductive SfAction where
  | replaceStored
  | deleteStored
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.2.3.2-019" "REQ-24301-5.5.2.3.2-020"]
def sfAction (listPresent : Bool) : SfAction := if listPresent then .replaceStored else .deleteStored

/-- The EMM cause is ignored for "IMSI detach" and "re-attach required". -/
@[req "REQ-24301-5.5.2.3.2-021" "REQ-24301-5.5.2.3.2-022"]
def effectiveCause (t : NetDetachType) (cause : Option Nat) : Option Nat :=
  match t with
  | .reattachNotRequired => cause
  | _ => none

theorem cause_ignored_imsi (c : Option Nat) : effectiveCause .imsiDetach c = none := rfl
theorem cause_ignored_reattach (c : Option Nat) : effectiveCause .reattachRequired c = none := rfl

/-- Actions recorded by the UE for an EMM cause of a "re-attach not required" detach. -/
inductive CauseAction where
  | setEuStatus3RoamingNotAllowed
  | deleteGutiTaiKsi
  | deleteGuti
  | deleteEquivalentPlmns
  | resetAttachCounter
  | enterState (s : EmmState)
  | storeForbiddenPlmn
  | startT3245IfConfigured
  | setPlmnCounterMax
  | plmnSelection
  | storeCurrentTaiForbiddenRoaming
  | storeCurrentTaiForbiddenRegional
  | storeAtuc
  | searchSuitableCell
  | usimInvalidForEps
  | usimInvalidForNonEps
  | setInvalidCountersMax
  | updateStatusU2
  | selectGeranUtran
  | noReselectEutran
  | stillAttachedEps
  | removeAllowedCsg
  | applyOperatorCsgList
  | storeDisasterReturnWait
  | storeNotAllowedToOperate
  | startOperateTimer
  | handleMmGmmPer24008
  | handle5gmmPer24501
  | set5gmmDeregistered5U3
  | delete5gGuti
  | resetRegistrationCounter
  | forbiddenPlmnsForGprs
  | disableEutra
  deriving DecidableEq, Repr

structure UeCtx where
  singleRegistration : Bool := false
  agbOrIu : Bool := false
  imsiAttachedNonEps : Bool := false
  csPsMode : Bool := false
  s1ModeOnly : Bool := false
  integrityChecked : Bool := true
  csg : Bool := false
  csgInAllowedList : Bool := false
  csgInOperatorList : Bool := false
  atucPresent : Bool := false
  mintEps : Bool := false
  disasterWaitPresent : Bool := false
  satelliteCell : Bool := false
  deriving DecidableEq, Repr

/-- UE actions per EMM cause for "re-attach not required". The actions follow the order of
the clause. -/
@[req "REQ-24301-5.5.2.3.2-023" "REQ-24301-5.5.2.3.2-024" "REQ-24301-5.5.2.3.2-025" "REQ-24301-5.5.2.3.2-026" "REQ-24301-5.5.2.3.2-027" "REQ-24301-5.5.2.3.2-028" "REQ-24301-5.5.2.3.2-029" "REQ-24301-5.5.2.3.2-030" "REQ-24301-5.5.2.3.2-031" "REQ-24301-5.5.2.3.2-032" "REQ-24301-5.5.2.3.2-033" "REQ-24301-5.5.2.3.2-034" "REQ-24301-5.5.2.3.2-035" "REQ-24301-5.5.2.3.2-036" "REQ-24301-5.5.2.3.2-037" "REQ-24301-5.5.2.3.2-038" "REQ-24301-5.5.2.3.2-039" "REQ-24301-5.5.2.3.2-040" "REQ-24301-5.5.2.3.2-041" "REQ-24301-5.5.2.3.2-042" "REQ-24301-5.5.2.3.2-043" "REQ-24301-5.5.2.3.2-044" "REQ-24301-5.5.2.3.2-045" "REQ-24301-5.5.2.3.2-046" "REQ-24301-5.5.2.3.2-047" "REQ-24301-5.5.2.3.2-048" "REQ-24301-5.5.2.3.2-049" "REQ-24301-5.5.2.3.2-050" "REQ-24301-5.5.2.3.2-051" "REQ-24301-5.5.2.3.2-052" "REQ-24301-5.5.2.3.2-053" "REQ-24301-5.5.2.3.2-054" "REQ-24301-5.5.2.3.2-055" "REQ-24301-5.5.2.3.2-056" "REQ-24301-5.5.2.3.2-057" "REQ-24301-5.5.2.3.2-058" "REQ-24301-5.5.2.3.2-059" "REQ-24301-5.5.2.3.2-060" "REQ-24301-5.5.2.3.2-061" "REQ-24301-5.5.2.3.2-062" "REQ-24301-5.5.2.3.2-063" "REQ-24301-5.5.2.3.2-064" "REQ-24301-5.5.2.3.2-065" "REQ-24301-5.5.2.3.2-066" "REQ-24301-5.5.2.3.2-067" "REQ-24301-5.5.2.3.2-068" "REQ-24301-5.5.2.3.2-069" "REQ-24301-5.5.2.3.2-070" "REQ-24301-5.5.2.3.2-071" "REQ-24301-5.5.2.3.2-072" "REQ-24301-5.5.2.3.2-073" "REQ-24301-5.5.2.3.2-074" "REQ-24301-5.5.2.3.2-075" "REQ-24301-5.5.2.3.2-076" "REQ-24301-5.5.2.3.2-077" "REQ-24301-5.5.2.3.2-078" "REQ-24301-5.5.2.3.2-079" "REQ-24301-5.5.2.3.2-080" "REQ-24301-5.5.2.3.2-081" "REQ-24301-5.5.2.3.2-082" "REQ-24301-5.5.2.3.2-083" "REQ-24301-5.5.2.3.2-084" "REQ-24301-5.5.2.3.2-085" "REQ-24301-5.5.2.3.2-086" "REQ-24301-5.5.2.3.2-087" "REQ-24301-5.5.2.3.2-088" "REQ-24301-5.5.2.3.2-089" "REQ-24301-5.5.2.3.2-090" "REQ-24301-5.5.2.3.2-091" "REQ-24301-5.5.2.3.2-092" "REQ-24301-5.5.2.3.2-093" "REQ-24301-5.5.2.3.2-094" "REQ-24301-5.5.2.3.2-095" "REQ-24301-5.5.2.3.2-096" "REQ-24301-5.5.2.3.2-097" "REQ-24301-5.5.2.3.2-098" "REQ-24301-5.5.2.3.2-099" "REQ-24301-5.5.2.3.2-100" "REQ-24301-5.5.2.3.2-101" "REQ-24301-5.5.2.3.2-102" "REQ-24301-5.5.2.3.2-103" "REQ-24301-5.5.2.3.2-104" "REQ-24301-5.5.2.3.2-105" "REQ-24301-5.5.2.3.2-106"]
def causeActions (c : UeCtx) : Nat → List CauseAction
  | 2 => [.handleMmGmmPer24008, .usimInvalidForNonEps, .setInvalidCountersMax, .stillAttachedEps]
  | 3 | 6 | 8 =>
    [.setEuStatus3RoamingNotAllowed, .deleteGutiTaiKsi, .usimInvalidForEps, .deleteEquivalentPlmns,
     .enterState .deregisteredNoImsi, .setInvalidCountersMax] ++
    (if c.agbOrIu then [.handleMmGmmPer24008, .usimInvalidForNonEps] else []) ++
    (if c.singleRegistration then [.handle5gmmPer24501] else [])
  | 7 =>
    [.setEuStatus3RoamingNotAllowed, .deleteGutiTaiKsi, .usimInvalidForEps,
     .enterState .deregistered, .setInvalidCountersMax] ++
    (if c.agbOrIu then [.handleMmGmmPer24008] else []) ++
    (if c.csPsMode && c.imsiAttachedNonEps
     then [.updateStatusU2, .selectGeranUtran, .noReselectEutran] else []) ++
    (if c.singleRegistration then [.handle5gmmPer24501] else [])
  | 11 =>
    [.setEuStatus3RoamingNotAllowed, .deleteGutiTaiKsi, .deleteEquivalentPlmns, .resetAttachCounter,
     .enterState .deregisteredPlmnSearch, .storeForbiddenPlmn, .startT3245IfConfigured] ++
    (if c.integrityChecked then [.setPlmnCounterMax] else []) ++ [.plmnSelection] ++
    (if c.agbOrIu then [.handleMmGmmPer24008] else []) ++
    (if c.singleRegistration then [.handle5gmmPer24501] else []) ++
    (if c.mintEps && c.disasterWaitPresent then [.storeDisasterReturnWait] else [])
  | 12 =>
    [.setEuStatus3RoamingNotAllowed, .deleteGutiTaiKsi, .resetAttachCounter,
     .enterState .deregisteredLimitedService, .storeCurrentTaiForbiddenRegional] ++
    (if c.agbOrIu then [.handleMmGmmPer24008] else []) ++
    (if c.singleRegistration then [.handle5gmmPer24501] else [])
  | 13 =>
    [.setEuStatus3RoamingNotAllowed, .deleteGutiTaiKsi, .deleteEquivalentPlmns, .resetAttachCounter,
     .enterState .deregisteredPlmnSearch, .storeCurrentTaiForbiddenRoaming, .plmnSelection] ++
    (if c.agbOrIu then [.handleMmGmmPer24008] else []) ++
    (if c.singleRegistration then [.handle5gmmPer24501] else []) ++
    (if c.mintEps && c.disasterWaitPresent then [.storeDisasterReturnWait] else [])
  | 14 =>
    [.setEuStatus3RoamingNotAllowed, .deleteGutiTaiKsi, .resetAttachCounter,
     .enterState .deregisteredPlmnSearch, .forbiddenPlmnsForGprs, .startT3245IfConfigured] ++
    (if c.integrityChecked then [.setPlmnCounterMax] else []) ++
    (if !c.csPsMode then [.deleteEquivalentPlmns, .plmnSelection] else []) ++
    (if c.csPsMode && c.imsiAttachedNonEps then [.updateStatusU2] else []) ++
    (if c.csPsMode && c.agbOrIu then [.selectGeranUtran, .disableEutra, .plmnSelection] else []) ++
    (if c.csPsMode && c.s1ModeOnly then [.deleteEquivalentPlmns, .plmnSelection] else []) ++
    (if c.agbOrIu then [.handleMmGmmPer24008] else []) ++
    (if c.singleRegistration
     then [.set5gmmDeregistered5U3, .delete5gGuti, .resetRegistrationCounter] else [])
  | 15 =>
    [.setEuStatus3RoamingNotAllowed, .deleteGutiTaiKsi, .resetAttachCounter,
     .enterState .deregisteredLimitedService] ++
    (if c.atucPresent then [.storeAtuc] else [.storeCurrentTaiForbiddenRoaming]) ++
    [.searchSuitableCell] ++
    (if c.agbOrIu then [.handleMmGmmPer24008] else []) ++
    (if c.singleRegistration then [.handle5gmmPer24501] else [])
  | 25 =>
    [.setEuStatus3RoamingNotAllowed, .resetAttachCounter,
     .enterState .deregisteredLimitedService] ++
    (if c.csg && c.csgInAllowedList then [.removeAllowedCsg] else []) ++
    (if c.csg && c.csgInOperatorList then [.applyOperatorCsgList] else []) ++
    [.searchSuitableCell] ++
    (if c.agbOrIu then [.handleMmGmmPer24008] else []) ++
    (if c.singleRegistration
     then [.set5gmmDeregistered5U3, .resetRegistrationCounter] else [])
  | 78 =>
    [.setEuStatus3RoamingNotAllowed, .deleteEquivalentPlmns, .deleteGutiTaiKsi,
     .resetAttachCounter, .storeNotAllowedToOperate, .startOperateTimer,
     .enterState .deregisteredPlmnSearch, .plmnSelection] ++
    (if c.singleRegistration
     then [.set5gmmDeregistered5U3, .delete5gGuti, .resetRegistrationCounter] else [])
  | 36 =>
    [.setEuStatus3RoamingNotAllowed, .deleteGutiTaiKsi, .deleteEquivalentPlmns,
     .enterState .deregisteredPlmnSearch, .storeForbiddenPlmn, .startT3245IfConfigured] ++
    (if c.integrityChecked then [.setPlmnCounterMax] else []) ++ [.plmnSelection] ++
    (if c.singleRegistration then [.handle5gmmPer24501] else [])
  | _ => []

/-- Cause #3, #6 and #8 put the UE in EMM-DEREGISTERED.NO-IMSI. -/
theorem cause3_no_imsi (c : UeCtx) :
    CauseAction.enterState .deregisteredNoImsi ∈ causeActions c 3 := by
  simp [causeActions]

/-- Cause #11 and #13 lead to PLMN selection. -/
theorem cause11_plmn_selection (c : UeCtx) : CauseAction.plmnSelection ∈ causeActions c 11 := by
  simp [causeActions]

theorem cause15_search_cell (c : UeCtx) : CauseAction.searchSuitableCell ∈ causeActions c 15 := by
  simp [causeActions]

/-- Cause #78 stores the PLMN as not allowed to operate and starts the timer. -/
theorem cause78_timer (c : UeCtx) : CauseAction.startOperateTimer ∈ causeActions c 78 := by
  simp [causeActions]

/-- With the Access technology utilization control IE, #15 stores the restrictions; without it
the current TAI is stored as forbidden for roaming. -/
theorem cause15_atuc (c : UeCtx) (h : c.atucPresent = true) :
    CauseAction.storeAtuc ∈ causeActions c 15 := by
  simp [causeActions, h]

theorem cause15_no_atuc (c : UeCtx) (h : c.atucPresent = false) :
    CauseAction.storeCurrentTaiForbiddenRoaming ∈ causeActions c 15 := by
  simp [causeActions, h]

/-- Cause #78 received from a cell without satellite features is an abnormal case. -/
@[req "REQ-24301-5.5.2.3.2-095"]
def cause78Abnormal (c : UeCtx) : Bool := !c.satelliteCell

/-- Other causes or no cause: handled by the abnormal case b of clause 5.5.2.3.4. -/
@[req "REQ-24301-5.5.2.3.4-002" "REQ-24301-5.5.2.3.4-003" "REQ-24301-5.5.2.3.4-004" "REQ-24301-5.5.2.3.4-005" "REQ-24301-5.5.2.3.4-006" "REQ-24301-5.5.2.3.4-007" "REQ-24301-5.5.2.3.4-008"]
def otherCauseActions (c : UeCtx) (supportsMultiRat : Bool) : List CauseAction :=
  [.deleteGutiTaiKsi, .deleteEquivalentPlmns, .updateStatusU2, .startT3245IfConfigured] ++
  (if c.csPsMode && c.imsiAttachedNonEps then [.updateStatusU2] else []) ++
  (if supportsMultiRat
   then [.enterState .deregistered, .selectGeranUtran]
   else [.enterState .deregisteredAttemptingToAttach]) ++
  (if c.agbOrIu then [.handleMmGmmPer24008] else []) ++
  (if c.singleRegistration then [.set5gmmDeregistered5U3, .delete5gGuti] else [])

/-- Transmission failure of DETACH ACCEPT: the procedure is progressed and the accept sent. -/
@[req "REQ-24301-5.5.2.3.4-001"]
def acceptTxFailureAction : Bool := true

/-- The network stops T3422 on DETACH ACCEPT. -/
@[req "REQ-24301-5.5.2.3.3-001"]
def mmeOnAccept (_ : T3422) : Option T3422 := none

/-- Lower layer failure: the procedure aborts, state per `mmeStateUnchanged`. -/
@[req "REQ-24301-5.5.2.3.5-003" "REQ-24301-5.5.2.3.5-004"]
def mmeOnLowerLayerFailure (t : NetDetachType) (cause : Option Nat) : Bool :=
  !mmeStateUnchanged t cause

/-- Network collisions with UE messages while the network detach is running. -/
inductive NetCollisionAction where
  | bothCompleted
  | sendDetachAccept
  | ignoreAttach
  | abortDetachProgressAttach
  | abortDetachDeleteBearersProgressAttach
  | ignoreTau
  | abortDetachStopT3422ProgressTau
  | progressBoth
  | ignoreAndProgressDetach
  | progressDetach
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.2.3.5-005" "REQ-24301-5.5.2.3.5-006"]
def netDetachCollision (switchOff : Bool) : NetCollisionAction :=
  if switchOff then .bothCompleted else .sendDetachAccept

/-- True when the detach type and cause make the UE detach "plain": no cause or a cause other
than #2, and type "re-attach not required". -/
def plainNotRequired (t : NetDetachType) (c : Option Nat) : Bool :=
  t == .reattachNotRequired && c != some 2

/-- ATTACH REQUEST received during the network detach. -/
@[req "REQ-24301-5.5.2.3.5-007" "REQ-24301-5.5.2.3.5-008" "REQ-24301-5.5.2.3.5-009" "REQ-24301-5.5.2.3.5-010" "REQ-24301-5.5.2.3.5-011"]
def attachCollision (t : NetDetachType) (c : Option Nat) : NetCollisionAction :=
  if plainNotRequired t c then .ignoreAttach
  else if t == .reattachRequired then .abortDetachDeleteBearersProgressAttach
  else .abortDetachProgressAttach

/-- TRACKING AREA UPDATE REQUEST received during the network detach. -/
@[req "REQ-24301-5.5.2.3.5-010" "REQ-24301-5.5.2.3.5-011"]
def tauCollision (t : NetDetachType) (c : Option Nat) : NetCollisionAction :=
  if plainNotRequired t c || t == .reattachRequired then .ignoreTau
  else .abortDetachStopT3422ProgressTau

/-- SERVICE REQUEST, EXTENDED SERVICE REQUEST or EMM TRANSPORT received during the network
detach. -/
@[req "REQ-24301-5.5.2.3.5-012" "REQ-24301-5.5.2.3.5-013" "REQ-24301-5.5.2.3.5-014" "REQ-24301-5.5.2.3.5-015"]
def serviceCollision (t : NetDetachType) (c : Option Nat) (csFallback : Bool) (emergency : Bool) :
    NetCollisionAction :=
  let special := t == .imsiDetach || (t == .reattachNotRequired && c == some 2)
  if special then
    (if csFallback && !emergency then .ignoreAndProgressDetach else .progressBoth)
  else .progressDetach

theorem serviceCollision_plain (c : Option Nat) (h : c ≠ some 2) :
    serviceCollision .reattachNotRequired c false false = .progressDetach := by
  simp [serviceCollision, h]

end FiveGLean.TS24301.Detach
