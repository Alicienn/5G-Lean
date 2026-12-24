/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clause 5.5.2: detach procedure

Computable models of the EPS detach procedure. The UE side covers the request content,
the T3421 retransmission machine, the end states after acceptance, abort or timeout, the
collision and abnormal cases. The network side covers the DETACH REQUEST content, the T3422
machine, the end states and the collisions. The UE handling of a network DETACH REQUEST is
split into one small function per group of sentences of the clause; each returns the list of
actions (`CauseAction`) that those sentences prescribe. Each of these functions takes the
received EMM cause and returns nothing for another cause. Every `@[req]` declaration cites at
most four requirements, all of which it encodes. Timers are counters of expiries.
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

/-- The detach type that fits the reason for invoking the detach procedure. -/
def detachTypeFor : UeReason → UeDetachType
  | .nonEpsServicesWanted => .imsiDetach
  | _ => .epsDetach

/-- USIM removal is indicated as "switch off" in the Detach type IE. -/
@[req "REQ-24301-5.5.2.1-002"]
def switchOffIndicated : UeReason → Bool
  | .switchOff | .usimRemoval => true
  | _ => false

theorem usimRemoval_switchOff : switchOffIndicated .usimRemoval = true := rfl

/-- After the upper layers no longer need emergency bearer services, a UE still attached for
them may detach and re-attach to regain normal service, if in or moving to a suitable cell. -/
@[req "REQ-24301-5.5.2.1-003"]
def mayDetachThenReattach (attachedForEmergency noLongerRequired suitableCell : Bool) : Bool :=
  attachedForEmergency && noLongerRequired && suitableCell

/-- What the MME does for a detach requested by the HSS. -/
inductive HssDetachAction where
  | sendDetachRequest
  /-- Deactivate the non-emergency bearers instead, as in clause 6.4.4.1. -/
  | deactivateNonEmergencyBearers
  deriving DecidableEq, Repr

/-- A detach requested by the HSS for a UE with emergency bearers sends no DETACH REQUEST; the
MME follows clause 6.4.4.1. -/
@[req "REQ-24301-5.5.2.1-004"]
def mmeOnHssDetach (hasEmergencyBearers : Bool) : HssDetachAction :=
  if hasEmergencyBearers then .deactivateNonEmergencyBearers else .sendDetachRequest

theorem hss_detach_emergency_no_request : mmeOnHssDetach true ≠ .sendDetachRequest := by decide

/-- A UE supporting A/Gb or Iu mode stores the TIN in non-volatile memory for a later attach. -/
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
theorem selectIdentity_imei : selectIdentity false false = .imei := rfl

/-- The state entered after sending the request, the MM state, and whether T3421 is started.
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
theorem switchOff_no_t3421 (s : EmmState) (t : UeDetachType) :
    (afterRequestSent s t true).2.2 = false := by
  cases t <;> simp [afterRequestSent]

/-- Period, in seconds, for which the UE tries to send the request when switched off. -/
@[req "REQ-24301-5.5.2.2.1-009" "REQ-24301-5.5.2.2.1-010" "REQ-24301-5.5.2.2.1-011"]
def switchOffPeriod (nbS1 : Bool) (wbEnhancedCoverage : Bool) : Nat :=
  if nbS1 then 85 else if wbEnhancedCoverage then 14 else 5

/-- The UE may be switched off as soon as the request has been sent. -/
def mayPowerOffAfterSent (requestSent : Bool) : Bool := requestSent

/-- Security context handling after the last DETACH REQUEST. -/
inductive SecurityAction where
  | storeCurrentNative
  | storeNonCurrentNativeDeleteMappedAndPartial
  | none
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.2.2.1-014" "REQ-24301-5.5.2.2.1-015"]
def securityAfterLastRequest (currentNative : Bool) (currentMapped : Bool)
    (nonCurrentFullNative : Bool) : SecurityAction :=
  if currentNative then .storeCurrentNative
  else if currentMapped && nonCurrentFullNative then .storeNonCurrentNativeDeleteMappedAndPartial
  else .none

/-- Parameters of the UE for the end state selection. -/
structure UeEnd where
  detachType : UeDetachType
  disablingEps : Bool := false
  deriving DecidableEq, Repr

/-- End state of the UE when the procedure is aborted (lower layer failure or release of the
NAS signalling connection before the DETACH ACCEPT): EMM-NULL when EPS services are disabled,
EMM-DEREGISTERED for an EPS detach, EMM-REGISTERED.NORMAL-SERVICE and MM-NULL for an IMSI
detach, and EMM-DEREGISTERED and MM-NULL for a combined detach. -/
@[req "REQ-24301-5.5.2.2.4-005" "REQ-24301-5.5.2.2.4-006" "REQ-24301-5.5.2.2.4-007" "REQ-24301-5.5.2.2.4-008"]
def abortEnd (e : UeEnd) : EmmState × MmState :=
  match e.detachType with
  | .imsiDetach => (.registeredNormalService, .null)
  | .combinedEpsImsi => (.deregistered, .null)
  | .epsDetach => if e.disablingEps then (.null, .other) else (.deregistered, .other)

/-- The fifth expiry of T3421 aborts the procedure, with the end states of `abortEnd`; earlier
expiries leave the state unchanged. -/
@[req "REQ-24301-5.5.2.2.4-012" "REQ-24301-5.5.2.2.4-013" "REQ-24301-5.5.2.2.4-014"
  "REQ-24301-5.5.2.2.4-015"]
def onT3421Expiry (expiriesSoFar : Nat) (e : UeEnd) : Option (EmmState × MmState) :=
  if 4 ≤ expiriesSoFar then some (abortEnd e) else none

theorem onT3421Expiry_fifth (e : UeEnd) : onT3421Expiry 4 e = some (abortEnd e) := rfl

/-- The UE receives the DETACH ACCEPT: T3421 is stopped and the end state is the one of the
detach (PS mode, or CS/PS mode with S1 mode only). -/
@[req "REQ-24301-5.5.2.2.2-004" "REQ-24301-5.5.2.2.2-005" "REQ-24301-5.5.2.2.2-006" "REQ-24301-5.5.2.2.3-003"]
def onDetachAccept (e : UeEnd) : EmmState × MmState × Bool :=
  let (s, m) := abortEnd e
  (s, m, true)

theorem onDetachAccept_stops_t3421 (e : UeEnd) : (onDetachAccept e).2.2 = true := rfl

/-- What a CS/PS mode UE does after the DETACH ACCEPT. -/
structure CsPsFallback where
  mmUpdateStatusU2 : Bool
  disableEutra : Bool
  selectGeranUtran : Bool
  deriving DecidableEq, Repr

/-- CS/PS mode 1 or 2 with A/Gb or Iu support, not due to switch off or eCall inactivity: update
status U2, E-UTRA capability disabled and GERAN or UTRAN selection attempted. -/
@[req "REQ-24301-5.5.2.2.2-007"]
def csPsFallbackAfterAccept (csPsMode : Bool) (supportsAGbOrIu : Bool) (switchOff : Bool)
    (ecall : Bool) : CsPsFallback :=
  let applies := csPsMode && supportsAGbOrIu && !switchOff && !ecall
  { mmUpdateStatusU2 := applies, disableEutra := applies, selectGeranUtran := applies }

/-- The T3421 machine: number of expiries so far. -/
structure T3421 where
  expiries : Nat := 0
  deriving DecidableEq, Repr

inductive T3421Action where
  | retransmitAndRestart
  | abort
  deriving DecidableEq, Repr

/-- First four expiries: retransmit and restart T3421. Fifth expiry: abort. -/
@[req "REQ-24301-5.5.2.2.4-010" "REQ-24301-5.5.2.2.4-011"]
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

/-- Collision of a received message with a UE initiated detach. -/
inductive CollisionAction where
  | ignoreMessage
  | treatPerNetworkProcedure
  | progressBoth
  | continueDetach
  | respondAndContinue
  deriving DecidableEq, Repr

/-- UE receives a DETACH REQUEST during its own detach: ignored for "switch off", otherwise
treated as in clause 5.5.2.3.2. -/
@[req "REQ-24301-5.5.2.2.4-017" "REQ-24301-5.5.2.2.4-018"]
def collisionWithNetworkDetach (ownSwitchOff : Bool) : CollisionAction :=
  if ownSwitchOff then .ignoreMessage else .treatPerNetworkProcedure

/-- "IMSI detach" received during an own EPS or combined detach. -/
structure ImsiDetachCollision where
  progressBoth : Bool
  reattachNonEpsNeeded : Bool
  deriving DecidableEq, Repr

/-- Both procedures progress, and the UE need not re-attach to non-EPS services. -/
@[req "REQ-24301-5.5.2.2.4-019" "REQ-24301-5.5.2.2.4-020"]
def imsiDetachCollision (received : NetDetachType) (ownType : UeDetachType) :
    Option ImsiDetachCollision :=
  if received == .imsiDetach && (ownType == .epsDetach || ownType == .combinedEpsImsi) then
    some { progressBoth := true, reattachNonEpsNeeded := false }
  else none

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

/-- Authentication, security mode and identity requests are answered and the detach continues. -/
def respondsToCommonRequest : CommonMessage → Bool
  | .authenticationRequest | .securityModeCommand | .identityRequest => true
  | _ => false

/-- Detach and EMM common procedure collision: ignored for "switch off"; both continue for an
IMSI detach; for the other detach types GUTI reallocation, EMM STATUS and EMM INFORMATION are
ignored. -/
@[req "REQ-24301-5.5.2.2.4-022" "REQ-24301-5.5.2.2.4-023" "REQ-24301-5.5.2.2.4-024"
  "REQ-24301-5.5.2.2.4-025"]
def commonProcedureCollision (switchOff : Bool) (imsiDetach : Bool) (m : CommonMessage) :
    CollisionAction :=
  if switchOff then .ignoreMessage
  else if imsiDetach then .progressBoth
  else match m with
    | .gutiRealloc | .emmStatus | .emmInformation => .ignoreMessage
    | m => if respondsToCommonRequest m then .respondAndContinue else .continueDetach

/-- Outcome of the tracking area changes during the UE detach. -/
inductive TaChangeAction where
  | abortAndReinitAfterTau
  | abortLocalDetach
  | restartProcedure
  deriving DecidableEq, Repr

/-- Change of cell into a new tracking area not in the stored list: abort and re-initiate after
a TAU, or local detach when the detach is due to USIM removal or switch off. -/
@[req "REQ-24301-5.5.2.2.4-026" "REQ-24301-5.5.2.2.4-027"]
def taChange (usimRemovalOrSwitchOff : Bool) : TaChangeAction :=
  if usimRemovalOrSwitchOff then .abortLocalDetach else .abortAndReinitAfterTau

/-- Transmission failure with TAI change: as above when the TAI is not in the list, restart
when it is still in the list. -/
@[req "REQ-24301-5.5.2.2.4-028" "REQ-24301-5.5.2.2.4-029" "REQ-24301-5.5.2.2.4-030"]
def txFailureWithTaiChange (usimRemovalOrSwitchOff : Bool) (taiInList : Bool) : TaChangeAction :=
  if taiInList then .restartProcedure else taChange usimRemovalOrSwitchOff

/-- Detach and paging collision: a CS SERVICE NOTIFICATION is ignored during a combined
detach. -/
@[req "REQ-24301-5.5.2.2.4-032"]
def csServiceNotificationDuringDetach (t : UeDetachType) : CollisionAction :=
  match t with
  | .epsDetach => .continueDetach
  | _ => .ignoreMessage

/-! ## Network side of the UE initiated detach -/

/-- What the MME does on a DETACH REQUEST of the UE: it sends a DETACH ACCEPT unless the type
indicates "switch off", deactivates the bearers locally and enters EMM-DEREGISTERED. -/
structure MmeDetachResult where
  sendAccept : Bool
  deactivateBearersLocally : Bool
  state : EmmState
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.2.2.2-001" "REQ-24301-5.5.2.2.2-003"]
def mmeOnUeDetach (switchOff : Bool) : MmeDetachResult :=
  { sendAccept := !switchOff, deactivateBearersLocally := true, state := .deregistered }

theorem mme_accept_iff_not_switch_off (s : Bool) : (mmeOnUeDetach s).sendAccept = !s := rfl

/-- Combined EPS/IMSI detach and IMSI detach on the network side: accept unless "switch off",
bearers deactivated only for the combined detach. -/
@[req "REQ-24301-5.5.2.2.3-001"]
def mmeOnImsiOrCombined (switchOff : Bool) (t : UeDetachType) : MmeDetachResult :=
  { sendAccept := !switchOff, deactivateBearersLocally := t == .combinedEpsImsi,
    state := if t == .combinedEpsImsi then .deregistered else .registeredNormalService }

/-- Detach request from the UE in a CSG cell with no valid subscription. -/
inductive CsgAction where
  | acceptAndDeactivateNonEmergency
  | networkDetachCause25
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.2.2.5-002" "REQ-24301-5.5.2.2.5-003" "REQ-24301-5.5.2.2.5-004"]
def csgDetachAction (imsiDetach : Bool) (emergencyPdn : Bool) : CsgAction :=
  if imsiDetach && emergencyPdn then .acceptAndDeactivateNonEmergency
  else .networkDetachCause25

/-- Retransmission of the DETACH ACCEPT not delivered due to handover: after a successful intra
MME handover with the target TA in the TAI list, or when the handover fails and the S1
signalling connection exists. -/
@[req "REQ-24301-5.5.2.2.5-006" "REQ-24301-5.5.2.2.5-007"]
def retransmitAcceptAfterHandover (intraMme : Bool) (targetTaInList : Bool)
    (handoverFailed : Bool) (s1Exists : Bool) : Bool :=
  (!handoverFailed && intraMme && targetTaInList) || (handoverFailed && s1Exists)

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

/-- The MME EMM state at the end of the network initiated detach: unchanged for an IMSI detach and
for "re-attach not required" with cause #2, otherwise EMM-DEREGISTERED. -/
@[req "REQ-24301-5.5.2.3.3-002" "REQ-24301-5.5.2.3.5-003"]
def mmeStateAfterDetach (t : NetDetachType) (cause : Option Nat) (current : EmmState) :
    EmmState :=
  if t == .imsiDetach || (t == .reattachNotRequired && cause == some 2) then current
  else .deregistered

/-- Lower layer failure: the procedure is aborted (first component) and the MME state is as at the
end of the procedure. -/
@[req "REQ-24301-5.5.2.3.5-004"]
def mmeOnLowerLayerFailure (t : NetDetachType) (cause : Option Nat) (current : EmmState) :
    Bool × EmmState :=
  (true, mmeStateAfterDetach t cause current)

/-- Content of the network DETACH REQUEST. -/
structure NetRequest where
  detachType : NetDetachType
  cause : Option Nat := none
  satelliteOrLspNotAllowedLocation : Bool := false
  ueSupportsAtuc : Bool := false
  notAttachedForDisasterRoaming : Bool := true
  mmeNeedsAtucUpdate : Bool := false
  mintEpsDisasterEnded : Bool := false
  mintEpsDisasterNotApplicableAtLocation : Bool := false
  deriving DecidableEq, Repr

/-- What happens to the current EPS security context. -/
inductive MmeContextAction where
  | storeNative
  | deleteMapped
  deriving DecidableEq, Repr

/-- For "re-attach required" or "re-attach not required" with a cause other than #2, or on a local
detach: a native context is stored, a mapped one deleted. -/
@[req "REQ-24301-5.5.2.3.1-003"]
def mmeContextAfterSending (r : NetRequest) (localDetach currentContextNative : Bool) :
    Option MmeContextAction :=
  if (r.detachType != .imsiDetach && r.cause != some 2) || localDetach then
    some (if currentContextNative then .storeNative else .deleteMapped)
  else none

/-- Bearer and state handling of the MME once the DETACH REQUEST is sent. -/
structure MmeAfterRequest where
  deactivateBearersLocally : Bool
  state : EmmState
  deriving DecidableEq, Repr

/-- For "re-attach required" or "re-attach not required" with a cause other than #2 the MME
deactivates the bearers locally and enters EMM-DEREGISTERED-INITIATED. -/
@[req "REQ-24301-5.5.2.3.1-004"]
def mmeAfterSending (r : NetRequest) (current : EmmState) : MmeAfterRequest :=
  if r.detachType != .imsiDetach && r.cause != some 2 then
    { deactivateBearersLocally := true, state := .deregisteredInitiated }
  else { deactivateBearersLocally := false, state := current }

/-- Cause #78 when the network is not allowed to operate at the UE location (satellite or LSP
PLMN). -/
@[req "REQ-24301-5.5.2.3.1-005"]
def causeForNotAllowedLocation (r : NetRequest) : Option Nat :=
  if r.satelliteOrLspNotAllowedLocation then some 78 else r.cause

/-- The Access technology utilization control IE: an access technology and whether it is
restricted. -/
structure AtucIe where
  accessTechnology : Nat
  restricted : Bool
  deriving DecidableEq, Repr

/-- A DETACH REQUEST of access technology utilization control. -/
structure AtucDetach where
  emmCause : Nat
  atuc : AtucIe
  deriving DecidableEq, Repr

/-- Access technology utilization control: cause #15 and the IE that marks as restricted the
access technology of the E-UTRAN cell on which the request is sent. -/
@[req "REQ-24301-5.5.2.3.1-006" "REQ-24301-5.5.2.3.1-007"]
def atucRequest (r : NetRequest) (cellAccessTechnology : Nat) : Option AtucDetach :=
  if r.ueSupportsAtuc && r.notAttachedForDisasterRoaming && r.mmeNeedsAtucUpdate then
    some { emmCause := 15, atuc := { accessTechnology := cellAccessTechnology, restricted := true } }
  else none

/-- The MME may include the S&F satellite operation parameters. -/
@[req "REQ-24301-5.5.2.3.1-012"]
def mayIncludeSfParams (ueSupportsSf mmeInSfMode : Bool) : Bool := ueSupportsSf && mmeInSfMode

/-- MINT-EPS disaster roaming: the cause of the network detach and whether a disaster return wait
range may be included. Cause #13 when the disaster condition no longer applies at the location,
cause #11 when it no longer applies in the PLMN and the PLMN of the MME is forbidden. -/
@[req "REQ-24301-5.5.2.3.1-013" "REQ-24301-5.5.2.3.1-014"]
def disasterCause (attachedForDisasterRoaming disasterEnded forbiddenPlmn notApplicableHere : Bool) :
    Option (Nat × Bool) :=
  if !attachedForDisasterRoaming then none
  else if notApplicableHere then some (13, true)
  else if disasterEnded && forbiddenPlmn then some (11, true) else none

/-- First group of the UE actions on "re-attach required": bearers deactivated locally and
the congestion and back-off timers stopped. -/
structure ReattachTimers where
  deactivateBearers : Bool
  stopT3346 : Bool
  stopT3396AndNonCongestionEsmBackoff : Bool
  stopNonCongestion5gsmBackoff : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.2.3.2-001" "REQ-24301-5.5.2.3.2-002" "REQ-24301-5.5.2.3.2-003" "REQ-24301-5.5.2.3.2-004"]
def onReattachRequiredTimers (singleRegistration : Bool) : ReattachTimers :=
  { deactivateBearers := true, stopT3346 := true, stopT3396AndNonCongestionEsmBackoff := true,
    stopNonCongestion5gsmBackoff := singleRegistration }

/-- Second group: accept, state, attach after the release, N1 mode and the PDN connections. -/
structure ReattachFollowUp where
  sendAccept : Bool
  endState : EmmState
  attachAfterRelease : Bool
  enableN1 : Bool
  reestablishPdn : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.2.3.2-005" "REQ-24301-5.5.2.3.2-006" "REQ-24301-5.5.2.3.2-007"]
def onReattachRequiredFollowUp (n1Disabled reenableConfigured : Bool) : ReattachFollowUp :=
  { sendAccept := true, endState := .deregistered, attachAfterRelease := true,
    enableN1 := n1Disabled && reenableConfigured, reestablishPdn := true }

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

/-- The UE actions on "re-attach not required" with no cause or a cause other than #2. -/
structure ReattachNotRequiredActions where
  deactivateBearersLocally : Bool
  sendAccept : Bool
  endState : EmmState
  deriving DecidableEq, Repr

/-- Bearers deactivated locally, DETACH ACCEPT sent and EMM-DEREGISTERED entered. -/
@[req "REQ-24301-5.5.2.3.2-015" "REQ-24301-5.5.2.3.2-016"]
def onReattachNotRequiredNoSpecialCause (cause : Option Nat) : Option ReattachNotRequiredActions :=
  if cause != some 2 then
    some { deactivateBearersLocally := true, sendAccept := true, endState := .deregistered }
  else none

/-- The SFMLI field of the S&F satellite operation parameters IE. -/
inductive Sfmli where
  | listPresent
  | listNotPresentDeleteStored
  deriving DecidableEq, Repr

/-- What the UE does with the stored S&F monitoring list of the current PLMN. -/
structure SfListActions where
  deletesStored : Bool := false
  storesReceived : Bool := false
  deriving DecidableEq, Repr

/-- S&F monitoring list of the current PLMN, for a UE supporting S&F and an MME in S&F mode. -/
@[req "REQ-24301-5.5.2.3.2-019" "REQ-24301-5.5.2.3.2-020"]
def sfAction (ueSupportsSf mmeInSfMode : Bool) (sfmli : Option Sfmli) (choosesToStore : Bool) :
    SfListActions :=
  if ueSupportsSf && mmeInSfMode then
    match sfmli with
    | some .listPresent => { deletesStored := true, storesReceived := choosesToStore }
    | some .listNotPresentDeleteStored => { deletesStored := true }
    | none => {}
  else {}

/-- The EMM cause is ignored for "IMSI detach" and "re-attach required". -/
@[req "REQ-24301-5.5.2.3.2-021"]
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
  | deleteEquivalentPlmns
  | resetAttachCounter
  | enterState (s : EmmState)
  | storeForbiddenPlmn
  | startT3245
  | setPlmnCounterMax
  | plmnSelection
  | storeCurrentTaiForbiddenRoaming
  | storeCurrentTaiForbiddenRegional
  | storeAtuc
  | searchSuitableCell
  | usimInvalidForEps
  | usimInvalidForNonEps
  | setGprsInvalidCounterMax
  | setNonGprsInvalidCounterMax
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
  | proceedMmProcedure
  | handleMmPer24008
  | setPlmnPsCounterMax
  | stillImsiAttachedNonEps
  | setEuStatus2NotUpdated
  | startT3402
  | setGprsStatusGu2
  | deleteGmmParameters
  | enterGmmDeregistered
  | set5gmmDeregistered5U2
  deriving DecidableEq, Repr

/-- What a CS/PS mode 1 UE supporting A/Gb or Iu mode chooses after #14. -/
inductive Cause14Choice where
  | selectGeranUtran
  | plmnSelection
  deriving DecidableEq, Repr

structure UeCtx where
  singleRegistration : Bool := false
  agbOrIu : Bool := false
  imsiAttachedNonEps : Bool := false
  csPsMode : Bool := false
  csPsMode1 : Bool := false
  s1ModeOnly : Bool := false
  integrityChecked : Bool := true
  csg : Bool := false
  csgInAllowedList : Bool := false
  csgInOperatorList : Bool := false
  atucPresent : Bool := false
  mintEps : Bool := false
  disasterWaitPresent : Bool := false
  satelliteCell : Bool := false
  /-- The UE maintains the counter "SIM/USIM considered invalid for GPRS services". -/
  gprsCounter : Bool := false
  /-- The UE maintains the counter "SIM/USIM considered invalid for non-GPRS services". -/
  nonGprsCounter : Bool := false
  /-- The UE maintains a PLMN-specific attempt counter for the PLMN. -/
  plmnCounter : Bool := false
  /-- The UE maintains a PLMN-specific PS-attempt counter for the PLMN. -/
  psCounter : Bool := false
  t3245Configured : Bool := false
  after14 : Option Cause14Choice := none
  deriving DecidableEq, Repr

/-- The "if X then actions" helper of the cause lists. -/
def when (b : Bool) (l : List CauseAction) : List CauseAction := if b then l else []

/-- Cause #2 (IMSI unknown in HSS): MM parameters per TS 24.008, the USIM invalid for non-EPS
services, the invalid counter at its maximum; the UE is still attached for EPS services. -/
@[req "REQ-24301-5.5.2.3.2-023" "REQ-24301-5.5.2.3.2-025"]
def cause2 (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 2)
    ([.handleMmGmmPer24008, .usimInvalidForNonEps, .stillAttachedEps] ++
      when c.nonGprsCounter [.setNonGprsInvalidCounterMax])

/-- Causes #3, #6 and #8, first part: EU3, deletion of the identities, the USIM invalid for EPS
services, the equivalent PLMN list deleted and the state EMM-DEREGISTERED.NO-IMSI. -/
@[req "REQ-24301-5.5.2.3.2-026" "REQ-24301-5.5.2.3.2-028"]
def cause368Core (cause : Nat) : List CauseAction :=
  when (cause == 3 || cause == 6 || cause == 8)
    [.setEuStatus3RoamingNotAllowed, .deleteGutiTaiKsi, .usimInvalidForEps,
     .deleteEquivalentPlmns, .enterState .deregisteredNoImsi]

/-- Causes #3, #6 and #8, second part: the counters for the invalid SIM and the A/Gb or Iu
handling. -/
@[req "REQ-24301-5.5.2.3.2-029" "REQ-24301-5.5.2.3.2-030" "REQ-24301-5.5.2.3.2-031"]
def cause368Counters (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 3 || cause == 6 || cause == 8)
    (when c.gprsCounter [.setGprsInvalidCounterMax] ++
      when c.nonGprsCounter [.setNonGprsInvalidCounterMax] ++
      [.usimInvalidForNonEps] ++ when c.agbOrIu [.handleMmGmmPer24008])

/-- Causes #3, #6 and #8, single-registration mode. -/
@[req "REQ-24301-5.5.2.3.2-033" "REQ-24301-5.5.2.3.2-034"]
def cause368Single (cause : Nat) (c : UeCtx) : List CauseAction :=
  when c.singleRegistration
    (when (cause == 3 || cause == 6) [.handle5gmmPer24501] ++
      when (cause == 8) [.set5gmmDeregistered5U3, .delete5gGuti])

/-- Cause #7, first part. -/
@[req "REQ-24301-5.5.2.3.2-035" "REQ-24301-5.5.2.3.2-037" "REQ-24301-5.5.2.3.2-038"]
def cause7Core (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 7)
    ([.setEuStatus3RoamingNotAllowed, .deleteGutiTaiKsi, .usimInvalidForEps,
      .enterState .deregistered] ++ when c.gprsCounter [.setGprsInvalidCounterMax])

/-- Cause #7, second part: A/Gb or Iu, CS/PS modes, single-registration mode. -/
@[req "REQ-24301-5.5.2.3.2-039" "REQ-24301-5.5.2.3.2-040" "REQ-24301-5.5.2.3.2-041" "REQ-24301-5.5.2.3.2-042"]
def cause7Rest (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 7)
    (when c.agbOrIu [.handleMmGmmPer24008] ++
      when (c.csPsMode && c.imsiAttachedNonEps)
        [.stillImsiAttachedNonEps, .updateStatusU2, .selectGeranUtran, .proceedMmProcedure,
         .noReselectEutran] ++
      when c.singleRegistration [.handle5gmmPer24501])

/-- Cause #11, first part. -/
@[req "REQ-24301-5.5.2.3.2-043" "REQ-24301-5.5.2.3.2-044" "REQ-24301-5.5.2.3.2-045" "REQ-24301-5.5.2.3.2-046"]
def cause11Core (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 11)
    ([.setEuStatus3RoamingNotAllowed, .deleteGutiTaiKsi, .deleteEquivalentPlmns, .resetAttachCounter,
    .enterState .deregisteredPlmnSearch, .storeForbiddenPlmn] ++
    when c.t3245Configured [.startT3245] ++
    when (c.integrityChecked && c.plmnCounter) [.setPlmnCounterMax])

/-- Cause #11, second part. -/
@[req "REQ-24301-5.5.2.3.2-047" "REQ-24301-5.5.2.3.2-048" "REQ-24301-5.5.2.3.2-049" "REQ-24301-5.5.2.3.2-050"]
def cause11Rest (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 11)
    ([.plmnSelection] ++ when c.agbOrIu [.handleMmGmmPer24008] ++
    when c.singleRegistration [.handle5gmmPer24501] ++
    when (c.mintEps && c.disasterWaitPresent) [.storeDisasterReturnWait])

/-- Cause #12, first part. -/
@[req "REQ-24301-5.5.2.3.2-051" "REQ-24301-5.5.2.3.2-052" "REQ-24301-5.5.2.3.2-053"]
def cause12Core (cause : Nat) : List CauseAction :=
  when (cause == 12)
    ([.setEuStatus3RoamingNotAllowed, .deleteGutiTaiKsi, .resetAttachCounter,
    .enterState .deregisteredLimitedService, .storeCurrentTaiForbiddenRegional])

/-- Cause #12, second part. -/
@[req "REQ-24301-5.5.2.3.2-054" "REQ-24301-5.5.2.3.2-056"]
def cause12Rest (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 12)
    (when c.agbOrIu [.handleMmGmmPer24008] ++ when c.singleRegistration [.handle5gmmPer24501])

/-- Cause #13, first part. -/
@[req "REQ-24301-5.5.2.3.2-057" "REQ-24301-5.5.2.3.2-058" "REQ-24301-5.5.2.3.2-059" "REQ-24301-5.5.2.3.2-060"]
def cause13Core (cause : Nat) : List CauseAction :=
  when (cause == 13)
    ([.setEuStatus3RoamingNotAllowed, .deleteGutiTaiKsi, .deleteEquivalentPlmns, .resetAttachCounter,
    .enterState .deregisteredPlmnSearch, .storeCurrentTaiForbiddenRoaming, .plmnSelection])

/-- Cause #13, second part. -/
@[req "REQ-24301-5.5.2.3.2-061" "REQ-24301-5.5.2.3.2-063" "REQ-24301-5.5.2.3.2-064"]
def cause13Rest (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 13)
    (when c.agbOrIu [.handleMmGmmPer24008] ++ when c.singleRegistration [.handle5gmmPer24501] ++
    when (c.mintEps && c.disasterWaitPresent) [.storeDisasterReturnWait])

/-- Cause #14, first part: status, identities, counter, state. -/
@[req "REQ-24301-5.5.2.3.2-065" "REQ-24301-5.5.2.3.2-066" "REQ-24301-5.5.2.3.2-067" "REQ-24301-5.5.2.3.2-068"]
def cause14Core (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 14)
    ([.setEuStatus3RoamingNotAllowed, .deleteGutiTaiKsi, .resetAttachCounter,
    .enterState .deregisteredPlmnSearch, .forbiddenPlmnsForGprs] ++
    when c.t3245Configured [.startT3245])

/-- Cause #14, second part: PLMN counter and the PS or CS/PS mode handling. -/
@[req "REQ-24301-5.5.2.3.2-069" "REQ-24301-5.5.2.3.2-070" "REQ-24301-5.5.2.3.2-071" "REQ-24301-5.5.2.3.2-072"]
def cause14Modes (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 14)
    (when (c.integrityChecked && c.psCounter) [.setPlmnPsCounterMax] ++
    when (!c.csPsMode) [.deleteEquivalentPlmns, .plmnSelection] ++
    when (c.csPsMode && c.imsiAttachedNonEps) [.stillImsiAttachedNonEps, .updateStatusU2] ++
    when (c.csPsMode1 && c.agbOrIu && c.after14 == some .selectGeranUtran)
    [.selectGeranUtran, .proceedMmProcedure])

/-- Cause #14, third part. -/
@[req "REQ-24301-5.5.2.3.2-073" "REQ-24301-5.5.2.3.2-074" "REQ-24301-5.5.2.3.2-075" "REQ-24301-5.5.2.3.2-076"]
def cause14Rat (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 14)
    (when (c.csPsMode1 && c.agbOrIu && c.after14 == some .selectGeranUtran) [.disableEutra] ++
    when (c.csPsMode1 && c.agbOrIu && c.after14 == some .plmnSelection) [.plmnSelection] ++
    when (c.csPsMode && (!c.csPsMode1 || c.s1ModeOnly)) [.deleteEquivalentPlmns, .plmnSelection] ++
    when c.agbOrIu [.handleMmGmmPer24008])

/-- Cause #14, single-registration mode. -/
@[req "REQ-24301-5.5.2.3.2-077" "REQ-24301-5.5.2.3.2-078"]
def cause14Single (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 14)
    (when c.singleRegistration [.set5gmmDeregistered5U3, .delete5gGuti, .resetRegistrationCounter])

/-- Cause #15, first part. -/
@[req "REQ-24301-5.5.2.3.2-079" "REQ-24301-5.5.2.3.2-080" "REQ-24301-5.5.2.3.2-081" "REQ-24301-5.5.2.3.2-082"]
def cause15Core (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 15)
    ([.setEuStatus3RoamingNotAllowed, .deleteGutiTaiKsi, .resetAttachCounter,
    .enterState .deregisteredLimitedService] ++
    (if c.atucPresent then [.storeAtuc] else [.storeCurrentTaiForbiddenRoaming]))

/-- Cause #15, second part. -/
@[req "REQ-24301-5.5.2.3.2-083" "REQ-24301-5.5.2.3.2-084" "REQ-24301-5.5.2.3.2-086"]
def cause15Rest (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 15)
    ([.searchSuitableCell] ++ when c.agbOrIu [.handleMmGmmPer24008] ++
    when c.singleRegistration [.handle5gmmPer24501])

/-- Cause #25, first part: the CSG lists. -/
@[req "REQ-24301-5.5.2.3.2-087" "REQ-24301-5.5.2.3.2-088" "REQ-24301-5.5.2.3.2-089" "REQ-24301-5.5.2.3.2-090"]
def cause25Core (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 25)
    ([.setEuStatus3RoamingNotAllowed, .resetAttachCounter, .enterState .deregisteredLimitedService] ++
    when (c.csg && c.csgInAllowedList) [.removeAllowedCsg] ++
    when (c.csg && c.csgInOperatorList) [.applyOperatorCsgList])

/-- Cause #25, second part. -/
@[req "REQ-24301-5.5.2.3.2-091" "REQ-24301-5.5.2.3.2-092" "REQ-24301-5.5.2.3.2-094"]
def cause25Rest (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 25)
    ([.searchSuitableCell] ++ when c.agbOrIu [.handleMmGmmPer24008] ++
    when c.singleRegistration [.set5gmmDeregistered5U3, .resetRegistrationCounter])

/-- Cause #78 received from a cell without satellite features is an abnormal case. -/
@[req "REQ-24301-5.5.2.3.2-095"]
def cause78Abnormal (cause : Nat) (c : UeCtx) : Bool := cause == 78 && !c.satelliteCell

/-- Cause #78: status, equivalent PLMNs, identities, counter. -/
@[req "REQ-24301-5.5.2.3.2-096" "REQ-24301-5.5.2.3.2-097"]
def cause78Core (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 78 && c.satelliteCell)
    ([.setEuStatus3RoamingNotAllowed, .deleteEquivalentPlmns, .deleteGutiTaiKsi,
    .resetAttachCounter, .storeNotAllowedToOperate, .startOperateTimer,
    .enterState .deregisteredPlmnSearch, .plmnSelection])

/-- Cause #78, single-registration mode. -/
@[req "REQ-24301-5.5.2.3.2-099" "REQ-24301-5.5.2.3.2-100"]
def cause78Single (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 78 && c.satelliteCell)
    (when c.singleRegistration [.set5gmmDeregistered5U3, .delete5gGuti, .resetRegistrationCounter])

/-- Cause #36 (IAB-node operation not authorized), first part. -/
@[req "REQ-24301-5.5.2.3.2-101" "REQ-24301-5.5.2.3.2-102" "REQ-24301-5.5.2.3.2-103" "REQ-24301-5.5.2.3.2-104"]
def cause36Core (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 36)
    ([.setEuStatus3RoamingNotAllowed, .deleteGutiTaiKsi, .deleteEquivalentPlmns,
    .enterState .deregisteredPlmnSearch, .storeForbiddenPlmn] ++
    when c.t3245Configured [.startT3245] ++
    when (c.integrityChecked && c.plmnCounter) [.setPlmnCounterMax])

/-- Cause #36, second part. -/
@[req "REQ-24301-5.5.2.3.2-105" "REQ-24301-5.5.2.3.2-106"]
def cause36Rest (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (cause == 36)
    ([.plmnSelection] ++ when c.singleRegistration [.handle5gmmPer24501])

/-- A UE IMSI attached for non-EPS services also handles the MM parameters for causes #12, #13,
#15 and #25. -/
@[req "REQ-24301-5.5.2.3.2-055" "REQ-24301-5.5.2.3.2-062" "REQ-24301-5.5.2.3.2-085"
  "REQ-24301-5.5.2.3.2-093"]
def imsiAttachedAdditionalMm (cause : Nat) (c : UeCtx) : List CauseAction :=
  when (c.imsiAttachedNonEps && (cause == 12 || cause == 13 || cause == 15 || cause == 25))
    [.handleMmPer24008]

/-- UE actions per EMM cause of a "re-attach not required" detach: the sum of the parts above
(not itself a requirement statement). -/
def causeActions (c : UeCtx) : Nat → List CauseAction
  | 2 => cause2 2 c
  | 3 => cause368Core 3 ++ cause368Counters 3 c ++ cause368Single 3 c
  | 6 => cause368Core 6 ++ cause368Counters 6 c ++ cause368Single 6 c
  | 8 => cause368Core 8 ++ cause368Counters 8 c ++ cause368Single 8 c
  | 7 => cause7Core 7 c ++ cause7Rest 7 c
  | 11 => cause11Core 11 c ++ cause11Rest 11 c
  | 12 => cause12Core 12 ++ cause12Rest 12 c ++ imsiAttachedAdditionalMm 12 c
  | 13 => cause13Core 13 ++ cause13Rest 13 c ++ imsiAttachedAdditionalMm 13 c
  | 14 => cause14Core 14 c ++ cause14Modes 14 c ++ cause14Rat 14 c ++ cause14Single 14 c
  | 15 => cause15Core 15 c ++ cause15Rest 15 c ++ imsiAttachedAdditionalMm 15 c
  | 25 => cause25Core 25 c ++ cause25Rest 25 c ++ imsiAttachedAdditionalMm 25 c
  | 78 => cause78Core 78 c ++ cause78Single 78 c
  | 36 => cause36Core 36 c ++ cause36Rest 36 c
  | _ => []

/-- Cause #3, #6 and #8 put the UE in EMM-DEREGISTERED.NO-IMSI. -/
theorem cause3_no_imsi (c : UeCtx) :
    CauseAction.enterState .deregisteredNoImsi ∈ causeActions c 3 := by
  simp [causeActions, cause368Core, when]

/-- Cause #8 also sets the 5GMM parameters in single-registration mode. -/
theorem cause8_5gmm_deregistered (c : UeCtx) (h : c.singleRegistration = true) :
    CauseAction.set5gmmDeregistered5U3 ∈ causeActions c 8 := by
  simp [causeActions, cause368Single, when, h]

theorem cause11_plmn_selection (c : UeCtx) : CauseAction.plmnSelection ∈ causeActions c 11 := by
  simp [causeActions, cause11Rest, when]

theorem cause15_search_cell (c : UeCtx) : CauseAction.searchSuitableCell ∈ causeActions c 15 := by
  simp [causeActions, cause15Rest, when]

theorem cause78_timer (c : UeCtx) (h : c.satelliteCell = true) :
    CauseAction.startOperateTimer ∈ causeActions c 78 := by
  simp [causeActions, cause78Core, when, h]

/-- With the Access technology utilization control IE, #15 stores the restrictions; without it
the current TAI is stored as forbidden for roaming. -/
theorem cause15_atuc (c : UeCtx) (h : c.atucPresent = true) :
    CauseAction.storeAtuc ∈ causeActions c 15 := by
  simp [causeActions, cause15Core, when, h]

theorem cause15_no_atuc (c : UeCtx) (h : c.atucPresent = false) :
    CauseAction.storeCurrentTaiForbiddenRoaming ∈ causeActions c 15 := by
  simp [causeActions, cause15Core, when, h]

/-- Abnormal case b: the detach type is "re-attach not required" and the EMM cause is absent, is
not one of those of clause 5.5.2.3.2, or is #78 from a cell without the satellite features. -/
def otherCauseApplies (t : NetDetachType) (cause : Option Nat) (c : UeCtx) : Bool :=
  t == .reattachNotRequired &&
    match cause with
    | none => true
    | some n => ![2, 3, 6, 7, 8, 11, 12, 13, 14, 15, 25, 36, 78].contains n || cause78Abnormal n c

/-- Abnormal case b: identities deleted, update status EU2, T3402 started, CS/PS mode update
status U2. -/
@[req "REQ-24301-5.5.2.3.4-002" "REQ-24301-5.5.2.3.4-003"]
def otherCauseCore (t : NetDetachType) (cause : Option Nat) (c : UeCtx) : List CauseAction :=
  when (otherCauseApplies t cause c)
    ([.deleteGutiTaiKsi, .deleteEquivalentPlmns, .setEuStatus2NotUpdated, .startT3402] ++
      when (c.csPsMode && c.imsiAttachedNonEps) [.stillImsiAttachedNonEps, .updateStatusU2])

/-- The state entered after the abnormal case b: PLMN search or attempting to attach for a UE
without A/Gb, Iu or N1 support (may), and for other UEs one of three options. -/
@[req "REQ-24301-5.5.2.3.4-004"]
def otherCauseStates (t : NetDetachType) (cause : Option Nat) (c : UeCtx)
    (supportsMultiRat : Bool) : List EmmState :=
  if !otherCauseApplies t cause c then []
  else if supportsMultiRat
  then [.deregistered, .deregisteredPlmnSearch, .deregisteredAttemptingToAttach]
  else [.deregisteredPlmnSearch, .deregisteredAttemptingToAttach]

/-- Abnormal case b: GPRS update status GU2 and, in single-registration mode, the 5GMM
parameters. -/
@[req "REQ-24301-5.5.2.3.4-007" "REQ-24301-5.5.2.3.4-008"]
def otherCauseGprs5g (t : NetDetachType) (cause : Option Nat) (c : UeCtx) : List CauseAction :=
  when (otherCauseApplies t cause c)
    (when c.agbOrIu [.setGprsStatusGu2, .deleteGmmParameters, .enterGmmDeregistered] ++
      when c.singleRegistration [.set5gmmDeregistered5U2, .delete5gGuti])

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

/-- True when the type is "re-attach not required" with no cause or a cause other than #2. -/
def plainNotRequired (t : NetDetachType) (c : Option Nat) : Bool :=
  t == .reattachNotRequired && c != some 2

/-- ATTACH REQUEST received during the network detach. -/
@[req "REQ-24301-5.5.2.3.5-007" "REQ-24301-5.5.2.3.5-008" "REQ-24301-5.5.2.3.5-009"]
def attachCollision (t : NetDetachType) (c : Option Nat) : NetCollisionAction :=
  if plainNotRequired t c then .ignoreAttach
  else if t == .reattachRequired then .abortDetachDeleteBearersProgressAttach
  else .abortDetachProgressAttach

/-- TRACKING AREA UPDATE REQUEST received during the network detach. -/
@[req "REQ-24301-5.5.2.3.5-010" "REQ-24301-5.5.2.3.5-011"]
def tauCollision (t : NetDetachType) (c : Option Nat) : NetCollisionAction :=
  if plainNotRequired t c || t == .reattachRequired then .ignoreTau
  else .abortDetachStopT3422ProgressTau

/-- SERVICE REQUEST, EXTENDED SERVICE REQUEST for packet services or EMM TRANSPORT received
during the network detach: both progress for an IMSI detach or cause #2, otherwise only the
detach. -/
@[req "REQ-24301-5.5.2.3.5-012" "REQ-24301-5.5.2.3.5-013"]
def serviceCollisionPacket (t : NetDetachType) (c : Option Nat) : NetCollisionAction :=
  if t == .imsiDetach || (t == .reattachNotRequired && c == some 2) then .progressBoth
  else .progressDetach

/-- EXTENDED SERVICE REQUEST for CS fallback: ignored for a non-emergency call when the detach is
an IMSI detach or has cause #2, both progress for an emergency call. -/
@[req "REQ-24301-5.5.2.3.5-014" "REQ-24301-5.5.2.3.5-015"]
def serviceCollisionCsFallback (t : NetDetachType) (c : Option Nat) (emergency : Bool) :
    NetCollisionAction :=
  if t == .imsiDetach || (t == .reattachNotRequired && c == some 2)
  then (if emergency then .progressBoth else .ignoreAndProgressDetach)
  else .progressDetach

theorem serviceCollision_plain (c : Option Nat) (h : c ≠ some 2) :
    serviceCollisionPacket .reattachNotRequired c = .progressDetach := by
  simp [serviceCollisionPacket, h]

/-- The DETACH REQUEST not delivered due to handover is retransmitted after a successful intra
MME handover with the target TA in the TAI list, or after a handover failure with an existing
S1 signalling connection. -/
@[req "REQ-24301-5.5.2.3.5-016" "REQ-24301-5.5.2.3.5-017"]
def retransmitRequestAfterHandover (intraMme : Bool) (targetTaInList : Bool)
    (handoverFailed : Bool) (s1Exists : Bool) : Bool :=
  (!handoverFailed && intraMme && targetTaInList) || (handoverFailed && s1Exists)

end FiveGLean.TS24301.Detach
