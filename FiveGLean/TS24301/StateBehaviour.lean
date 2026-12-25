/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clause 5.2: UE behaviour in the EMM states

Computable model of the choice of substate and of what the UE does in the substates of
EMM-DEREGISTERED (5.2.2) and EMM-REGISTERED (5.2.3). The current substate, timer events, cell
selection results and upper layer requests are inputs. A function named `may...` gives what the UE
is permitted to do; the others give what it shall do. Every `@[req]` declaration cites at most four
requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.States

open FiveGLean.Spec

/-- Substates of EMM-DEREGISTERED. -/
inductive Dereg where
  | normalService
  | limitedService
  | attemptingToAttach
  | plmnSearch
  | noImsi
  | attachNeeded
  | noCellAvailable
  | ecallInactive
  deriving DecidableEq, Repr

/-- Substates of EMM-REGISTERED. -/
inductive Reg where
  | normalService
  | attemptingToUpdate
  | limitedService
  | plmnSearch
  | updateNeeded
  | noCellAvailable
  | attemptingToUpdateMm
  | imsiDetachInitiated
  deriving DecidableEq, Repr

/-- The EMM main states. -/
inductive EmmState where
  | null
  | deregistered
  | registeredInitiated
  | registered
  | deregisteredInitiated
  | trackingAreaUpdatingInitiated
  | serviceRequestInitiated
  deriving DecidableEq, Repr

/-- The attach types the UE may start. -/
inductive AttachKind where
  | attach
  | emergency
  | rlos
  deriving DecidableEq, Repr

/-- Back-off and retry timers that may block or trigger a procedure. -/
inductive Timer where
  | t3346
  | t3402
  | t3411
  | t3447
  deriving DecidableEq, Repr

/-! ## 5.2.2.2 Substate after power on -/

/-- What the UE knows when it is switched on and after PLMN-SEARCH. -/
structure SwitchOn where
  usimPresent : Bool
  usimValid : Bool
  cellSelectable : Bool
  suitableCell : Bool
  plmnOrTaiForbidden : Bool
  knownLimited : Bool
  manualSelection : Bool
  cellOfSelectedPlmnFound : Bool
  non3gppCell : Bool
  ecallOnly : Bool
  deriving DecidableEq, Repr

/-- At switch on, a UE with an available and valid USIM is in PLMN-SEARCH. -/
@[req "REQ-24301-5.2.2.2.1-001"]
def substateAtSwitchOn (s : SwitchOn) : Option Dereg :=
  if s.usimPresent && s.usimValid then some .plmnSearch else none

/-- NO-CELL-AVAILABLE after PLMN-SEARCH: no cell can be selected, no cell of the manually selected
PLMN is found, or the selected cell is a non-3GPP cell. -/
@[req "REQ-24301-5.2.2.2.1-002" "REQ-24301-5.2.2.2.1-006" "REQ-24301-5.2.2.2.1-007"]
def noCellAfterSearch (s : SwitchOn) : Option Dereg :=
  if !s.cellSelectable || (s.manualSelection && !s.cellOfSelectedPlmnFound) || s.non3gppCell then
    some .noCellAvailable
  else none

/-- NO-IMSI without a USIM. -/
@[req "REQ-24301-5.2.2.2.1-003"]
def noImsiAfterSearch (s : SwitchOn) : Option Dereg :=
  if !s.usimPresent then some .noImsi else none

/-- NORMAL-SERVICE on a suitable cell whose PLMN and tracking area are not forbidden, and
LIMITED-SERVICE on a cell known not to give normal service. -/
@[req "REQ-24301-5.2.2.2.1-004" "REQ-24301-5.2.2.2.1-005"]
def serviceAfterSearch (s : SwitchOn) : Option Dereg :=
  if s.knownLimited then some .limitedService
  else if s.suitableCell && !s.plmnOrTaiForbidden then some .normalService
  else none

/-- A UE configured for eCall only mode is in eCALL-INACTIVE. -/
@[req "REQ-24301-5.2.2.2.1-008"]
def ecallAfterSearch (s : SwitchOn) : Option Dereg :=
  if s.ecallOnly then some .ecallInactive else none

/-! ## 5.2.2.3 Behaviour in EMM-DEREGISTERED -/

/-- T3346 as seen by the attach trigger. -/
inductive T3346State where
  | notRunning
  | running
  | justExpired
  deriving DecidableEq, Repr

/-- In NORMAL-SERVICE the UE attaches when T3346 is not running, and otherwise on its expiry. -/
@[req "REQ-24301-5.2.2.3.1-001" "REQ-24301-5.2.2.3.1-002"]
def normalServiceAttachDue (s : Dereg) (t3346 : T3346State) : Bool :=
  s == .normalService && t3346 != .running

/-- An attach for emergency bearer services is permitted in NORMAL-SERVICE whether or not T3346
runs. -/
@[req "REQ-24301-5.2.2.3.1-003"]
def mayEmergencyAttachInNormalService (s : Dereg) (_t3346 : T3346State) : Bool :=
  s == .normalService

/-- In LIMITED-SERVICE the UE attaches on entering a cell with normal service. -/
@[req "REQ-24301-5.2.2.3.2-001"]
def limitedServiceAttachDue (s : Dereg) (entersCellWithNormalService : Bool) : Bool :=
  s == .limitedService && entersCellWithNormalService

/-- In LIMITED-SERVICE, emergency and RLOS attaches are permitted. -/
@[req "REQ-24301-5.2.2.3.2-002" "REQ-24301-5.2.2.3.2-003"]
def mayAttachInLimitedService (s : Dereg) (k : AttachKind) : Bool :=
  s == .limitedService && (k == .emergency || k == .rlos)

/-- The timers whose expiry starts an attach in ATTEMPTING-TO-ATTACH. -/
inductive RetryTimer where
  | t3411
  | t3402
  | t3346
  deriving DecidableEq, Repr

/-- In ATTEMPTING-TO-ATTACH the UE attaches on the expiry of T3411, T3402 or T3346. -/
@[req "REQ-24301-5.2.2.3.3-001"]
def attachOnTimerExpiry (s : Dereg) (expired : Option RetryTimer) : Bool :=
  s == .attemptingToAttach && expired.isSome

/-- Whether a running timer may be ignored in ATTEMPTING-TO-ATTACH: T3346 for an emergency attach;
T3402, T3346 and T3447 for a UE configured to use AC11 to AC15 in the selected PLMN. -/
@[req "REQ-24301-5.2.2.3.3-002" "REQ-24301-5.2.2.3.3-003"]
def mayIgnoreTimerToAttach (s : Dereg) (t : Timer) (k : AttachKind) (ac11to15 : Bool) : Bool :=
  s == .attemptingToAttach &&
    ((t == .t3346 && k == .emergency) || (ac11to15 && (t == .t3402 || t == .t3346 || t == .t3447)))

/-- A change of cell seen while waiting. -/
structure CellChange where
  newPlmn : Bool
  t3346Running : Bool
  equivalentToT3346Plmn : Bool
  plmnForbidden : Bool
  taiForbidden : Bool
  trackingAreaChanged : Bool
  deriving DecidableEq, Repr

/-- A new PLMN that is not equivalent to the one of T3346, while it runs, or a new tracking area
while it does not; neither the PLMN nor the tracking area is forbidden. -/
def cellChangeTriggers (c : CellChange) : Bool :=
  let allowed := !c.plmnForbidden && !c.taiForbidden
  (c.newPlmn && c.t3346Running && !c.equivalentToT3346Plmn && allowed) ||
    (c.trackingAreaChanged && !c.t3346Running && allowed)

@[req "REQ-24301-5.2.2.3.3-004" "REQ-24301-5.2.2.3.3-005"]
def attachOnCellChange (s : Dereg) (c : CellChange) : Bool :=
  s == .attemptingToAttach && cellChangeTriggers c

/-- Inputs of the faster service recovery. -/
structure FasterRecovery where
  supported : Bool
  configured : Bool
  /-- The substate was entered because of abnormal case aa) or b). -/
  enteredByAbnormalAaOrB : Bool
  t3411Running : Bool
  shortTimerEvent : Bool
  shortAttempts : Nat
  maxShortAttempts : Nat
  t3402Running : Bool
  longTimerEvent : Bool
  longAttempts : Nat
  maxLongAttempts : Nat
  deriving DecidableEq, Repr

def FasterRecovery.shortEligible (f : FasterRecovery) : Bool :=
  f.supported && f.configured && f.enteredByAbnormalAaOrB && f.t3411Running &&
    f.shortTimerEvent && decide (f.shortAttempts < f.maxShortAttempts)

def FasterRecovery.longEligible (f : FasterRecovery) : Bool :=
  f.supported && f.configured && f.enteredByAbnormalAaOrB && f.t3402Running &&
    f.longTimerEvent && decide (f.longAttempts < f.maxLongAttempts)

/-- What the UE may do on a long timer event, with the new value of the attempt counter. -/
structure LongRecovery where
  mayReenableEutra : Bool
  attempts : Nat
  deriving DecidableEq, Repr

/-- While T3411 runs, a short timer event lets the UE attach and count the attempt to stop
T3411. -/
@[req "REQ-24301-5.2.2.3.3-006"]
def mayAttachOnShortEvent (s : Dereg) (f : FasterRecovery) : Option Nat :=
  if s == .attemptingToAttach && f.shortEligible then some (f.shortAttempts + 1) else none

/-- While T3402 runs, a long timer event lets the UE re-enable E-UTRA, attach and count the
attempt. -/
@[req "REQ-24301-5.2.2.3.3-007"]
def mayAttachOnLongEvent (s : Dereg) (f : FasterRecovery) : Option LongRecovery :=
  if s == .attemptingToAttach && f.longEligible then
    some { mayReenableEutra := true, attempts := f.longAttempts + 1 }
  else none

/-- Uses of a request from the CM layers for a non-EPS service. -/
inductive NonEpsUse where
  | combinedProcedure
  | selectOtherRat
  deriving DecidableEq, Repr

/-- A non-emergency call triggers a combined attach (only without T3346) or a move to GERAN or
UTRAN; an emergency call moves to GERAN or UTRAN. -/
@[req "REQ-24301-5.2.2.3.3-008" "REQ-24301-5.2.2.3.3-009"]
def usesOfNonEpsRequest (s : Dereg) (emergencyCall t3346Running : Bool) : List NonEpsUse :=
  if s != .attemptingToAttach then []
  else if emergencyCall || t3346Running then [.selectOtherRat]
  else [.combinedProcedure, .selectOtherRat]

/-- Upper layer requests that may start an attach. -/
inductive UpperRequest where
  | exceptionData (allowed : Bool)
  | emergencyPdn
  | rlosPdn
  deriving DecidableEq, Repr

/-- Exception data when allowed and T3346 is not running for "MO exception data", an emergency PDN
connection, or an RLOS PDN connection when T3346 is not running. -/
@[req "REQ-24301-5.2.2.3.3-010" "REQ-24301-5.2.2.3.3-011" "REQ-24301-5.2.2.3.3-012"]
def mayAttachOnRequest (s : Dereg) (r : UpperRequest)
    (t3346ForExceptionData t3346Running : Bool) : Bool :=
  s == .attemptingToAttach &&
    match r with
    | .exceptionData allowed => allowed && !t3346ForExceptionData
    | .emergencyPdn => true
    | .rlosPdn => !t3346Running

/-- What the UE does in PLMN-SEARCH of EMM-DEREGISTERED. -/
structure DeregPlmnSearch where
  performsPlmnSelection : Bool
  attachAttempts : Nat
  initiatesAttach : Bool
  deriving DecidableEq, Repr

/-- PLMN selection; a new PLMN resets the attach attempt counter and starts the attach. -/
@[req "REQ-24301-5.2.2.3.4-001" "REQ-24301-5.2.2.3.4-002"]
def deregPlmnSearch (s : Dereg) (newPlmn : Bool) (attempts : Nat) : Option DeregPlmnSearch :=
  if s == .plmnSearch then
    some { performsPlmnSelection := true,
           attachAttempts := if newPlmn then 0 else attempts,
           initiatesAttach := newPlmn }
  else none

/-- On a cell known not to give normal service, emergency and RLOS attaches are permitted. -/
@[req "REQ-24301-5.2.2.3.4-003" "REQ-24301-5.2.2.3.4-004"]
def mayAttachInPlmnSearch (s : Dereg) (cellKnownLimited : Bool) (k : AttachKind) : Bool :=
  s == .plmnSearch && cellKnownLimited && (k == .emergency || k == .rlos)

/-- In NO-IMSI the UE performs cell selection. -/
@[req "REQ-24301-5.2.2.3.5-001"]
def noImsiSelectsCell (s : Dereg) : Bool := s == .noImsi

/-- In NO-IMSI, emergency and RLOS attaches are permitted. -/
@[req "REQ-24301-5.2.2.3.5-002" "REQ-24301-5.2.2.3.5-003"]
def mayAttachInNoImsi (s : Dereg) (k : AttachKind) : Bool :=
  s == .noImsi && (k == .emergency || k == .rlos)

/-- In ATTACH-NEEDED the UE attaches, if still needed, as soon as access is allowed. -/
@[req "REQ-24301-5.2.2.3.6-001"]
def attachNeededDue (s : Dereg) (accessAllowed stillNeeded : Bool) : Bool :=
  s == .attachNeeded && accessAllowed && stillNeeded

/-- In ATTACH-NEEDED, emergency and RLOS attaches are permitted. -/
@[req "REQ-24301-5.2.2.3.6-002" "REQ-24301-5.2.2.3.6-003"]
def mayAttachWhenNeeded (s : Dereg) (k : AttachKind) : Bool :=
  s == .attachNeeded && (k == .emergency || k == .rlos)

/-- Lower layers asking to prepare a handover from S101 mode, for a PLMN that is not forbidden,
lead to NORMAL-SERVICE. -/
@[req "REQ-24301-5.2.2.3.7-002"]
def onS101Preparation (s : Dereg) (indicated targetPlmnForbidden : Bool) : Option Dereg :=
  if s == .noCellAvailable && indicated && !targetPlmnForbidden then some .normalService else none

/-- Events that may happen in eCALL-INACTIVE. -/
inductive EcallEvent where
  | usimRemoved
  | coverageLost
  | deactivatedByUser
  | emergencyRequest
  | testCallRequest
  | paging
  deriving DecidableEq, Repr

/-- Where the UE goes when it leaves eCALL-INACTIVE. -/
inductive EcallExit where
  | deregistered (substate : Dereg)
  | emmNull
  deriving DecidableEq, Repr

/-- The UE leaves eCALL-INACTIVE only on the listed events; paging is ignored. -/
@[req "REQ-24301-5.2.2.3.8-001"]
def leaveEcallInactive : EcallEvent → Option EcallExit
  | .usimRemoved => some (.deregistered .noImsi)
  | .coverageLost => some (.deregistered .plmnSearch)
  | .deactivatedByUser => some .emmNull
  | .emergencyRequest => some (.deregistered .attemptingToAttach)
  | .testCallRequest => some (.deregistered .attemptingToAttach)
  | .paging => none

/-- The call set up after the attach that left eCALL-INACTIVE. -/
inductive CallToSetUp where
  | ecallOrImsEmergencySession
  | nonEmergencyTestCall
  deriving DecidableEq, Repr

@[req "REQ-24301-5.2.2.3.8-002" "REQ-24301-5.2.2.3.8-003"]
def callAfterAttach (e : EcallEvent) (attachCompleted : Bool) : Option CallToSetUp :=
  if !attachCompleted then none
  else match e with
    | .emergencyRequest => some .ecallOrImsEmergencySession
    | .testCallRequest => some .nonEmergencyTestCall
    | _ => none

/-! ## 5.2.2.4 Substate when the UE returns to EMM-DEREGISTERED -/

/-- Returning to EMM-DEREGISTERED from another EMM state requires a cell selection. -/
@[req "REQ-24301-5.2.2.4-001"]
def cellSelectionOnReturn (previous next : EmmState) : Bool :=
  previous != .deregistered && next == .deregistered

/-- What the choice of substate depends on. -/
structure Return where
  cellFound : Bool
  usimPresent : Bool
  usimConsideredInvalid : Bool
  suitableCell : Bool
  plmnOrTaiForbidden : Bool
  attachToBePerformed : Bool
  plmnReselectionNeeded : Bool
  knownLimited : Bool
  non3gppCell : Bool
  ecallOnly : Bool
  t3444or3445Running : Bool
  deriving DecidableEq, Repr

/-- NO-IMSI without a usable USIM, NORMAL-SERVICE on a suitable and not forbidden cell. -/
@[req "REQ-24301-5.2.2.4-002" "REQ-24301-5.2.2.4-003"]
def returnByUsimAndCell (r : Return) : Option Dereg :=
  if !r.usimPresent || r.usimConsideredInvalid then some .noImsi
  else if r.suitableCell && !r.plmnOrTaiForbidden then some .normalService
  else none

/-- ATTEMPTING-TO-ATTACH when an attach is to be performed, PLMN-SEARCH when a PLMN reselection is
needed. -/
@[req "REQ-24301-5.2.2.4-004" "REQ-24301-5.2.2.4-005"]
def returnByProcedure (r : Return) : Option Dereg :=
  if r.plmnReselectionNeeded then some .plmnSearch
  else if r.attachToBePerformed then some .attemptingToAttach
  else none

/-- LIMITED-SERVICE on a cell known not to give normal service, NO-CELL-AVAILABLE on a non-3GPP
cell. -/
@[req "REQ-24301-5.2.2.4-006" "REQ-24301-5.2.2.4-007"]
def returnByCellKind (r : Return) : Option Dereg :=
  if r.non3gppCell then some .noCellAvailable
  else if r.knownLimited then some .limitedService
  else none

/-- eCALL-INACTIVE for an eCall only UE whose T3444 and T3445 are not running, when PLMN-SEARCH is
not required. -/
@[req "REQ-24301-5.2.2.4-008"]
def returnToEcallInactive (r : Return) : Option Dereg :=
  if r.ecallOnly && !r.t3444or3445Running && !r.plmnReselectionNeeded then some .ecallInactive
  else none

/-! ## 5.2.3.2 Behaviour in EMM-REGISTERED -/

/-- In NORMAL-SERVICE the UE performs periodic updating, except when attached for emergency bearer
services. -/
@[req "REQ-24301-5.2.3.2.1-002"]
def periodicUpdateDue (s : Reg) (periodicTimerExpired emergencyAttached : Bool) : Bool :=
  s == .normalService && periodicTimerExpired && !emergencyAttached

/-- In NORMAL-SERVICE the UE updates on the expiry of T3411. -/
@[req "REQ-24301-5.2.3.2.1-003"]
def updateOnT3411InNormalService (s : Reg) (t3411Expired : Bool) : Bool :=
  s == .normalService && t3411Expired

/-- In NORMAL-SERVICE the UE responds to paging. -/
@[req "REQ-24301-5.2.3.2.1-004"]
def respondsToPaging (s : Reg) (paged : Bool) : Bool := s == .normalService && paged

/-- The eCall inactivity procedure in the NORMAL-SERVICE, LIMITED-SERVICE, UPDATE-NEEDED and
ATTEMPTING-TO-UPDATE-MM substates. -/
@[req "REQ-24301-5.2.3.2.1-005" "REQ-24301-5.2.3.2.3-005" "REQ-24301-5.2.3.2.5-006"
  "REQ-24301-5.2.3.2.7-007"]
def ecallInactivityDue (s : Reg) (ecallOnly t3444or3445Expired : Bool) : Bool :=
  (s == .normalService || s == .limitedService || s == .updateNeeded ||
    s == .attemptingToUpdateMm) && ecallOnly && t3444or3445Expired

/-- The eCall inactivity procedure in the ATTEMPTING-TO-UPDATE and IMSI-DETACH-INITIATED
substates. -/
@[req "REQ-24301-5.2.3.2.2-015" "REQ-24301-5.2.3.2.8-003"]
def ecallInactivityDueWhileUpdating (s : Reg) (ecallOnly t3444or3445Expired : Bool) : Bool :=
  (s == .attemptingToUpdate || s == .imsiDetachInitiated) && ecallOnly && t3444or3445Expired

/-- No user data is sent in ATTEMPTING-TO-UPDATE and UPDATE-NEEDED. -/
@[req "REQ-24301-5.2.3.2.2-001" "REQ-24301-5.2.3.2.5-001"]
def userDataAllowed (s : Reg) : Bool := !(s == .attemptingToUpdate || s == .updateNeeded)

/-- Timers whose expiry starts an update in ATTEMPTING-TO-UPDATE. -/
inductive UpdateTimer where
  | t3411
  | t3402
  | t3346
  | discontinuousCoverageMaximumTimeOffset
  deriving DecidableEq, Repr

@[req "REQ-24301-5.2.3.2.2-002"]
def updateOnTimerExpiry (s : Reg) (expired : Option UpdateTimer) : Bool :=
  s == .attemptingToUpdate && expired.isSome

/-- A change of cell, or an update status EU2 with no timer running. -/
@[req "REQ-24301-5.2.3.2.2-003" "REQ-24301-5.2.3.2.2-004" "REQ-24301-5.2.3.2.2-014"]
def updateOnCondition (s : Reg) (c : CellChange) (notUpdated t3411Running t3402Running : Bool) :
    Bool :=
  s == .attemptingToUpdate &&
    (cellChangeTriggers c || (notUpdated && !t3411Running && !t3402Running && !c.t3346Running))

/-- While T3411 runs, a short timer event lets the UE update and count the attempt to stop
T3411. -/
@[req "REQ-24301-5.2.3.2.2-005"]
def mayUpdateOnShortEvent (s : Reg) (f : FasterRecovery) : Option Nat :=
  if s == .attemptingToUpdate && f.shortEligible then some (f.shortAttempts + 1) else none

/-- While T3402 runs, a long timer event lets the UE re-enable E-UTRA, update and count the
attempt. -/
@[req "REQ-24301-5.2.3.2.2-006"]
def mayUpdateOnLongEvent (s : Reg) (f : FasterRecovery) : Option LongRecovery :=
  if s == .attemptingToUpdate && f.longEligible then
    some { mayReenableEutra := true, attempts := f.longAttempts + 1 }
  else none

/-- What the UE may do when the upper layers ask for an emergency PDN connection. -/
inductive EmergencyPdnOption where
  | trackingAreaUpdate
  | detachLocallyAndAttachForEmergency
  deriving DecidableEq, Repr

/-- Both options are permitted; T3346 does not block the emergency attach. -/
@[req "REQ-24301-5.2.3.2.2-007" "REQ-24301-5.2.3.2.2-009"]
def emergencyPdnOptions (s : Reg) (requested : Bool) : List EmergencyPdnOption :=
  if s == .attemptingToUpdate && requested then
    [.trackingAreaUpdate, .detachLocallyAndAttachForEmergency]
  else []

/-- A PDN connection without the low priority indication is requested while T3346 runs because of
a request with that indicator, and T3402 and T3411 are not running. -/
@[req "REQ-24301-5.2.3.2.2-008"]
def updateForNormalPriorityPdn (s : Reg) (requestedWithoutLowPriority t3346Running
    t3346FromLowPriorityRequest t3402Running t3411Running : Bool) : Bool :=
  s == .attemptingToUpdate && requestedWithoutLowPriority && t3346Running &&
    t3346FromLowPriorityRequest && !t3402Running && !t3411Running

/-- A CM request for a non-EPS service triggers a combined update (only without T3346) or a move
to another RAT. -/
@[req "REQ-24301-5.2.3.2.2-010"]
def usesOfNonEpsRequestUpdating (s : Reg) (t3346Running : Bool) : List NonEpsUse :=
  if s != .attemptingToUpdate then []
  else if t3346Running then [.selectOtherRat]
  else [.combinedProcedure, .selectOtherRat]

/-- An MMTEL voice or video call request may start an update when T3346 is not running. -/
@[req "REQ-24301-5.2.3.2.2-011"]
def mayUpdateForMmtel (s : Reg) (mmtelRequest t3346Running : Bool) : Bool :=
  s == .attemptingToUpdate && mmtelRequest && !t3346Running

/-- An inter-system change from N1 mode starts an update even if T3402 runs. -/
@[req "REQ-24301-5.2.3.2.2-012"]
def updateOnChangeFromN1 (s : Reg) (changedFromN1 _t3402Running : Bool) : Bool :=
  s == .attemptingToUpdate && changedFromN1

/-- Identity used in a paging message. -/
inductive PagingIdentity where
  | sTmsi
  | imsi
  deriving DecidableEq, Repr

/-- A paging message: the identity and whether the domain indicator is "CS". -/
structure Paging where
  identity : PagingIdentity
  csDomain : Bool
  deriving DecidableEq, Repr

/-- Paging with S-TMSI, or with IMSI and the CS domain indicator, starts an update. -/
@[req "REQ-24301-5.2.3.2.2-013"]
def updateOnPaging (s : Reg) (p : Paging) : Bool :=
  s == .attemptingToUpdate && (p.identity == .sTmsi || (p.identity == .imsi && p.csDomain))

/-- Exception data may start an update when allowed and T3346 is not running for "MO exception
data", even if T3402 or T3411 runs. -/
@[req "REQ-24301-5.2.3.2.2-016"]
def mayUpdateForExceptionData (s : Reg) (requested allowed t3346ForExceptionData : Bool) : Bool :=
  s == .attemptingToUpdate && requested && allowed && !t3346ForExceptionData

/-- A UE configured to use AC11 to AC15 may update although T3402, T3346 or T3447 runs. -/
@[req "REQ-24301-5.2.3.2.2-017"]
def mayIgnoreTimerToUpdate (s : Reg) (t : Timer) (ac11to15 : Bool) : Bool :=
  s == .attemptingToUpdate && ac11to15 && (t == .t3402 || t == .t3346 || t == .t3447)

/-- The indication of a detach. -/
inductive DetachIndication where
  | normalDetach
  | switchOff
  deriving DecidableEq, Repr

/-- A normal detach only in a tracking area of the TAI list; a switch off detach always. -/
@[req "REQ-24301-5.2.3.2.2-018" "REQ-24301-5.2.3.2.2-019"]
def mayStartDetach (s : Reg) (d : DetachIndication) (currentTaiInList : Bool) : Bool :=
  s == .attemptingToUpdate && (d == .switchOff || currentTaiInList)

/-- Cell selection and reselection in LIMITED-SERVICE, UPDATE-NEEDED, NO-CELL-AVAILABLE and
ATTEMPTING-TO-UPDATE-MM. -/
@[req "REQ-24301-5.2.3.2.3-001" "REQ-24301-5.2.3.2.5-004" "REQ-24301-5.2.3.2.6-001"
  "REQ-24301-5.2.3.2.7-001"]
def performsCellSelection (s : Reg) : Bool :=
  s == .limitedService || s == .updateNeeded || s == .noCellAvailable || s == .attemptingToUpdateMm

/-- In LIMITED-SERVICE the UE may respond to paging with IMSI. -/
@[req "REQ-24301-5.2.3.2.3-002"]
def mayRespondToImsiPaging (s : Reg) (pagedWithImsi : Bool) : Bool :=
  s == .limitedService && pagedWithImsi

/-- An attach made after a local detach. -/
inductive AttachAfterLocalDetach where
  | emergency
  | rlos
  deriving DecidableEq, Repr

/-- The attaches the UE may initiate after a local detach in LIMITED-SERVICE. -/
@[req "REQ-24301-5.2.3.2.3-003" "REQ-24301-5.2.3.2.3-004"]
def mayDetachAndAttach (s : Reg) : List AttachAfterLocalDetach :=
  if s == .limitedService then [.emergency, .rlos] else []

/-- The procedures whose rejection by the network may lead to PLMN-SEARCH. -/
inductive RejectedProcedure where
  | trackingAreaUpdate
  | serviceRequest
  deriving DecidableEq, Repr

/-- PLMN-SEARCH may be entered, in automatic selection mode, after the maximum number of failed
updates, and after a tracking area update reject or a service reject. -/
@[req "REQ-24301-5.2.3.2.4-001" "REQ-24301-5.2.3.2.4-002"]
def mayEnterPlmnSearch (automaticSelection maxUpdateFailures : Bool)
    (rejected : Option RejectedProcedure) : Bool :=
  (automaticSelection && maxUpdateFailures) || rejected.isSome

/-- What the UE does in PLMN-SEARCH of EMM-REGISTERED. -/
structure RegPlmnSearch where
  updateAttempts : Nat
  initiatesUpdate : Bool
  deriving DecidableEq, Repr

/-- A new PLMN resets the tracking area updating attempt counter and starts the update. -/
@[req "REQ-24301-5.2.3.2.4-003"]
def regPlmnSearch (s : Reg) (newPlmn : Bool) (attempts : Nat) : Option RegPlmnSearch :=
  if s == .plmnSearch then
    some { updateAttempts := if newPlmn then 0 else attempts, initiatesUpdate := newPlmn }
  else none

/-- On a cell known not to give normal service, attaches after a local detach are permitted. -/
@[req "REQ-24301-5.2.3.2.4-004" "REQ-24301-5.2.3.2.4-005"]
def mayDetachAndAttachInSearch (s : Reg) (cellKnownLimited : Bool) : List AttachAfterLocalDetach :=
  if s == .plmnSearch && cellKnownLimited then [.emergency, .rlos] else []

/-- EMM signalling a UE in UPDATE-NEEDED might send. -/
inductive Signalling where
  | serviceRequest
  | trackingAreaUpdate
  | combinedTrackingAreaUpdate
  | other
  deriving DecidableEq, Repr

/-- What triggers that signalling. -/
inductive SignallingTrigger where
  | paging
  | emergencyPdnRequest
  | mmtelOrSmsRequest
  | other
  deriving DecidableEq, Repr

/-- In UPDATE-NEEDED only a service request or an update triggered by paging, an emergency PDN
connection or an MMTEL or SMS request is sent. -/
@[req "REQ-24301-5.2.3.2.5-002" "REQ-24301-5.2.3.2.5-003"]
def signallingAllowedIn (s : Reg) (m : Signalling) (t : SignallingTrigger) : Bool :=
  s != .updateNeeded || (m != .other && t != .other)

/-- A procedure that was still waiting when access was barred. -/
inductive PendingProcedure where
  | trackingAreaUpdate
  | combinedTrackingAreaUpdate
  | detach
  deriving DecidableEq, Repr

/-- What the UE does when access becomes allowed in UPDATE-NEEDED. -/
structure Resumption where
  entersNewSubstate : Bool
  starts : Option PendingProcedure
  deriving DecidableEq, Repr

/-- As soon as access is allowed the UE enters the appropriate substate and starts what is still
needed. -/
@[req "REQ-24301-5.2.3.2.5-005"]
def resumeFromUpdateNeeded (s : Reg) (accessAllowed : Bool) (stillNeeded : Option PendingProcedure) :
    Option Resumption :=
  if s == .updateNeeded && accessAllowed then
    some { entersNewSubstate := true, starts := stillNeeded }
  else none

/-- ATTEMPTING-TO-UPDATE-MM and IMSI-DETACH-INITIATED keep user data and signalling. -/
@[req "REQ-24301-5.2.3.2.7-002" "REQ-24301-5.2.3.2.8-001"]
def exchangesDataAndSignalling (s : Reg) : Bool :=
  s == .attemptingToUpdateMm || s == .imsiDetachInitiated

/-- The update type indicated by the combined tracking area update of ATTEMPTING-TO-UPDATE-MM. -/
inductive CombinedUpdateType where
  | combinedTaLaUpdatingWithImsiAttach
  deriving DecidableEq, Repr

/-- "Combined TA/LA updating with IMSI attach" on the expiry of T3411 or T3402, or in a tracking
area neither registered nor forbidden. -/
@[req "REQ-24301-5.2.3.2.7-003"]
def startsCombinedUpdate (s : Reg)
    (t3411Expired t3402Expired entersArea inRegisteredList inForbiddenList : Bool) :
    Option CombinedUpdateType :=
  if s == .attemptingToUpdateMm &&
      (t3411Expired || t3402Expired || (entersArea && !inRegisteredList && !inForbiddenList)) then
    some .combinedTaLaUpdatingWithImsiAttach
  else none

/-- Paging with IMSI or S-TMSI for the PS domain is answered in ATTEMPTING-TO-UPDATE-MM. -/
@[req "REQ-24301-5.2.3.2.7-004"]
def respondsToPsPaging (s : Reg) (p : Paging) : Bool :=
  s == .attemptingToUpdateMm && !p.csDomain

/-- A CM request for a non-EPS service moves the UE to GERAN or UTRAN, except while T3402 runs
because of EMM cause #22 and the call is not an emergency call. -/
@[req "REQ-24301-5.2.3.2.7-005" "REQ-24301-5.2.3.2.7-006"]
def movesForCmRequest (s : Reg) (emergencyCall t3402ForCongestion : Bool) : Bool :=
  s == .attemptingToUpdateMm && (emergencyCall || !t3402ForCongestion)

/-! ## Properties -/

/-- Without a USIM the UE is not in PLMN-SEARCH at switch on. -/
theorem no_usim_no_search (s : SwitchOn) (h : s.usimPresent = false) :
    substateAtSwitchOn s = none := by
  simp [substateAtSwitchOn, h]

end FiveGLean.TS24301.States
