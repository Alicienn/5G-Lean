/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clause 5.2: UE behaviour in the EMM states

Computable model of the choice of substate and of what the UE does in the substates of
EMM-DEREGISTERED (5.2.2) and EMM-REGISTERED (5.2.3). Timers, cell selection results and upper
layer requests are inputs. Every `@[req]` declaration cites at most four requirements, all of
which it encodes.
-/

namespace FiveGLean.TS24301.States

open FiveGLean.Spec

/-- Substates of EMM-DEREGISTERED that the clause names. -/
inductive Dereg where
  | plmnSearch
  | noCellAvailable
  | noImsi
  | normalService
  | limitedService
  | attemptingToAttach
  | ecallInactive
  deriving DecidableEq, Repr

/-! ## 5.2.2 EMM-DEREGISTERED -/

/-- The UE behaves according to the substate: the clause that gives its behaviour. -/
@[req "REQ-24301-5.2.2.1-001"]
def behaviourClause : Dereg → String
  | .normalService => "5.2.2.3.1"
  | .attemptingToAttach => "5.2.2.3.3"
  | .plmnSearch => "5.2.2.3.4"
  | .noCellAvailable => "5.2.2.3.5"
  | .limitedService => "5.2.2.3.6"
  | .noImsi => "5.2.2.3.2"
  | .ecallInactive => "5.2.2.3.8"

/-- What the UE knows when it is switched on. -/
structure SwitchOn where
  usimPresent : Bool
  usimValid : Bool
  cellFound : Bool
  forbidden : Bool
  knownLimited : Bool
  manualNoCell : Bool
  non3gpp : Bool
  ecallOnly : Bool
  deriving DecidableEq, Repr

/-- The substate at switch on: USIM, then cell, then forbidden lists and configuration. -/
@[req "REQ-24301-5.2.2.2.1-001", req "REQ-24301-5.2.2.2.1-002",
  req "REQ-24301-5.2.2.2.1-003", req "REQ-24301-5.2.2.2.1-004"]
def atSwitchOn (s : SwitchOn) : Dereg :=
  if !s.usimPresent then .noImsi
  else if s.ecallOnly then .ecallInactive
  else if s.non3gpp || !s.cellFound || s.manualNoCell then .noCellAvailable
  else if s.knownLimited then .limitedService
  else if !s.forbidden then .normalService
  else .plmnSearch

/-- The limited service, manual selection, non-3GPP and eCall cases of the choice. -/
@[req "REQ-24301-5.2.2.2.1-005", req "REQ-24301-5.2.2.2.1-006",
  req "REQ-24301-5.2.2.2.1-007", req "REQ-24301-5.2.2.2.1-008"]
def atSwitchOnSpecial (s : SwitchOn) : Dereg := atSwitchOn s

/-- The attach types the UE may start. -/
inductive AttachKind where
  | attach
  | emergency
  | rlos
  deriving DecidableEq, Repr

/-- In NORMAL-SERVICE without T3346 an attach starts now; with it on
expiry; an emergency attach is allowed anyway. -/
@[req "REQ-24301-5.2.2.3.1-001", req "REQ-24301-5.2.2.3.1-002",
  req "REQ-24301-5.2.2.3.1-003"]
def mayAttachNow (k : AttachKind) (t3346Running : Bool) : Bool :=
  !t3346Running || k == .emergency

/-- What the UE does on entering a cell with normal service. -/
structure NormalCell where
  attaches : Bool
  mayEmergency : Bool
  mayRlos : Bool
  deriving DecidableEq, Repr

/-- The UE attaches, and may attach for emergency services or RLOS. -/
@[req "REQ-24301-5.2.2.3.2-001", req "REQ-24301-5.2.2.3.2-002",
  req "REQ-24301-5.2.2.3.2-003"]
def onNormalCell : NormalCell := ⟨true, true, true⟩

/-- Timers whose expiry starts an attach in ATTEMPTING-TO-ATTACH. -/
inductive RetryTimer where
  | t3411
  | t3402
  | t3346
  deriving DecidableEq, Repr

/-- Inputs of the decisions in ATTEMPTING-TO-ATTACH. -/
structure Attempting where
  t3346Running : Bool
  t3402Running : Bool
  t3447Running : Bool
  newPlmn : Bool
  equivalentToT3346Plmn : Bool
  plmnForbidden : Bool
  taiForbidden : Bool
  trackingAreaChanged : Bool
  deriving DecidableEq, Repr

/-- Attach is started on the expiry of one of the timers; an emergency attach may ignore T3346,
and an AC11 to AC15 UE also T3402 and T3447. -/
@[req "REQ-24301-5.2.2.3.3-001", req "REQ-24301-5.2.2.3.3-002",
  req "REQ-24301-5.2.2.3.3-003"]
def attachInAttempting (expired : Option RetryTimer) (emergency ac11to15 : Bool) : Bool :=
  expired.isSome || emergency || ac11to15

/-- Cell changes: a new PLMN with T3346 running, or a new tracking area without it. -/
@[req "REQ-24301-5.2.2.3.3-004", req "REQ-24301-5.2.2.3.3-005"]
def attachOnCellChange (s : Attempting) : Bool :=
  let allowed := !s.plmnForbidden && !s.taiForbidden
  (s.newPlmn && s.t3346Running && !s.equivalentToT3346Plmn && allowed) ||
    (s.trackingAreaChanged && !s.t3346Running && allowed)

/-- Faster service recovery: a short or long timer event lets the UE attach and count the
attempt while below the maximum. -/
@[req "REQ-24301-5.2.2.3.3-006", req "REQ-24301-5.2.2.3.3-007"]
def fasterRecovery (configured timerRunning event : Bool) (count maximum : Nat) : Option Nat :=
  if configured && timerRunning && event && decide (count < maximum) then some (count + 1)
  else none

/-- What a request for a non-EPS service leads to. -/
inductive NonEps where
  | combinedAttachOrGsm
  | gsmOrUmts
  deriving DecidableEq, Repr

/-- A non-emergency call without T3346 running may trigger a combined attach or another RAT; an
emergency call selects GERAN or UTRAN. -/
@[req "REQ-24301-5.2.2.3.3-008", req "REQ-24301-5.2.2.3.3-009"]
def onNonEpsRequest (emergencyCall t3346Running : Bool) : NonEps :=
  if !emergencyCall && !t3346Running then .combinedAttachOrGsm else .gsmOrUmts

/-- Upper layer requests that start an attach: exception data, emergency PDN and RLOS PDN. -/
@[req "REQ-24301-5.2.2.3.3-010", req "REQ-24301-5.2.2.3.3-011",
  req "REQ-24301-5.2.2.3.3-012"]
def mayAttachOnRequest (k : AttachKind) (exceptionData exceptionAllowed t3346Running : Bool) :
    Bool :=
  if exceptionData then exceptionAllowed && !t3346Running
  else k == .emergency || (k == .rlos && !t3346Running)

/-- In PLMN-SEARCH the UE selects a PLMN, resets the attempt counter on a new one and attaches;
emergency and RLOS attaches are allowed. -/
@[req "REQ-24301-5.2.2.3.4-001", req "REQ-24301-5.2.2.3.4-002",
  req "REQ-24301-5.2.2.3.4-003", req "REQ-24301-5.2.2.3.4-004"]
def plmnSearch (newPlmn : Bool) (attempts : Nat) (k : AttachKind) : Nat × Option AttachKind :=
  if newPlmn then (0, some .attach)
  else (attempts, if k == .attach then none else some k)

/-- In NO-CELL-AVAILABLE the UE selects a cell; emergency and RLOS attaches remain
possible. -/
@[req "REQ-24301-5.2.2.3.5-001", req "REQ-24301-5.2.2.3.5-002",
  req "REQ-24301-5.2.2.3.5-003"]
def noCell (k : AttachKind) : Bool × Option AttachKind :=
  (true, if k == .attach then none else some k)

/-- In LIMITED-SERVICE the attach is made as soon as access is allowed, if still needed;
emergency and RLOS attaches are possible. -/
@[req "REQ-24301-5.2.2.3.6-001", req "REQ-24301-5.2.2.3.6-002",
  req "REQ-24301-5.2.2.3.6-003"]
def limitedService (k : AttachKind) (accessAllowed needed : Bool) : Option AttachKind :=
  if k == .attach then (if accessAllowed && needed then some .attach else none) else some k

/-- In the substate for S101 handover the UE selects a cell; an S101 indication for an allowed
PLMN gives NORMAL-SERVICE. -/
@[req "REQ-24301-5.2.2.3.7-001", req "REQ-24301-5.2.2.3.7-002"]
def onS101 (indicated forbidden cellFound : Bool) (other : Dereg) : Dereg :=
  if indicated && !forbidden then .normalService
  else if cellFound then other else .noCellAvailable

/-- Events that leave eCALL-INACTIVE. -/
inductive EcallEvent where
  | usimRemoved
  | coverageLost
  | deactivated
  | emergencyRequest
  | hplmnTestCall
  | paging
  deriving DecidableEq, Repr

/-- Where the UE goes from eCALL-INACTIVE (`none`: it stays, ignoring paging). -/
@[req "REQ-24301-5.2.2.3.8-001"]
def leaveEcallInactive : EcallEvent → Option (Option Dereg)
  | .usimRemoved => some (some .noImsi)
  | .coverageLost => some (some .plmnSearch)
  | .deactivated => some none
  | .emergencyRequest | .hplmnTestCall => some (some .attemptingToAttach)
  | .paging => none

/-- After the attach the eCall or IMS emergency session, or the test call, is set up. -/
@[req "REQ-24301-5.2.2.3.8-002", req "REQ-24301-5.2.2.3.8-003"]
def setsUpAfterAttach (e : EcallEvent) (attached : Bool) : Bool :=
  attached && (e == .emergencyRequest || e == .hplmnTestCall)

/-- Inputs of the choice on returning to EMM-DEREGISTERED. -/
structure Return where
  usimUsable : Bool
  cellSuitable : Bool
  forbidden : Bool
  attachDue : Bool
  reselectionNeeded : Bool
  knownLimited : Bool
  non3gpp : Bool
  ecallInactiveDue : Bool
  deriving DecidableEq, Repr

/-- A cell is selected and the substate chosen. -/
@[req "REQ-24301-5.2.2.4-001", req "REQ-24301-5.2.2.4-002",
  req "REQ-24301-5.2.2.4-004", req "REQ-24301-5.2.2.4-005"]
def onReturn (r : Return) : Dereg :=
  if !r.usimUsable then .noImsi
  else if r.reselectionNeeded then .plmnSearch
  else if r.non3gpp then .noCellAvailable
  else if r.ecallInactiveDue then .ecallInactive
  else if r.attachDue then .attemptingToAttach
  else if r.knownLimited || r.forbidden || !r.cellSuitable then .limitedService
  else .normalService

/-- The normal service, limited service, non-3GPP and eCall only cases of the choice. -/
@[req "REQ-24301-5.2.2.4-003", req "REQ-24301-5.2.2.4-006", req "REQ-24301-5.2.2.4-007",
  req "REQ-24301-5.2.2.4-008"]
def onReturnSpecial (r : Return) : Dereg := onReturn r

/-! ## 5.2.3 EMM-REGISTERED -/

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

/-- The UE behaves according to the substate: the clause that gives its behaviour. -/
@[req "REQ-24301-5.2.3.1-001"]
def registeredClause : Reg → String
  | .normalService => "5.2.3.2.1"
  | .attemptingToUpdate => "5.2.3.2.2"
  | .noCellAvailable => "5.2.3.2.3"
  | .plmnSearch => "5.2.3.2.4"
  | .limitedService => "5.2.3.2.5"
  | .updateNeeded => "5.2.3.2.6"
  | .attemptingToUpdateMm => "5.2.3.2.7"
  | .imsiDetachInitiated => "5.2.3.2.8"

/-- What the UE does in NORMAL-SERVICE. -/
structure NormalDuties where
  updatesOnChange : Bool
  periodicUpdate : Bool
  updatesOnT3411 : Bool
  answersPaging : Bool
  deriving DecidableEq, Repr

/-- Normal and periodic updating (not periodic for emergency), updating on T3411 and paging. -/
@[req "REQ-24301-5.2.3.2.1-001", req "REQ-24301-5.2.3.2.1-002",
  req "REQ-24301-5.2.3.2.1-003", req "REQ-24301-5.2.3.2.1-004"]
def normalDuties (emergencyAttached : Bool) : NormalDuties := ⟨true, !emergencyAttached, true, true⟩

/-- An eCall only UE performs the inactivity procedure when T3444 or T3445 expires, in every
registered substate that lists it. -/
@[req "REQ-24301-5.2.3.2.1-005", req "REQ-24301-5.2.3.2.3-005",
  req "REQ-24301-5.2.3.2.5-006", req "REQ-24301-5.2.3.2.7-007"]
def ecallInactivity (ecallOnly t3444or3445Expired : Bool) : Bool := ecallOnly && t3444or3445Expired

/-- No user data is sent in ATTEMPTING-TO-UPDATE, and in LIMITED-SERVICE neither data nor
signalling except for the triggers of the clause. -/
@[req "REQ-24301-5.2.3.2.2-001", req "REQ-24301-5.2.3.2.5-001"]
def sendsUserData (s : Reg) : Bool := !(s == .attemptingToUpdate || s == .limitedService)

/-- Timers whose expiry starts an update. -/
inductive UpdateTimer where
  | t3411
  | t3402
  | t3346
  | discontinuousCoverage
  deriving DecidableEq, Repr

/-- Inputs of the update decisions in ATTEMPTING-TO-UPDATE. -/
structure Updating where
  t3346Running : Bool
  t3402Running : Bool
  t3411Running : Bool
  newPlmn : Bool
  equivalentToT3346Plmn : Bool
  plmnForbidden : Bool
  taiForbidden : Bool
  trackingAreaChanged : Bool
  notUpdated : Bool
  deriving DecidableEq, Repr

/-- An update starts on the expiry of any of the four timers. -/
@[req "REQ-24301-5.2.3.2.2-002"]
def updateOnExpiry (_ : UpdateTimer) : Bool := true

/-- A new PLMN with T3346 running, a new tracking area without it, or a not updated status with
no timer running. -/
@[req "REQ-24301-5.2.3.2.2-003", req "REQ-24301-5.2.3.2.2-004",
  req "REQ-24301-5.2.3.2.2-014"]
def updateOnCondition (s : Updating) : Bool :=
  let allowed := !s.plmnForbidden && !s.taiForbidden
  (s.newPlmn && s.t3346Running && !s.equivalentToT3346Plmn && allowed) ||
    (s.trackingAreaChanged && !s.t3346Running && allowed) ||
    (s.notUpdated && !s.t3411Running && !s.t3402Running && !s.t3346Running)

/-- Faster service recovery while T3411 or T3402 runs. -/
@[req "REQ-24301-5.2.3.2.2-005", req "REQ-24301-5.2.3.2.2-006"]
def fasterRecoveryUpdate (configured timerRunning event : Bool) (count maximum : Nat) :
    Option Nat :=
  if configured && timerRunning && event && decide (count < maximum) then some (count + 1)
  else none

/-- Requests for emergency PDN connections and for a PDN connection without low priority. -/
@[req "REQ-24301-5.2.3.2.2-007", req "REQ-24301-5.2.3.2.2-008",
  req "REQ-24301-5.2.3.2.2-009"]
def onPdnRequest (emergency lowPriorityT3346 : Bool) (s : Updating) : Bool × Bool :=
  (emergency || (lowPriorityT3346 && s.t3346Running && !s.t3402Running && !s.t3411Running),
    emergency)

/-- A CM request for a non-EPS service triggers a combined update when T3346 is not running, else
another RAT; an MMTEL request may trigger an update. -/
@[req "REQ-24301-5.2.3.2.2-010", req "REQ-24301-5.2.3.2.2-011"]
def onServiceFromCm (mmtel t3346Running : Bool) : Bool × Bool :=
  if mmtel then (!t3346Running, false) else (!t3346Running, t3346Running)

/-- Triggers that update even with T3402 running. -/
@[req "REQ-24301-5.2.3.2.2-012", req "REQ-24301-5.2.3.2.2-013"]
def updatesAnyway (fromN1 pagingSTmsiOrCs : Bool) : Bool := fromN1 || pagingSTmsiOrCs

/-- Exception data and AC11 to AC15 may update despite the timers. -/
@[req "REQ-24301-5.2.3.2.2-016", req "REQ-24301-5.2.3.2.2-017"]
def mayUpdateDespiteTimers (exceptionData allowed t3346ForException ac11to15 : Bool) : Bool :=
  (exceptionData && allowed && !t3346ForException) || ac11to15

/-- Detach signalling: normal detach only in a TAI of the list, switch off always. -/
@[req "REQ-24301-5.2.3.2.2-018", req "REQ-24301-5.2.3.2.2-019"]
def mayDetach (switchOff currentTaiInList : Bool) : Bool := switchOff || currentTaiInList

/-- The eCall inactivity procedure in ATTEMPTING-TO-UPDATE and ATTEMPTING-TO-UPDATE-MM. -/
@[req "REQ-24301-5.2.3.2.2-015", req "REQ-24301-5.2.3.2.8-003"]
def ecallInactivityUpdating (ecallOnly expired : Bool) : Bool := ecallOnly && expired

/-- In PLMN-SEARCH (registered) and in NO-CELL-AVAILABLE the UE selects cells and reacts to
paging with IMSI, emergency and RLOS requests. -/
@[req "REQ-24301-5.2.3.2.3-001", req "REQ-24301-5.2.3.2.3-002",
  req "REQ-24301-5.2.3.2.3-003", req "REQ-24301-5.2.3.2.3-004"]
def noCellActions (pagingImsi emergency rlos : Bool) : List String :=
  ["cell selection"] ++ (if pagingImsi then ["respond"] else []) ++
    (if emergency then ["detach and emergency attach"] else []) ++
    (if rlos then ["detach and RLOS attach"] else [])

/-- When the UE enters the PLMN search substate. -/
@[req "REQ-24301-5.2.3.2.4-001", req "REQ-24301-5.2.3.2.4-002"]
def entersPlmnSearch (automaticSelection maxFailures rejected : Bool) : Bool :=
  (automaticSelection && maxFailures) || rejected

/-- A new PLMN resets the update counter and starts the update; emergency and RLOS attaches are
possible after a local detach. -/
@[req "REQ-24301-5.2.3.2.4-003", req "REQ-24301-5.2.3.2.4-004",
  req "REQ-24301-5.2.3.2.4-005"]
def searchOutcome (newPlmn emergency rlos : Bool) (attempts : Nat) : Nat × List String :=
  if newPlmn then (0, ["update"])
  else (attempts, (if emergency then ["emergency attach"] else []) ++
    (if rlos then ["RLOS attach"] else []))

/-- Signalling allowed in LIMITED-SERVICE: a service request or update for paging, emergency
PDN, or a voice, video or SMS request. -/
@[req "REQ-24301-5.2.3.2.5-002", req "REQ-24301-5.2.3.2.5-003"]
def limitedMaySignal (serviceOrUpdate paging emergencyPdn voiceOrSms : Bool) : Bool :=
  serviceOrUpdate && (paging || emergencyPdn || voiceOrSms)

/-- LIMITED-SERVICE selects cells and resumes once access is allowed, starting what is still
needed. -/
@[req "REQ-24301-5.2.3.2.5-004", req "REQ-24301-5.2.3.2.5-005"]
def resumeFromLimited (accessAllowed stillNeeded : Bool) : Bool × Bool :=
  (true, accessAllowed && stillNeeded)

/-- In UPDATE-NEEDED the UE performs cell selection. -/
@[req "REQ-24301-5.2.3.2.6-001"]
def selectsCell (s : Reg) : Bool := s == .updateNeeded

/-- Duties in the ATTEMPTING-TO-UPDATE-MM substate: full EPS service, combined updates on T3411,
T3402 or a new tracking area, paging for the PS domain. -/
structure MmDuties where
  cellSelection : Bool
  userData : Bool
  combinedUpdate : Bool
  answersPaging : Bool
  deriving DecidableEq, Repr

/-- The duties of the combined attach substate that keeps EPS service. -/
@[req "REQ-24301-5.2.3.2.7-001", req "REQ-24301-5.2.3.2.7-002",
  req "REQ-24301-5.2.3.2.7-004"]
def mmDuties : MmDuties := ⟨true, true, true, true⟩

/-- The combined update "with IMSI attach" starts on T3411 or T3402 expiry, or in a new tracking
area that is neither registered nor forbidden. -/
@[req "REQ-24301-5.2.3.2.7-003"]
def startsCombinedUpdate (timerExpired newArea registered forbidden : Bool) : Bool :=
  timerExpired || (newArea && !registered && !forbidden)

/-- CM requests for non-EPS services go to GERAN or UTRAN, except when T3402 runs because of
EMM cause #22, unless it is an emergency call. -/
@[req "REQ-24301-5.2.3.2.7-005", req "REQ-24301-5.2.3.2.7-006"]
def movesForCm (emergencyCall t3402ForCongestion : Bool) : Bool :=
  emergencyCall || !t3402ForCongestion

/-- In the substate after an IMSI detach the UE keeps EPS service and performs the combined
update. -/
@[req "REQ-24301-5.2.3.2.8-001", req "REQ-24301-5.2.3.2.8-002"]
def imsiDetachDuties : Bool × Bool := (true, true)

/-! ## Properties -/

/-- Without a USIM the UE never reaches normal service at switch on. -/
theorem no_usim_no_service (s : SwitchOn) (h : s.usimPresent = false) :
    atSwitchOn s = .noImsi := by
  simp [atSwitchOn, h]

end FiveGLean.TS24301.States
