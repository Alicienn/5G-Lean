/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.Basic

/-!
# TS 23.122 clauses 4.2 to 4.4, 4.6 to 4.8, 5 and 6: states and abnormal cases

The states of the PLMN selection process (automatic and manual mode), the states
of location registration with the LR responses that lead to them, the effect of
an LR outcome on the registered PLMN (table 1 of clause 5) and what the MS may do
in each state (table 2), the handling of IMS emergency call failures, the
service indication, paging, the MM restart and the multi mode MS of clause 6.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec

/-! ## Processes and states (clauses 4.2 to 4.4) -/

/-- The states of the PLMN selection process in automatic mode. -/
inductive AutoState where
  | tryingRplmn
  | onPlmn
  | tryingPlmn
  | waitForPlmns
  | hplmnSearch
  | noSim
  deriving DecidableEq, Repr

/-- The states of the PLMN selection process in manual mode. -/
inductive ManualState where
  | tryingRegistered
  | onPlmn
  | notOnPlmn
  | tryingUserPlmn
  | noSim
  deriving DecidableEq, Repr

/-- The state of the location registration process. -/
inductive LrState where
  | null
  | updated
  | idleNoImsi
  | roamingNotAllowed
  | notUpdated
  | lrRequest
  | lrPending
  deriving DecidableEq, Repr

/-- The outcome or LR response. -/
inductive LrResponse where
  | accepted
  | imsiUnknownInHlr
  | illegalMe
  | illegalMs
  | gprsNotAllowed
  | gprsAndNonGprsNotAllowed
  | noSim
  | plmnNotAllowed
  | laNotAllowed
  | taNotAllowed
  | roamingNotAllowedLa
  | roamingNotAllowedTa
  | gprsNotAllowedInPlmn
  | noSuitableCellsLa
  | noSuitableCellsTa
  | notAuthorizedCsg
  | otherFailure
  deriving DecidableEq, Repr

/-- The state an LR response leads to. -/
@[req "REQ-23122-4.2-001" "REQ-23122-4.2-002"]
def stateAfter : LrResponse → LrState
  | .accepted => .updated
  | .imsiUnknownInHlr | .illegalMe | .illegalMs | .gprsNotAllowed
  | .gprsAndNonGprsNotAllowed | .noSim => .idleNoImsi
  | .plmnNotAllowed | .laNotAllowed | .taNotAllowed | .roamingNotAllowedLa
  | .roamingNotAllowedTa | .gprsNotAllowedInPlmn | .noSuitableCellsLa
  | .noSuitableCellsTa | .notAuthorizedCsg => .roamingNotAllowed
  | .otherFailure => .notUpdated

/-- The update statuses of the GPRS and non-GPRS services may be entered
independently; a combined acceptance enters both. -/
structure UpdateStatus where
  gprsUpdated : Bool := false
  nonGprsUpdated : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-23122-4.3.3-001"]
def acceptedStatus (gprs nonGprs : Bool) (s : UpdateStatus) : UpdateStatus :=
  { gprsUpdated := s.gprsUpdated || gprs, nonGprsUpdated := s.nonGprsUpdated || nonGprs }

/-- A PLMN is registered when at least one of both statuses is updated. -/
@[req "REQ-23122-5-001"]
def plmnRegistered (s : UpdateStatus) : Bool := s.gprsUpdated || s.nonGprsUpdated

theorem registered_after_accept (g n : Bool) (s : UpdateStatus) (h : g || n) :
    plmnRegistered (acceptedStatus g n s) = true := by
  cases g <;> cases n <;> simp_all [acceptedStatus, plmnRegistered]

/-- The MS not in SNPN access operation mode performs PLMN selection, the MS in
that mode does not. -/
@[req "REQ-23122-4.4.1-001" "REQ-23122-4.4.1-002"]
def performsPlmnSelection (snpnMode : Bool) : Bool := !snpnMode

/-- The MS registers on a PLMN when it is capable of services requiring
registration; it succeeds with a suitable cell and an accepted LR. -/
@[req "REQ-23122-4.4.2-001"]
def registersOn (capable suitableCell lrAccepted : Bool) : Bool :=
  capable && suitableCell && lrAccepted

/-! ## Effect of an LR outcome on the registered PLMN (clause 5, table 1) -/

/-- The registration status of table 1. -/
inductive RegStatus where
  | successful
  | unsuccessful
  | indeterminate
  deriving DecidableEq, Repr

def regStatus : LrResponse → RegStatus
  | .accepted => .successful
  | .laNotAllowed | .taNotAllowed | .roamingNotAllowedLa | .roamingNotAllowedTa
  | .noSuitableCellsLa | .noSuitableCellsTa | .notAuthorizedCsg => .indeterminate
  | _ => .unsuccessful

/-- Only a successful registration leaves a registered PLMN; the list of
equivalent PLMNs is invalid where table 1 says so. -/
def hasRegisteredPlmn (r : LrResponse) : Bool := r == .accepted

theorem registered_iff_successful (r : LrResponse) :
    hasRegisteredPlmn r = true ↔ regStatus r = .successful := by cases r <;> decide

/-! ## Allowed actions in each LR state (clause 5, table 2) -/

/-- What a new registration area, a new PLMN or a normal call requires. -/
structure Actions where
  lrOnCellChange : Bool := false
  lrOnAreaChange : Bool := false
  lrOnPlmnChange : Bool := false
  normalCall : Bool := false
  pagingAnswered : Bool := false
  deriving DecidableEq, Repr

/-- Table 2, for the states that allow something. Emergency calls are possible in
every state, subject to access control. -/
@[req "REQ-23122-5-002" "REQ-23122-5-003" "REQ-23122-5-004" "REQ-23122-5-005"]
def actionsIn : LrState → Actions
  | .updated => { lrOnAreaChange := true, lrOnPlmnChange := true, normalCall := true,
                  pagingAnswered := true }
  | .roamingNotAllowed => { lrOnAreaChange := true, lrOnPlmnChange := true }
  | .notUpdated => { lrOnCellChange := true, lrOnAreaChange := true, lrOnPlmnChange := true,
                     pagingAnswered := false }
  | _ => {}

/-- In the roaming not allowed state no normal call is made. -/
theorem no_call_when_roaming_forbidden : (actionsIn .roamingNotAllowed).normalCall = false := rfl

/-- Where an LR is allowed on entering a new registration area in the roaming not
allowed state: not in a forbidden area, not on a CSG cell outside the lists, and
not on a satellite cell, or a terrestrial cell, that the corresponding location
list excludes. -/
@[req "REQ-23122-5-006" "REQ-23122-5-007" "REQ-23122-5-008"]
def lrAllowedOnNewArea (areaForbidden csgCellNotListed locationExcluded : Bool) : Bool :=
  !areaForbidden && !csgCellNotListed && !locationExcluded

/-- The LR request performed when the MS is activated in the registration area in
which it was deactivated while updated (IMSI attach), and a successful
"not updated" call request. -/
@[req "REQ-23122-5-009" "REQ-23122-5-010"]
def imsiAttachDue (activated sameArea updated attachDetach : Bool) : Bool :=
  activated && sameArea && updated && attachDetach

/-! ## Abnormal cases (clause 4.4.4) -/

/-- In automatic mode, after the maximum number of unsuccessful LR requests in
"not updated" state with suitable cells, the MS may continue user reselection; a
multi mode MS without SIM may fall back to 3GPP2. -/
@[req "REQ-23122-4.4.4.1-001"]
def mayStartUserReselection (automatic notUpdated cells maxAttempts : Bool) : Bool :=
  automatic && notUpdated && cells && maxAttempts

@[req "REQ-23122-4.4.4.1-002" "REQ-23122-4.5.1-001"]
def mayFallbackTo3gpp2 (multiMode sim : Bool) : Bool := multiMode && !sim

/-- The list of PLMN/access technology combinations with emergency call
failure. -/
abbrev EmergencyFailures := List Combo

/-- A combination where the IMS emergency call cannot succeed is recorded. -/
@[req "REQ-23122-4.4.4.2-001"]
def recordFailure (l : EmergencyFailures) (c : Combo) : EmergencyFailures :=
  if l.contains c then l else c :: l

/-- While an emergency call is needed, the MS avoids the recorded combinations. -/
@[req "REQ-23122-4.4.4.2-002"]
def emergencyCandidates (l : EmergencyFailures) (cells : List Combo) : List Combo :=
  cells.filter (!l.contains ·)

/-- All entries are deleted when only recorded combinations are available while
the call is needed, or the call is no longer needed or is over. -/
@[req "REQ-23122-4.4.4.2-003" "REQ-23122-4.4.4.2-004" "REQ-23122-4.4.4.2-005"]
def cleanFailures (l : EmergencyFailures) (cells : List Combo) (callNeeded : Bool) :
    EmergencyFailures :=
  if !callNeeded || (cells.all l.contains && !cells.isEmpty) then [] else l

/-- The deletion may wait, at most 60 seconds. -/
@[req "REQ-23122-4.4.4.2-006"]
def deletionDelayOk (seconds : Nat) : Bool := seconds ≤ 60

theorem cleanFailures_candidates (l : EmergencyFailures) (cells : List Combo)
    (hne : cells ≠ []) : emergencyCandidates (cleanFailures l cells true) cells ≠ [] := by
  unfold cleanFailures emergencyCandidates
  by_cases h : cells.all l.contains
  · have : cells.isEmpty = false := by cases cells <;> simp_all
    simp only [h, this, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or, ite_true]
    cases cells with
    | nil => exact absurd rfl hne
    | cons a t => simp
  · simp only [Bool.not_true, Bool.false_or, h, Bool.false_and, Bool.false_eq_true, ite_false]
    intro hf
    apply h
    rw [List.all_eq_true]
    intro c hc
    have := List.filter_eq_nil_iff.mp hf c hc
    simpa using this

/-! ## Service indication, paging, MM restart (clauses 4.6 to 4.8) -/

/-- The service indication conditions (A/Gb mode). -/
@[req "REQ-23122-4.6-001" "REQ-23122-4.6-002" "REQ-23122-4.6-003" "REQ-23122-4.6-004"]
def serviceIndication (suitableOrConnected updated ctsAttached : Bool) : Bool × Bool :=
  (suitableOrConnected && updated, ctsAttached)

/-- The indication may stay up to 10 seconds after the conditions are lost, and
take up to 1 second to appear. -/
@[req "REQ-23122-4.6-005"]
def indicationDelayOk (setting : Bool) (seconds : Nat) : Bool :=
  if setting then seconds ≤ 1 else seconds ≤ 10

/-- The MS listens to paging when a SIM is inserted, it camps on a cell, it is not
in "Idle, No IMSI" and is not searching for networks; it listens anyway during the
regular search for a higher priority PLMN while registered. -/
@[req "REQ-23122-4.7-001" "REQ-23122-4.7-002"]
def mustListenToPaging (sim camped noImsi searching higherSearch registered : Bool) : Bool :=
  sim && camped && !noImsi && (!searching || (higherSearch && registered))

/-- The MM restart behaves as removal followed by insertion of the SIM. -/
@[req "REQ-23122-4.8-001"]
def mmRestart {σ : Type} (removeSim insertSim : σ → σ) (s : σ) : σ := insertSim (removeSim s)

/-! ## Multi mode MS (clause 6) -/

/-- The specification whose signalling procedures apply to the selected access. -/
inductive Family where
  | threeGpp
  | threeGpp2
  deriving DecidableEq, Repr

/-- A multi mode MS considers all its access technologies in the common
selection, and follows the specification of the family of the selected one. -/
@[req "REQ-23122-6.1-001" "REQ-23122-6.1-002" "REQ-23122-6.1-003" "REQ-23122-6.1-004"]
def signallingFamily : AccessTech → Family
  | .cdma1xRtt | .cdmaHrpd => .threeGpp2
  | _ => .threeGpp

/-- While registered on a 3GPP2 VPLMN the MS follows the 3GPP2 scan and also the
periodic search of clause 4.4.3.3. -/
@[req "REQ-23122-6.1-005" "REQ-23122-6.1-006"]
def periodicSearchOn3gpp2 (vplmn : Bool) (t : AccessTech) : Bool :=
  vplmn && signallingFamily t == .threeGpp2

theorem signallingFamily_3gpp2_iff (t : AccessTech) :
    signallingFamily t = .threeGpp2 ↔ t = .cdma1xRtt ∨ t = .cdmaHrpd := by
  cases t <;> simp [signallingFamily]

end FiveGLean.TS23122
