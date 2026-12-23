/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.BearerModification

/-!
# TS 24.301 clause 6.5.3: UE requested bearer resource allocation

Computable model of the initiation by the UE (6.5.3.1 and 6.5.3.2), of the acceptance
(6.5.3.3), of the rejection with its TFT checks and back-off timers (6.5.3.4) and of the abnormal
cases (6.5.3.5 and 6.5.3.6). Every `@[req]` declaration cites at most four requirements, all of
which it encodes.
-/

namespace FiveGLean.TS24301.BearerAlloc

open FiveGLean.Spec
open FiveGLean.TS24301.BearerMod (TftOp)

/-! ## 6.5.3.1 and 6.5.3.2 Initiation -/

/-- A UE does not ask for more resources on an emergency PDN connection. -/
@[req "REQ-24301-6.5.3.1-001"]
def mayRequest (emergencyConnection : Bool) : Bool := !emergencyConnection

/-- Required traffic flow QoS: a QCI and optionally the additional GBR. -/
structure RequiredQos where
  qci : Nat
  gbr : Option Nat
  deriving DecidableEq, Repr

/-- Traffic flow aggregate IE. -/
structure Aggregate where
  length : Nat
  op : TftOp
  eBit : Bool
  filterCount : Nat
  uplinkFilters : Nat
  deriving DecidableEq, Repr

/-- The BEARER RESOURCE ALLOCATION REQUEST. -/
structure Request where
  linkedEbi : Nat
  aggregate : Aggregate
  qos : RequiredQos
  deriving DecidableEq, Repr

/-- Transaction state of the UE. -/
inductive PtiState where
  | inactive
  | pending
  deriving DecidableEq, Repr

/-- The UE side. -/
structure Ue where
  state : PtiState
  t3480 : Bool
  pti : Option Nat
  expiries : Nat := 0
  deriving DecidableEq, Repr

/-- The request creates a new TFT, names the default bearer and has an uplink filter. It starts
T3480 and leaves the transaction pending. -/
@[req "REQ-24301-6.5.3.2-001", req "REQ-24301-6.5.3.2-002", req "REQ-24301-6.5.3.2-003",
  req "REQ-24301-6.5.3.2-004"]
def initiate (defaultEbi pti filters uplink : Nat) (qos : RequiredQos) :
    Option (Request × Ue) :=
  if 1 ≤ uplink ∧ uplink ≤ filters then
    some (⟨defaultEbi, ⟨filters, .createNew, false, filters, uplink⟩, qos⟩,
      ⟨.pending, true, some pti, 0⟩)
  else none

/-- The required QoS carries the QCI and the additional GBR if any. -/
@[req "REQ-24301-6.5.3.2-005"]
def requiredQos (qci : Nat) (additionalGbr : Option Nat) : RequiredQos := ⟨qci, additionalGbr⟩

/-- The request may be used for NBIFOM. -/
@[req "REQ-24301-6.5.3.2-006"]
def mayUseForNbifom (nbifom : Bool) : Bool := nbifom

/-- The aggregate of a procedure that needs no traffic flow aggregate. -/
@[req "REQ-24301-6.5.3.2-007", req "REQ-24301-6.5.3.2-008", req "REQ-24301-6.5.3.2-009",
  req "REQ-24301-6.5.3.2-010"]
def emptyAggregate : Aggregate := ⟨1, .noOp, false, 0, 0⟩

/-- Its packet filter count is zero. -/
@[req "REQ-24301-6.5.3.2-011"]
def emptyFilterCount : Nat := emptyAggregate.filterCount

/-! ## 6.5.3.3 Acceptance -/

/-- Procedure the MME starts when it accepts. -/
inductive Accepted where
  | activateDedicated
  | modify
  deriving DecidableEq, Repr

/-- The MME answers an accepted request with a dedicated activation or a modification. -/
@[req "REQ-24301-6.5.3.3-001"]
def acceptedProcedure (needsNewBearer : Bool) : Accepted :=
  if needsNewBearer then .activateDedicated else .modify

/-- A matching network request stops T3480 and ends the transaction, and the PTI is kept. -/
@[req "REQ-24301-6.5.3.3-002", req "REQ-24301-6.5.3.3-003"]
def onNetworkRequest (u : Ue) (pti : Nat) : Option Ue :=
  if u.pti = some pti then some { u with state := .inactive, t3480 := false } else none

/-- A dedicated activation needs an unused identity and then follows 6.4.2; a modification
follows 6.4.3. -/
@[req "REQ-24301-6.5.3.3-004", req "REQ-24301-6.5.3.3-005", req "REQ-24301-6.5.3.3-006"]
def followingClause (p : Accepted) (ebiInUse : Bool) : Option String :=
  match p with
  | .activateDedicated => if ebiInUse then none else some "6.4.2"
  | .modify => some "6.4.3"

/-! ## 6.5.3.4.1 Rejection by the network -/

/-- A BEARER RESOURCE ALLOCATION REJECT. -/
structure Reject where
  pti : Nat
  cause : Nat
  backoff : Option Nat
  reattempt : Option Nat
  deriving DecidableEq, Repr

/-- A request that cannot be accepted is rejected with PTI and cause; LIPA and SIPTO local network
connections give #60; an unavailable TFT is rejected too. -/
@[req "REQ-24301-6.5.3.4.1-001", req "REQ-24301-6.5.3.4.1-002",
  req "REQ-24301-6.5.3.4.1-003", req "REQ-24301-6.5.3.4.1-004"]
def reject (accept lipaOrSipto tftAvailable : Bool) (pti cause : Nat) : Option Reject :=
  if lipaOrSipto then some ⟨pti, 60, none, none⟩
  else if !tftAvailable || !accept then some ⟨pti, cause, none, none⟩
  else none

/-- Errors of a TFT in the allocation request. -/
inductive TftError where
  | otherOperation
  | emptyFilterList
  | otherOpCoding
  | semanticFilter
  | noUplinkFilter
  | duplicateId
  | duplicatePrecedenceDedicated
  | duplicatePrecedenceDefault
  | filterCoding
  deriving DecidableEq, Repr

/-- What the network does about a TFT error. -/
structure Handling where
  cause : Option Nat := none
  deletesOld : Bool := false
  deactivatesDedicated : Bool := false
  releasesConnection : Bool := false
  detachReattach : Bool := false
  deriving DecidableEq, Repr

/-- Operation errors give #41 or #42 and packet filter errors #44. -/
@[req "REQ-24301-6.5.3.4.1-005", req "REQ-24301-6.5.3.4.1-006",
  req "REQ-24301-6.5.3.4.1-007", req "REQ-24301-6.5.3.4.1-012"]
def causeFor : TftError → Nat
  | .otherOperation => 41
  | .emptyFilterList | .otherOpCoding => 42
  | .semanticFilter | .noUplinkFilter => 44
  | _ => 45

/-- Old filters of dedicated bearers with the same precedence are deleted and those bearers
deactivated. -/
@[req "REQ-24301-6.5.3.4.1-008", req "REQ-24301-6.5.3.4.1-009"]
def onDuplicateDedicated (processedOk : Bool) : Handling :=
  { deletesOld := processedOk, deactivatesDedicated := processedOk }

/-- Old filters of the default bearer release the connection, detaching with "re-attach required"
for the last connection without EMM-REGISTERED without PDN connection. -/
@[req "REQ-24301-6.5.3.4.1-010", req "REQ-24301-6.5.3.4.1-011"]
def onDuplicateDefault (lastConnection emmRegisteredWithoutPdn : Bool) : Handling :=
  { releasesConnection := true, detachReattach := lastConnection && !emmRegisteredWithoutPdn }

/-- The optional back-off timer and, for causes other than #26 and #65, the Re-attempt
indicator. -/
@[req "REQ-24301-6.5.3.4.1-013", req "REQ-24301-6.5.3.4.1-014"]
def addBackoff (r : Reject) (backoff reattempt : Option Nat) : Reject :=
  { r with
    backoff := backoff
    reattempt := if backoff.isSome ∧ r.cause ≠ 26 ∧ r.cause ≠ 65 then reattempt else none }

/-- The two indications of a Re-attempt indicator. -/
structure Reattempt where
  otherRatAllowed : Bool
  equivalentPlmnAllowed : Bool
  deriving DecidableEq, Repr

/-- What the indicator says about other modes and equivalent PLMNs. -/
@[req "REQ-24301-6.5.3.4.1-015", req "REQ-24301-6.5.3.4.1-016"]
def decodeReattempt (otherRatBit equivalentBit : Bool) : Reattempt :=
  ⟨!otherRatBit, !equivalentBit⟩

/-- On a REJECT the UE stops T3480, releases the aggregate and ends the transaction. -/
@[req "REQ-24301-6.5.3.4.1-017"]
def onReject (u : Ue) : Ue := { u with state := .inactive, t3480 := false, pti := none }

/-! ## 6.5.3.4.2 Cause #26 -/

/-- Value of the Back-off timer value IE. -/
inductive Backoff where
  | running (seconds : Nat)
  | zero
  | deactivated
  deriving DecidableEq, Repr

/-- State of T3396 for an APN. -/
inductive T3396 where
  | stopped
  | started (seconds : Nat)
  | deactivated
  deriving DecidableEq, Repr

/-- Which APN the connection was established with, if any. -/
structure Target where
  apnProvided : Bool
  emergency : Bool
  deriving DecidableEq, Repr

/-- Effect of cause #26 with a Back-off timer value: the Re-attempt indicator is ignored, T3396
is restarted for the APN, and that for no APN is handled when no APN was provided. -/
structure Outcome26 where
  apnTimer : T3396
  noApnTimer : Option T3396
  reattemptUsed : Bool
  deriving DecidableEq, Repr

/-- The timer of the APN. -/
def timerFor (b : Backoff) : T3396 :=
  match b with
  | .running s => .started s
  | .deactivated => .deactivated
  | .zero => .stopped

/-- A connection established without APN and not for emergency also sets the timer without
APN. -/
def touchesNoApn (t : Target) : Bool := !t.apnProvided && !t.emergency

/-- Running timer value: stop, restart and apply also to the timer without APN. -/
@[req "REQ-24301-6.5.3.4.2-001", req "REQ-24301-6.5.3.4.2-002",
  req "REQ-24301-6.5.3.4.2-003", req "REQ-24301-6.5.3.4.2-004"]
def onCause26 (b : Backoff) (t : Target) : Outcome26 :=
  ⟨timerFor b, if touchesNoApn t then some (timerFor b) else none, false⟩

/-- The same for a connection without APN. -/
@[req "REQ-24301-6.5.3.4.2-005", req "REQ-24301-6.5.3.4.2-007",
  req "REQ-24301-6.5.3.4.2-008", req "REQ-24301-6.5.3.4.2-010"]
def noApnTimerFor (b : Backoff) : T3396 := timerFor b

/-- With zero the timer without APN is stopped and requests are allowed again. -/
@[req "REQ-24301-6.5.3.4.2-011"]
def zeroNoApn (t : Target) : Option T3396 := (onCause26 .zero t).noApnTimer

/-- A PLMN change or an inter-system change does not stop or reactivate T3396. -/
@[req "REQ-24301-6.5.3.4.2-006", req "REQ-24301-6.5.3.4.2-009"]
def afterChange (s : T3396) : T3396 := s

/-- A request for the APN is blocked while the timer runs or is deactivated. -/
def blocked : T3396 → Bool
  | .stopped => false
  | _ => true

/-- Without a Back-off timer value IE the UE may try again as in 6.3.5. -/
@[req "REQ-24301-6.5.3.4.2-012"]
def retryClauseWithoutBackoff (included : Bool) : Option String :=
  if included then none else some "6.3.5"

/-- Time left after a switch off, when T3396 had `t1` left and `t` elapsed (`none` when the UE
cannot tell). -/
@[req "REQ-24301-6.5.3.4.2-013", req "REQ-24301-6.5.3.4.2-014"]
def afterSwitchOn (t1 : Nat) : Option Nat → Option Nat
  | some t => if t < t1 then some (t1 - t) else none
  | none => some t1

/-- A UE with dual priority whose restarted timer comes from a low priority rejection, with or
without an ATTACH REQUEST, follows 6.5.5. -/
@[req "REQ-24301-6.5.3.4.2-015", req "REQ-24301-6.5.3.4.2-016"]
def dualPriorityHandling (dualPriority restarted lowPriorityReject : Bool) : Option String :=
  if dualPriority && restarted && lowPriorityReject then some "6.5.5" else none

/-! ## 6.5.3.4.3 Other causes -/

/-- State of the back-off timer of a PLMN and APN. -/
inductive Timer where
  | none
  | running (minutes : Nat)
  | deactivated
  deriving DecidableEq, Repr

/-- The back-off timer for a value of the IE. -/
@[req "REQ-24301-6.5.3.4.3-001", req "REQ-24301-6.5.3.4.3-002",
  req "REQ-24301-6.5.3.4.3-003", req "REQ-24301-6.5.3.4.3-004"]
def backoffTimer : Backoff → Timer
  | .running s => .running s
  | .deactivated => .deactivated
  | .zero => .none

/-- Whether the UE is in its home PLMN (HPLMN or EHPLMN list). -/
structure HomeConfig where
  home : Bool
  retryWaitTime : Option Nat
  retryAtRatChange : Option Bool
  deriving DecidableEq, Repr

/-- Without the IE the Re-attempt indicator is ignored, and causes #32 and #33 use the
configured SM_RetryWaitTime at home, else 12 minutes. -/
@[req "REQ-24301-6.5.3.4.3-005", req "REQ-24301-6.5.3.4.3-006",
  req "REQ-24301-6.5.3.4.3-007", req "REQ-24301-6.5.3.4.3-008"]
def withoutBackoffIe (cause : Nat) (c : HomeConfig) (_reattempt : Option Reattempt) :
    Timer × Option Reattempt :=
  let t := if cause = 32 ∨ cause = 33 then
      Timer.running (if c.home then c.retryWaitTime.getD 12 else 12)
    else .none
  (t, Option.none)

/-- A PLMN change or an inter-system change stops no back-off timer; after it a new PLMN may be
tried when nothing blocks it. -/
@[req "REQ-24301-6.5.3.4.3-009", req "REQ-24301-6.5.3.4.3-010"]
def mayTryNewPlmn (timerInNewPlmn : Timer) : Bool := timerInNewPlmn = .none

/-- For #32 and #33 without a Re-attempt indicator the UE may skip automatic retries in an
equivalent PLMN. -/
@[req "REQ-24301-6.5.3.4.3-011"]
def maySkipEquivalentRetry (cause : Nat) (reattempt : Option Reattempt) (equivalent : Bool) :
    Bool := (cause = 32 ∨ cause = 33) && reattempt.isNone && equivalent

/-- At home SM_RetryAtRATChange decides whether another mode may be tried. -/
@[req "REQ-24301-6.5.3.4.3-012"]
def retryOnOtherRat (c : HomeConfig) : Option Bool :=
  if c.home then c.retryAtRatChange else none

/-- Modes for which the timer of an equivalent PLMN applies. -/
inductive Modes where
  | s1Only
  | all
  deriving DecidableEq, Repr

/-- When the equivalent PLMNs are not allowed, their timers are started or deactivated, for S1
mode only if another mode is allowed. -/
@[req "REQ-24301-6.5.3.4.3-013", req "REQ-24301-6.5.3.4.3-014",
  req "REQ-24301-6.5.3.4.3-015"]
def equivalentTimers (b : Backoff) (r : Reattempt) : Option (Timer × Modes) :=
  if r.equivalentPlmnAllowed then none
  else some (backoffTimer b, if r.otherRatAllowed then .s1Only else .all)

/-- A back-off timer of another system whose network did not allow S1 mode. -/
structure ForeignTimer where
  deactivated : Bool
  expired : Bool
  s1Allowed : Bool
  deriving DecidableEq, Repr

/-- After moving to S1 mode requests stay blocked while any timer of an A/Gb, Iu or N1 rejection
that forbids S1 mode is running, and for good if one is deactivated. -/
@[req "REQ-24301-6.5.3.4.3-016", req "REQ-24301-6.5.3.4.3-017",
  req "REQ-24301-6.5.3.4.3-018", req "REQ-24301-6.5.3.4.3-019"]
def blockedInS1 (timers : List ForeignTimer) : Bool :=
  timers.any fun f => !f.s1Allowed && (f.deactivated || !f.expired)

/-- Cause #65 records the maximum number of bearers of the PLMN as the number active, ignoring
the back-off IEs. -/
@[req "REQ-24301-6.5.3.4.3-020", req "REQ-24301-6.5.3.4.3-021"]
def onCause65 (active : Nat) (_backoff : Option Backoff) (_reattempt : Option Reattempt) : Nat :=
  active

/-- The determinations are cleared on switch off or USIM removal, and may be cleared after
registering in a new PLMN. -/
@[req "REQ-24301-6.5.3.4.3-022", req "REQ-24301-6.5.3.4.3-023"]
def maximaAfter (maxima : List (Nat × Nat)) (switchOffOrRemoved newPlmn clears : Bool) :
    List (Nat × Nat) :=
  if switchOffOrRemoved || (newPlmn && clears) then [] else maxima

/-- At the maximum, a bearer is deactivated before asking, never the emergency default one. -/
@[req "REQ-24301-6.5.3.4A-001"]
def mayDeactivateFirst (atMaximum emergencyDefault : Bool) : Bool :=
  atMaximum && !emergencyDefault

/-! ## 6.5.3.5 and 6.5.3.6 Abnormal cases -/

/-- What the UE does on expiry of T3480. -/
inductive Expiry where
  | retransmit
  | abort
  deriving DecidableEq, Repr

/-- Four retransmissions, then abort, release the PTI and end the transaction. -/
@[req "REQ-24301-6.5.3.5-001", req "REQ-24301-6.5.3.5-002"]
def onExpiry (u : Ue) : Expiry × Ue :=
  if u.expiries < 4 then (.retransmit, { u with t3480 := true, expiries := u.expiries + 1 })
  else (.abort, ⟨.inactive, false, none, u.expiries + 1⟩)

/-- Cause #43 deactivates the default bearer locally; a deactivation of that bearer aborts the
procedure. Both stop T3480. -/
@[req "REQ-24301-6.5.3.5-003", req "REQ-24301-6.5.3.5-004"]
def onBearerGone (u : Ue) (causeInvalidEbi deactivationOfDefault : Bool) : Ue × Bool :=
  if causeInvalidEbi then ({ u with state := .inactive, t3480 := false }, true)
  else if deactivationOfDefault then ({ u with state := .inactive, t3480 := false }, false)
  else (u, false)

/-- The MME rejects a request linked to no default bearer with #43 and one for an emergency
connection with #31. -/
@[req "REQ-24301-6.5.3.6-001", req "REQ-24301-6.5.3.6-002"]
def checkLinked (defaultOfConnection emergency : Bool) : Option Nat :=
  if !defaultOfConnection then some 43 else if emergency then some 31 else none

/-! ## Properties -/

/-- A started aggregate always has an uplink packet filter. -/
theorem initiated_has_uplink (d p f u : Nat) (q : RequiredQos) (r : Request × Ue)
    (h : initiate d p f u q = some r) : 1 ≤ r.1.aggregate.uplinkFilters := by
  unfold initiate at h
  split at h
  · rename_i hc
    cases h
    exact hc.1
  · cases h

end FiveGLean.TS24301.BearerAlloc
