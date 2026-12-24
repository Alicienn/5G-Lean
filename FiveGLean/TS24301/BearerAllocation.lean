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

/-- The request may be used for NBIFOM. -/
def mayUseForNbifom (nbifom : Bool) : Bool := nbifom

/-- In a procedure that needs no traffic flow aggregate, the IE has length 1, TFT operation code
"000", E bit zero and no packet filter; otherwise it is left as built. -/
@[req "REQ-24301-6.5.3.2-007", req "REQ-24301-6.5.3.2-008", req "REQ-24301-6.5.3.2-009",
  req "REQ-24301-6.5.3.2-010"]
def nbifomAggregate (needed : Bool) (built : Aggregate) : Aggregate :=
  if needed then built else ⟨1, .noOp, false, 0, 0⟩

/-- The number of packet filters of that aggregate. -/
@[req "REQ-24301-6.5.3.2-011"]
def nbifomFilterCount (needed : Bool) (built : Aggregate) : Nat :=
  (nbifomAggregate needed built).filterCount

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

/-- The UE checks that the identity of a dedicated activation request is not used by any bearer
context. -/
@[req "REQ-24301-6.5.3.3-004"]
def ebiUnused (usedEbis : List Nat) (ebi : Nat) : Bool := !usedEbis.contains ebi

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

/-- Operation errors give #41 or #42, packet filter errors #44 and the other filter syntax errors
#45; identical precedence with old filters is not by itself an error. -/
@[req "REQ-24301-6.5.3.4.1-005", req "REQ-24301-6.5.3.4.1-006",
  req "REQ-24301-6.5.3.4.1-007", req "REQ-24301-6.5.3.4.1-012"]
def causeFor : TftError → Option Nat
  | .otherOperation => some 41
  | .emptyFilterList | .otherOpCoding => some 42
  | .semanticFilter | .noUplinkFilter => some 44
  | .duplicateId | .filterCoding => some 45
  | .duplicatePrecedenceDedicated | .duplicatePrecedenceDefault => none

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

/-- The UE after a REJECT, and the PTI whose traffic flow aggregate description it releases. -/
structure AfterReject where
  ue : Ue
  releasedAggregateOf : Option Nat
  deriving DecidableEq, Repr

/-- On a REJECT the UE stops T3480, releases the aggregate description of the PTI and ends the
transaction. -/
@[req "REQ-24301-6.5.3.4.1-017"]
def onReject (u : Ue) : AfterReject := ⟨{ u with state := .inactive, t3480 := false }, u.pti⟩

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

/-- The timer of the APN. -/
def timerFor (b : Backoff) : T3396 :=
  match b with
  | .running s => .started s
  | .deactivated => .deactivated
  | .zero => .stopped

/-- A connection established without APN and not for emergency also sets the timer without
APN. -/
def touchesNoApn (t : Target) : Bool := !t.apnProvided && !t.emergency

/-- A request for the APN is blocked while the timer runs or is deactivated. -/
def blocked : T3396 → Bool
  | .stopped => false
  | _ => true

/-- What may happen to a back-off timer. -/
inductive BackoffEvent where
  | expiry
  | stopped
  | switchOff
  | usimRemoved
  | bearerRequestForApn
  | deactivationCause39
  | plmnChange
  | interSystemChange
  deriving DecidableEq, Repr

/-- A running T3396 ends when it expires or is stopped. A deactivated one ends on switch off, USIM
removal, a bearer activation or modification request for the APN, or a deactivation with #39. -/
def afterEvent : T3396 → BackoffEvent → T3396
  | .started _, .expiry => .stopped
  | .started _, .stopped => .stopped
  | .deactivated, .switchOff => .stopped
  | .deactivated, .usimRemoved => .stopped
  | .deactivated, .bearerRequestForApn => .stopped
  | .deactivated, .deactivationCause39 => .stopped
  | s, _ => s

/-- The requests that T3396 concerns. -/
inductive SmRequest where
  | pdnConnectivity
  | resourceAllocation
  | resourceModification (psDataOffChange : Bool)
  deriving DecidableEq, Repr

/-- A modification that reports a PS data off change is sent despite a timer (6.5.4.1). -/
def exemptFromBackoff : SmRequest → Bool
  | .resourceModification true => true
  | _ => false

/-- T3396 of an APN and whether the UE may send the request for it. -/
structure ApnBackoff where
  timer : T3396
  mayRequest : Bool
  deriving DecidableEq, Repr

/-- The timer of the APN after the received value and the later events: a running or deactivated
timer blocks further requests for the APN, except the exempt ones, and zero allows them. -/
@[req "REQ-24301-6.5.3.4.2-002", req "REQ-24301-6.5.3.4.2-003",
  req "REQ-24301-6.5.3.4.2-007", req "REQ-24301-6.5.3.4.2-010"]
def apnBackoff (b : Option Backoff) (events : List BackoffEvent) (request : SmRequest) :
    ApnBackoff :=
  let timer := events.foldl afterEvent (b.elim .stopped timerFor)
  ⟨timer, !blocked timer || exemptFromBackoff request⟩

/-- The same for the timer without APN, for a connection established without APN and not for
emergency bearer services. -/
@[req "REQ-24301-6.5.3.4.2-004", req "REQ-24301-6.5.3.4.2-005",
  req "REQ-24301-6.5.3.4.2-008", req "REQ-24301-6.5.3.4.2-011"]
def noApnBackoff (t : Target) (b : Option Backoff) (events : List BackoffEvent)
    (request : SmRequest) : Option ApnBackoff :=
  if touchesNoApn t then some (apnBackoff b events request) else none

/-- The effect of cause #26 on the timers. -/
structure Outcome26 where
  apn : ApnBackoff
  noApn : Option ApnBackoff
  deriving DecidableEq, Repr

/-- Cause #26: the Re-attempt indicator is ignored and the Back-off timer value decides. Without
the value nothing is started and the UE may ask again. -/
@[req "REQ-24301-6.5.3.4.2-001", req "REQ-24301-6.5.3.4.2-012"]
def onCause26 (cause : Nat) (b : Option Backoff) (t : Target) (events : List BackoffEvent)
    (request : SmRequest) (_reattempt : Option Reattempt) : Option Outcome26 :=
  if cause == 26 then some ⟨apnBackoff b events request, noApnBackoff t b events request⟩
  else none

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
def backoffTimer : Backoff → Timer
  | .running s => .running s
  | .deactivated => .deactivated
  | .zero => .none

/-- A running back-off timer ends on expiry, switch off or USIM removal; a deactivated one only on
switch off or USIM removal. -/
def afterTimerEvent : Timer → BackoffEvent → Timer
  | .running _, .expiry => .none
  | .running _, .switchOff => .none
  | .running _, .usimRemoved => .none
  | .deactivated, .switchOff => .none
  | .deactivated, .usimRemoved => .none
  | t, _ => t

/-- The back-off timer of the PLMN and APN and whether another allocation request may be sent. -/
structure OtherBackoff where
  timer : Timer
  mayRequest : Bool
  deriving DecidableEq, Repr

/-- For causes other than #26 and #65 the received value starts, deactivates or does not start the
back-off timer, which blocks further allocation requests until it ends. -/
@[req "REQ-24301-6.5.3.4.3-001", req "REQ-24301-6.5.3.4.3-002",
  req "REQ-24301-6.5.3.4.3-003", req "REQ-24301-6.5.3.4.3-004"]
def otherBackoff (cause : Nat) (b : Backoff) (events : List BackoffEvent) : Option OtherBackoff :=
  if cause = 26 ∨ cause = 65 then none
  else
    let timer := events.foldl afterTimerEvent (backoffTimer b)
    some ⟨timer, timer = .none⟩

/-- Whether the UE is in its home PLMN (HPLMN or EHPLMN list). -/
structure HomeConfig where
  home : Bool
  retryWaitTime : Option Nat
  retryAtRatChange : Option Bool
  deriving DecidableEq, Repr

/-- Without the IE the Re-attempt indicator is ignored. Causes #32 and #33 use the configured
SM_RetryWaitTime at home, else 12 minutes; other causes are left to 6.3.6. -/
@[req "REQ-24301-6.5.3.4.3-005", req "REQ-24301-6.5.3.4.3-006",
  req "REQ-24301-6.5.3.4.3-007", req "REQ-24301-6.5.3.4.3-008"]
def withoutBackoffIe (cause : Nat) (c : HomeConfig) (_reattempt : Option Reattempt) : Timer :=
  if cause = 32 ∨ cause = 33 then
    .running (if c.home then c.retryWaitTime.getD 12 else 12)
  else .none

/-- A PLMN change or an inter-system change stops no back-off timer; after it a new PLMN may be
tried when nothing blocks it. -/
@[req "REQ-24301-6.5.3.4.3-010"]
def mayTryNewPlmn (timerInNewPlmn : Timer) : Bool := timerInNewPlmn = .none

/-- For #32 and #33 without a Re-attempt indicator the UE may skip automatic retries in an
equivalent PLMN. -/
@[req "REQ-24301-6.5.3.4.3-011"]
def maySkipEquivalentRetry (cause : Nat) (reattempt : Option Reattempt) (equivalent : Bool) :
    Bool := (cause = 32 ∨ cause = 33) && reattempt.isNone && equivalent

/-- Whether another mode may be tried. When no Re-attempt indicator is used, because it was not
included or is ignored, the configured SM_RetryAtRATChange decides at home. -/
@[req "REQ-24301-6.5.3.4.3-012"]
def retryOnOtherRat (used : Option Reattempt) (c : HomeConfig) : Option Bool :=
  match used with
  | some r => some r.otherRatAllowed
  | none => if c.home then c.retryAtRatChange else none

/-- Modes for which the timer of an equivalent PLMN applies. -/
inductive Modes where
  | s1Only
  | all
  deriving DecidableEq, Repr

/-- The back-off timer of an equivalent PLMN and the modes it applies to. -/
structure EquivalentTimer where
  plmn : Nat
  timer : Timer
  modes : Modes
  deriving DecidableEq, Repr

/-- When re-attempt in equivalent PLMNs is not allowed, each of them gets the timer of the
received value, for S1 mode only if another mode is allowed. -/
@[req "REQ-24301-6.5.3.4.3-013", req "REQ-24301-6.5.3.4.3-014",
  req "REQ-24301-6.5.3.4.3-015"]
def equivalentTimers (b : Backoff) (r : Reattempt) (equivalentPlmns : List Nat) :
    List EquivalentTimer :=
  if r.equivalentPlmnAllowed then []
  else equivalentPlmns.map fun p =>
    ⟨p, backoffTimer b, if r.otherRatAllowed then .s1Only else .all⟩

/-- A back-off timer of another system whose network did not allow S1 mode. -/
structure ForeignTimer where
  deactivated : Bool
  expired : Bool
  s1Allowed : Bool
  deriving DecidableEq, Repr

/-- After moving to S1 mode requests stay blocked while any timer of an A/Gb, Iu or N1 rejection
that forbids S1 mode is running, and if one is deactivated, until switch off or USIM removal. -/
@[req "REQ-24301-6.5.3.4.3-016", req "REQ-24301-6.5.3.4.3-017",
  req "REQ-24301-6.5.3.4.3-018", req "REQ-24301-6.5.3.4.3-019"]
def blockedInS1 (timers : List ForeignTimer) (switchedOffOrUsimRemoved : Bool) : Bool :=
  !switchedOffOrUsimRemoved &&
    timers.any fun f => !f.s1Allowed && (f.deactivated || !f.expired)

/-- Cause #65 records the maximum number of bearers of the PLMN as the number active, ignoring
the back-off IEs. -/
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

/-- What else follows when the bearer of a pending request is gone. -/
inductive BearerGoneAction where
  | deactivateDefaultLocally
  | proceedWithDeactivation
  deriving DecidableEq, Repr

/-- The UE after that. -/
structure BearerGone where
  ue : Ue
  action : BearerGoneAction
  deriving DecidableEq, Repr

/-- A reject with #43 deactivates the default bearer locally; a deactivation request for that
bearer aborts the procedure and is carried out. Both stop T3480. -/
@[req "REQ-24301-6.5.3.5-003", req "REQ-24301-6.5.3.5-004"]
def onBearerGone (u : Ue) (causeInvalidEbi deactivationOfDefault : Bool) : Option BearerGone :=
  let stopped := { u with state := .inactive, t3480 := false }
  if causeInvalidEbi then some ⟨stopped, .deactivateDefaultLocally⟩
  else if deactivationOfDefault then some ⟨stopped, .proceedWithDeactivation⟩
  else none

/-- The MME rejects a request linked to no default bearer with #43 and one for an emergency
connection with #31. -/
@[req "REQ-24301-6.5.3.6-001", req "REQ-24301-6.5.3.6-002"]
def checkLinked (pti : Nat) (defaultOfConnection emergency : Bool) : Option Reject :=
  if !defaultOfConnection then some ⟨pti, 43, none, none⟩
  else if emergency then some ⟨pti, 31, none, none⟩
  else none

end FiveGLean.TS24301.BearerAlloc
