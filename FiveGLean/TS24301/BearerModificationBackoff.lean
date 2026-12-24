/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.BearerAllocation

/-!
# TS 24.301 clauses 6.5.4.4 to 6.5.4.6: back-off timers and abnormal cases of a modification

The timers of a BEARER RESOURCE MODIFICATION REJECT behave as those of an allocation reject, so
most declarations delegate to `BearerAlloc`. Every `@[req]` declaration cites at most four
requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.BearerMod

open FiveGLean.Spec
open FiveGLean.TS24301.BearerAlloc (Backoff BackoffEvent SmRequest Target T3396 Timer Reattempt
  HomeConfig OtherBackoff EquivalentTimer ApnBackoff Outcome26)
open FiveGLean.TS24301.Pdn (BlockEnd)

/-! ## The Re-attempt indicator of the reject -/

/-- What the indicator says about a modification in other modes and about equivalent PLMNs. -/
@[req "REQ-24301-6.5.4.4.1-023"]
def decodeReattempt (otherRatBit equivalentBit : Bool) : Reattempt :=
  BearerAlloc.decodeReattempt otherRatBit equivalentBit

/-! ## 6.5.4.4.2 ESM cause #26 -/

/-- Cause #26 with a Back-off timer value: the Re-attempt indicator is ignored and the value
decides. -/
@[req "REQ-24301-6.5.4.4.2-001"]
def onCause26 (cause : Nat) (b : Option Backoff) (t : Target) (events : List BackoffEvent)
    (request : SmRequest) (reattempt : Option Reattempt) : Option Outcome26 :=
  if cause == 26 then BearerAlloc.onCause26 cause b t events request reattempt else none

/-- A running or deactivated T3396 blocks requests for the APN, except a PS data off change; zero
allows them. -/
@[req "REQ-24301-6.5.4.4.2-003", req "REQ-24301-6.5.4.4.2-007", req "REQ-24301-6.5.4.4.2-010"]
def apnBackoff (b : Option Backoff) (events : List BackoffEvent) (request : SmRequest) :
    ApnBackoff :=
  BearerAlloc.apnBackoff b events request

/-- The same for the timer without APN. -/
@[req "REQ-24301-6.5.4.4.2-004", req "REQ-24301-6.5.4.4.2-005",
  req "REQ-24301-6.5.4.4.2-008", req "REQ-24301-6.5.4.4.2-011"]
def noApnBackoff (t : Target) (b : Option Backoff) (events : List BackoffEvent)
    (request : SmRequest) : Option ApnBackoff :=
  BearerAlloc.noApnBackoff t b events request

/-- A PLMN change or an inter-system change neither stops T3396 nor reactivates it. -/
@[req "REQ-24301-6.5.4.4.2-006", req "REQ-24301-6.5.4.4.2-009"]
def t3396AfterChange (s : T3396) (interSystem : Bool) : T3396 :=
  BearerAlloc.afterEvent s (if interSystem then .interSystemChange else .plmnChange)

/-- A dual priority UE whose restarted timer comes from a low priority rejection follows 6.5.5. -/
@[req "REQ-24301-6.5.4.4.2-015", req "REQ-24301-6.5.4.4.2-016"]
def dualPriorityHandling (dualPriority restarted lowPriorityReject : Bool) : Option String :=
  BearerAlloc.dualPriorityHandling dualPriority restarted lowPriorityReject

/-! ## 6.5.4.4.3 Other ESM causes -/

/-- For causes other than #26 the received value starts, deactivates or does not start the back-off
timer, which blocks further requests other than a PS data off change until it ends. -/
@[req "REQ-24301-6.5.4.4.3-001", req "REQ-24301-6.5.4.4.3-002",
  req "REQ-24301-6.5.4.4.3-003", req "REQ-24301-6.5.4.4.3-004"]
def otherBackoff (cause : Nat) (b : Backoff) (events : List BackoffEvent)
    (psDataOffChange : Bool) : Option OtherBackoff :=
  if cause = 26 then none
  else
    let timer := events.foldl BearerAlloc.afterTimerEvent (BearerAlloc.backoffTimer b)
    some ⟨timer, timer = .none || psDataOffChange⟩

/-- Without the value the Re-attempt indicator is ignored. -/
@[req "REQ-24301-6.5.4.4.3-005"]
def withoutBackoffIe (cause : Nat) (c : HomeConfig) (reattempt : Option Reattempt) : Timer :=
  BearerAlloc.withoutBackoffIe cause c reattempt

/-- Causes #32 and #33: SM_RetryWaitTime in the HPLMN or an equivalent home PLMN, else 12
minutes. -/
@[req "REQ-24301-6.5.4.4.3-006", req "REQ-24301-6.5.4.4.3-007", req "REQ-24301-6.5.4.4.3-008"]
def backoffForSubscriptionCauses (cause : Nat) (inHomeOrEhplmn : Bool) (retryWaitTime : Option Nat) :
    Option Nat :=
  if [32, 33].contains cause then
    (if inHomeOrEhplmn then retryWaitTime else none).orElse (fun _ => some 12)
  else none

/-- A PLMN change or an inter-system change stops no back-off timer. -/
@[req "REQ-24301-6.5.4.4.3-009"]
def timerAfterChange (t : Timer) (interSystem : Bool) : Timer :=
  BearerAlloc.afterTimerEvent t (if interSystem then .interSystemChange else .plmnChange)

/-- For #32 and #33 without a Re-attempt indicator the UE may skip automatic retries in an
equivalent PLMN. -/
@[req "REQ-24301-6.5.4.4.3-011"]
def maySkipEquivalentRetry (cause : Nat) (reattempt : Option Reattempt) (equivalent : Bool) :
    Bool :=
  BearerAlloc.maySkipEquivalentRetry cause reattempt equivalent

/-- Whether another mode may be tried; without a used indicator the configured value applies at
home. -/
@[req "REQ-24301-6.5.4.4.3-012"]
def retryOnOtherRat (used : Option Reattempt) (c : HomeConfig) : Option Bool :=
  BearerAlloc.retryOnOtherRat used c

/-- When re-attempt in equivalent PLMNs is not allowed, each of them gets the timer. -/
@[req "REQ-24301-6.5.4.4.3-013", req "REQ-24301-6.5.4.4.3-014", req "REQ-24301-6.5.4.4.3-015"]
def equivalentTimers (b : Backoff) (r : Reattempt) (equivalentPlmns : List Nat) :
    List EquivalentTimer :=
  BearerAlloc.equivalentTimers b r equivalentPlmns

/-- After moving to S1 mode, a re-attempt in S1 mode that was not allowed stays blocked. -/
@[req "REQ-24301-6.5.4.4.3-016", req "REQ-24301-6.5.4.4.3-017"]
def blockedAfterChangeToS1 (s1NotAllowed : Bool) : BlockEnd :=
  if s1NotAllowed then .timerExpiryOrSwitchOffOrUsim else .none

/-- With several timers, all must expire, and a deactivated one blocks until switch off or USIM
removal. -/
@[req "REQ-24301-6.5.4.4.3-018", req "REQ-24301-6.5.4.4.3-019"]
def blockedWithMultipleTimers (timersStarted : Nat) (anyDeactivated : Bool) : BlockEnd :=
  FiveGLean.TS24301.Pdn.blockedWithMultipleTimers timersStarted anyDeactivated

/-! ## 6.5.4.5 Abnormal cases on the UE side -/

/-- The transaction after an expiry of T3481, and whether the request is sent again. -/
structure Retry where
  txn : Txn
  resends : Bool
  deriving DecidableEq, Repr

/-- The first four expiries resend and restart T3481; the fifth aborts, releases the PTI and ends
the transaction. -/
@[req "REQ-24301-6.5.4.5-001", req "REQ-24301-6.5.4.5-002"]
def onT3481Expiry (u : Txn) : Retry :=
  if u.expiries < 4 then ⟨{ u with t3481 := true, expiries := u.expiries + 1 }, true⟩
  else ⟨⟨.inactive, false, none, u.expiries + 1⟩, false⟩

/-- What the UE does about a bearer it asked to release. -/
inductive UeAction where
  | deactivateBearerLocally
  | sendTauWithBearerStatus
  deriving DecidableEq, Repr

/-- An aborted release of all traffic flows deactivates the bearer locally and, back in E-UTRAN
coverage, reports the bearer context status with a tracking area update. -/
@[req "REQ-24301-6.5.4.5-003", req "REQ-24301-6.5.4.5-004"]
def afterAbortedRelease (releasedAll backInCoverage : Bool) : List UeAction :=
  if releasedAll then
    .deactivateBearerLocally :: (if backInCoverage then [.sendTauWithBearerStatus] else [])
  else []

/-- The UE after a reject that makes it deactivate the bearer. -/
structure BearerDropped where
  txn : Txn
  actions : List UeAction
  deriving DecidableEq, Repr

/-- A reject with #43 deactivates the bearer locally and stops T3481. -/
@[req "REQ-24301-6.5.4.5-005"]
def onInvalidBearerIdentity (u : Txn) (cause : Nat) : Option BearerDropped :=
  if cause = 43 then some ⟨{ u with t3481 := false }, [.deactivateBearerLocally]⟩ else none

/-- A reject with #31 of a release of all traffic flows deactivates the bearer locally and stops
T3481; the UE may report the status with a tracking area update. -/
@[req "REQ-24301-6.5.4.5-007", req "REQ-24301-6.5.4.5-008"]
def onUnspecifiedReject (u : Txn) (cause : Nat) (releasedAll reportsStatus : Bool) :
    Option BearerDropped :=
  if cause = 31 && releasedAll then
    some ⟨{ u with t3481 := false },
      .deactivateBearerLocally :: (if reportsStatus then [.sendTauWithBearerStatus] else [])⟩
  else none

/-! ## 6.5.4.6 Abnormal cases on the network side -/

/-- A request for a bearer that is not activated is rejected with #43, and one for an emergency
connection with #30. -/
@[req "REQ-24301-6.5.4.6-001", req "REQ-24301-6.5.4.6-002"]
def checkRequest (pti : Nat) (bearerActive emergencyConnection : Bool) :
    Option ModificationReject :=
  if !bearerActive then some { pti, cause := 43 }
  else if emergencyConnection then some { pti, cause := 30 }
  else none

end FiveGLean.TS24301.BearerMod
