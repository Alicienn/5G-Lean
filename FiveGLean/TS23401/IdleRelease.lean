/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.CpDataTransport
import FiveGLean.TS23401.SecondaryRat

/-!
# TS 23.401 clauses 5.3.4A, 5.3.5, 5.3.5A, 5.3.5B, 5.3.6A and 5.3.7

Connection suspend and resume, S1 release, MT-EDT, pause of PDN GW charging and GUTI
reallocation.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Suspend and release (clauses 5.3.4A and 5.3.5) -/

/-- Information on recommended cells and eNodeBs for paging: sent by WUS eNodeBs, optional
for others, and stored by the MME. -/
@[req "REQ-23401-5.3.4A-001" "REQ-23401-5.3.4A-002" "REQ-23401-5.3.5-008"
  "REQ-23401-5.3.5-009"]
def recommendedCells (wus optionalSend : Bool) (cells stored : List Nat) : List Nat :=
  if wus || optionalSend then cells else stored

/-- Last known PSCell ID with the time elapsed since Dual Connectivity release. -/
@[req "REQ-23401-5.3.4A-003" "REQ-23401-5.3.5-007"]
def lastPsCell : DcState → Option (Nat × Nat)
  | .never => none
  | .active c => some (c, 0)
  | .released c t => some (c, t)

/-- How the connection that ends was initiated. -/
inductive ConnectionOrigin where
  | pagingMt | tauNoActiveFlag | tauRegulatory | exceptionReport | other
  deriving DecidableEq, Repr

/-- The Service Gap timer starts on entering ECM-IDLE when gap control applies and it is not
running, unless the connection came from MT paging, a TAU without active flag or
regulatory prioritised access. -/
@[req "REQ-23401-5.3.4A-004" "REQ-23401-5.3.4A-005" "REQ-23401-5.3.5-001"]
def startServiceGap (applied running : Bool) (origin : ConnectionOrigin) : Bool :=
  applied && !running && origin == .other

theorem no_gap_after_paging (a r : Bool) : startServiceGap a r .pagingMt = false := by
  simp [startServiceGap]

/-- The eNodeB may release the RRC connection first (CS fallback redirection); with a
Release Assistance Indicator it instead asks the MME for release. -/
@[req "REQ-23401-5.3.5-002" "REQ-23401-5.3.5-003"]
def enbReleaseAction (csfbRedirect rai : Bool) : List String :=
  if rai then ["S1UeContextReleaseRequest:user-inactivity"]
  else if csfbRedirect then ["RrcRelease", "S1UeContextReleaseRequest"]
  else ["S1UeContextReleaseRequest"]

/-- With user inactivity the MME goes on unless downlink data or signalling is expected. -/
@[req "REQ-23401-5.3.5-004"]
def mmeContinuesRelease (mtPending downlinkExpected : Bool) : Bool :=
  !mtPending && !downlinkExpected

/-- A satellite UE leaving the PLMN area may be detached first. -/
@[req "REQ-23401-5.3.5-005"]
def detachBeforeRelease (leftArea : Bool) (policy : Bool) : Bool := leftArea && policy

/-- The eNodeB releases towards the MME promptly, without waiting for the UE. -/
@[req "REQ-23401-5.3.5-006"]
def releaseStepReady (ueAcked : Bool) : Bool := true || ueAcked

/-- Release causes. -/
inductive ReleaseCause where
  | userInactivity | interRatRedirection | radioLost | s1Lost | enbFailure
  deriving DecidableEq, Repr

/-- GBR bearers are preserved on inactivity and redirection and otherwise deactivated after
the release. -/
@[req "REQ-23401-5.3.5-010" "REQ-23401-5.3.5-011"]
def preservesGbr : ReleaseCause → Bool
  | .userInactivity | .interRatRedirection => true
  | _ => false

/-! ## Resume (clause 5.3.5A) -/

/-- EPS bearer state synchronisation at resume: bearers without radio bearer are removed
unless they use Control Plane CIoT, and those of a default bearer without radio too. -/
@[req "REQ-23401-5.3.5A-001" "REQ-23401-5.3.5A-002"]
def resumeSync (l : List CpBearer) : List CpBearer := cpSync l

/-- Partial admission: rejected bearers are listed by eNodeB or MME, and a default bearer
not accepted takes its bearers with it. -/
@[req "REQ-23401-5.3.5A-003" "REQ-23401-5.3.5A-005" "REQ-23401-5.3.5A-008"]
def failedToResume (suspended : List SyncBearer) : List Nat :=
  (suspended.filter fun b => !(syncBearers suspended).contains b).map (·.ebi)

/-- A resume in another PLMN selects an MME there so that the resume fails. -/
@[req "REQ-23401-5.3.5A-004"]
def resumeMme (storedPlmn currentPlmn : Nat) (mmeOf : Nat → Nat) : Nat × Bool :=
  (mmeOf currentPlmn, storedPlmn = currentPlmn)

/-- MO exception resume over NB-IoT notifies the S-GW, which notifies the PDN GW. -/
@[req "REQ-23401-5.3.5A-006" "REQ-23401-5.3.5A-007"]
def resumeExceptionChain (nbIot moException s1uResumed : Bool) : List String :=
  if nbIot && moException && s1uResumed then ["SGW", "PGW"] else []

/-- Modify Access Bearers at resume, with the same fallback as the service request. -/
@[req "REQ-23401-5.3.5A-009" "REQ-23401-5.3.5A-010" "REQ-23401-5.3.5A-011"]
def resumeModify (sgwSupports pgwNeeded useIt unpauseOnly : Bool) (address teid : Nat) :
    Bool × SgwAnswer := cpModifyAccess sgwSupports pgwNeeded useIt unpauseOnly address teid

/-- SIPTO at the local network is disconnected when the local network or L-GW differ. -/
@[req "REQ-23401-5.3.5A-012" "REQ-23401-5.3.5A-013"]
def resumeSipto (origin accessed : Nat) : Option String := siptoDisconnect origin accessed

/-! ## MT-EDT for User Plane CIoT (clause 5.3.5B) -/

/-- Data size from S-GW to MME, in paging, and the eNodeB decision to use MT-EDT. -/
@[req "REQ-23401-5.3.5B-001" "REQ-23401-5.3.5B-002" "REQ-23401-5.3.5B-003"]
def mtEdtPaging (applicable : Bool) (size : Nat) (enbUses : Bool) : Option (Nat × Bool) :=
  (mtEdtSize applicable size).map (·, enbUses)

/-! ## Pause of PDN GW charging (clause 5.3.6A) -/

/-- State of a PDN connection for charging pause. -/
structure PauseState where
  sgwSupports : Bool
  enabled : Bool := false
  paused : Bool := false
  deriving DecidableEq, Repr

/-- The S-GW advertises support; the PDN GW enables the feature per connection if its policy
says so. -/
@[req "REQ-23401-5.3.6A-001" "REQ-23401-5.3.6A-002"]
def enablePause (sgwSupports operatorPolicy : Bool) : PauseState :=
  { sgwSupports, enabled := sgwSupports && operatorPolicy }

theorem pause_requires_support (p : Bool) : (enablePause false p).enabled = false := rfl

/-- Indications of a Modify Bearer Request. -/
inductive PauseIndication where
  | start | stop | none_
  deriving DecidableEq, Repr

/-- The PDN GW stops charging on Pause Start and resumes on a request without it. -/
@[req "REQ-23401-5.3.6A-003" "REQ-23401-5.3.6A-004" "REQ-23401-5.3.6A-011"]
def pgwOnModify (_paused : Bool) : PauseIndication → Bool
  | .start => true
  | .stop | .none_ => false

theorem any_non_start_resumes (p : Bool) (i : PauseIndication) (h : i ≠ .start) :
    pgwOnModify p i = false := by
  cases i <;> simp_all [pgwOnModify]

/-- While paused: no downlink charging, optional rate limit at the PDN GW. -/
@[req "REQ-23401-5.3.6A-005" "REQ-23401-5.3.6A-006"]
def pausedDownlink (paused : Bool) (bytes : Nat) (limit : Option Nat) : Nat × Nat :=
  if paused then ((limit.map (shape · bytes)).getD bytes, 0) else (bytes, bytes)

/-- The S-GW may discard instead of buffering, but downlink data still triggers a
notification. -/
@[req "REQ-23401-5.3.6A-007" "REQ-23401-5.3.6A-008"]
def sgwPausedData (discard : Bool) : List String :=
  "DownlinkDataNotification" :: (if discard then ["discard"] else ["buffer"])

theorem paused_always_notifies (d : Bool) : "DownlinkDataNotification" ∈ sgwPausedData d := by
  simp [sgwPausedData]

/-- A Modify (Access) Bearers Request leading to the PDN GW unpauses. -/
@[req "REQ-23401-5.3.6A-009"]
def sgwUnpause (paused towardsPgw : Bool) : Bool := paused && !towardsPgw

/-- Example S-GW policy for starting the pause: enough notifications without response. -/
@[req "REQ-23401-5.3.6A-010"]
def pausePolicy (unanswered threshold : Nat) : Bool := threshold ≤ unanswered

/-! ## GUTI reallocation (clause 5.3.7) -/

/-- Procedures that may reallocate GUTI and TAI list. -/
inductive GutiCarrier where
  | reallocationProcedure | attach | tau
  deriving DecidableEq, Repr

/-- GUTI Reallocation whenever a signalling association exists; Attach and TAU may also
reallocate. -/
@[req "REQ-23401-5.3.7-001" "REQ-23401-5.3.7-002"]
def mayReallocate (connected : Bool) : GutiCarrier → Bool
  | .reallocationProcedure => connected
  | .attach | .tau => true

/-- GUTI Reallocation may give a RACS UE a capability ID, or a deletion indication. -/
@[req "REQ-23401-5.3.7-003" "REQ-23401-5.3.7-004"]
def gutiRacsContent (ueRacs : Bool) (assign : Option Nat) (delete : Bool) :
    Option Nat × Bool :=
  if ueRacs then (assign, delete) else (none, false)

/-- The UE deletes the PLMN assigned IDs of this PLMN on the indication. -/
@[req "REQ-23401-5.3.7-005"]
def ueDeleteRadioIds (plmn : Nat) (ids : List (Nat × Nat)) : List (Nat × Nat) :=
  ids.filter (·.1 != plmn)

end FiveGLean.TS23401
