/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clause 4.12: minimization of service interruption in EPS (MINT-EPS)

Computable model of disaster roaming: the attach or update, the wait range and return wait range
timers and the MME's handling of the disaster area. Every `@[req]` declaration cites at most four
requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Disaster

open FiveGLean.Spec

/-- A UE supporting MINT-EPS says so at attach and tracking area update. -/
def indication (supports : Bool) : Bool := supports

/-- The procedure and type used on a PLMN selected for disaster roaming. -/
inductive Registration where
  | attach (disaster : Bool)
  | tau (disaster : Bool)
  deriving DecidableEq, Repr

/-- Attach with "disaster roaming attach", or an update with "disaster roaming update" coming from
5GS. -/
@[req "REQ-24301-4.12-003"]
def registrationFor (from5gs : Bool) : Registration :=
  if from5gs then .tau true else .attach true

/-- For a UE attached for disaster roaming the MME includes only TAIs of the disaster area, in the
accept messages and when it assigns a tracking area. -/
@[req "REQ-24301-4.12-004", req "REQ-24301-4.12-027"]
def taiListFor (attachedForDisaster : Bool) (tais : List Nat) (covers : Nat → Bool) : List Nat :=
  if attachedForDisaster then tais.filter covers else tais

/-- What the UE does on the selected PLMN. -/
inductive Start where
  | attachNow
  | waitFor (seconds : Nat)
  deriving DecidableEq, Repr

/-- Without a stored wait range attach, with one start a timer of a random value in it. -/
@[req "REQ-24301-4.12-005", req "REQ-24301-4.12-006"]
def onSelected (waitRange : Option (Nat × Nat)) (random : Nat) : Start :=
  match waitRange with
  | none => .attachNow
  | some (lo, hi) => .waitFor (lo + random % (hi - lo + 1))

/-- The attach the UE initiates on the PLMN selected for disaster roaming. -/
inductive AttachType where
  | disasterRoaming
  | epsEmergency
  deriving DecidableEq, Repr

/-- What a wish to attach leads to, and whether the wait range timer still runs. -/
structure Attempt where
  attach : Option AttachType
  timerRunning : Bool
  deriving DecidableEq, Repr

/-- While the timer runs, only an "EPS emergency attach" for a needed emergency PDN connection,
keeping the timer running. -/
@[req "REQ-24301-4.12-007"]
def attachAttempt (timerRunning emergencyNeeded : Bool) : Attempt :=
  if timerRunning then
    ⟨if emergencyNeeded then some .epsEmergency else none, true⟩
  else ⟨some .disasterRoaming, false⟩

/-- At expiry: attach if still camped, after the release of an emergency PDN connection. -/
inductive AtExpiry where
  | attachNow
  | attachAfterEmergencyRelease
  | nothing
  deriving DecidableEq, Repr

/-- Expiry of the wait range timer. -/
@[req "REQ-24301-4.12-008", req "REQ-24301-4.12-009"]
def onWaitExpiry (camped emergency : Bool) : AtExpiry :=
  if !camped then .nothing
  else if emergency then .attachAfterEmergencyRelease else .attachNow

/-- After the wait range timer expired, its value starts no timer again until the disaster
condition has ended. -/
@[req "REQ-24301-4.12-014"]
def mayStartWaitAgain (expired disasterEnded : Bool) : Bool := !expired || disasterEnded

/-- After switch on, `t1` remaining and `t` elapsed if known. -/
@[req "REQ-24301-4.12-012", req "REQ-24301-4.12-013"]
def resume (t1 : Nat) : Option Nat → Option Nat
  | some t => if t < t1 then some (t1 - t) else none
  | none => some t1

/-- The wait range timer resumes when the same USIM selects the PLMN again. -/
@[req "REQ-24301-4.12-010"]
def resumeWait (sameUsim selectsSame : Bool) (t1 : Nat) (t : Option Nat) : Option Nat :=
  if sameUsim && selectsSame then resume t1 t else none

/-- The return wait range timer resumes likewise. -/
@[req "REQ-24301-4.12-022", req "REQ-24301-4.12-024", req "REQ-24301-4.12-025"]
def resumeReturn (sameUsim selectsUeDetermined : Bool) (t1 : Nat) (t : Option Nat) : Option Nat :=
  if sameUsim && selectsUeDetermined then resume t1 t else none

/-- When the disaster ends the UE stops the wait timer and selects a PLMN, then either waits the
return wait range before registering or registers. -/
inductive Return where
  | stopWaitTimer
  | selectPlmn
  | startReturnTimer (seconds : Nat)
  | register
  deriving DecidableEq, Repr

/-- The steps at the end of the disaster condition: the return wait timer is for a selected UE
determined PLMN with disaster condition and a stored range; otherwise the UE registers. -/
@[req "REQ-24301-4.12-015", req "REQ-24301-4.12-016", req "REQ-24301-4.12-017",
  req "REQ-24301-4.12-021"]
def onDisasterEnd (alreadySelected selectsDisasterPlmn : Bool) (returnRange : Option (Nat × Nat))
    (random : Nat) : List Return :=
  [.stopWaitTimer] ++ (if alreadySelected then [] else [.selectPlmn]) ++
    match returnRange with
    | some (lo, hi) =>
      if selectsDisasterPlmn then [.startReturnTimer (lo + random % (hi - lo + 1))]
      else [.register]
    | none => [.register]

/-- The registration the UE initiates on the PLMN it selected after the disaster. -/
inductive RegistrationType where
  | emergencyRegistration
  | notEmergency
  deriving DecidableEq, Repr

/-- What a wish to register leads to, and whether the return wait timer still runs. -/
structure RegistrationAttempt where
  registration : Option RegistrationType
  timerRunning : Bool
  deriving DecidableEq, Repr

/-- While the return timer runs, only an "emergency registration" for a needed emergency PDU
session, keeping the timer running. -/
@[req "REQ-24301-4.12-018"]
def registrationAttempt (timerRunning emergencyNeeded : Bool) : RegistrationAttempt :=
  if timerRunning then
    ⟨if emergencyNeeded then some .emergencyRegistration else none, true⟩
  else ⟨some .notEmergency, false⟩

/-- What the expiry of the return wait range timer leads to. -/
inductive AtReturnExpiry where
  | nothing
  | registerNow
  | registerAfterEmergencySessionRelease
  deriving DecidableEq, Repr

/-- Expiry of the return timer: register if still camped, after an emergency PDU session if any. -/
@[req "REQ-24301-4.12-019", req "REQ-24301-4.12-020"]
def onReturnExpiry (camped emergency : Bool) : AtReturnExpiry :=
  if !camped then .nothing
  else if emergency then .registerAfterEmergencySessionRelease else .registerNow

/-- A return timer is not started again before a new selection for disaster roaming. -/
@[req "REQ-24301-4.12-026"]
def mayStartReturnAgain (usedSinceSelection newSelection : Bool) : Bool :=
  !usedSinceSelection || newSelection

/-- Once the disaster has ended for a UE attached for disaster roaming with an emergency PDN
connection, the MME deactivates all non-emergency bearer contexts. -/
@[req "REQ-24301-4.12-028"]
def deactivated (disasterEnded attachedForDisaster hasEmergencyPdn : Bool)
    (emergencyOf : Nat → Bool) (bearers : List Nat) : List Nat :=
  if disasterEnded && attachedForDisaster && hasEmergencyPdn then
    bearers.filter fun b => !emergencyOf b
  else []

/-- What the UE does when its registered PLMN is removed from the forbidden lists. -/
inductive RemovalStep where
  | initiateDetach
  | selectPlmn
  deriving DecidableEq, Repr

/-- Removal of the PLMN from the forbidden lists, for one of the listed reasons, leads to detach
and PLMN selection. -/
@[req "REQ-24301-4.12-029"]
def detachAndSelect (attachedForDisaster removedForListedReason : Bool) : List RemovalStep :=
  if attachedForDisaster && removedForListedReason then [.initiateDetach, .selectPlmn] else []

end FiveGLean.TS24301.Disaster
