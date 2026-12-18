/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegReject

/-!
# TS 24.501 clause 5.5.1.2.7: abnormal cases, the parts around `RegCore`

`RegCore.lean` implements the cases a (T3346), b, ba, c, d, d1, e, f (abort
and identity), h (re-initiation), k, l (T3447), the counter logic and the fifth
failure. This module adds, as pure predicates and functions that the 5GMM layer
calls, the cases it leaves out:

* f, g: the local de-registration and the collision;
* h, i: what happens after a tracking area change before and after the
  REGISTRATION COMPLETE;
* m: registered to only the access where the REGISTRATION ACCEPT was received;
* n: access for localized services in the SNPN no longer allowed.
-/

namespace FiveGLean.TS24501.MM.Reg.Abnormal

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

/-! ## Cases f and g: de-registration -/

/-- If the de-registration is due to USIM removal and T3519 is not running, the
UE may perform a local de-registration (`localAllowed` is the UE's choice). -/
@[req "REQ-24501-5.5.1.2.7-023"]
def mayDeregisterLocally (usimRemoval t3519Running localAllowed : Bool) : Bool :=
  usimRemoval && !t3519Running && localAllowed

/-- Outcome of a de-registration collision (case g). -/
inductive Collision where
  /-- The de-registration procedure is aborted and the initial registration
  progressed. -/
  | abortDeregistrationProgressRegistration
  /-- The DEREGISTRATION REQUEST does not indicate the access of the registration:
  both procedures progress (note 2). -/
  | bothProgress
  deriving DecidableEq, Repr

/-- The UE receives a DEREGISTRATION REQUEST in 5GMM-REGISTERED-INITIATED. -/
@[req "REQ-24501-5.5.1.2.7-024"]
def collision (accessMatches : Bool) : Collision :=
  if accessMatches then .abortDeregistrationProgressRegistration else .bothProgress

/-! ## Cases h and i: change of the tracking area -/

/-- What the UE does at a tracking area change around the REGISTRATION
COMPLETE. -/
inductive TaiChangeDecision where
  /-- Send (case h) or resend (case i) the REGISTRATION COMPLETE. -/
  | sendComplete
  /-- Abort the initial registration and initiate the mobility registration
  update. -/
  | mobilityRegistrationUpdate
  deriving DecidableEq, Repr

/-- After the REGISTRATION ACCEPT but before the REGISTRATION COMPLETE (case h),
and after a transmission failure of the REGISTRATION COMPLETE with a change of the
TAI (case i): if the current TAI is in the TAI list the message is (re)sent,
otherwise the initial registration is aborted and a mobility registration update
initiated. -/
@[req "REQ-24501-5.5.1.2.7-026" "REQ-24501-5.5.1.2.7-028"]
def afterTaiChange (taiInList : Bool) : TaiChangeDecision :=
  if taiInList then .sendComplete else .mobilityRegistrationUpdate

/-- The 5G-GUTI to use in the registration procedure: one allocated during the
procedure takes precedence. -/
@[req "REQ-24501-5.5.1.2.7-027"]
def gutiToUse (allocated current : Option Bytes) : Option Bytes := allocated.orElse fun _ => current

/-! ## Case m: registered over one access only -/

/-- The accesses the UE considers itself registered to after a REGISTRATION ACCEPT
received over `a` with the 5GS registration result "3GPP access and non-3GPP
access": if it is not registered to the other access, only `a`. -/
@[req "REQ-24501-5.5.1.2.7-034"]
def registeredAccesses (u : UeMm) (a : Access) (resultBoth : Bool) : List Access :=
  let o := Reject.otherOf a
  let otherReg : Bool :=
    match (u.acc o).state with
    | .registered _ => true
    | _ => false
  if resultBoth && !otherReg then [a] else if resultBoth then [a, o] else [a]

/-! ## Case n: access for localized services no longer allowed -/

/-- The access for localized services in the current SNPN is no longer allowed
(disabled, or the validity information is no longer met), for a registration that
is neither for emergency services nor for an emergency PDU session: reset the
registration attempt counter, stop T3510, abort the procedure, release the NAS
signalling connection locally and enter 5GMM-DEREGISTERED.LIMITED-SERVICE or
PLMN-SEARCH (`plmnSearch`, the UE's choice) to select an SNPN. -/
@[req "REQ-24501-5.5.1.2.7-035"]
def localizedAccessLost (cfg : Reg.Config) (s : UeMm × RegUe) (k : Kind) (selectedForLocalized disabled validityMet plmnSearch : Bool) :
    (UeMm × RegUe) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  if !k.emergencyLike && selectedForLocalized && (disabled || !validityMet) then
    let st : UeState := if plmnSearch then .deregistered .plmnSearch else .deregistered .limitedService
    let u1 := (setState cfg s.1 st)
    ((Reject.resetAttempts u1, { s.2 with attempts := 0, ongoing := none, retry := none }),
      [.stop .t3510], [.inr .releaseLocally])
  else (s, [], [])

end FiveGLean.TS24501.MM.Reg.Abnormal
