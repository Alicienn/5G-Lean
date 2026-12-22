/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Qos

/-!
# TS 29.212 clauses 4.5.6 to 4.5.13: bearer and session events, errors and timers

Termination indications, PCRF initiated releases, bearer control mode, event reports, PCC rule
error handling, revalidation and the deferred activation and deactivation of rules.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- The access network information which `RAN-NAS-Cause` adds when available. -/
structure AccessReport where
  userLocation : Option Nat := none
  twanId : Option Nat := none
  locationTime : Option Nat := none
  timeZone : Option Nat := none
  /-- RAN, NAS, TWAN or untrusted WLAN release causes. -/
  causes : List Nat := []
  deriving DecidableEq, Repr

/-- The AVPs carrying the access network information, `TWAN-Identifier` only with
`Trusted-WLAN`, and nothing without `RAN-NAS-Cause`. -/
def accessAvps (ranNasCause trustedWlan : Bool) (r : AccessReport) : List String :=
  if ranNasCause then
    incl r.userLocation "3GPP-User-Location-Info" ++
    (if trustedWlan then incl r.twanId "TWAN-Identifier" else []) ++
    incl r.locationTime "User-Location-Info-Time" ++ incl r.timeZone "3GPP-MS-TimeZone"
  else []

theorem accessAvps_no_feature (w : Bool) (r : AccessReport) : accessAvps false w r = [] := rfl

/-- `Rule-Failure-Code` values used by the PCEF. -/
inductive FailureCode where
  | unknownRuleName | resourceAllocationFailure | noBearerBound | sameTimeError
  | other (code : Nat)
  deriving DecidableEq, Repr

/-- The numeric values. -/
def FailureCode.code : FailureCode → Nat
  | .unknownRuleName => 1
  | .resourceAllocationFailure => 10
  | .noBearerBound => 15
  | .sameTimeError => 29
  | .other c => c

/-- The content of a `Charging-Rule-Report`. -/
structure RuleReport where
  names : List String
  active : Bool
  failure : Option FailureCode := none
  contentVersion : Option Nat := none
  releaseCauses : List Nat := []
  deriving DecidableEq, Repr

/-! ## Indication of bearer and session termination (clauses 4.5.6 and 4.5.7) -/

/-- Why the bearer goes away. -/
inductive BearerEnd where
  | lastBearer | dedicatedFailed
  deriving DecidableEq, Repr

/-- What the PCEF sends. -/
inductive TerminationMessage where
  | sessionTermination
  | update (report : RuleReport) (access : List String)
  deriving DecidableEq, Repr

/-- The last bearer of a session ends the session; a dedicated bearer that cannot be activated
or ends removes its rules, reported inactive with `RESOURCE_ALLOCATION_FAILURE`, with the
access information and release causes. -/
@[req "REQ-29212-4.5.6-001" "REQ-29212-4.5.6-002" "REQ-29212-4.5.6-003" "REQ-29212-4.5.6-004"]
def bearerEnd (why : BearerEnd) (ranNasCause trustedWlan : Bool) (affectedRules : List String)
    (r : AccessReport) : TerminationMessage :=
  match why with
  | .lastBearer => .sessionTermination
  | .dedicatedFailed =>
    .update
      { names := affectedRules, active := false, failure := some .resourceAllocationFailure,
        releaseCauses := if ranNasCause then r.causes else [] }
      (accessAvps ranNasCause trustedWlan r)

/-- The indication is sent both for a bearer deactivation requested by the IP-CAN and for rules
the PCEF removes without a PCRF request. -/
@[req "REQ-29212-4.5.6-005" "REQ-29212-4.5.6-006" "REQ-29212-4.5.6-007"]
def mustIndicate (ipCanDeactivation pcefRemoval : Bool) : Bool := ipCanDeactivation || pcefRemoval

/-- The session termination CC-Request, unless the PCRF restarted since the session was set
up. -/
@[req "REQ-29212-4.5.7-001" "REQ-29212-4.5.7-002" "REQ-29212-4.5.7-005"]
def terminationRequest (pcrfRestarted : Bool) : Option CcRequestType :=
  if pcrfRestarted then none else some .termination

/-- With `RAN-NAS-Cause`, the termination carries the access information and, at command level,
the release causes. -/
@[req "REQ-29212-4.5.7-003" "REQ-29212-4.5.7-004"]
def terminationAvps (ranNasCause trustedWlan : Bool) (r : AccessReport) : List String :=
  accessAvps ranNasCause trustedWlan r ++
  (if ranNasCause && !r.causes.isEmpty then ["RAN-NAS-Release-Cause"] else [])

/-- The PCRF acknowledges the termination with a CC-Answer. -/
@[req "REQ-29212-4.5.7-006"]
def acknowledge (t : CcRequestType) : Delivery := match t with
  | .initial | .update | .termination => .ccAnswer

/-! ## Request of termination by the PCRF (clauses 4.5.8 and 4.5.9) -/

/-- Bearer control mode selected for the session. -/
inductive Bcm where
  | ueOnly | ueNw
  deriving DecidableEq, Repr

/-- What the PCRF does when it wants to remove rules: at once in `UE_ONLY`, after a timer for a
UE initiated release, which makes the removal unnecessary. -/
inductive RemovalPlan where
  | removeNow | waitForUe | nothing
  deriving DecidableEq, Repr

/-- The PCRF may remove all provisioned rules and deactivate the predefined ones, completely or
by reinstalling them with other QoS or charging; to avoid races it waits for a UE initiated
release, except in `UE_ONLY`. -/
@[req "REQ-29212-4.5.8-003" "REQ-29212-4.5.8-004" "REQ-29212-4.5.8-007" "REQ-29212-4.5.8-010"]
def removalPlan (bcm : Bcm) (internalOrSpr ueReleaseExpected : Bool) : RemovalPlan :=
  if bcm = .ueOnly && internalOrSpr then .removeNow
  else if ueReleaseExpected then .waitForUe else .removeNow

/-- On expiry without a UE release the rules are removed; a release received before the timer
means no removal. -/
@[req "REQ-29212-4.5.8-008" "REQ-29212-4.5.8-009"]
def afterTimer (ueReleased : Bool) : RemovalPlan := if ueReleased then .nothing else .removeNow

/-- A bearer with no rules left is terminated (with the IP-CAN specific procedure if there is
one). Removing all rules of a bearer in `UE_NW` starts the termination at once. Removals may
therefore end a bearer without the PCRF knowing it. -/
@[req "REQ-29212-4.5.8-011" "REQ-29212-4.5.8-012" "REQ-29212-4.5.8-001" "REQ-29212-4.5.8-002"]
def terminatesBearer (hasProcedure : Bool) (rules : List ActiveRule) (bearer : Nat) : Bool :=
  hasProcedure && !rules.any (fun a => a.bearer == bearer)

/-- With `Enh-RAN-NAS-Cause`, rules whose release is to be confirmed are kept by both sides
until `RESOURCE_RELEASE` (53) is reported. -/
@[req "REQ-29212-4.5.8-005" "REQ-29212-4.5.8-006"]
def keptUntilReleaseReported (feature : Bool) (marked reported : List String) : List String :=
  if feature then marked.filter (fun n => !reported.contains n) else []

/-- When the bearer ends because of the removal, the PCEF reports `RESOURCE_RELEASE` for the
rules that asked for it, with the release causes and access information. -/
@[req "REQ-29212-4.5.8-013" "REQ-29212-4.5.8-014"]
def releaseReport (feature trustedWlan : Bool) (marked : List String) (r : AccessReport) :
    Option (Nat × RuleReport × List String) :=
  if feature && !marked.isEmpty then
    some (53, { names := marked, active := false, releaseCauses := r.causes },
      accessAvps true trustedWlan r)
  else none

/-- Why the PCRF asks for the session to end. -/
inductive SessionRelease where
  | internalOrSpr | onUpdateRequest
  deriving DecidableEq, Repr

/-- The release is asked with `Session-Release-Cause` in an RAR, or in the CCA answering an
update. -/
@[req "REQ-29212-4.5.9-001" "REQ-29212-4.5.9-002" "REQ-29212-4.5.9-004" "REQ-29212-4.5.9-005"]
def sessionReleaseCommand : SessionRelease → Delivery
  | .internalOrSpr => .raRequest
  | .onUpdateRequest => .ccAnswer

/-- The PCEF acknowledges (RAA), removes all rules of the session, applies the IP-CAN
termination and the termination indication of clause 4.5.7. -/
@[req "REQ-29212-4.5.9-003" "REQ-29212-4.5.9-006" "REQ-29212-4.5.9-007" "REQ-29212-4.5.9-008"]
def releaseSession (s : PcefState) : PcefState × List String :=
  ({ rules := [], notifyAlloc := [], notifyRelease := s.notifyRelease },
   ["RA-Answer", "IP-CAN session termination", "4.5.7"])

theorem releaseSession_no_rules (s : PcefState) : (releaseSession s).1.rules = [] := rfl

/-! ## Bearer control mode (clause 4.5.10) -/

/-- The PCEF sends `Network-Request-Support` in the initial and update requests when it knows
the support. The BCM selection may be asked at establishment or modification, also after a
change of binding function from BBERF to PCEF. -/
@[req "REQ-29212-4.5.10-001" "REQ-29212-4.5.10-002" "REQ-29212-4.5.10-003" "REQ-29212-4.5.10-007"]
def bcmRequestAvps (t : CcRequestType) (support : Option Bool) : List String :=
  match t with
  | .initial | .update => incl support "Network-Request-Support"
  | .termination => []

/-- The PCRF provides `Bearer-Control-Mode` at establishment if the PCEF reported support, and
at modification only when the mode changed. -/
@[req "REQ-29212-4.5.10-005" "REQ-29212-4.5.10-006"]
def provideBcm (t : CcRequestType) (supportReported : Bool) (old new : Bcm) : Option Bcm :=
  if !supportReported then none
  else match t with
    | .initial => some new
    | .update => if old = new then none else some new
    | .termination => none

/-- In `UE_NW` the PCRF decides for each rule whether it is UE or network controlled. -/
@[req "REQ-29212-4.5.10-004"]
def ruleModes (networkControlled : String → Bool) (bcm : Bcm) (rules : List String) :
    List (String × Bool) :=
  rules.map (fun n => (n, bcm == .ueNw && networkControlled n))

/-! ## Event reporting from the access network (clause 4.5.11) -/

/-- The event subscriptions of the PCEF, per BBERF address in flow mobility. -/
structure EventSubscription where
  events : List Nat
  routingAddress : Option Nat := none
  deriving DecidableEq, Repr

/-- The PCEF subscribes with `Event-Report-Indication`, naming the BBERF with
`Routing-IP-Address` when there are several; the PCRF subscribes the triggers in that BBERF. -/
@[req "REQ-29212-4.5.11-001" "REQ-29212-4.5.11-002" "REQ-29212-4.5.11-008" "REQ-29212-4.5.11-009"]
def bberfSubscriptions (multipleBberf : Bool) (s : EventSubscription) :
    Option (Option Nat × List Nat) :=
  if multipleBberf then s.routingAddress.map (fun a => (some a, s.events))
  else some (s.routingAddress, s.events)

/-- After the BBERF reply, and on a notification of an event the PCEF subscribed to, the PCRF
sends the information to the PCEF by RA-Request, with or without rule provisioning. -/
@[req "REQ-29212-4.5.11-003" "REQ-29212-4.5.11-004" "REQ-29212-4.5.11-005"]
def relayEvent (subscribed : List Nat) (event : Nat) (information : List String) :
    Option (List String) :=
  if subscribed.contains event then some information else none

/-- A CCR subscription is answered with the currently applicable values that were updated, and
with no `Event-Trigger`. -/
@[req "REQ-29212-4.5.11-006" "REQ-29212-4.5.11-007"]
def subscriptionAnswer (updated : List (String × Nat)) (requested : List String) :
    List (String × Nat) :=
  updated.filter (fun v => requested.contains v.1 && v.1 != "Event-Trigger")

/-! ## PCC rule error handling (clause 4.5.12) -/

/-- How the rule was provisioned. -/
inductive Mode where
  | push | pull
  deriving DecidableEq, Repr

/-- Where the failure appears. -/
inductive Stage where
  | validation | resourceAllocation | lateEnforcement
  deriving DecidableEq, Repr

/-- The message carrying a failure report: the RAA answers a failed validation of a pushed rule,
every other failure needs a new CC-Request. -/
@[req "REQ-29212-4.5.12-003" "REQ-29212-4.5.12-004" "REQ-29212-4.5.12-009" "REQ-29212-4.5.12-011"]
def reportCommand : Mode → Stage → String
  | .push, .validation => "RA-Answer"
  | _, _ => "CC-Request"

/-- The report for failed rules: names, failure code, status, and the content version when rule
versioning is in use and one was given. -/
@[req "REQ-29212-4.5.12-001" "REQ-29212-4.5.12-002" "REQ-29212-4.5.12-012" "REQ-29212-4.5.12-015"]
def failureReport (versioning : Bool) (names : List String) (code : FailureCode)
    (version : Option Nat) : RuleReport :=
  { names, active := false, failure := some code,
    contentVersion := if versioning then version else none }

/-- A failed new installation leaves the rule inactive; a failed modification keeps the active
rule unchanged unless the failure also hits it. -/
@[req "REQ-29212-4.5.12-005" "REQ-29212-4.5.12-008" "REQ-29212-4.5.12-010" "REQ-29212-4.5.12-014"]
def afterFailure (existing : Option ActiveRule) (affectsExisting : Bool) : Option ActiveRule :=
  if affectsExisting then none else existing

theorem new_install_failure_inactive (b : Bool) : afterFailure none b = none := by
  cases b <;> rfl

/-- A removal never fails: the rule is gone, and the PCEF keeps track of the IP-CAN procedure
with the UE to run it when possible. -/
@[req "REQ-29212-4.5.12-006" "REQ-29212-4.5.12-007"]
def removeAlways (name : String) (ueProcedureOk : Bool) (rules : List ActiveRule)
    (pending : List String) : List ActiveRule × List String :=
  (removeName name rules, if ueProcedureOk then pending else name :: pending)

theorem removeAlways_removes (n : String) (ok : Bool) (r : List ActiveRule) (p : List String) :
    ∀ a ∈ (removeAlways n ok r p).1, a.rule.name ≠ n := removeName_absent n r

/-- The PCRF reacts to the failure code and content version as it decides, and the PCEF adds
release causes and access information when `RAN-NAS-Cause` is supported. -/
@[req "REQ-29212-4.5.12-013" "REQ-29212-4.5.12-016" "REQ-29212-4.5.12-017"]
def withAccessInfo (ranNasCause trustedWlan : Bool) (r : AccessReport) (report : RuleReport) :
    RuleReport × List String :=
  ({ report with releaseCauses := if ranNasCause then r.causes else [] },
   accessAvps ranNasCause trustedWlan r)

/-! ## Time of the day procedures (clause 4.5.13) -/

/-- The revalidation timer: the pending revalidation time, when the trigger is armed. -/
structure Revalidation where
  time : Option Nat := none
  armed : Bool := false
  deriving DecidableEq, Repr

/-- The PCRF arms `REVALIDATION_TIMEOUT` (17), gives or changes `Revalidation-Time`, and stops
the timer by disabling the trigger. -/
@[req "REQ-29212-4.5.13-002" "REQ-29212-4.5.13-006" "REQ-29212-4.5.13-007" "REQ-29212-4.5.13-008"]
def Revalidation.command (r : Revalidation) (trigger : Option Bool) (time : Option Nat) :
    Revalidation :=
  let armed := trigger.getD r.armed
  if armed then { armed, time := time <|> r.time } else { armed, time := none }

theorem disable_stops (r : Revalidation) (t : Option Nat) :
    (r.command (some false) t).time = none := by
  simp [Revalidation.command]

/-- The PCEF asks for rules a preconfigured period before the revalidation time and then stops
the timer. -/
@[req "REQ-29212-4.5.13-001" "REQ-29212-4.5.13-003" "REQ-29212-4.5.13-004" "REQ-29212-4.5.13-005"]
def Revalidation.tick (margin now : Nat) (r : Revalidation) : Revalidation × Bool :=
  match r.time with
  | some t => if r.armed && t ≤ now + margin then ({ r with time := none }, true) else (r, false)
  | none => (r, false)

/-- `Rule-Activation-Time` and `Rule-Deactivation-Time`. -/
structure Schedule where
  activation : Option Nat := none
  deactivation : Option Nat := none
  deriving DecidableEq, Repr

/-- Both times equal is an error (`SAME_TIME_ERROR`). -/
@[req "REQ-29212-4.5.13-018"]
def scheduleError (s : Schedule) : Option FailureCode :=
  if s.activation.isSome && s.activation == s.deactivation then some .sameTimeError else none

/-- Whether a rule with deferred times is active at `now`. With one time, the rule switches at
it. With both, the earlier event applies first, then the later one. -/
@[req "REQ-29212-4.5.13-009" "REQ-29212-4.5.13-010" "REQ-29212-4.5.13-011" "REQ-29212-4.5.13-012"]
def scheduledActive (s : Schedule) (now : Nat) : Bool :=
  match s.activation, s.deactivation with
  | none, none => true
  | some a, none => decide (a ≤ now)
  | none, some d => decide (now < d)
  | some a, some d =>
    if a < d then decide (a ≤ now ∧ now < d) else decide (now < d ∨ a ≤ now)

/-- Only a deactivation time: active until it, inactive from it on. -/
@[req "REQ-29212-4.5.13-013"]
theorem deactivation_passed (d now : Nat) (h : d ≤ now) :
    scheduledActive { deactivation := some d } now = false := by
  simp [scheduledActive]; omega

/-- Activation before deactivation: inactive before, active between, inactive after. -/
@[req "REQ-29212-4.5.13-014" "REQ-29212-4.5.13-016"]
theorem activation_first (a d now : Nat) (h : a < d) :
    scheduledActive { activation := some a, deactivation := some d } now = decide (a ≤ now ∧ now < d) := by
  simp [scheduledActive, h]

/-- Deactivation before activation: active before, inactive between, active after. -/
@[req "REQ-29212-4.5.13-015" "REQ-29212-4.5.13-017"]
theorem deactivation_first (a d now : Nat) (h : d < a) :
    scheduledActive { activation := some a, deactivation := some d } now = decide (now < d ∨ a ≤ now) := by
  have : ¬ a < d := by omega
  simp [scheduledActive, this]

/-- The PCRF may derive the times from the time zone of the UE. -/
@[req "REQ-29212-4.5.13-019"]
def toUtc (offsetQuarterHours : Int) (localSeconds : Int) : Int :=
  localSeconds - offsetQuarterHours * 900

/-- A rule with an activation time that needs a bearer with traffic mapping information is
reported with `NO_BEARER_BOUND`. -/
@[req "REQ-29212-4.5.13-020"]
def deferredBindingError (s : Schedule) (needsTft : Bool) : Option FailureCode :=
  if s.activation.isSome && needsTft then some .noBearerBound else none

/-- Deferred times only switch a rule on and off; they cannot carry a change of QoS or of the
service data flows. -/
@[req "REQ-29212-4.5.13-021"]
def deferredUpdateAllowed (old new : Rule) (s : Schedule) : Bool :=
  (s.activation.isNone && s.deactivation.isNone) || (new.qos == old.qos && new.filters == old.filters)

/-- A modification of a rule with deferred times gives all its attributes, and may set, change
or clear the times. -/
@[req "REQ-29212-4.5.13-022" "REQ-29212-4.5.13-023"]
def scheduledModification (prior new : Schedule) (full : Rule) (installed : Rule) : Rule × Schedule :=
  if prior != {} || new != {} then (full, new) else (installed.merge full, new)

end FiveGLean.TS29212
