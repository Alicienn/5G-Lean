/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.PdnConnectivity

/-!
# TS 24.301 clauses 6.5.1.4.1 to 6.5.1.4.3: UE requested PDN connectivity not accepted

Computable model of the PDN CONNECTIVITY REJECT: the network content (6.5.1.4.1), the handling of
ESM cause #26 with timer T3396 (6.5.1.4.2) and of the other ESM causes with the back-off timer and
the Re-attempt indicator (6.5.1.4.3). The effect of a reject on the UE is a `Decision` record:
whether a timer is started, with which kind of value, how long re-requests are blocked, and
whether the UE may resend. Every `@[req]` declaration cites at most four requirements, all of
which it encodes.
-/

namespace FiveGLean.TS24301.Pdn

open FiveGLean.Spec

/-- Presence and value class of the Back-off timer value IE. -/
inductive BackoffIe where
  | absent | zero | deactivated | value
  deriving DecidableEq, Repr

/-- Until when new requests are blocked. -/
inductive BlockEnd where
  | none
  | timerExpiryOrSwitchOffOrUsim
  | switchOffOrUsim
  deriving DecidableEq, Repr

/-- Effect of a reject on the UE. -/
structure Decision where
  startsTimer : Bool := false
  randomValue : Bool := false
  blockEnd : BlockEnd := .none
  mayResend : Bool := false
  proceedsAsAttachAbnormalD : Bool := false
  deriving DecidableEq, Repr

/-- ESM causes that have their own rules besides the general back-off handling. -/
def specialCauses : List Nat := [26, 28, 50, 51, 54, 57, 58, 61, 65, 66]

/-- ESM causes for which the network sends a Re-attempt indicator without a timer. -/
def ipTypeCauses : List Nat := [50, 51, 57, 58, 61]

/-- Re-attempt indicator IE content. -/
structure ReattemptIndicator where
  equivalentPlmnAllowed : Bool
  otherRatAllowed : Bool
  deriving DecidableEq, Repr

/-! ## 6.5.1.4.1 Content of the PDN CONNECTIVITY REJECT -/

@[req "REQ-24301-6.5.1.4.1-001" "REQ-24301-6.5.1.4.1-002" "REQ-24301-6.5.1.4.1-003"]
def rejectContent (cannotAccept : Bool) (ptiOfRequest : Nat) (cause : Nat) (backoff : Bool) :
    Option (Nat × Nat × Bool) :=
  if cannotAccept then some (ptiOfRequest, cause, backoff) else none

/-- No back-off timer for cause #26 on a high priority access (AC11 to 15) connection or for an
emergency request. -/
@[req "REQ-24301-6.5.1.4.1-004"]
def mayIncludeBackoffFor26 (cause : Nat) (highPriorityAccess emergencyRequest : Bool) : Bool :=
  !(cause == 26 && (highPriorityAccess || emergencyRequest))

/-- The same rule for the other causes (no back-off timer on a high priority access connection). -/
@[req "REQ-24301-6.5.1.4.1-005"]
def mayIncludeBackoffOther (cause : Nat) (highPriorityAccess : Bool) : Bool :=
  !(!specialCauses.contains cause && highPriorityAccess)

/-- The Re-attempt indicator may accompany a back-off timer for causes other than those listed. -/
@[req "REQ-24301-6.5.1.4.1-006" "REQ-24301-6.5.1.4.1-007" "REQ-24301-6.5.1.4.1-008"]
def mayIncludeReattempt (cause : Nat) (backoffIncluded : Bool) : Bool :=
  backoffIncluded && ![26, 50, 51, 57, 58, 61, 65].contains cause

/-- The Re-attempt indicator without a timer for the IP type causes and for #66. -/
@[req "REQ-24301-6.5.1.4.1-009" "REQ-24301-6.5.1.4.1-010"]
def mayIncludeReattemptWithoutBackoff (cause : Nat) : Bool := ipTypeCauses.contains cause || cause == 66

/-- On receipt the UE stops T3482 and enters PROCEDURE TRANSACTION INACTIVE. -/
@[req "REQ-24301-6.5.1.4.1-011"]
def onRejectReceived : Bool × PtiState := (true, .inactive)

/-- A reject caused by "ESM failure" (EMM cause #19) lets the UE try another APN. -/
@[req "REQ-24301-6.5.1.4.1-012"]
def mayChangeApn (emmCause : Option Nat) : Bool := emmCause == some 19

/-- A rejected stand-alone emergency request may be reported to the upper layers or retried as an
attach for emergency bearer services. -/
@[req "REQ-24301-6.5.1.4.1-013" "REQ-24301-6.5.1.4.1-014"]
def emergencyRejectOptions (emergency standalone : Bool) : Bool × Bool :=
  (emergency && standalone, emergency && standalone)

/-- An Ethernet request rejected with #58 may be retried with the non-IP PDN type. -/
@[req "REQ-24301-6.5.1.4.1-015"]
def mayRetryAsNonIp (requested : PdnType) (cause : Nat) : Bool := requested == .ethernet && cause == 58

/-- The UE does not send a new request for UAS services without providing its CAA-level UAV ID. -/
@[req "REQ-24301-6.5.1.4.1-016"]
def mayRequestUasAgain (uasNotAllowedIndication uavIdProvided : Bool) : Bool :=
  !(uasNotAllowedIndication && !uavIdProvided)

/-! ## 6.5.1.4.2 ESM cause #26 and timer T3396 -/

/-- With cause #26 and a back-off timer the Re-attempt indicator is ignored. -/
@[req "REQ-24301-6.5.1.4.2-001"]
def ignoresReattemptFor26 (cause : Nat) (backoffIncluded : Bool) : Bool := cause == 26 && backoffIncluded

/-- Stand-alone request: the timer value decides (nonzero, deactivated or zero). -/
@[req "REQ-24301-6.5.1.4.2-002"]
def standaloneCase (withAttach : Bool) : Bool := !withAttach

/-- Which T3396 timers are stopped: the one of the APN, or the one for no APN. -/
@[req "REQ-24301-6.5.1.4.2-003" "REQ-24301-6.5.1.4.2-004"]
def t3396Stopped (ie : BackoffIe) (apnIncluded : Bool) (rt : RequestType) : Bool × Bool :=
  let nonzero := ie == .value
  (nonzero && apnIncluded, nonzero && !apnIncluded && rt != .emergency && rt != .handoverEmergency)

/-- T3396 is started with the IE value and keeps running across PLMN and system changes. -/
@[req "REQ-24301-6.5.1.4.2-005" "REQ-24301-6.5.1.4.2-008"]
def t3396Started (ie : BackoffIe) : Bool × Bool := (ie == .value, ie == .value)

/-- No new request (PDN CONNECTIVITY, BEARER RESOURCE MODIFICATION or ALLOCATION) for the same
APN, or without an APN, while T3396 runs. -/
@[req "REQ-24301-6.5.1.4.2-006" "REQ-24301-6.5.1.4.2-007"]
def t3396BlocksUntilExpiry (ie : BackoffIe) : BlockEnd :=
  if ie == .value then .timerExpiryOrSwitchOffOrUsim else .none

/-- With T3396 deactivated, requests are blocked until switch off, USIM removal, or a network
initiated activation, modification or "reactivation requested" deactivation for the APN. -/
@[req "REQ-24301-6.5.1.4.2-009" "REQ-24301-6.5.1.4.2-010"]
def t3396DeactivatedBlocks (ie : BackoffIe) (networkInitiatedForApn : Bool) : BlockEnd :=
  if ie == .deactivated && !networkInitiatedForApn then .switchOffOrUsim else .none

/-- With a zero value T3396 is stopped for the APN or for no APN and the UE may send again. -/
@[req "REQ-24301-6.5.1.4.2-011" "REQ-24301-6.5.1.4.2-012"]
def t3396Zero (ie : BackoffIe) : Decision :=
  if ie == .zero then { mayResend := true } else {}

/-- PDN CONNECTIVITY REQUEST sent with the ATTACH REQUEST: the decision depends on the timer value and
the integrity protection of the ATTACH REJECT message. -/
@[req "REQ-24301-6.5.1.4.2-013"]
def attachCase (withAttach : Bool) : Bool := withAttach

/-- An unprotected ATTACH REJECT stops T3396 for the APN sent, or for no APN. -/
@[req "REQ-24301-6.5.1.4.2-014" "REQ-24301-6.5.1.4.2-015"]
def t3396StoppedUnprotected (integrity apnSent : Bool) (rt : RequestType) : Bool × Bool :=
  (!integrity && apnSent, !integrity && !apnSent && rt != .emergency && rt != .handoverEmergency)

/-- Unprotected ATTACH REJECT: T3396 starts with a random value from the default range, requests
are blocked until expiry, and T3396 is not stopped on a PLMN or system change. -/
@[req "REQ-24301-6.5.1.4.2-016" "REQ-24301-6.5.1.4.2-017" "REQ-24301-6.5.1.4.2-018" "REQ-24301-6.5.1.4.2-019"]
def t3396Unprotected (integrity : Bool) : Decision :=
  if integrity then {}
  else { startsTimer := true, randomValue := true, blockEnd := .timerExpiryOrSwitchOffOrUsim }

@[req "REQ-24301-6.5.1.4.2-020"]
def protectedAttachRejectCase (integrity : Bool) : Bool := integrity

/-- Protected ATTACH REJECT with a nonzero value: stop the matching timers and start T3396. -/
@[req "REQ-24301-6.5.1.4.2-021" "REQ-24301-6.5.1.4.2-022"]
def t3396StoppedProtected (ie : BackoffIe) (apnSent : Bool) (rt : RequestType) : Bool × Bool :=
  t3396Stopped ie apnSent rt

@[req "REQ-24301-6.5.1.4.2-023" "REQ-24301-6.5.1.4.2-024" "REQ-24301-6.5.1.4.2-025" "REQ-24301-6.5.1.4.2-026"]
def t3396ProtectedNonzero (ie : BackoffIe) : Decision :=
  if ie == .value then { startsTimer := true, blockEnd := .timerExpiryOrSwitchOffOrUsim } else {}

/-- Protected ATTACH REJECT with T3396 deactivated, or a zero value (clause 5.5.1.2.6 item d). -/
@[req "REQ-24301-6.5.1.4.2-027" "REQ-24301-6.5.1.4.2-028" "REQ-24301-6.5.1.4.2-029"]
def t3396ProtectedOther (ie : BackoffIe) : Decision :=
  if ie == .deactivated then { blockEnd := .switchOffOrUsim }
  else if ie == .zero then { proceedsAsAttachAbnormalD := true } else {}

/-- Stand-alone request without a Back-off timer value IE: the UE may send again. -/
@[req "REQ-24301-6.5.1.4.2-030"]
def noBackoffStandalone (ie : BackoffIe) (standalone : Bool) : Decision :=
  if ie == .absent && standalone then { mayResend := true } else {}

/-- Remaining time of T3396 after switch off: t1 - t when t1 > t, t1 when t is unknown. -/
@[req "REQ-24301-6.5.1.4.2-031" "REQ-24301-6.5.1.4.2-032" "REQ-24301-6.5.1.4.2-033" "REQ-24301-6.5.1.4.2-034"]
def t3396AfterSwitchOn (t1 : Nat) (elapsed : Option Nat) (sameUsim : Bool) : Option Nat :=
  if !sameUsim then none
  else match elapsed with
    | none => some t1
    | some t => if t1 > t then some (t1 - t) else none

/-- A UE configured for dual priority handles session management requests as in clause 6.5.5
when T3396 is restarted for a low priority rejection. -/
@[req "REQ-24301-6.5.1.4.2-035" "REQ-24301-6.5.1.4.2-036"]
def dualPriorityHandling (dualPriority restarted : Bool) : Bool := dualPriority && restarted

/-! ## 6.5.1.4.3 Other ESM causes -/

/-- General causes: applies when the cause has no rule of its own and a back-off timer is present. -/
@[req "REQ-24301-6.5.1.4.3-001"]
def generalBackoffApplies (cause : Nat) (ie : BackoffIe) : Bool :=
  !specialCauses.contains cause && ie != .absent

/-- Stand-alone request: the timer value decides. -/
@[req "REQ-24301-6.5.1.4.3-002"]
def standaloneDecides (withAttach : Bool) : Bool := !withAttach

/-- A nonzero value starts the back-off timer for the PLMN and APN combination; no request for the
same APN, or for no APN, until it expires, switch off or USIM removal. -/
@[req "REQ-24301-6.5.1.4.3-003" "REQ-24301-6.5.1.4.3-004" "REQ-24301-6.5.1.4.3-005"]
def standaloneNonzero (ie : BackoffIe) : Decision :=
  if ie == .value then { startsTimer := true, blockEnd := .timerExpiryOrSwitchOffOrUsim } else {}

/-- A deactivated timer blocks requests until switch off or USIM removal. -/
@[req "REQ-24301-6.5.1.4.3-006" "REQ-24301-6.5.1.4.3-007"]
def standaloneDeactivated (ie : BackoffIe) : Decision :=
  if ie == .deactivated then { blockEnd := .switchOffOrUsim } else {}

/-- A zero value lets the UE send a new request, also without an APN. -/
@[req "REQ-24301-6.5.1.4.3-008" "REQ-24301-6.5.1.4.3-009"]
def standaloneZero (ie : BackoffIe) : Decision :=
  if ie == .zero then { mayResend := true } else {}

/-- PDN CONNECTIVITY REQUEST sent with the ATTACH REQUEST. -/
@[req "REQ-24301-6.5.1.4.3-010"]
def withAttachDecides (withAttach : Bool) : Bool := withAttach

/-- Unprotected ATTACH REJECT: random back-off, no new attach or request for the same APN (or no
APN) until expiry, switch off or USIM removal. -/
@[req "REQ-24301-6.5.1.4.3-011" "REQ-24301-6.5.1.4.3-012" "REQ-24301-6.5.1.4.3-013"]
def attachUnprotected (integrity : Bool) : Decision :=
  if integrity then {}
  else { startsTimer := true, randomValue := true, blockEnd := .timerExpiryOrSwitchOffOrUsim }

@[req "REQ-24301-6.5.1.4.3-014"]
def attachProtectedCase (integrity : Bool) : Bool := integrity

@[req "REQ-24301-6.5.1.4.3-015" "REQ-24301-6.5.1.4.3-016" "REQ-24301-6.5.1.4.3-017"]
def attachProtectedNonzero (ie : BackoffIe) : Decision :=
  if ie == .value then { startsTimer := true, blockEnd := .timerExpiryOrSwitchOffOrUsim } else {}

@[req "REQ-24301-6.5.1.4.3-018" "REQ-24301-6.5.1.4.3-019"]
def attachProtectedDeactivated (ie : BackoffIe) : Decision :=
  if ie == .deactivated then { blockEnd := .switchOffOrUsim } else {}

/-- A zero value follows clause 5.5.1.2.6 item d. -/
@[req "REQ-24301-6.5.1.4.3-020"]
def attachProtectedZero (ie : BackoffIe) : Decision :=
  if ie == .zero then { proceedsAsAttachAbnormalD := true } else {}

/-- Without a back-off timer value IE and a stand-alone request, the Re-attempt indicator is ignored. -/
@[req "REQ-24301-6.5.1.4.3-021"]
def ignoresReattemptNoBackoff (ie : BackoffIe) (standalone : Bool) : Bool :=
  ie == .absent && standalone

/-- Causes #8, #27, #32 and #33 are handled in the same way, with a back-off value of
SM_RetryWaitTime in the HPLMN or an equivalent home PLMN, and 12 minutes otherwise. -/
@[req "REQ-24301-6.5.1.4.3-022" "REQ-24301-6.5.1.4.3-023" "REQ-24301-6.5.1.4.3-024"]
def backoffForSubscriptionCauses (cause : Nat) (inHomeOrEhplmn : Bool) (retryWaitTime : Option Nat) :
    Option Nat :=
  if [8, 27, 32, 33].contains cause then
    (if inHomeOrEhplmn then retryWaitTime else none).orElse (fun _ => some 12)
  else none

/-- No back-off timer is stopped on a PLMN or system change. -/
@[req "REQ-24301-6.5.1.4.3-025"]
def backoffSurvivesChange : Bool := true

/-- With the ATTACH REQUEST and no back-off timer, the Re-attempt indicator is ignored and the UE
proceeds as in clause 5.5.1.2.6 item d. -/
@[req "REQ-24301-6.5.1.4.3-026"]
def attachNoBackoff (ie : BackoffIe) (withAttach : Bool) : Decision :=
  if ie == .absent && withAttach then { proceedsAsAttachAbnormalD := true } else {}

/-- After a PLMN change the UE may send the request for the same APN if no back-off timer runs or
is deactivated for the new PLMN and APN combination. -/
@[req "REQ-24301-6.5.1.4.3-027"]
def mayResendInNewPlmn (timerRunningOrDeactivated : Bool) : Bool := !timerRunningOrDeactivated

/-- Optionally no automatic request for the same APN and PDN type in a new equivalent PLMN when
no Re-attempt indicator was included. -/
@[req "REQ-24301-6.5.1.4.3-028"]
def mayRefrainInEquivalentPlmn (cause : Nat) (indicatorIncluded newPlmnEquivalent : Bool) : Bool :=
  [8, 27, 32, 33].contains cause && !indicatorIncluded && newPlmnEquivalent

/-- Inter-system change: in the HPLMN or an equivalent home PLMN the UE applies the configured
SM_RetryAtRATChange value. -/
@[req "REQ-24301-6.5.1.4.3-029"]
def usesRetryAtRatChange (inHomeOrEhplmn configured : Bool) : Bool := inHomeOrEhplmn && configured

/-- Scope of back-off timers when the Re-attempt indicator forbids a re-attempt in an equivalent
PLMN: timers per combination of an equivalent PLMN and the APN, started or deactivated by value. -/
inductive TimerScope where
  | currentPlmnOnly
  | allEquivalentPlmns
  deriving DecidableEq, Repr

@[req "REQ-24301-6.5.1.4.3-030" "REQ-24301-6.5.1.4.3-031" "REQ-24301-6.5.1.4.3-032"]
def timerScopeAndRats (ri : Option ReattemptIndicator) : TimerScope × Bool :=
  match ri with
  | some r => if r.equivalentPlmnAllowed then (.currentPlmnOnly, false)
              else (.allEquivalentPlmns, r.otherRatAllowed)
  | none => (.currentPlmnOnly, false)

/-- No request after an inter-system change to S1 mode while S1 re-attempt is not allowed. -/
@[req "REQ-24301-6.5.1.4.3-033" "REQ-24301-6.5.1.4.3-034"]
def blockedAfterChangeToS1 (s1NotAllowed : Bool) : BlockEnd :=
  if s1NotAllowed then .timerExpiryOrSwitchOffOrUsim else .none

/-- Several timers started in N1 mode with S1 not allowed: blocked until all expire; if one was
deactivated: until switch off or USIM removal. -/
@[req "REQ-24301-6.5.1.4.3-035" "REQ-24301-6.5.1.4.3-036"]
def blockedWithMultipleTimers (timersStarted : Nat) (anyDeactivated : Bool) : BlockEnd :=
  if anyDeactivated then .switchOffOrUsim
  else if timersStarted > 1 then .timerExpiryOrSwitchOffOrUsim else .none

/-- Cause #28: the timers and the Re-attempt indicator are ignored and the UE may send another
request with another PDN type. -/
@[req "REQ-24301-6.5.1.4.3-037" "REQ-24301-6.5.1.4.3-038"]
def unknownPdnType (cause : Nat) (pdnTypeIncluded : Bool) : Bool × Bool :=
  (cause == 28 && pdnTypeIncluded, cause == 28 && pdnTypeIncluded)

/-- IP type causes: the back-off timer is ignored. -/
@[req "REQ-24301-6.5.1.4.3-039"]
def ignoresBackoffForIpTypeCauses (cause : Nat) : Bool := ipTypeCauses.contains cause

/-- No automatic request for another PDN type until a new PLMN (subject to the Re-attempt
indicator), a new PLMN outside the previously equivalent list, switch off, or USIM removal. -/
@[req "REQ-24301-6.5.1.4.3-040" "REQ-24301-6.5.1.4.3-041" "REQ-24301-6.5.1.4.3-042" "REQ-24301-6.5.1.4.3-043"]
def pdnTypeBlockEnds (newPlmn : Bool) (ri : Option ReattemptIndicator) (notInOldEplmnList switchedOff : Bool) :
    Bool :=
  (newPlmn && (ri.map (·.equivalentPlmnAllowed)).getD true) || (newPlmn && notInOldEplmnList) || switchedOff

@[req "REQ-24301-6.5.1.4.3-044"]
def pdnTypeBlockEndsUsim (usimRemoved : Bool) : Bool := usimRemoved

/-- The same conditions apply to a new attach with the PDN CONNECTIVITY REQUEST. -/
@[req "REQ-24301-6.5.1.4.3-045" "REQ-24301-6.5.1.4.3-046" "REQ-24301-6.5.1.4.3-047" "REQ-24301-6.5.1.4.3-048"]
def attachPdnTypeBlockEnds (newPlmn : Bool) (ri : Option ReattemptIndicator) (notInOldEplmnList switchedOff : Bool) :
    Bool :=
  pdnTypeBlockEnds newPlmn ri notInOldEplmnList switchedOff

@[req "REQ-24301-6.5.1.4.3-049"]
def attachPdnTypeBlockEndsUsim (usimRemoved : Bool) : Bool := usimRemoved

/-- The RATC bit of the Re-attempt indicator is ignored for the IP type causes and for #66. -/
@[req "REQ-24301-6.5.1.4.3-050" "REQ-24301-6.5.1.4.3-073"]
def ignoresRatcBit (cause : Nat) : Bool := ipTypeCauses.contains cause || cause == 66

/-- Optionally, without a Re-attempt indicator, no automatic request with the same PDN type in a
new equivalent PLMN. -/
@[req "REQ-24301-6.5.1.4.3-051" "REQ-24301-6.5.1.4.3-074"]
def mayRefrainForIpTypeCauses (cause : Nat) (indicatorIncluded newPlmnEquivalent : Bool) : Bool :=
  (ipTypeCauses.contains cause || cause == 66) && !indicatorIncluded && newPlmnEquivalent

/-- Cause #65: the maximum number of EPS bearer contexts is the number of active contexts, and the
timers and the Re-attempt indicator are ignored. -/
@[req "REQ-24301-6.5.1.4.3-052" "REQ-24301-6.5.1.4.3-053"]
def maxBearersDetermined (cause activeContexts : Nat) : Option Nat := if cause == 65 then some activeContexts else none

/-- The determination is cleared at switch off, USIM removal or a change of the "15 bearers" bit;
it may be cleared at registration with a new PLMN. -/
@[req "REQ-24301-6.5.1.4.3-054" "REQ-24301-6.5.1.4.3-055"]
def clearsMaxBearers (switchedOffOrUsimRemoved bitChanged newPlmnRegistration : Bool) : Bool × Bool :=
  (switchedOffOrUsimRemoved || bitChanged, newPlmnRegistration)

/-- Cause #66, stand-alone request without a back-off timer. -/
@[req "REQ-24301-6.5.1.4.3-056" "REQ-24301-6.5.1.4.3-057" "REQ-24301-6.5.1.4.3-058"]
def cause66NoBackoff (standalone : Bool) (ie : BackoffIe) (ri : Option ReattemptIndicator) :
    Option TimerScope :=
  if standalone && ie == .absent then
    (match ri with
     | some r => if r.equivalentPlmnAllowed then some .currentPlmnOnly else some .allEquivalentPlmns
     | none => some .currentPlmnOnly)
  else none

/-- Cause #66, stand-alone request with a back-off timer: a nonzero value starts the timer, a
deactivated one blocks until switch off, a zero value lets the UE send again. -/
@[req "REQ-24301-6.5.1.4.3-059" "REQ-24301-6.5.1.4.3-060" "REQ-24301-6.5.1.4.3-061" "REQ-24301-6.5.1.4.3-062"]
def cause66WithBackoff (standalone : Bool) (ie : BackoffIe) : Decision :=
  if !standalone then {}
  else match ie with
    | .value => { startsTimer := true, blockEnd := .timerExpiryOrSwitchOffOrUsim }
    | .deactivated => { blockEnd := .switchOffOrUsim }
    | .zero => { mayResend := true }
    | .absent => {}

/-- Cause #66, request with the ATTACH REQUEST. -/
@[req "REQ-24301-6.5.1.4.3-063" "REQ-24301-6.5.1.4.3-064" "REQ-24301-6.5.1.4.3-065"]
def cause66Attach (withAttach integrity : Bool) : Decision :=
  if !withAttach then {}
  else if !integrity then
    { startsTimer := true, randomValue := true, blockEnd := .timerExpiryOrSwitchOffOrUsim }
  else {}

/-- Protected ATTACH REJECT for #66 with a Back-off timer value IE. -/
@[req "REQ-24301-6.5.1.4.3-066" "REQ-24301-6.5.1.4.3-067" "REQ-24301-6.5.1.4.3-068"]
def cause66AttachProtected (ie : BackoffIe) : Decision :=
  match ie with
  | .value => { startsTimer := true, blockEnd := .timerExpiryOrSwitchOffOrUsim }
  | .deactivated => { blockEnd := .switchOffOrUsim }
  | .zero => { proceedsAsAttachAbnormalD := true }
  | .absent => {}

/-- Protected ATTACH REJECT for #66 without a Back-off timer value IE. -/
@[req "REQ-24301-6.5.1.4.3-069" "REQ-24301-6.5.1.4.3-070"]
def cause66AttachProtectedNoBackoff (ie : BackoffIe) (ri : Option ReattemptIndicator) :
    Option TimerScope :=
  if ie != .absent then none
  else match ri with
    | some r => if r.equivalentPlmnAllowed then some .currentPlmnOnly else some .allEquivalentPlmns
    | none => some .currentPlmnOnly

/-- In the cases where the Re-attempt indicator forbids equivalent PLMNs the timers are also
started, or deactivated, for each combination of an equivalent PLMN and the APN. -/
@[req "REQ-24301-6.5.1.4.3-071" "REQ-24301-6.5.1.4.3-072"]
def equivalentPlmnTimers (ie : BackoffIe) (equivalentNotAllowed : Bool) : Option Bool :=
  if !equivalentNotAllowed then none
  else match ie with
    | .value => some true
    | .deactivated => some false
    | _ => none

/-- Cause #54: the timers and the Re-attempt indicator are ignored and the request type of the
next request is "initial request". -/
@[req "REQ-24301-6.5.1.4.3-075" "REQ-24301-6.5.1.4.3-076" "REQ-24301-6.5.1.4.3-077"]
def cause54NextRequestType (cause : Nat) : Option RequestType :=
  if cause == 54 then some .initialRequest else none

/-- UAS services: a failed service level authentication makes the UE consider the UUAA procedure
failed and stop establishing PDN connections for UAS services. -/
@[req "REQ-24301-6.5.1.4.3-078"]
def uuaaFailed (supportsUas forUas containerPresent slarNotSuccessful : Bool) : Bool :=
  supportsUas && forUas && containerPresent && slarNotSuccessful

end FiveGLean.TS24301.Pdn
