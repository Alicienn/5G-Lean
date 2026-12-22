/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.PdnConnectivityReject

/-!
# TS 24.301 clause 6.5.4: UE requested bearer resource modification

Computable model of the bearer resource modification procedure: preconditions (6.5.4.1), the
BEARER RESOURCE MODIFICATION REQUEST content (6.5.4.2), acceptance (6.5.4.3), the checks of the
TFT by the network and the reject (6.5.4.4.1), the handling of ESM cause #26 with timer T3396
(6.5.4.4.2), the other causes with their back-off timer (6.5.4.4.3) and the abnormal cases
(6.5.4.5, 6.5.4.6). The back-off effects reuse the vocabulary of the PDN connectivity reject
(`BackoffIe`, `BlockEnd`, `Decision`). Every `@[req]` declaration cites at most four requirements,
all of which it encodes.
-/

namespace FiveGLean.TS24301.BearerMod

open FiveGLean.Spec
open FiveGLean.TS24301.Pdn (BackoffIe BlockEnd Decision ReattemptIndicator PtiState)

/-! ## 6.5.4.1 and 6.5.4.2 Initiation -/

/-- No modification of bearer resources for the PDN connection for emergency bearer services. -/
@[req "REQ-24301-6.5.4.1-001"]
def mayRequestModification (emergencyPdn : Bool) : Bool := !emergencyPdn

/-- A change of 3GPP PS data off status is sent even if T3396 or the back-off timer runs or is
deactivated. -/
@[req "REQ-24301-6.5.4.1-002"]
def mayInitiateDespiteBackoff (psDataOffChange timerRunningOrDeactivated : Bool) : Bool :=
  psDataOffChange || !timerRunningOrDeactivated

/-- The UE sends the request, starts T3481 and enters PROCEDURE TRANSACTION PENDING, with the EPS
bearer identity of the traffic flow aggregate. -/
@[req "REQ-24301-6.5.4.2-001" "REQ-24301-6.5.4.2-002"]
def initiation (bearerId : Nat) : Bool × PtiState × Nat := (true, .pending, bearerId)

/-- TFT operation code of the request. -/
inductive TftOp where
  | noOp | createNew | replace | add | delete | deleteExisting
  deriving DecidableEq, Repr

/-- Intention of the UE. -/
inductive Purpose where
  | changeGbrOnly | modifyFilters | releaseResources
  deriving DecidableEq, Repr

/-- A GBR change uses "no TFT operation" with the filter identifiers; a modification uses replace
or add; a release uses delete. -/
@[req "REQ-24301-6.5.4.2-003" "REQ-24301-6.5.4.2-005" "REQ-24301-6.5.4.2-008"]
def tftOpFor (p : Purpose) (addFilters : Bool) : TftOp :=
  match p with
  | .changeGbrOnly => .noOp
  | .modifyFilters => if addFilters then .add else .replace
  | .releaseResources => .delete

/-- When the requested GBR is put in the Required traffic flow QoS IE. -/
@[req "REQ-24301-6.5.4.2-004" "REQ-24301-6.5.4.2-007" "REQ-24301-6.5.4.2-009"]
def includesRequiredQos (p : Purpose) (gbrBearer wantsGbrChange releaseAll : Bool) : Bool :=
  match p with
  | .changeGbrOnly => true
  | .modifyFilters => gbrBearer && wantsGbrChange
  | .releaseResources => gbrBearer && !releaseAll

/-- When adding filters, one existing packet filter identifier links the new filters. -/
@[req "REQ-24301-6.5.4.2-006"]
def linkingFilterCount (op : TftOp) : Nat := if op == .add then 1 else 0

/-- Header compression renegotiation, and negotiation when supported by the network. -/
@[req "REQ-24301-6.5.4.2-010" "REQ-24301-6.5.4.2-011"]
def includesHeaderCompression (renegotiate networkSupportsCpCiot networkSupportsHc : Bool) : Bool :=
  renegotiate && networkSupportsCpCiot && networkSupportsHc

/-- The PS data off status is set only if the network indicated support at activation, or the PDU
session was established in N1 mode. -/
@[req "REQ-24301-6.5.4.2-012" "REQ-24301-6.5.4.2-013" "REQ-24301-6.5.4.2-014"]
def setsPsDataOffStatus (networkIndicatedSupport establishedInN1 : Bool) : Bool :=
  networkIndicatedSupport || establishedInN1

/-- For a dedicated bearer at least one own uplink packet filter remains, or none of its own. -/
@[req "REQ-24301-6.5.4.2-015"]
def keepsUplinkFilter (ownFilters ownUplinkFilters : Nat) : Bool := ownFilters == 0 || ownUplinkFilters ≥ 1

/-- The QCI of the Required traffic flow QoS IE is the current one. -/
@[req "REQ-24301-6.5.4.2-016"]
def requiredQci (currentQci : Nat) : Nat := currentQci

/-- C2 authorization over an existing USS PDN connection. -/
structure C2Container where
  inEpco : Bool
  deviceId : Bool
  c2Payload : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-6.5.4.2-017" "REQ-24301-6.5.4.2-018" "REQ-24301-6.5.4.2-019" "REQ-24301-6.5.4.2-020"]
def c2Container (pdnForUss : Bool) : Option C2Container :=
  if pdnForUss then some { inEpco := true, deviceId := true, c2Payload := true } else none

/-- A UE policy container with the UE STATE INDICATION, and the URSP provisioning indicator. -/
@[req "REQ-24301-6.5.4.2-021" "REQ-24301-6.5.4.2-022"]
def includesPolicyContent (providesUePolicy releasesUrspBearer : Bool) : Bool × Bool :=
  (providesUePolicy, releasesUrspBearer)

/-- The request may be used for the NBIFOM procedures. -/
@[req "REQ-24301-6.5.4.2-023"]
def mayUseForNbifom (nbifom : Bool) : Bool := nbifom

/-- Content of a Traffic flow aggregate IE that carries no information. -/
structure EmptyTft where
  length : Nat
  opCode : Nat
  eBit : Bool
  filterCount : Nat
  bearerId : Nat
  deriving DecidableEq, Repr

@[req "REQ-24301-6.5.4.2-024" "REQ-24301-6.5.4.2-025" "REQ-24301-6.5.4.2-026" "REQ-24301-6.5.4.2-027"]
def emptyTftHeader (defaultBearerId : Nat) : EmptyTft :=
  { length := 1, opCode := 0, eBit := false, filterCount := 0, bearerId := defaultBearerId }

@[req "REQ-24301-6.5.4.2-028" "REQ-24301-6.5.4.2-029"]
def emptyTftBearer (t : EmptyTft) : Nat × Nat := (t.filterCount, t.bearerId)

/-! ## 6.5.4.3 Accepted by the network -/

/-- Procedure the MME starts on acceptance. -/
inductive NetworkProcedure where
  | activateDedicated | modify | deactivate
  deriving DecidableEq, Repr

@[req "REQ-24301-6.5.4.3-001" "REQ-24301-6.5.4.3-002"]
def acceptedProcedure (needsNewBearer releasesBearer headerCompressionOnly : Bool) : NetworkProcedure :=
  if headerCompressionOnly then .modify
  else if needsNewBearer then .activateDedicated
  else if releasesBearer then .deactivate
  else .modify

/-- A release leaving only uplink filters may lead to deactivation of the bearer. -/
@[req "REQ-24301-6.5.4.3-003"]
def mayDeactivate (onlyUplinkFiltersLeft : Bool) : Bool := onlyUplinkFiltersLeft

/-- A network request with the same PTI stops T3481 and ends the transaction; the PTI should not
be released at once. -/
@[req "REQ-24301-6.5.4.3-004" "REQ-24301-6.5.4.3-005"]
def onNetworkRequest (ptiMatches : Bool) : Option (PtiState × Bool) :=
  if ptiMatches then some (.inactive, true) else none

/-- A dedicated activation uses an unused EPS bearer identity; the clause for each request type
then applies. -/
@[req "REQ-24301-6.5.4.3-006" "REQ-24301-6.5.4.3-007" "REQ-24301-6.5.4.3-008" "REQ-24301-6.5.4.3-009"]
def handlingClause (p : NetworkProcedure) (bearerIdInUse : Bool) : Option String :=
  match p with
  | .activateDedicated => if bearerIdInUse then none else some "6.4.2"
  | .modify => some "6.4.3"
  | .deactivate => some "6.4.4"

/-- After a new dedicated bearer, the network may delete the replaced filters of the old bearer,
with the PTI "no procedure transaction identity assigned". -/
@[req "REQ-24301-6.5.4.3-010" "REQ-24301-6.5.4.3-011"]
def cleanupModification (newBearerActivated : Bool) : Option Nat :=
  if newBearerActivated then some 0 else none

/-! ## 6.5.4.4.1 Reject and TFT checks by the network -/

/-- Network content of a reject. -/
@[req "REQ-24301-6.5.4.4.1-001" "REQ-24301-6.5.4.4.1-002"]
def rejectContent (cannotAccept : Bool) (pti cause : Nat) : Option (Nat × Nat) :=
  if cannotAccept then some (pti, cause) else none

/-- LIPA and SIPTO at the local network PDN connections: #60; an unavailable TFT is rejected. -/
@[req "REQ-24301-6.5.4.4.1-003" "REQ-24301-6.5.4.4.1-004"]
def rejectForConnection (lipaOrSipto tftAvailable : Bool) : Option (Option Nat) :=
  if lipaOrSipto then some (some 60) else if !tftAvailable then some none else none

/-- Semantic errors in TFT operations (case a). -/
inductive OpError where
  | unknownOperation   -- case 1
  | defaultWithoutTft  -- case 2
  | deleteWouldEmpty   -- case 3
  deriving DecidableEq, Repr

/-- What the network does after checking the TFT. -/
inductive TftOutcome where
  | reject (cause : Nat)
  | proceed (op : TftOp)
  | removeDefaultTft
  | deleteTftThenDeactivate
  deriving DecidableEq, Repr

/-- Case 1 is rejected with #41; case 2 becomes "delete existing TFT" for a delete and "create new
TFT" for a replace or add. -/
@[req "REQ-24301-6.5.4.4.1-005" "REQ-24301-6.5.4.4.1-006" "REQ-24301-6.5.4.4.1-007"]
def semanticOpOutcome (e : OpError) (op : TftOp) : Option TftOutcome :=
  match e with
  | .unknownOperation => some (.reject 41)
  | .defaultWithoutTft => some (.proceed (if op == .delete then .deleteExisting else .createNew))
  | .deleteWouldEmpty => none

/-- Case 3: for a dedicated bearer the TFT is deleted and the bearer deactivated; for the default
bearer the TFT is removed. -/
@[req "REQ-24301-6.5.4.4.1-008" "REQ-24301-6.5.4.4.1-009" "REQ-24301-6.5.4.4.1-010"]
def deleteWouldEmptyOutcome (dedicatedBearer : Bool) : TftOutcome :=
  if dedicatedBearer then .deleteTftThenDeactivate else .removeDefaultTft

/-- Syntactical errors in TFT operations (case b). -/
inductive OpSyntaxError where
  | emptyFilterList | noOpWithFilters | replaceMissing | deleteMissing | otherCoding | noOpEmptyParameters
  deriving DecidableEq, Repr

/-- A replace of a missing filter is turned into an add, a delete of a missing one is processed;
the other syntactical errors of TFT operations give #42. -/
@[req "REQ-24301-6.5.4.4.1-011" "REQ-24301-6.5.4.4.1-012" "REQ-24301-6.5.4.4.1-013"]
def syntaxOpOutcome : OpSyntaxError → TftOutcome
  | .replaceMissing => .proceed .add
  | .deleteMissing => .proceed .delete
  | _ => .reject 42

/-- Semantic errors in packet filters give #44. -/
@[req "REQ-24301-6.5.4.4.1-014"]
def semanticFilterCause : Nat := 44

/-- Duplicate precedence values: filters of dedicated bearers are deleted and those bearers
deactivated; a default bearer filter releases the PDN connection (detach "re-attach required" for
the last connection without EMM-REGISTERED without PDN connection). -/
structure PrecedenceResolution where
  deletesOldFilters : Bool := false
  deactivatesDedicated : Bool := false
  releasesPdnConnection : Bool := false
  detachReattach : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-24301-6.5.4.4.1-015" "REQ-24301-6.5.4.4.1-016"]
def duplicatePrecedenceDedicated (processedOk : Bool) : PrecedenceResolution :=
  { deletesOldFilters := processedOk, deactivatesDedicated := processedOk }

@[req "REQ-24301-6.5.4.4.1-017" "REQ-24301-6.5.4.4.1-018"]
def duplicatePrecedenceDefault (lastPdn emmRegWithoutPdnSupported : Bool) : PrecedenceResolution :=
  { releasesPdnConnection := true, detachReattach := lastPdn && !emmRegWithoutPdnSupported }

/-- Other syntactical errors in packet filters give #45. -/
@[req "REQ-24301-6.5.4.4.1-019"]
def syntaxFilterCause : Nat := 45

/-- A Back-off timer value IE may be included; #26 is not used for APN based congestion control. -/
@[req "REQ-24301-6.5.4.4.1-020" "REQ-24301-6.5.4.4.1-021"]
def rejectCauseAllowed (cause : Nat) (apnCongestionControl : Bool) : Bool := !(cause == 26 && apnCongestionControl)

/-- The Re-attempt indicator may accompany a back-off timer for causes other than #26. -/
@[req "REQ-24301-6.5.4.4.1-022" "REQ-24301-6.5.4.4.1-023" "REQ-24301-6.5.4.4.1-024"]
def mayIncludeReattempt (cause : Nat) (backoffIncluded : Bool) : Bool := backoffIncluded && cause != 26

/-- On receipt the UE stops T3481, releases the traffic flow aggregate description and enters
PROCEDURE TRANSACTION INACTIVE. -/
@[req "REQ-24301-6.5.4.4.1-025"]
def onReject : Bool × Bool × PtiState := (true, true, .inactive)

/-! ## 6.5.4.4.2 ESM cause #26 -/

@[req "REQ-24301-6.5.4.4.2-001"]
def ignoresReattemptFor26 (cause : Nat) (backoffIncluded : Bool) : Bool := cause == 26 && backoffIncluded

/-- Nonzero value: T3396 is stopped for the APN and restarted, blocking requests for the APN. -/
@[req "REQ-24301-6.5.4.4.2-002" "REQ-24301-6.5.4.4.2-003"]
def t3396ForApn (ie : BackoffIe) : Decision :=
  if ie == .value then { startsTimer := true, blockEnd := .timerExpiryOrSwitchOffOrUsim } else {}

/-- The timer for no APN, when the UE did not provide an APN. -/
@[req "REQ-24301-6.5.4.4.2-004" "REQ-24301-6.5.4.4.2-005"]
def t3396ForNoApn (ie : BackoffIe) (apnProvided emergencyRequest : Bool) : Decision :=
  if ie == .value && !apnProvided && !emergencyRequest then
    { startsTimer := true, blockEnd := .timerExpiryOrSwitchOffOrUsim }
  else {}

/-- T3396 survives PLMN and system changes; deactivated T3396 blocks until switch off or USIM
removal, also for no APN. -/
@[req "REQ-24301-6.5.4.4.2-006" "REQ-24301-6.5.4.4.2-007" "REQ-24301-6.5.4.4.2-008" "REQ-24301-6.5.4.4.2-009"]
def t3396Deactivated (ie : BackoffIe) : Decision × Bool :=
  (if ie == .deactivated then { blockEnd := .switchOffOrUsim } else {}, true)

/-- A zero value stops T3396 for the APN or for no APN and allows a new request. -/
@[req "REQ-24301-6.5.4.4.2-010" "REQ-24301-6.5.4.4.2-011"]
def t3396Zero (ie : BackoffIe) : Decision := if ie == .zero then { mayResend := true } else {}

/-- Without a back-off timer value the UE may send again (clause 6.3.5). -/
@[req "REQ-24301-6.5.4.4.2-012"]
def noBackoffResend (ie : BackoffIe) : Decision := if ie == .absent then { mayResend := true } else {}

/-- Remaining T3396 after switch off. -/
@[req "REQ-24301-6.5.4.4.2-013" "REQ-24301-6.5.4.4.2-014"]
def t3396AfterSwitchOn (t1 : Nat) (elapsed : Option Nat) : Option Nat :=
  FiveGLean.TS24301.Pdn.t3396AfterSwitchOn t1 elapsed true

/-- A dual priority UE handles session management requests as in clause 6.5.5. -/
@[req "REQ-24301-6.5.4.4.2-015" "REQ-24301-6.5.4.4.2-016"]
def dualPriorityHandling (dualPriority restarted : Bool) : Bool := dualPriority && restarted

/-! ## 6.5.4.4.3 Other ESM causes -/

@[req "REQ-24301-6.5.4.4.3-001"]
def otherCauseBackoffApplies (cause : Nat) (ie : BackoffIe) : Bool := cause != 26 && ie != .absent

@[req "REQ-24301-6.5.4.4.3-002"]
def backoffNonzero (ie : BackoffIe) : Decision :=
  if ie == .value then { startsTimer := true, blockEnd := .timerExpiryOrSwitchOffOrUsim } else {}

@[req "REQ-24301-6.5.4.4.3-003" "REQ-24301-6.5.4.4.3-004"]
def backoffDeactivatedOrZero (ie : BackoffIe) : Decision :=
  if ie == .deactivated then { blockEnd := .switchOffOrUsim }
  else if ie == .zero then { mayResend := true } else {}

@[req "REQ-24301-6.5.4.4.3-005"]
def ignoresReattemptNoBackoff (ie : BackoffIe) : Bool := ie == .absent

/-- Causes #32 and #33: SM_RetryWaitTime in the HPLMN or an equivalent home PLMN, else 12 minutes. -/
@[req "REQ-24301-6.5.4.4.3-006" "REQ-24301-6.5.4.4.3-007" "REQ-24301-6.5.4.4.3-008"]
def backoffForSubscriptionCauses (cause : Nat) (inHomeOrEhplmn : Bool) (retryWaitTime : Option Nat) :
    Option Nat :=
  if [32, 33].contains cause then
    (if inHomeOrEhplmn then retryWaitTime else none).orElse (fun _ => some 12)
  else none

/-- No back-off timer is stopped on a PLMN or system change. -/
@[req "REQ-24301-6.5.4.4.3-009"]
def backoffSurvivesChange : Bool := true

@[req "REQ-24301-6.5.4.4.3-010"]
def mayResendInNewPlmn (timerRunningOrDeactivated : Bool) : Bool := !timerRunningOrDeactivated

/-- Optionally no automatic request in a new equivalent PLMN without a Re-attempt indicator; in
the home PLMN the configured SM_RetryAtRATChange value applies. -/
@[req "REQ-24301-6.5.4.4.3-011" "REQ-24301-6.5.4.4.3-012"]
def mayRefrain (cause : Nat) (indicatorIncluded newPlmnEquivalent inHomeOrEhplmn : Bool) : Bool × Bool :=
  ([32, 33].contains cause && !indicatorIncluded && newPlmnEquivalent, inHomeOrEhplmn)

/-- Equivalent PLMN re-attempt forbidden: per combination timers, for S1 only when other modes
are allowed, otherwise for all modes. -/
@[req "REQ-24301-6.5.4.4.3-013" "REQ-24301-6.5.4.4.3-014" "REQ-24301-6.5.4.4.3-015"]
def equivalentPlmnTimers (ri : Option ReattemptIndicator) : Option Bool :=
  match ri with
  | some r => if r.equivalentPlmnAllowed then none else some r.otherRatAllowed
  | none => none

@[req "REQ-24301-6.5.4.4.3-016" "REQ-24301-6.5.4.4.3-017"]
def blockedAfterChangeToS1 (s1NotAllowed : Bool) : BlockEnd :=
  if s1NotAllowed then .timerExpiryOrSwitchOffOrUsim else .none

@[req "REQ-24301-6.5.4.4.3-018" "REQ-24301-6.5.4.4.3-019"]
def blockedWithMultipleTimers (timersStarted : Nat) (anyDeactivated : Bool) : BlockEnd :=
  FiveGLean.TS24301.Pdn.blockedWithMultipleTimers timersStarted anyDeactivated

/-! ## 6.5.4.5 Abnormal cases on the UE side -/

/-- Action on an expiry of T3481. -/
inductive T3481Action where
  | resend | abort
  deriving DecidableEq, Repr

@[req "REQ-24301-6.5.4.5-001" "REQ-24301-6.5.4.5-002"]
def onT3481Expiry (expiryCount : Nat) : T3481Action := if expiryCount ≥ 5 then .abort else .resend

/-- Release of all traffic flows of the bearer: deactivate locally, and report the status with a
tracking area update when back in E-UTRAN coverage. -/
@[req "REQ-24301-6.5.4.5-003" "REQ-24301-6.5.4.5-004"]
def afterAbortedRelease (releasedAll backInCoverage : Bool) : Bool × Bool :=
  (releasedAll, releasedAll && backInCoverage)

/-- #43: deactivate the bearer locally and stop T3481. -/
@[req "REQ-24301-6.5.4.5-005"]
def onInvalidBearerIdentity (cause : Nat) : Bool := cause == 43

/-- A DEACTIVATE EPS BEARER CONTEXT REQUEST for a bearer of the procedure ends the procedure. -/
@[req "REQ-24301-6.5.4.5-006"]
def abortsOnDeactivation (bearerInProcedure : Bool) : Bool := bearerInProcedure

/-- #31 with all flows released: local deactivation; the UE may report it with a tracking area
update. -/
@[req "REQ-24301-6.5.4.5-007" "REQ-24301-6.5.4.5-008"]
def onUnspecifiedReject (cause : Nat) (releasedAll : Bool) : Bool × Bool :=
  let local' := cause == 31 && releasedAll
  (local', local')

/-! ## 6.5.4.6 Abnormal cases on the network side -/

/-- An unknown EPS bearer identity for packet filter gives #43, other failures #30. -/
@[req "REQ-24301-6.5.4.6-001" "REQ-24301-6.5.4.6-002"]
def networkRejectCause (bearerActive gatewayRejected : Bool) : Option Nat :=
  if !bearerActive then some 43 else if gatewayRejected then some 30 else none

end FiveGLean.TS24301.BearerMod
