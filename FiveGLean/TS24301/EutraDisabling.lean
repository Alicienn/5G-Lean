/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clause 4.5: disabling and re-enabling of the UE's E-UTRA capability

Computable model of the conditions under which the UE disables its E-UTRA capability, of what it
does afterwards and of when it enables it again. Every `@[req]` declaration cites at most four
requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Eutra

open FiveGLean.Spec

/-! ## Disabling -/

/-- The UE disables only in EMM-IDLE mode. -/
def mayDisable (idle : Bool) : Bool := idle

/-- With N1 and S1 modes the access to the 5GCN via E-UTRA is not affected. -/
def fiveGcViaEutra (allowed _eutraDisabled : Bool) : Bool := allowed

/-- Why the capability was disabled. -/
inductive Reason where
  | imsVoiceUnavailable
  | detachEpsOnly
  | cause14
  | attemptCounter
  | other
  deriving DecidableEq, Repr

/-- What the UE does after disabling, when not redirected to the 5GCN. -/
inductive Plan where
  | otherRatOfEquivalentPlmn
  | plmnSelection (mayReenable : Bool)
  | reenableBothModes
  | reenableEutra
  | mayReenableEutra
  deriving DecidableEq, Repr

/-- When the disabling is not due to a required redirection: another access technology if one is
found and the UE has a registered PLMN, else a PLMN selection, which may re-enable unless the
detach for EPS services caused the disabling. -/
@[req "REQ-24301-4.5-006"]
def planAfter (redirectionRequired otherRatFound registeredPlmn : Bool) (reason : Reason) :
    Option Plan :=
  if redirectionRequired then none
  else if otherRatFound && registeredPlmn then some .otherRatOfEquivalentPlmn
  else some (.plmnSelection (decide (reason ≠ .detachEpsOnly)))

/-- The other access technologies. -/
inductive Rat where
  | geran
  | utran
  | ngRan
  deriving DecidableEq, Repr

/-- An access technology of some PLMN that the UE could move to. -/
structure Candidate where
  rat : Rat
  registeredOrEquivalentPlmn : Bool
  restricted : Bool
  deriving DecidableEq, Repr

/-- When the disabling is not due to a required redirection to the 5GCN, the access technology
taken instead of E-UTRA: not restricted, of the registered or an equivalent PLMN, and NG-RAN only
while the N1 mode capability is not disabled. -/
@[req "REQ-24301-4.5-004"]
def selectInstead (redirectionRequired n1Disabled : Bool) (candidates : List Candidate) :
    Option Candidate :=
  if redirectionRequired then none
  else candidates.find? fun c =>
    c.registeredOrEquivalentPlmn && !c.restricted && (c.rat != .ngRan || !n1Disabled)

/-- What remains when no such access technology is found. -/
inductive Fallback where
  | plmnSelection
  | otherRatOfChosenPlmn
  deriving DecidableEq, Repr

/-- When the disabling is not due to a required redirection: without another access technology of
those PLMNs, or without a registered PLMN, a PLMN selection or, as an implementation option,
another access technology of the chosen PLMN. -/
@[req "REQ-24301-4.5-005"]
def fallbacks (redirectionRequired otherRatFound registeredPlmn : Bool) : List Fallback :=
  if !redirectionRequired && (!otherRatFound || !registeredPlmn) then
    [.plmnSelection, .otherRatOfChosenPlmn]
  else []

/-- With no allowed combination at all: re-enable both modes, re-enable E-UTRA, or possibly
re-enable. -/
@[req "REQ-24301-4.5-007", req "REQ-24301-4.5-008", req "REQ-24301-4.5-009"]
def planWithoutAlternative (reason : Reason) (supportsN1 n1Disabled : Bool) : Plan :=
  if reason = .imsVoiceUnavailable then
    if n1Disabled then .reenableBothModes
    else if !supportsN1 then .reenableEutra else .mayReenableEutra
  else .mayReenableEutra

/-- After re-enabling and staying, the UE may periodically search for non-EPS services. -/
def mayScanForNonEps (reenabledAndStayed : Bool) : Bool := reenabledAndStayed

/-! ## Redirection to the 5GCN -/

/-- Actions upon reject cause #31. -/
inductive Redirect where
  | searchCell5gc
  | selectCoreNetwork
  | campAndWait
  deriving DecidableEq, Repr

/-- Without an indication of a suitable 5GCN cell the UE searches one; with it, it selects the
5GCN. -/
def onRedirection (cellConnected supportsCiot : Bool) : Redirect :=
  if cellConnected && supportsCiot then .selectCoreNetwork else .searchCell5gc

/-- What a UE may do when the timer of the implementation option expires. -/
inductive AfterExpiry where
  | keepDisabled
  | reenable
  | reenableAndProceed
  deriving DecidableEq, Repr

/-- The implementation option when no suitable 5GCN cell is found. -/
structure CampOnEpc where
  remainOnEpcCell : Bool
  timerStarted : Bool
  emmState : String
  choicesAtExpiry : List AfterExpiry
  deriving DecidableEq, Repr

/-- After reject cause #31, without a suitable cell connected to the 5GCN that supports the CIoT
optimizations of the UE, in NB-S1 as in WB-S1 mode: the UE that takes the option stays camped on
the EPC cell in limited service and may start a timer; only if it was started, at its expiry the
UE may re-enable E-UTRA and proceed with the appropriate EMM procedure. -/
@[req "REQ-24301-4.5-012", req "REQ-24301-4.5-013"]
def onNoSuitableCell (cause : Nat) (suitableCellFound takesOption startsTimer timerExpired : Bool) :
    Option CampOnEpc :=
  if cause == 31 && !suitableCellFound && takesOption then
    some { remainOnEpcCell := true, timerStarted := startsTimer,
           emmState := "EMM-REGISTERED.LIMITED-SERVICE",
           choicesAtExpiry :=
             if startsTimer && timerExpired then [.keepDisabled, .reenable, .reenableAndProceed]
             else [] }
  else none

/-! ## Re-enabling at PLMN selection, handover and configuration -/

/-- Re-enable at PLMN selection unless a detach for EPS services caused the disabling or it was
already re-enabled. -/
@[req "REQ-24301-4.5-014", req "REQ-24301-4.5-015", req "REQ-24301-4.5-016"]
def reenablesAtSelection (reason : Reason) (alreadyReenabled : Bool) : Bool :=
  reason ≠ .detachEpsOnly && !alreadyReenabled

/-- After a handover to a new PLMN that is neither equivalent nor memorized the UE re-enables
once the connection is released. -/
@[req "REQ-24301-4.5-017"]
def reenablesAfterHandover (newPlmn equivalent memorized : Bool) (reason : Reason)
    (connectionReleased : Bool) : Bool :=
  newPlmn && !equivalent && !memorized && reason ≠ .detachEpsOnly && connectionReleased

/-- UE memory of the PLMNs in which E-UTRA was disabled. -/
structure Memory where
  plmns : List Nat := []
  disabled : Bool := false
  deriving DecidableEq, Repr

/-- The PLMN in which E-UTRA is disabled is memorized. -/
@[req "REQ-24301-4.5-039"]
def memorize (m : Memory) (plmn : Nat) : Memory := { m with plmns := plmn :: m.plmns }

/-- The memory after a PLMN selection and the PLMNs it leaves as E-UTRA candidates. -/
structure Selectable where
  memory : Memory
  eutraCandidates : List Nat
  deriving DecidableEq, Repr

/-- A UE that had disabled E-UTRA for lack of IMS voice and CS fallback, and re-enables it at a
PLMN selection, memorizes the PLMN and uses that memory in later selections. -/
@[req "REQ-24301-4.5-018"]
def reenableAtSelection (m : Memory) (noImsVoiceNoCsfb reenabled : Bool) (plmn : Nat)
    (plmns : List Nat) : Selectable :=
  let m' := if noImsVoiceNoCsfb && reenabled then memorize m plmn else m
  { memory := m', eutraCandidates := plmns.filter fun p => p ∉ m'.plmns }

/-- Disabling for EMM cause #15 with "E-UTRAN not allowed", when configured. -/
@[req "REQ-24301-4.5-020"]
def onCause15 (m : Memory) (supported enabled : Bool) (cause : Nat) (eutranNotAllowed : Bool)
    (plmn : Nat) : Memory :=
  if supported && enabled && cause = 15 && eutranNotAllowed then
    { memorize m plmn with disabled := true }
  else m

/-! ## Staying in another mode -/

/-- What the UE does to stay in A/Gb or Iu mode. -/
structure StayInGsm where
  eutraDisabled : Bool
  epcBitInAttach : Bool
  epcBitInRau : Bool
  accessStratumTold : Bool
  deriving DecidableEq, Repr

/-- A UE with A/Gb or Iu mode and S1 mode that needs to stay in the former disables E-UTRA, uses
the same EPC bit in attach and routing area update and tells the access stratum. -/
@[req "REQ-24301-4.5-021", req "REQ-24301-4.5-023", req "REQ-24301-4.5-024"]
def stayInGsm (supportsGsmAndS1 needsToStay epcBit : Bool) : Option StayInGsm :=
  if supportsGsmAndS1 && needsToStay then
    some { eutraDisabled := true, epcBitInAttach := epcBit, epcBitInRau := epcBit,
           accessStratumTold := true }
  else none

/-- The two messages of GERAN and UTRAN that carry these capability bits. -/
inductive GsmMessage where
  | attachRequest
  | routingAreaUpdateRequest
  deriving DecidableEq, Repr

/-- The E-UTRA related capability bits of the two messages: MS Radio Access capability, Mobile
Station Classmark 3, and the PS inter-RAT handover and ISR bits of the MS network capability. -/
structure GsmCapabilityBits where
  eutraRadioAccess : Bool
  eutraClassmark3 : Bool
  psHandoverToEutran : Bool
  isr : Bool
  deriving DecidableEq, Repr

/-- The bits that the UE puts in an ATTACH REQUEST or ROUTING AREA UPDATE REQUEST: while it stays
in A/Gb or Iu mode and has selected GERAN or UTRAN, none of the E-UTRA related ones is set. -/
@[req "REQ-24301-4.5-022"]
def capabilityBitsSent (needsToStay selectedGeranOrUtran : Bool) (_message : GsmMessage)
    (supported : GsmCapabilityBits) : GsmCapabilityBits :=
  if needsToStay && selectedGeranOrUtran then ⟨false, false, false, false⟩ else supported

/-- What the UE does to stay in N1 mode. -/
structure StayInN1 where
  eutraDisabled : Bool
  s1ModeSupportedBit : Bool
  includesS1NetworkCapability : Bool
  accessStratumTold : Bool
  deriving DecidableEq, Repr

/-- A UE with N1 and S1 modes that needs to stay in N1 mode disables E-UTRA, declares no S1 mode
in the REGISTRATION REQUEST and tells the access stratum. -/
@[req "REQ-24301-4.5-025", req "REQ-24301-4.5-026", req "REQ-24301-4.5-027",
  req "REQ-24301-4.5-028"]
def stayInN1 (supportsN1AndS1 needsToStay : Bool) : Option StayInN1 :=
  if supportsN1AndS1 && needsToStay then
    some { eutraDisabled := true, s1ModeSupportedBit := false,
           includesS1NetworkCapability := false, accessStratumTold := true }
  else none

/-- How a UE in EMM-CONNECTED mode leaves E-UTRAN. -/
inductive Leave where
  | waitForBearerRelease
  | releaseLocallyAndIdle
  deriving DecidableEq, Repr

/-- The departure from E-UTRAN: whether a detach is performed, and what a connected UE does before
it selects the other access technology. -/
structure Departure where
  performsDetach : Bool
  beforeSelecting : Option Leave
  deriving DecidableEq, Repr

/-- No detach is performed; a connected UE waits for the radio bearer of a persistent context
unless it is detaching, and otherwise releases the connection locally first. -/
@[req "REQ-24301-4.5-029", req "REQ-24301-4.5-030", req "REQ-24301-4.5-031"]
def leaveForOtherRat (connected persistentBearer detaching : Bool) : Departure :=
  { performsDetach := false
    beforeSelecting :=
      if connected then
        some (if persistentBearer && !detaching then .waitForBearerRelease
          else .releaseLocallyAndIdle)
      else none }

/-! ## Enabling again -/

/-- Events that may enable the capability. -/
inductive Event where
  | reattachRequested
  | powerCycle
  | usimRemoved
  | csPsModeChange
  | psModeChange
  deriving DecidableEq, Repr

/-- After a detach for EPS services only, an attach request of the upper layers enables. -/
@[req "REQ-24301-4.5-032"]
def enablesAfterDetach (reason : Reason) (e : Event) : Bool :=
  reason == .detachEpsOnly && e == .reattachRequested

/-- After cause #14, a power cycle or the removal of the USIM enables. -/
@[req "REQ-24301-4.5-033"]
def enablesAfterCause14 (reason : Reason) (e : Event) : Bool :=
  reason == .cause14 && (e == .powerCycle || e == .usimRemoved)

/-- For any other reason: a change from mode 1 to mode 2 of operation, a power cycle or the
removal of the USIM. -/
@[req "REQ-24301-4.5-034", req "REQ-24301-4.5-035", req "REQ-24301-4.5-036",
  req "REQ-24301-4.5-037"]
def enablesOtherwise (reason : Reason) (e : Event) : Bool :=
  reason != .detachEpsOnly && reason != .cause14 &&
    (e == .csPsModeChange || e == .psModeChange || e == .powerCycle || e == .usimRemoved)

/-- State of the UE in the other system when the timer expires. -/
inductive Other where
  | gsmIdle
  | rrConnected
  | iuPsOnly
  | n1Idle
  | n1Connected
  deriving DecidableEq, Repr

/-- What happens on expiry of the enabling timer. -/
inductive OnExpiry where
  | enable
  | delayUntilRelease
  | mayAbortThenEnable
  deriving DecidableEq, Repr

/-- Enable when idle, delay while connected, and the UE may abort an Iu PS connection. -/
@[req "REQ-24301-4.5-040", req "REQ-24301-4.5-041", req "REQ-24301-4.5-042",
  req "REQ-24301-4.5-043"]
def onTimerExpiry : Other → OnExpiry
  | .gsmIdle | .n1Idle => .enable
  | .iuPsOnly => .mayAbortThenEnable
  | .rrConnected | .n1Connected => .delayUntilRelease

/-- After the expiry of the timer in 5GMM-CONNECTED mode: the enabling is delayed until the N1 NAS
signalling connection is released. -/
@[req "REQ-24301-4.5-044"]
def afterExpiryInN1Connected (signallingReleased : Bool) : OnExpiry :=
  if signallingReleased then .enable else .delayUntilRelease

/-- Enabling removes the PLMN from the memorized ones. -/
@[req "REQ-24301-4.5-045"]
def enable (m : Memory) (plmn : Nat) : Memory :=
  { plmns := m.plmns.filter (· != plmn), disabled := false }

/-- For an emergency or RLOS attempt in a PLMN disabled by the attempt counters the UE may
enable. -/
@[req "REQ-24301-4.5-046"]
def mayEnableForEmergency (reason : Reason) (emergencyOrRlos : Bool) : Bool :=
  reason = .attemptCounter && emergencyOrRlos

/-- With "No E-UTRA Disabling In 5GS" enabled, selecting an NG-RAN cell of such a PLMN enables. -/
@[req "REQ-24301-4.5-048"]
def enablesOnNr (supported configured : Bool) (reason : Reason) (selectsNgRan : Bool) : Bool :=
  supported && configured && reason = .attemptCounter && selectsNgRan

/-! ## Properties -/

/-- After cause #14 a mode change does not enable E-UTRA. -/
theorem cause14_only_power_or_usim :
    enablesAfterCause14 .cause14 .csPsModeChange = false ∧
      enablesAfterCause14 .cause14 .psModeChange = false :=
  ⟨rfl, rfl⟩

end FiveGLean.TS24301.Eutra
