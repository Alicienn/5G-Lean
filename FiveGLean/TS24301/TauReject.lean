/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.TauAcceptUe

/-!
# TS 24.301 clauses 5.5.3.2.5, 5.5.3.2.5A and 5.5.3.2.5B: tracking area update not accepted

Computable model of the TRACKING AREA UPDATE REJECT: the MME choice of the EMM cause, the UE
handling of the reject (integrity protection rules, forbidden lists) and the actions per EMM
cause, expressed as a `RejectEffect` record built from small partial effects, plus the variants
for emergency bearer services and for access to RLOS. Every `@[req]` declaration cites at most
four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Tau

open FiveGLean.Spec
open FiveGLean.TS24301.Attach

/-- MME side: the EMM cause chosen for the various reject reasons. -/
inductive MmeRejectReason where
  | lipaNotAccepted
  | generalCongestion
  | nbS1OperatorBarring
  | serviceGapControl
  | n1ToS1WithoutN26
  | identityNotDerivable
  | satelliteFeederLinkUnavailable
  | disasterRoamingNotAllowed
  | outsideOperatingLocation
  | coreNetworkRedirection
  deriving DecidableEq, Repr

/-- EMM cause value for the reject reason (with the back-off timer T3346 for congestion). -/
@[req "REQ-24301-5.5.3.2.5-001" "REQ-24301-5.5.3.2.5-004"]
def mmeRejectCause : MmeRejectReason → Nat
  | .lipaNotAccepted => 10
  | .generalCongestion => 22
  | .nbS1OperatorBarring => 22
  | .serviceGapControl => 22
  | _ => 0

/-- T3346 is assigned for congestion and operator barring; for service gap control it may carry
the remaining time of T3447. -/
def mmeAssignsT3346 : MmeRejectReason → Bool
  | .generalCongestion => true
  | .nbS1OperatorBarring => true
  | .serviceGapControl => true
  | _ => false

/-- Reasons with a fixed cause: redirection #31, N1 to S1 without N26 #9, identity not derivable
#9, feeder link #83, disaster roaming #80, location #78. -/
@[req "REQ-24301-5.5.3.2.5-006" "REQ-24301-5.5.3.2.5-007" "REQ-24301-5.5.3.2.5-010" "REQ-24301-5.5.3.3.5-007"]
def mmeRejectCauseFixed : MmeRejectReason → Nat
  | .coreNetworkRedirection => 31
  | .n1ToS1WithoutN26 => 9
  | .identityNotDerivable => 9
  | .satelliteFeederLinkUnavailable => 83
  | _ => 0

@[req "REQ-24301-5.5.3.2.5-017" "REQ-24301-5.5.3.2.5-018"]
def mmeRejectCauseDisasterLocation : MmeRejectReason → Nat
  | .disasterRoamingNotAllowed => 80
  | .outsideOperatingLocation => 78
  | _ => 0

/-- An Extended EMM cause may accompany #15 for incompatible CIoT optimizations. -/
@[req "REQ-24301-5.5.3.2.5-005"]
def mayAddExtendedEmmCause (cause : Nat) (ciotIncompatible : Bool) : Bool := cause == 15 && ciotIncompatible

/-- With the current EPS security context retrievable the MME proceeds as for an accept; without
it, it may ask for the IMSI before the actions of clause 4.4.4.3. -/
def mmeSecurityContextAction (retrievable : Bool) : Bool × Bool := (retrievable, !retrievable)

/-- S&F wait time and monitoring list choices that may accompany cause #83. -/
def sfRejectParams (p : SfParams) : Bool := p.items > 0

/-- A UE that does not indicate S&F support never gets cause #83. -/
@[req "REQ-24301-5.5.3.2.5-016"]
def causeAllowedForUe (cause : Nat) (ueSupportsSf : Bool) : Bool := cause != 83 || ueSupportsSf

/-- Access technology utilization control in the reject: integrity protected, cause #15, type
"current PLMN", and the current cell technology restricted. -/
@[req "REQ-24301-5.5.3.2.5-020"]
def atucRejectCorrect (integrityProtected : Bool) (cause : Nat) (typeCurrentPlmn restrictsCurrentRat : Bool) :
    Bool :=
  integrityProtected && cause == 15 && typeCurrentPlmn && restrictsCurrentRat

/-- Disaster conditions no longer applying: #11 with a disaster return wait range, or #13. -/
def disasterEndCause (plmnForbiddenForUe : Bool) : Nat := if plmnForbiddenForUe then 11 else 13

/-- Forbidden TAIs reported when all TAIs of a satellite list are forbidden. -/
@[req "REQ-24301-5.5.3.2.5-025"]
def allTaisForbiddenReported (forbiddenForRoaming forbiddenRegional total : Nat) : Bool :=
  total > 0 && forbiddenForRoaming + forbiddenRegional == total

/-- Upon reception the UE stops T3430 and user data transmission if the message is integrity
protected or the cause is not #25; an unprotected #25 or #78 is discarded. -/
@[req "REQ-24301-5.5.3.2.5-024"]
def ueOnRejectReceived (integrityProtected : Bool) (cause : Nat) : Bool × Bool :=
  let discard := !integrityProtected && (cause == 25 || cause == 78)
  (!discard && (integrityProtected || cause != 25), discard)

/-- Forbidden TAIs in the reject are stored for the serving or equivalent PLMNs (roaming list
only when no ATUC IE is present). -/
@[req "REQ-24301-5.5.2.3.2-017" "REQ-24301-5.5.3.2.5-029" "REQ-24301-5.5.3.2.5-030"]
def rejectForbiddenTais (stored received : List (Nat × Nat)) (plmns : List Nat) (atucPresent : Bool)
    (roaming : Bool) : List (Nat × Nat) :=
  if roaming && atucPresent then stored
  else stored ++ received.filter (fun t => plmns.contains t.1 && !stored.contains t)

/-- Records of what the UE does on a reject. -/
inductive EmmSubstate where
  | deregNoImsi
  | deregNormal
  | deregPlmnSearch
  | deregLimited
  | regPlmnSearch
  | regLimited
  | regAttemptingToUpdate
  | dereg
  | unchanged
  deriving DecidableEq, Repr

inductive EuStatus where
  | eu1
  | eu2
  | eu3
  deriving DecidableEq, Repr

structure RejectEffect where
  eu : Option EuStatus := none
  deletesIdentity : Bool := false
  deletesEplmn : Bool := false
  resetsTauCounter : Bool := false
  setsTauCounter5 : Bool := false
  state : EmmSubstate := .unchanged
  usimInvalidEps : Bool := false
  usimInvalidNonEps : Bool := false
  counterGprsMax : Bool := false
  counterNonGprsMax : Bool := false
  counterPlmnMax : Bool := false
  counterPsMax : Bool := false
  legacyHandled : Bool := false
  fiveGHandled : Bool := false
  forbiddenPlmn : Bool := false
  forbiddenGprs : Bool := false
  startsT3245 : Bool := false
  storeTaiRoaming : Bool := false
  storeTaiRegional : Bool := false
  memorizeNonIntegrity : Bool := false
  plmnSelection : Bool := false
  startsAttach : Bool := false
  removeTaiFromList : Bool := false
  disableEutra : Bool := false
  neverReselectEutra : Bool := false
  searchSuitableCell : Bool := false
  deactivatesBearers : Bool := false
  deletesMappedContext : Bool := false
  selectGeranUtran : Bool := false
  /-- CS/PS mode 1 or 2: the (non-EPS) update status is U2 NOT UPDATED. -/
  csPsUpdateU2 : Bool := false
  deriving DecidableEq, Repr

/-- Context of a reject. -/
structure RejCtx where
  integrityOk : Bool := false
  singleReg : Bool := false
  supportsAgbIu : Bool := false
  emergencyPdn : Bool := false
  t3245Configured : Bool := false
  periodic : Bool := false
  csPsMode : Bool := false
  s1Only : Bool := false
  notProtected : Bool := false
  deriving DecidableEq, Repr

/-- Combine two partial effects (the first decided field wins, Booleans are or-ed). -/
def RejectEffect.merge (a b : RejectEffect) : RejectEffect :=
  { eu := a.eu.orElse (fun _ => b.eu)
    deletesIdentity := a.deletesIdentity || b.deletesIdentity
    deletesEplmn := a.deletesEplmn || b.deletesEplmn
    resetsTauCounter := a.resetsTauCounter || b.resetsTauCounter
    setsTauCounter5 := a.setsTauCounter5 || b.setsTauCounter5
    state := if a.state == .unchanged then b.state else a.state
    usimInvalidEps := a.usimInvalidEps || b.usimInvalidEps
    usimInvalidNonEps := a.usimInvalidNonEps || b.usimInvalidNonEps
    counterGprsMax := a.counterGprsMax || b.counterGprsMax
    counterNonGprsMax := a.counterNonGprsMax || b.counterNonGprsMax
    counterPlmnMax := a.counterPlmnMax || b.counterPlmnMax
    counterPsMax := a.counterPsMax || b.counterPsMax
    legacyHandled := a.legacyHandled || b.legacyHandled
    fiveGHandled := a.fiveGHandled || b.fiveGHandled
    forbiddenPlmn := a.forbiddenPlmn || b.forbiddenPlmn
    forbiddenGprs := a.forbiddenGprs || b.forbiddenGprs
    startsT3245 := a.startsT3245 || b.startsT3245
    storeTaiRoaming := a.storeTaiRoaming || b.storeTaiRoaming
    storeTaiRegional := a.storeTaiRegional || b.storeTaiRegional
    memorizeNonIntegrity := a.memorizeNonIntegrity || b.memorizeNonIntegrity
    plmnSelection := a.plmnSelection || b.plmnSelection
    startsAttach := a.startsAttach || b.startsAttach
    removeTaiFromList := a.removeTaiFromList || b.removeTaiFromList
    disableEutra := a.disableEutra || b.disableEutra
    neverReselectEutra := a.neverReselectEutra || b.neverReselectEutra
    searchSuitableCell := a.searchSuitableCell || b.searchSuitableCell
    deactivatesBearers := a.deactivatesBearers || b.deactivatesBearers
    deletesMappedContext := a.deletesMappedContext || b.deletesMappedContext
    selectGeranUtran := a.selectGeranUtran || b.selectGeranUtran
    csPsUpdateU2 := a.csPsUpdateU2 || b.csPsUpdateU2 }

/-- Legacy (A/Gb, Iu) and 5GMM parameter handling is delegated for the cause value. -/
def delegated (c : RejCtx) : RejectEffect :=
  { legacyHandled := c.supportsAgbIu, fiveGHandled := c.singleReg }

/-- #3, #6, #8: EU3, identities deleted, USIM invalid for EPS, equivalent PLMNs deleted,
EMM-DEREGISTERED.NO-IMSI, counter set to the maximum when the message passed the integrity check. -/
@[req "REQ-24301-5.5.3.2.5-032" "REQ-24301-5.5.3.2.5-033" "REQ-24301-5.5.3.2.5-034" "REQ-24301-5.5.3.2.5-035"]
def cause368State (c : RejCtx) : RejectEffect :=
  { eu := some .eu3, deletesIdentity := true, usimInvalidEps := true, deletesEplmn := true,
    state := .deregNoImsi, counterGprsMax := c.integrityOk }

/-- #3, #6, #8: delegated handling, USIM also invalid for non-EPS services. -/
@[req "REQ-24301-5.5.3.2.5-036" "REQ-24301-5.5.3.2.5-037" "REQ-24301-5.5.3.2.5-038" "REQ-24301-5.5.3.2.5-039"]
def cause368Delegated (c : RejCtx) : RejectEffect :=
  RejectEffect.merge (delegated c)
    { usimInvalidNonEps := true, counterNonGprsMax := c.integrityOk }

/-- #8 with single-registration mode: 5GMM deregistered and 5U3, identities deleted. -/
def cause8FiveGs (c : RejCtx) : RejectEffect := { fiveGHandled := c.singleReg }

/-- #7: EU3, identities deleted, USIM invalid for EPS, EMM-DEREGISTERED, counter maximum. -/
@[req "REQ-24301-5.5.3.2.5-041" "REQ-24301-5.5.3.2.5-042" "REQ-24301-5.5.3.2.5-043" "REQ-24301-5.5.3.2.5-044"]
def cause7State (c : RejCtx) : RejectEffect :=
  { eu := some .eu3, deletesIdentity := true, usimInvalidEps := true, state := .dereg,
    counterGprsMax := c.integrityOk }

/-- #7: CS/PS modes go to GERAN or UTRAN, E-UTRAN is not reselected, delegated handling. -/
@[req "REQ-24301-5.5.3.2.5-045" "REQ-24301-5.5.3.2.5-046" "REQ-24301-5.5.3.2.5-047" "REQ-24301-5.5.3.2.5-048"]
def cause7Rest (c : RejCtx) : RejectEffect :=
  RejectEffect.merge (delegated c)
    { selectGeranUtran := c.csPsMode, neverReselectEutra := c.csPsMode,
      csPsUpdateU2 := c.csPsMode }

/-- #9: EU2, identities deleted, EMM-DEREGISTERED.NORMAL-SERVICE, automatic attach unless the
request was for an emergency PDN connection. -/
@[req "REQ-24301-5.5.3.2.5-049" "REQ-24301-5.5.3.2.5-050" "REQ-24301-5.5.3.2.5-051"]
def cause9State (c : RejCtx) : RejectEffect :=
  { eu := some .eu2, deletesIdentity := true, state := .deregNormal, startsAttach := !c.emergencyPdn }

@[req "REQ-24301-5.5.3.2.5-052" "REQ-24301-5.5.3.2.5-053"]
def cause9Delegated (c : RejCtx) : RejectEffect := delegated c

/-- #10: EMM-DEREGISTERED.NORMAL-SERVICE, mapped or partial native context deleted, new attach
unless emergency. -/
@[req "REQ-24301-5.5.3.2.5-054" "REQ-24301-5.5.3.2.5-055" "REQ-24301-5.5.3.2.5-056"]
def cause10State (c : RejCtx) : RejectEffect :=
  { state := .deregNormal, deletesMappedContext := true, startsAttach := !c.emergencyPdn }

@[req "REQ-24301-5.5.3.2.5-057" "REQ-24301-5.5.3.2.5-058"]
def cause10Delegated (c : RejCtx) : RejectEffect := delegated c

/-- #11 and #35: EU3, identities deleted, counter reset, equivalent PLMNs deleted,
EMM-DEREGISTERED.PLMN-SEARCH. -/
@[req "REQ-24301-5.5.3.2.5-059" "REQ-24301-5.5.3.2.5-060"]
def cause11_35State (_c : RejCtx) : RejectEffect :=
  { eu := some .eu3, deletesIdentity := true, resetsTauCounter := true, deletesEplmn := true,
    state := .deregPlmnSearch }

/-- #11 and #35: forbidden PLMN list (and T3245), PLMN counter maximum, PLMN selection. -/
@[req "REQ-24301-5.5.3.2.5-061" "REQ-24301-5.5.3.2.5-062" "REQ-24301-5.5.3.2.5-063"]
def cause11_35Lists (c : RejCtx) : RejectEffect :=
  { forbiddenPlmn := true, startsT3245 := c.t3245Configured, counterPlmnMax := c.integrityOk,
    plmnSelection := true }

/-- #11 and #35: delegated handling (5GMM details differ per cause). -/
@[req "REQ-24301-5.5.3.2.5-064" "REQ-24301-5.5.3.2.5-065"]
def cause11_35Delegated (c : RejCtx) : RejectEffect := delegated c

/-- #11 with the Disaster return wait range IE and MINT-EPS: the stored range is replaced. -/
@[req "REQ-24301-5.5.3.2.5-068"]
def disasterReturnWaitRangeStored (stored received : Option (Nat × Nat)) (ueMint : Bool) :
    Option (Nat × Nat) :=
  if ueMint then received.orElse (fun _ => stored) else stored

/-- #12: EU3, identities deleted, counter reset, EMM-DEREGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24301-5.5.3.2.5-069" "REQ-24301-5.5.3.2.5-070"]
def cause12State (_c : RejCtx) : RejectEffect :=
  { eu := some .eu3, deletesIdentity := true, resetsTauCounter := true, state := .deregLimited }

/-- #12: the current TAI goes to the list of forbidden tracking areas for regional provision of
service, memorized when the reject is not integrity protected. -/
@[req "REQ-24301-5.5.3.2.5-071" "REQ-24301-5.5.3.2.5-072" "REQ-24301-5.5.3.2.5-073" "REQ-24301-5.5.3.2.5-074"]
def cause12Lists (c : RejCtx) : RejectEffect :=
  RejectEffect.merge (delegated c)
    { storeTaiRegional := true, memorizeNonIntegrity := c.notProtected }

/-- #13: EU3, equivalent PLMNs deleted, counter reset, EMM-REGISTERED.PLMN-SEARCH. -/
@[req "REQ-24301-5.5.3.2.5-075" "REQ-24301-5.5.3.2.5-076"]
def cause13State (_c : RejCtx) : RejectEffect :=
  { eu := some .eu3, deletesEplmn := true, resetsTauCounter := true, state := .regPlmnSearch }

/-- #13: the current TAI goes to the list of forbidden tracking areas for roaming and leaves the
TAI list; memorized when not integrity protected; otherwise PLMN selection. -/
@[req "REQ-24301-5.5.3.2.5-077" "REQ-24301-5.5.3.2.5-078" "REQ-24301-5.5.3.2.5-079"]
def cause13Lists (c : RejCtx) (n1DualRegistration : Bool := false) : RejectEffect :=
  { storeTaiRoaming := true, removeTaiFromList := true, memorizeNonIntegrity := c.notProtected,
    plmnSelection := !n1DualRegistration }

@[req "REQ-24301-5.5.3.2.5-080" "REQ-24301-5.5.3.2.5-081"]
def cause13Delegated (c : RejCtx) : RejectEffect := delegated c

/-- A received disaster return wait range replaces the stored one in a UE supporting MINT-EPS. -/
@[req "REQ-24301-5.5.3.2.5-082"]
def storedDisasterReturnRange (supportsMintEps : Bool) (stored received : Option (Nat × Nat)) :
    Option (Nat × Nat) :=
  if supportsMintEps && received.isSome then received else stored

/-- #14: EU3, identities deleted, counter reset, EMM-DEREGISTERED.PLMN-SEARCH. -/
@[req "REQ-24301-5.5.3.2.5-083" "REQ-24301-5.5.3.2.5-084" "REQ-24301-5.5.3.2.5-085"]
def cause14State (_c : RejCtx) : RejectEffect :=
  { eu := some .eu3, deletesIdentity := true, resetsTauCounter := true, state := .deregPlmnSearch }

/-- #14: forbidden PLMNs for GPRS service (and T3245), PS counter maximum, and PLMN selection for
"TA updating" or periodic updating in PS mode; S1-only UEs delete the equivalent PLMN list. -/
@[req "REQ-24301-5.5.3.2.5-086" "REQ-24301-5.5.3.2.5-087" "REQ-24301-5.5.3.2.5-088" "REQ-24301-5.5.3.2.5-089"]
def cause14Lists (c : RejCtx) : RejectEffect :=
  { forbiddenGprs := true, startsT3245 := c.t3245Configured, counterPsMax := c.integrityOk,
    plmnSelection := !c.periodic || !c.csPsMode, deletesEplmn := c.s1Only }

/-- #14: periodic update of a CS/PS UE still IMSI attached: update status U2, optional GERAN or UTRAN
selection with E-UTRA capability disabled. -/
@[req "REQ-24301-5.5.3.2.5-091" "REQ-24301-5.5.3.2.5-092" "REQ-24301-5.5.3.2.5-093"]
def cause14Periodic (c : RejCtx) (mode1 : Bool := false) (choosesGeranUtran : Bool := false) :
    RejectEffect :=
  let selects := c.periodic && c.csPsMode && mode1 && c.supportsAgbIu && choosesGeranUtran
  { selectGeranUtran := selects, disableEutra := selects, csPsUpdateU2 := c.periodic && c.csPsMode }

/-- #14: PLMN selection; S1 only or CS/PS mode 2 deletes the equivalent PLMN list. -/
@[req "REQ-24301-5.5.3.2.5-095"]
def cause14Selection (c : RejCtx) (mode2 : Bool := false) : RejectEffect :=
  let applies := c.periodic && c.csPsMode && (mode2 || c.s1Only)
  { plmnSelection := applies, deletesEplmn := applies }

/-- #14: delegated handling and counter reset. -/
@[req "REQ-24301-5.5.3.2.5-096"]
def cause14Delegated (c : RejCtx) : RejectEffect := delegated c

/-- #15: EU3, counter reset, EMM-REGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24301-5.5.3.2.5-099" "REQ-24301-5.5.3.2.5-100"]
def cause15State (_c : RejCtx) : RejectEffect :=
  { eu := some .eu3, resetsTauCounter := true, state := .regLimited }

/-- #15 with the Access technology utilization control IE of type "current PLMN" and integrity
check: the information is stored; otherwise it is ignored. -/
@[req "REQ-24301-5.5.3.2.5-101" "REQ-24301-5.5.3.2.5-102"]
def cause15AtucStored (atucPresent typeCurrentPlmn integrityOk : Bool) : Bool :=
  atucPresent && typeCurrentPlmn && integrityOk

/-- #15: the current TAI is stored as forbidden for roaming (memorized when not integrity protected)
and removed from the TAI list. -/
@[req "REQ-24301-5.5.3.2.5-103" "REQ-24301-5.5.3.2.5-104" "REQ-24301-5.5.3.2.5-105"]
def cause15Lists (c : RejCtx) (satelliteValueIncluded : Bool := false)
    (atucIncluded : Bool := false) : RejectEffect :=
  let stores := !(satelliteValueIncluded && !c.notProtected) && !(atucIncluded && !c.notProtected)
  { storeTaiRoaming := stores, memorizeNonIntegrity := stores && c.notProtected,
    removeTaiFromList := true }

/-- #15 with the Extended EMM cause IE: the E-UTRA capability may be disabled in WB-S1 mode, NB-IoT
in NB-S1 mode, satellite E-UTRAN when configured; otherwise a suitable cell is searched. -/
@[req "REQ-24301-5.5.3.2.5-106" "REQ-24301-5.5.3.2.5-109" "REQ-24301-5.5.3.3.5-090"]
def cause15Extended (wbS1 eutraNotAllowedValue supportsAndEnabled : Bool) : RejectEffect :=
  { disableEutra := wbS1 && eutraNotAllowedValue && supportsAndEnabled,
    searchSuitableCell := true }

/-- "Satellite E-UTRAN not allowed in PLMN" in a protected reject: a UE configured for satellite
disabling disables the satellite E-UTRAN capability. -/
@[req "REQ-24301-5.5.3.2.5-108"]
def cause15DisablesSatellite (satelliteValue integrityOk configured : Bool) : Bool :=
  satelliteValue && integrityOk && configured

@[req "REQ-24301-5.5.3.2.5-110" "REQ-24301-5.5.3.2.5-111" "REQ-24301-5.5.3.2.5-112"]
def cause15Search (c : RejCtx) : RejectEffect := RejectEffect.merge (delegated c) { searchSuitableCell := true }

/-- #22: with a valid T3346 value, otherwise an abnormal case (5.5.3.2.6). -/
@[req "REQ-24301-5.5.3.2.5-113"]
def t3346Usable (present : Bool) (value : Nat) (deactivated : Bool) : Bool :=
  present && value != 0 && !deactivated

/-- #22: abort, counter reset, EU2, ATTEMPTING-TO-UPDATE unless emergency. -/
@[req "REQ-24301-5.5.3.2.5-115"]
def cause22State (c : RejCtx) : RejectEffect :=
  { eu := some .eu2, resetsTauCounter := true,
    state := if c.emergencyPdn then .unchanged else .regAttemptingToUpdate }

/-- T3346 handling: stopped if running, started with the received value when integrity protected,
else with a random value of the default range. -/
@[req "REQ-24301-5.5.3.2.5-117" "REQ-24301-5.5.3.2.5-118"]
def t3346Start (integrityProtected : Bool) (received random : Nat) : Nat :=
  if integrityProtected then received else random

/-- #22: delegated handling and user notification for MO MMTEL calls. -/
@[req "REQ-24301-5.5.3.2.5-119" "REQ-24301-5.5.3.2.5-121"]
def cause22Delegated (c : RejCtx) (moMmtel : Bool) : RejectEffect × Bool := (delegated c, moMmtel)

/-- #25: EU3, counter reset, EMM-REGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24301-5.5.3.2.5-122" "REQ-24301-5.5.3.2.5-123"]
def cause25State (_c : RejCtx) : RejectEffect :=
  { eu := some .eu3, resetsTauCounter := true, state := .regLimited }

/-- #25: the CSG of the cell leaves the Allowed CSG list; an operator CSG entry follows the PLMN
selection rules; a suitable cell is searched. -/
@[req "REQ-24301-5.5.3.2.5-124"]
def cause25Csg (allowed : List (Nat × Nat)) (csgId plmn : Nat) : List (Nat × Nat) :=
  allowed.filter (fun e => e != (csgId, plmn))

@[req "REQ-24301-5.5.3.2.5-126" "REQ-24301-5.5.3.2.5-127"]
def cause25Delegated (c : RejCtx) : RejectEffect := RejectEffect.merge (delegated c) { searchSuitableCell := true }

/-- #31: EU3, counter reset, EMM-REGISTERED.LIMITED-SERVICE, N1 mode enabled and E-UTRA disabled. -/
@[req "REQ-24301-5.5.3.2.5-129" "REQ-24301-5.5.3.2.5-130"]
def cause31State (_c : RejCtx) : RejectEffect :=
  { eu := some .eu3, resetsTauCounter := true, state := .regLimited, disableEutra := true }

/-- #31: single-registration mode handles the 5GMM parameters as specified in TS 24.501. -/
@[req "REQ-24301-5.5.3.2.5-132"]
def cause31Delegated (c : RejCtx) : RejectEffect := delegated c

/-- #36: EU3, identities deleted, counter reset, equivalent PLMNs deleted, PLMN-SEARCH. -/
@[req "REQ-24301-5.5.3.2.5-133" "REQ-24301-5.5.3.2.5-134"]
def cause36State (_c : RejCtx) : RejectEffect :=
  { eu := some .eu3, deletesIdentity := true, resetsTauCounter := true, deletesEplmn := true,
    state := .deregPlmnSearch }

/-- #36: forbidden PLMN list (and T3245), PLMN counter maximum, PLMN selection, delegated handling. -/
@[req "REQ-24301-5.5.3.2.5-135" "REQ-24301-5.5.3.2.5-136" "REQ-24301-5.5.3.2.5-137" "REQ-24301-5.5.3.2.5-138"]
def cause36Lists (c : RejCtx) : RejectEffect :=
  RejectEffect.merge (delegated c)
    { forbiddenPlmn := true, startsT3245 := c.t3245Configured,
      counterPlmnMax := c.integrityOk, plmnSelection := true }

/-- #40: EPS bearers deactivated locally, EMM-DEREGISTERED.NORMAL-SERVICE, new attach unless
emergency; delegated handling of the GMM and 5GMM states. -/
@[req "REQ-24301-5.5.3.2.5-139" "REQ-24301-5.5.3.2.5-140" "REQ-24301-5.5.3.2.5-141" "REQ-24301-5.5.3.3.5-123"]
def cause40State (c : RejCtx) : RejectEffect :=
  RejectEffect.merge (delegated c)
    { deactivatesBearers := true, state := .deregNormal, startsAttach := !c.emergencyPdn }

/-- #42: EU2, identities and equivalent PLMNs deleted, counter set to 5. -/
@[req "REQ-24301-5.5.3.2.5-143" "REQ-24301-5.5.3.2.5-145"]
def cause42State (_c : RejCtx) : RejectEffect :=
  { eu := some .eu2, deletesIdentity := true, deletesEplmn := true, setsTauCounter5 := true,
    disableEutra := true, state := .deregPlmnSearch, plmnSelection := true }

/-- #42: legacy and 5GMM states set to deregistered and not updated. -/
def cause42Delegated (c : RejCtx) : RejectEffect := delegated c

/-- #42 from a cell not deployed with satellite features is an abnormal case (5.5.3.2.6). -/
@[req "REQ-24301-5.5.3.2.5-148"]
def cause78IsAbnormal (cellHasSatelliteFeatures : Bool) : Bool := !cellHasSatelliteFeatures

/-- #78: EU3, equivalent PLMNs and identities deleted, counter reset, with the stored data. -/
@[req "REQ-24301-5.5.3.2.5-149" "REQ-24301-5.5.3.2.5-150" "REQ-24301-5.5.3.2.5-152"]
def cause78State (c : RejCtx) : RejectEffect :=
  RejectEffect.merge (delegated c)
    { eu := some .eu3, deletesEplmn := true, deletesIdentity := true,
      resetsTauCounter := true }

/-- #80: abort, EU2, PLMN-SEARCH, identities deleted, counter reset. -/
@[req "REQ-24301-5.5.3.2.5-154" "REQ-24301-5.5.3.2.5-155"]
def cause80State (_c : RejCtx) : RejectEffect :=
  { eu := some .eu2, deletesIdentity := true, resetsTauCounter := true, state := .deregPlmnSearch }

/-- #80: no disaster roaming attach on this PLMN for 12 to 24 hours (determined PLMN) or 3 to 10
minutes. -/
@[req "REQ-24301-5.5.3.2.5-156" "REQ-24301-5.5.3.2.5-157"]
def disasterBlockMinutes (determinedPlmn : Bool) : Nat × Nat :=
  if determinedPlmn then (720, 1440) else (3, 10)

/-- #80: PLMN selection, counter maximum for the disaster PLMN, delegated handling. -/
@[req "REQ-24301-5.5.3.2.5-158" "REQ-24301-5.5.3.2.5-159" "REQ-24301-5.5.3.2.5-160"]
def cause80Lists (c : RejCtx) : RejectEffect :=
  RejectEffect.merge (delegated c)
    { plmnSelection := true, counterPlmnMax := c.integrityOk }

/-- #83: abort, counter reset, EU2, EMM-REGISTERED.ATTEMPTING-TO-UPDATE. -/
def cause83State (_c : RejCtx) : RejectEffect :=
  { eu := some .eu2, resetsTauCounter := true, state := .regAttemptingToUpdate }

/-- Timers on a reject with a non-zero S&F wait time: T3451 and T3452 are stopped if running and
T3452 is started with the received value, or, without integrity protection, with the value of
clause 4.11.5.2 (`randomValue`). -/
structure SfTimers where
  stopsT3451 : Bool
  stopsT3452 : Bool
  startsT3452 : Nat
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.5-162" "REQ-24301-5.5.3.2.5-163"]
def sfRejectTimers (integrityProtected : Bool) (waitTime : Option Nat) (randomValue : Nat) :
    Option SfTimers :=
  match waitTime with
  | some w =>
    if w == 0 then none
    else some ⟨true, true, if integrityProtected then w else randomValue⟩
  | none => none

/-- #83: single-registration mode 5GMM state. -/
def cause83FiveGs (c : RejCtx) : RejectEffect := { fiveGHandled := c.singleReg }

/-- EMM cause #31 and #83 by a UE without the matching support are abnormal cases. -/
def causeIsAbnormalForUe (cause : Nat) (ciotOrN1Support sfSupport : Bool) : Bool :=
  (cause == 31 && !ciotOrN1Support) || (cause == 83 && !sfSupport)

/-- Reject effect for a cause, composed from the partial effects above. -/
def rejectEffectFor (cause : Nat) (c : RejCtx) : RejectEffect :=
  let parts : List RejectEffect :=
    match cause with
    | 3 | 6 => [cause368State c, cause368Delegated c]
    | 8 => [cause368State c, cause368Delegated c, cause8FiveGs c]
    | 7 => [cause7State c, cause7Rest c]
    | 9 => [cause9State c, cause9Delegated c]
    | 10 => [cause10State c, cause10Delegated c]
    | 11 | 35 => [cause11_35State c, cause11_35Lists c]
    | 12 => [cause12State c, cause12Lists c]
    | 13 => [cause13State c, cause13Lists c]
    | 14 => [cause14State c, cause14Lists c]
    | 15 => [cause15State c, cause15Lists c, cause15Search c]
    | 22 => [cause22State c]
    | 25 => [cause25State c, cause25Delegated c]
    | 31 => [cause31State c, cause31Delegated c]
    | 36 => [cause36State c, cause36Lists c]
    | 40 => [cause40State c]
    | 42 => [cause42State c, cause42Delegated c]
    | 78 => [cause78State c]
    | 80 => [cause80State c, cause80Lists c]
    | 83 => [cause83State c, cause83FiveGs c]
    | _ => []
  parts.foldl RejectEffect.merge {}

/-- Failures of the emergency request due to abnormal cases: case a) follows 5.5.3.2.6 and informs
the upper layers; cases b), c), d), f), k) and ka) follow 5.5.3.2.6. -/
@[req "REQ-24301-5.5.3.2.5A-005"]
def emergencyAbnormalInform (caseName : String) : Bool := caseName == "a"

/-- 5.5.3.2.5B: access to RLOS follows 5.5.3.2.5, with skipped GERAN, UTRAN and E-UTRAN
disabling actions while RLOS access is needed, and a new search in E-UTRAN. -/
@[req "REQ-24301-5.5.3.2.5B-003"]
def rlosRejectSkipsAction (selectsGeranUtranOrDisablesEutra rlosStillNeeded : Bool) : Bool :=
  selectsGeranUtranOrDisablesEutra && rlosStillNeeded

/-- RLOS: abnormal cases a) or b), c), d). -/
def rlosAbnormalHandled (caseName : String) : Bool :=
  caseName == "a" || caseName == "b" || caseName == "c" || caseName == "d"

end FiveGLean.TS24301.Tau
