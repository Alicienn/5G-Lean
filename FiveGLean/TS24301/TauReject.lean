/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.TauAcceptUe

/-!
# TS 24.301 clauses 5.5.3.2.5, 5.5.3.2.5A and 5.5.3.2.5B: tracking area update not accepted

Computable model of the TRACKING AREA UPDATE REJECT: the MME choice of the EMM cause, the UE
handling of the reject (integrity protection rules, forbidden lists) and the actions per EMM
cause, expressed as a `RejectEffect` record built from small partial effects, plus the variants
for emergency bearer services and for access to RLOS. Every partial effect takes the received EMM
cause and is empty for any other cause or when the cause does not apply to the UE or cell. Every `@[req]` declaration cites at most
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

/-- Forbidden TAIs received over satellite E-UTRAN (in the TRACKING AREA UPDATE REJECT or DETACH
REQUEST) are stored for the serving or equivalent PLMNs (roaming list only when no ATUC IE is
present). -/
@[req "REQ-24301-5.5.2.3.2-017" "REQ-24301-5.5.2.3.2-018" "REQ-24301-5.5.3.2.5-029"
  "REQ-24301-5.5.3.2.5-030"]
def rejectForbiddenTais (viaSatellite : Bool) (stored received : List (Nat × Nat)) (plmns : List Nat)
    (atucPresent : Bool) (roaming : Bool) : List (Nat × Nat) :=
  if !viaSatellite || (roaming && atucPresent) then stored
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

/-- The events that end a block of E-UTRAN. -/
inductive BlockEnd where
  | switchOff
  | uiccRemoved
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
  searchSuitableCell : Bool := false
  deactivatesBearers : Bool := false
  deletesMappedContext : Bool := false
  selectGeranUtran : Bool := false
  /-- CS/PS mode 1 or 2: the (non-EPS) update status is U2 NOT UPDATED. -/
  csPsUpdateU2 : Bool := false
  /-- Proceed with the appropriate MM specific procedure according to the MM service state. -/
  proceedsMm : Bool := false
  /-- The events until which E-UTRAN is not reselected; empty when it may be reselected. -/
  eutraBlockedUntil : List BlockEnd := []
  enablesN1 : Bool := false
  fiveGDeregistered : Bool := false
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
  /-- The UE maintains the counter "SIM/USIM considered invalid for GPRS services". -/
  gprsCounter : Bool := false
  /-- The UE maintains the counter "SIM/USIM considered invalid for non-GPRS services". -/
  nonGprsCounter : Bool := false
  /-- The UE maintains a PLMN-specific attempt counter for the PLMN. -/
  plmnCounter : Bool := false
  /-- The UE maintains a PLMN-specific PS-attempt counter for the PLMN. -/
  psCounter : Bool := false
  /-- The reject was received from a CSG cell. -/
  csgCell : Bool := false
  /-- The UE has indicated support for CIoT optimizations and for N1 mode. -/
  ciotAndN1Indicated : Bool := false
  /-- The cell belongs to a 4G PLMN and access technology combination with specific satellite
  features. -/
  satelliteFeaturesCell : Bool := false
  /-- The UE indicated "disaster roaming update" in the request. -/
  disasterRoamingRequested : Bool := false
  /-- The T3346 value IE, if present. -/
  t3346 : Option Nat := none
  t3346Deactivated : Bool := false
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
    searchSuitableCell := a.searchSuitableCell || b.searchSuitableCell
    deactivatesBearers := a.deactivatesBearers || b.deactivatesBearers
    deletesMappedContext := a.deletesMappedContext || b.deletesMappedContext
    selectGeranUtran := a.selectGeranUtran || b.selectGeranUtran
    csPsUpdateU2 := a.csPsUpdateU2 || b.csPsUpdateU2
    proceedsMm := a.proceedsMm || b.proceedsMm
    eutraBlockedUntil := if a.eutraBlockedUntil == [] then b.eutraBlockedUntil else a.eutraBlockedUntil
    enablesN1 := a.enablesN1 || b.enablesN1
    fiveGDeregistered := a.fiveGDeregistered || b.fiveGDeregistered }

/-- Legacy (A/Gb, Iu) and 5GMM parameter handling is delegated for the cause value. -/
def delegated (c : RejCtx) : RejectEffect :=
  { legacyHandled := c.supportsAgbIu, fiveGHandled := c.singleReg }

/-- #3, #6, #8: EU3, identities deleted, USIM invalid for EPS, equivalent PLMNs deleted,
EMM-DEREGISTERED.NO-IMSI, GPRS counter set to the maximum when the message passed the integrity
check and the UE maintains it. -/
@[req "REQ-24301-5.5.3.2.5-032" "REQ-24301-5.5.3.2.5-034" "REQ-24301-5.5.3.2.5-035"]
def cause368State (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 3 || cause == 6 || cause == 8 then
    { eu := some .eu3, deletesIdentity := true, usimInvalidEps := true, deletesEplmn := true,
      state := .deregNoImsi, counterGprsMax := c.integrityOk && c.gprsCounter }
  else {}

/-- #3, #6, #8: legacy handling, USIM also invalid for non-EPS services and its counter; #3 and #6
in single-registration mode handle the 5GMM parameters. -/
@[req "REQ-24301-5.5.3.2.5-036" "REQ-24301-5.5.3.2.5-038" "REQ-24301-5.5.3.2.5-039"]
def cause368Delegated (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 3 || cause == 6 || cause == 8 then
    { legacyHandled := c.supportsAgbIu, fiveGHandled := c.singleReg && (cause == 3 || cause == 6),
      usimInvalidNonEps := true, counterNonGprsMax := c.integrityOk && c.nonGprsCounter }
  else {}

/-- #8 in single-registration mode: 5GMM deregistered, with the 5GS update status and identities of
`Attach.c8FiveGs`. -/
def cause8FiveGs (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 8 then { fiveGHandled := c.singleReg, fiveGDeregistered := c.singleReg } else {}

/-- #7: EU3, identities deleted, USIM invalid for EPS, EMM-DEREGISTERED, counter maximum. -/
@[req "REQ-24301-5.5.3.2.5-041" "REQ-24301-5.5.3.2.5-043" "REQ-24301-5.5.3.2.5-044"]
def cause7State (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 7 then
    { eu := some .eu3, deletesIdentity := true, usimInvalidEps := true, state := .dereg,
      counterGprsMax := c.integrityOk && c.gprsCounter }
  else {}

/-- #7: CS/PS mode 1 or 2 sets U2, selects GERAN or UTRAN, proceeds with MM and does not reselect
E-UTRAN until switch off or removal of the UICC; legacy and 5GMM handling. -/
@[req "REQ-24301-5.5.3.2.5-045" "REQ-24301-5.5.3.2.5-046" "REQ-24301-5.5.3.2.5-047" "REQ-24301-5.5.3.2.5-048"]
def cause7Rest (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 7 then
    { legacyHandled := c.supportsAgbIu, fiveGHandled := c.singleReg,
      selectGeranUtran := c.csPsMode, proceedsMm := c.csPsMode, csPsUpdateU2 := c.csPsMode,
      eutraBlockedUntil := if c.csPsMode then [.switchOff, .uiccRemoved] else [] }
  else {}

/-- #9: EU2, identities deleted, EMM-DEREGISTERED.NORMAL-SERVICE, automatic attach unless the
request was for an emergency PDN connection. -/
@[req "REQ-24301-5.5.3.2.5-049" "REQ-24301-5.5.3.2.5-050" "REQ-24301-5.5.3.2.5-051"]
def cause9State (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 9 then
    { eu := some .eu2, deletesIdentity := true, state := .deregNormal,
      startsAttach := !c.emergencyPdn }
  else {}

/-- #9: legacy GMM and 5GMM parameter handling. -/
@[req "REQ-24301-5.5.3.2.5-052" "REQ-24301-5.5.3.2.5-053"]
def cause9Delegated (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 9 then delegated c else {}

/-- #10: EMM-DEREGISTERED.NORMAL-SERVICE, mapped or partial native context deleted, new attach
unless emergency. -/
@[req "REQ-24301-5.5.3.2.5-054" "REQ-24301-5.5.3.2.5-055" "REQ-24301-5.5.3.2.5-056"]
def cause10State (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 10 then
    { state := .deregNormal, deletesMappedContext := true, startsAttach := !c.emergencyPdn }
  else {}

/-- #10: legacy GMM state and 5GMM state handling. -/
@[req "REQ-24301-5.5.3.2.5-057" "REQ-24301-5.5.3.2.5-058"]
def cause10Delegated (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 10 then delegated c else {}

/-- #11 and #35: EU3, identities deleted, counter reset, equivalent PLMNs deleted,
EMM-DEREGISTERED.PLMN-SEARCH. -/
@[req "REQ-24301-5.5.3.2.5-059" "REQ-24301-5.5.3.2.5-060"]
def cause11_35State (cause : Nat) : RejectEffect :=
  if cause == 11 || cause == 35 then
    { eu := some .eu3, deletesIdentity := true, resetsTauCounter := true, deletesEplmn := true,
      state := .deregPlmnSearch }
  else {}

/-- #11 and #35: forbidden PLMN list (and T3245), PLMN counter maximum, PLMN selection. -/
@[req "REQ-24301-5.5.3.2.5-061" "REQ-24301-5.5.3.2.5-062" "REQ-24301-5.5.3.2.5-063"]
def cause11_35Lists (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 11 || cause == 35 then
    { forbiddenPlmn := true, startsT3245 := c.t3245Configured,
      counterPlmnMax := c.integrityOk && c.plmnCounter, plmnSelection := true }
  else {}

/-- #11 and #35: legacy handling; for #11 the 5GMM parameters in single-registration mode (#35 has
its own 5GMM actions, `Attach.c35FiveGs`). -/
@[req "REQ-24301-5.5.3.2.5-064" "REQ-24301-5.5.3.2.5-065"]
def cause11_35Delegated (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 11 || cause == 35 then
    { legacyHandled := c.supportsAgbIu, fiveGHandled := c.singleReg && cause == 11 }
  else {}

/-- #11 with the Disaster return wait range IE and MINT-EPS: the stored range is replaced. -/
@[req "REQ-24301-5.5.3.2.5-068"]
def disasterReturnWaitRangeStored (cause : Nat) (stored received : Option (Nat × Nat))
    (ueMint : Bool) : Option (Nat × Nat) :=
  if cause == 11 && ueMint then received.orElse (fun _ => stored) else stored

/-- #12: EU3, identities deleted, counter reset, EMM-DEREGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24301-5.5.3.2.5-069" "REQ-24301-5.5.3.2.5-070"]
def cause12State (cause : Nat) : RejectEffect :=
  if cause == 12 then
    { eu := some .eu3, deletesIdentity := true, resetsTauCounter := true, state := .deregLimited }
  else {}

/-- #12: the current TAI goes to the list of forbidden tracking areas for regional provision of
service, memorized when the reject is not integrity protected; legacy and 5GMM handling. -/
@[req "REQ-24301-5.5.3.2.5-071" "REQ-24301-5.5.3.2.5-072" "REQ-24301-5.5.3.2.5-073" "REQ-24301-5.5.3.2.5-074"]
def cause12Lists (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 12 then
    RejectEffect.merge (delegated c)
      { storeTaiRegional := true, memorizeNonIntegrity := c.notProtected }
  else {}

/-- #13: EU3, equivalent PLMNs deleted, counter reset, EMM-REGISTERED.PLMN-SEARCH. -/
@[req "REQ-24301-5.5.3.2.5-075" "REQ-24301-5.5.3.2.5-076"]
def cause13State (cause : Nat) : RejectEffect :=
  if cause == 13 then
    { eu := some .eu3, deletesEplmn := true, resetsTauCounter := true, state := .regPlmnSearch }
  else {}

/-- #13: the current TAI goes to the list of forbidden tracking areas for roaming and leaves the
TAI list; memorized when not integrity protected; PLMN selection unless in N1 dual registration. -/
@[req "REQ-24301-5.5.3.2.5-077" "REQ-24301-5.5.3.2.5-078" "REQ-24301-5.5.3.2.5-079"]
def cause13Lists (cause : Nat) (c : RejCtx) (n1DualRegistration : Bool := false) : RejectEffect :=
  if cause == 13 then
    { storeTaiRoaming := true, removeTaiFromList := true, memorizeNonIntegrity := c.notProtected,
      plmnSelection := !n1DualRegistration }
  else {}

/-- #13: legacy GMM and 5GMM handling. -/
@[req "REQ-24301-5.5.3.2.5-080" "REQ-24301-5.5.3.2.5-081"]
def cause13Delegated (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 13 then delegated c else {}

/-- #13 with a received disaster return wait range: it replaces the stored one in a UE supporting
MINT-EPS. -/
@[req "REQ-24301-5.5.3.2.5-082"]
def storedDisasterReturnRange (cause : Nat) (supportsMintEps : Bool)
    (stored received : Option (Nat × Nat)) : Option (Nat × Nat) :=
  if cause == 13 && supportsMintEps && received.isSome then received else stored

/-- #14: EU3, identities deleted, counter reset, EMM-DEREGISTERED.PLMN-SEARCH. -/
@[req "REQ-24301-5.5.3.2.5-083" "REQ-24301-5.5.3.2.5-084" "REQ-24301-5.5.3.2.5-085"]
def cause14State (cause : Nat) : RejectEffect :=
  if cause == 14 then
    { eu := some .eu3, deletesIdentity := true, resetsTauCounter := true,
      state := .deregPlmnSearch }
  else {}

/-- #14: forbidden PLMNs for GPRS service (and T3245), PS counter maximum, and PLMN selection for
"TA updating" or periodic updating in PS mode; a UE supporting S1 mode only then deletes the
equivalent PLMN list first. -/
@[req "REQ-24301-5.5.3.2.5-086" "REQ-24301-5.5.3.2.5-087" "REQ-24301-5.5.3.2.5-088" "REQ-24301-5.5.3.2.5-089"]
def cause14Lists (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 14 then
    let selects := !c.periodic || !c.csPsMode
    { forbiddenGprs := true, startsT3245 := c.t3245Configured,
      counterPsMax := c.integrityOk && c.psCounter, plmnSelection := selects,
      deletesEplmn := selects && c.s1Only }
  else {}

/-- #14: periodic update of a CS/PS UE still IMSI attached: update status U2, optional GERAN or UTRAN
selection with the MM procedure and E-UTRA capability disabled. -/
@[req "REQ-24301-5.5.3.2.5-091" "REQ-24301-5.5.3.2.5-092" "REQ-24301-5.5.3.2.5-093"]
def cause14Periodic (cause : Nat) (c : RejCtx) (mode1 : Bool := false)
    (choosesGeranUtran : Bool := false) : RejectEffect :=
  if cause == 14 && c.periodic && c.csPsMode then
    let selects := mode1 && c.supportsAgbIu && choosesGeranUtran
    { selectGeranUtran := selects, proceedsMm := selects, disableEutra := selects,
      csPsUpdateU2 := true }
  else {}

/-- #14: periodic update of a CS/PS UE in mode 1 supporting S1 mode only, or in mode 2: the
equivalent PLMN list is deleted and a PLMN is selected. -/
@[req "REQ-24301-5.5.3.2.5-095"]
def cause14Selection (cause : Nat) (c : RejCtx) (mode2 : Bool := false) : RejectEffect :=
  if cause == 14 && c.periodic && c.csPsMode && (mode2 || c.s1Only) then
    { plmnSelection := true, deletesEplmn := true }
  else {}

/-- #14: legacy GMM handling. -/
@[req "REQ-24301-5.5.3.2.5-096"]
def cause14Delegated (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 14 then delegated c else {}

/-- #15: EU3, counter reset, EMM-REGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24301-5.5.3.2.5-099" "REQ-24301-5.5.3.2.5-100"]
def cause15State (cause : Nat) : RejectEffect :=
  if cause == 15 then { eu := some .eu3, resetsTauCounter := true, state := .regLimited } else {}

/-- #15 with the Access technology utilization control IE of type "current PLMN" and integrity
check: the information is stored; otherwise it is ignored. -/
@[req "REQ-24301-5.5.3.2.5-101" "REQ-24301-5.5.3.2.5-102"]
def cause15AtucStored (cause : Nat) (atucPresent typeCurrentPlmn integrityOk : Bool) : Bool :=
  cause == 15 && atucPresent && typeCurrentPlmn && integrityOk

/-- #15: the current TAI is stored as forbidden for roaming (memorized when not integrity protected)
and removed from the TAI list. -/
@[req "REQ-24301-5.5.3.2.5-103" "REQ-24301-5.5.3.2.5-104" "REQ-24301-5.5.3.2.5-105"]
def cause15Lists (cause : Nat) (c : RejCtx) (satelliteValueIncluded : Bool := false)
    (atucIncluded : Bool := false) : RejectEffect :=
  if cause == 15 then
    let stores := !(satelliteValueIncluded && !c.notProtected) && !(atucIncluded && !c.notProtected)
    { storeTaiRoaming := stores, memorizeNonIntegrity := stores && c.notProtected,
      removeTaiFromList := true }
  else {}

/-- #15 in WB-S1 mode with "E-UTRAN not allowed", E-UTRA disabling supported and allowed: the E-UTRA
capability is disabled and a suitable cell is searched. -/
@[req "REQ-24301-5.5.3.2.5-106"]
def cause15Extended (cause : Nat) (wbS1 eutraNotAllowedValue supportsAndEnabled : Bool) :
    RejectEffect :=
  if cause == 15 && wbS1 && eutraNotAllowedValue && supportsAndEnabled then
    { disableEutra := true, searchSuitableCell := true }
  else {}

/-- What the UE does with "Satellite E-UTRAN not allowed in PLMN". -/
structure SatelliteValueHandling where
  disablesSatelliteEutran : Bool := false
  ignoresValue : Bool := false
  searchesAnotherTa : Bool := false
  deriving DecidableEq, Repr

/-- #15 with "Satellite E-UTRAN not allowed in PLMN": a protected reject in a UE configured for
satellite disabling disables satellite E-UTRAN; otherwise the value is ignored; in both cases
another tracking area is searched. -/
@[req "REQ-24301-5.5.3.2.5-108" "REQ-24301-5.5.3.2.5-109"]
def cause15Satellite (cause : Nat) (satelliteValue integrityOk configured : Bool) :
    SatelliteValueHandling :=
  if cause == 15 && satelliteValue then
    { disablesSatelliteEutran := integrityOk && configured,
      ignoresValue := !(integrityOk && configured), searchesAnotherTa := true }
  else {}

/-- #15 when no Extended EMM cause value applies: another tracking or location area is searched;
legacy and 5GMM handling. -/
@[req "REQ-24301-5.5.3.2.5-110" "REQ-24301-5.5.3.2.5-111" "REQ-24301-5.5.3.2.5-112"]
def cause15Search (cause : Nat) (c : RejCtx) (extendedValueApplies : Bool := false) :
    RejectEffect :=
  if cause == 15 then
    RejectEffect.merge (delegated c) { searchSuitableCell := !extendedValueApplies }
  else {}

/-- #22: with a valid T3346 value, otherwise an abnormal case (5.5.3.2.6). -/
@[req "REQ-24301-5.5.3.2.5-113"]
def t3346Usable (present : Bool) (value : Nat) (deactivated : Bool) : Bool :=
  present && value != 0 && !deactivated

/-- #22 with a usable T3346 value: abort, counter reset, EU2, ATTEMPTING-TO-UPDATE unless
emergency. -/
@[req "REQ-24301-5.5.3.2.5-115"]
def cause22State (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 22 && c.t3346.any (fun v => t3346Usable true v c.t3346Deactivated) then
    { eu := some .eu2, resetsTauCounter := true,
      state := if c.emergencyPdn then .unchanged else .regAttemptingToUpdate }
  else {}

/-- #22 T3346 handling: started with the received value when integrity protected, else with a
random value of the default range. -/
@[req "REQ-24301-5.5.3.2.5-117" "REQ-24301-5.5.3.2.5-118"]
def t3346Start (cause : Nat) (integrityProtected : Bool) (received random : Nat) : Option Nat :=
  if cause == 22 then some (if integrityProtected then received else random) else none

/-- #22: legacy and 5GMM handling and user notification for MO MMTEL calls. -/
@[req "REQ-24301-5.5.3.2.5-119" "REQ-24301-5.5.3.2.5-121"]
def cause22Delegated (cause : Nat) (c : RejCtx) (moMmtel : Bool) : RejectEffect × Bool :=
  if cause == 22 then (delegated c, moMmtel) else ({}, false)

/-- #25 from a CSG cell, integrity protected: EU3, counter reset, EMM-REGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24301-5.5.3.2.5-122" "REQ-24301-5.5.3.2.5-123"]
def cause25State (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 25 && c.csgCell && !c.notProtected then
    { eu := some .eu3, resetsTauCounter := true, state := .regLimited }
  else {}

/-- #25: the CSG of the cell leaves the Allowed CSG list. -/
@[req "REQ-24301-5.5.3.2.5-124"]
def cause25Csg (cause : Nat) (c : RejCtx) (allowed : List (Nat × Nat)) (csgId plmn : Nat) :
    List (Nat × Nat) :=
  if cause == 25 && c.csgCell && !c.notProtected then allowed.filter (fun e => e != (csgId, plmn))
  else allowed

/-- #25: a suitable cell is searched; legacy GMM handling. -/
@[req "REQ-24301-5.5.3.2.5-126" "REQ-24301-5.5.3.2.5-127"]
def cause25Delegated (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 25 && c.csgCell && !c.notProtected then
    RejectEffect.merge (delegated c) { searchSuitableCell := true }
  else {}

/-- #31 in a UE that indicated CIoT optimizations and N1 mode: EU3, counter reset,
EMM-REGISTERED.LIMITED-SERVICE, N1 mode enabled and E-UTRA disabled. -/
@[req "REQ-24301-5.5.3.2.5-129" "REQ-24301-5.5.3.2.5-130" "REQ-24301-5.5.3.2.5-131"]
def cause31State (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 31 && c.ciotAndN1Indicated then
    { eu := some .eu3, resetsTauCounter := true, state := .regLimited, enablesN1 := true,
      disableEutra := true }
  else {}

/-- #31: single-registration mode handles the 5GMM parameters as specified in TS 24.501. -/
@[req "REQ-24301-5.5.3.2.5-132"]
def cause31Delegated (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 31 && c.ciotAndN1Indicated then delegated c else {}

/-- #36: EU3, identities deleted, counter reset, equivalent PLMNs deleted, PLMN-SEARCH. -/
@[req "REQ-24301-5.5.3.2.5-133" "REQ-24301-5.5.3.2.5-134"]
def cause36State (cause : Nat) : RejectEffect :=
  if cause == 36 then
    { eu := some .eu3, deletesIdentity := true, resetsTauCounter := true, deletesEplmn := true,
      state := .deregPlmnSearch }
  else {}

/-- #36: forbidden PLMN list (and T3245), PLMN counter maximum, PLMN selection, 5GMM handling. -/
@[req "REQ-24301-5.5.3.2.5-135" "REQ-24301-5.5.3.2.5-136" "REQ-24301-5.5.3.2.5-137" "REQ-24301-5.5.3.2.5-138"]
def cause36Lists (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 36 then
    { fiveGHandled := c.singleReg, forbiddenPlmn := true, startsT3245 := c.t3245Configured,
      counterPlmnMax := c.integrityOk && c.plmnCounter, plmnSelection := true }
  else {}

/-- #40: EPS bearers deactivated locally, EMM-DEREGISTERED.NORMAL-SERVICE, new attach unless
emergency; legacy GMM state; 5GMM deregistered in single-registration mode. -/
@[req "REQ-24301-5.5.3.2.5-139" "REQ-24301-5.5.3.2.5-140" "REQ-24301-5.5.3.2.5-141" "REQ-24301-5.5.3.2.5-142"]
def cause40State (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 40 then
    { legacyHandled := c.supportsAgbIu, fiveGHandled := c.singleReg,
      fiveGDeregistered := c.singleReg, deactivatesBearers := true, state := .deregNormal,
      startsAttach := !c.emergencyPdn }
  else {}

/-- #42: EU2, identities and equivalent PLMNs deleted, counter set to 5, E-UTRA disabled,
PLMN-SEARCH and PLMN selection. -/
@[req "REQ-24301-5.5.3.2.5-143" "REQ-24301-5.5.3.2.5-145"]
def cause42State (cause : Nat) : RejectEffect :=
  if cause == 42 then
    { eu := some .eu2, deletesIdentity := true, deletesEplmn := true, setsTauCounter5 := true,
      disableEutra := true, state := .deregPlmnSearch, plmnSelection := true }
  else {}

/-- #42: legacy and 5GMM states set to deregistered and not updated. -/
def cause42Delegated (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 42 then delegated c else {}

/-- #78 from a cell not deployed with satellite features is an abnormal case (5.5.3.2.6). -/
@[req "REQ-24301-5.5.3.2.5-148"]
def cause78IsAbnormal (cause : Nat) (cellHasSatelliteFeatures : Bool) : Bool :=
  cause == 78 && !cellHasSatelliteFeatures

/-- #78 from a cell with satellite features, integrity protected: EU3, equivalent PLMNs and
identities deleted, counter reset, 5GMM handling. -/
@[req "REQ-24301-5.5.3.2.5-149" "REQ-24301-5.5.3.2.5-150" "REQ-24301-5.5.3.2.5-152"]
def cause78State (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 78 && c.satelliteFeaturesCell && !c.notProtected then
    { fiveGHandled := c.singleReg, eu := some .eu3, deletesEplmn := true, deletesIdentity := true,
      resetsTauCounter := true }
  else {}

/-- #80 after "disaster roaming update": abort, EU2, PLMN-SEARCH, identities deleted, counter
reset. -/
@[req "REQ-24301-5.5.3.2.5-154" "REQ-24301-5.5.3.2.5-155"]
def cause80State (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 80 && c.disasterRoamingRequested then
    { eu := some .eu2, deletesIdentity := true, resetsTauCounter := true,
      state := .deregPlmnSearch }
  else {}

/-- The two periods the UE chooses for #80, within the ranges of the specification. -/
structure DisasterBar where
  /-- Hours without disaster roaming attach for the determined PLMN with disaster condition. -/
  hours : Nat
  /-- Minutes without disaster roaming attach on this PLMN. -/
  minutes : Nat
  hoursInRange : 12 ≤ hours ∧ hours ≤ 24
  minutesInRange : 3 ≤ minutes ∧ minutes ≤ 10

/-- #80: whether a disaster roaming attach on a PLMN is barred `elapsedMinutes` after the reject:
for the hours of the bar with the same determined PLMN, and for the minutes of the bar whatever the
determined PLMN. -/
@[req "REQ-24301-5.5.3.2.5-156" "REQ-24301-5.5.3.2.5-157"]
def disasterAttachBarred (cause : Nat) (bar : DisasterBar) (elapsedMinutes : Nat)
    (samePlmn sameDeterminedPlmn : Bool) : Bool :=
  cause == 80 && samePlmn &&
    ((sameDeterminedPlmn && elapsedMinutes < 60 * bar.hours) || elapsedMinutes < bar.minutes)

/-- #80: PLMN selection, counter maximum for the disaster PLMN, 5GMM handling. -/
@[req "REQ-24301-5.5.3.2.5-158" "REQ-24301-5.5.3.2.5-159" "REQ-24301-5.5.3.2.5-160"]
def cause80Lists (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 80 && c.disasterRoamingRequested then
    { fiveGHandled := c.singleReg, plmnSelection := true,
      counterPlmnMax := c.integrityOk && c.plmnCounter }
  else {}

/-- #83: abort, counter reset, EU2, EMM-REGISTERED.ATTEMPTING-TO-UPDATE. -/
def cause83State (cause : Nat) : RejectEffect :=
  if cause == 83 then { eu := some .eu2, resetsTauCounter := true, state := .regAttemptingToUpdate }
  else {}

/-- Timers on a reject with a non-zero S&F wait time: T3451 and T3452 are stopped if running and
T3452 is started with the received value, or, without integrity protection, with the value of
clause 4.11.5.2 (`randomValue`). -/
structure SfTimers where
  stopsT3451 : Bool
  stopsT3452 : Bool
  startsT3452 : Nat
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.5-162" "REQ-24301-5.5.3.2.5-163"]
def sfRejectTimers (cause : Nat) (supportsSf integrityProtected : Bool) (waitTime : Option Nat)
    (randomValue : Nat) : Option SfTimers :=
  match waitTime with
  | some w =>
    if cause != 83 || !supportsSf || w == 0 then none
    else some ⟨true, true, if integrityProtected then w else randomValue⟩
  | none => none

/-- #83: single-registration mode 5GMM state. -/
def cause83FiveGs (cause : Nat) (c : RejCtx) : RejectEffect :=
  if cause == 83 then { fiveGHandled := c.singleReg } else {}

/-- EMM cause #31 and #83 by a UE without the matching support are abnormal cases. -/
def causeIsAbnormalForUe (cause : Nat) (ciotOrN1Support sfSupport : Bool) : Bool :=
  (cause == 31 && !ciotOrN1Support) || (cause == 83 && !sfSupport)

/-- Reject effect for a cause, composed from the partial effects above. -/
def rejectEffectFor (cause : Nat) (c : RejCtx) : RejectEffect :=
  let parts : List RejectEffect :=
    match cause with
    | 3 | 6 => [cause368State cause c, cause368Delegated cause c]
    | 8 => [cause368State cause c, cause368Delegated cause c, cause8FiveGs cause c]
    | 7 => [cause7State cause c, cause7Rest cause c]
    | 9 => [cause9State cause c, cause9Delegated cause c]
    | 10 => [cause10State cause c, cause10Delegated cause c]
    | 11 | 35 => [cause11_35State cause, cause11_35Lists cause c, cause11_35Delegated cause c]
    | 12 => [cause12State cause, cause12Lists cause c]
    | 13 => [cause13State cause, cause13Lists cause c, cause13Delegated cause c]
    | 14 => [cause14State cause, cause14Lists cause c, cause14Periodic cause c,
        cause14Selection cause c, cause14Delegated cause c]
    | 15 => [cause15State cause, cause15Lists cause c, cause15Search cause c]
    | 22 => [cause22State cause c]
    | 25 => [cause25State cause c, cause25Delegated cause c]
    | 31 => [cause31State cause c, cause31Delegated cause c]
    | 36 => [cause36State cause, cause36Lists cause c]
    | 40 => [cause40State cause c]
    | 42 => [cause42State cause, cause42Delegated cause c]
    | 78 => [cause78State cause c]
    | 80 => [cause80State cause c, cause80Lists cause c]
    | 83 => [cause83State cause, cause83FiveGs cause c]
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
