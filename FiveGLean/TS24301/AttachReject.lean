/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachAccept

/-!
# TS 24.301 clause 5.5.1.2.5: attach not accepted by the network (ATTACH REJECT)

Computable model of the network side (choice of the EMM cause) and of the UE reaction per EMM
cause: update status, deleted identities, counters, forbidden lists, EMM substate, PLMN selection,
T3346, CSG list and the handling of unprotected rejects. Handling "as specified in TS 24.008 or
TS 24.501" is recorded as a delegation flag. Every UE rule of one EMM cause takes the received
cause and does nothing for another cause or when the cause does not apply. Every `@[req]` declaration cites at most four
requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.AttachReject

open FiveGLean.Spec

/-- EMM substates entered after an attach reject. -/
inductive RejState where
  | unchanged
  | deregNoImsi
  | dereg
  | deregPlmnSearch
  | deregLimitedService
  | deregNoCellAvailable
  | deregAttemptingToAttach
  deriving DecidableEq, Repr

/-- What the UE does on an attach reject. -/
structure AttachRejectEffect where
  eu : Option Nat := none
  deletesIdentity : Bool := false
  deletesEplmn : Bool := false
  resetsAttachCounter : Bool := false
  setsAttachCounter5 : Bool := false
  state : RejState := .unchanged
  usimInvalidEps : Bool := false
  usimInvalidNonEps : Bool := false
  counterGprsMax : Bool := false
  counterNonGprsMax : Bool := false
  counterPlmnMax : Bool := false
  forbiddenPlmn : Bool := false
  forbiddenPlmnGprs : Bool := false
  forbiddenPlmnS101 : Bool := false
  startsT3245 : Bool := false
  storeTaiRoaming : Bool := false
  storeTaiRegional : Bool := false
  memorizeNonIntegrity : Bool := false
  plmnSelection : Bool := false
  searchSuitableCell : Bool := false
  disableEutra : Bool := false
  enableN1 : Bool := false
  legacyHandled : Bool := false
  fiveGHandled : Bool := false
  deriving DecidableEq, Repr

/-- Context of a reject. -/
structure RejectCtx where
  integrityOk : Bool := false
  singleReg : Bool := false
  supportsAgbIu : Bool := false
  s101 : Bool := false
  t3245Configured : Bool := false
  /-- The reject was received without integrity protection. -/
  notProtected : Bool := false
  /-- The UE maintains the counter "SIM/USIM considered invalid for GPRS services". -/
  gprsCounter : Bool := false
  /-- The UE maintains the counter "SIM/USIM considered invalid for non-GPRS services". -/
  nonGprsCounter : Bool := false
  /-- The UE maintains a PLMN-specific attempt counter for the PLMN. -/
  plmnCounter : Bool := false
  /-- The reject was received from a CSG cell. -/
  csgCell : Bool := false
  /-- The UE has indicated support for CIoT optimizations and for N1 mode. -/
  ciotAndN1Indicated : Bool := false
  /-- The cell belongs to a 4G PLMN and access technology combination with specific satellite
  features. -/
  satelliteFeaturesCell : Bool := false
  /-- The UE indicated "disaster roaming attach" in the request. -/
  disasterAttach : Bool := false
  /-- The UE supports S&F satellite operation. -/
  sfSupported : Bool := false
  /-- The reject was received from an S&F satellite E-UTRAN cell. -/
  sfCell : Bool := false
  /-- The T3346 value IE, if present. -/
  t3346 : Option Nat := none
  t3346Deactivated : Bool := false
  deriving DecidableEq, Repr

def AttachRejectEffect.merge (a b : AttachRejectEffect) : AttachRejectEffect :=
  { eu := a.eu.orElse (fun _ => b.eu)
    deletesIdentity := a.deletesIdentity || b.deletesIdentity
    deletesEplmn := a.deletesEplmn || b.deletesEplmn
    resetsAttachCounter := a.resetsAttachCounter || b.resetsAttachCounter
    setsAttachCounter5 := a.setsAttachCounter5 || b.setsAttachCounter5
    state := if a.state == .unchanged then b.state else a.state
    usimInvalidEps := a.usimInvalidEps || b.usimInvalidEps
    usimInvalidNonEps := a.usimInvalidNonEps || b.usimInvalidNonEps
    counterGprsMax := a.counterGprsMax || b.counterGprsMax
    counterNonGprsMax := a.counterNonGprsMax || b.counterNonGprsMax
    counterPlmnMax := a.counterPlmnMax || b.counterPlmnMax
    forbiddenPlmn := a.forbiddenPlmn || b.forbiddenPlmn
    forbiddenPlmnGprs := a.forbiddenPlmnGprs || b.forbiddenPlmnGprs
    forbiddenPlmnS101 := a.forbiddenPlmnS101 || b.forbiddenPlmnS101
    startsT3245 := a.startsT3245 || b.startsT3245
    storeTaiRoaming := a.storeTaiRoaming || b.storeTaiRoaming
    storeTaiRegional := a.storeTaiRegional || b.storeTaiRegional
    memorizeNonIntegrity := a.memorizeNonIntegrity || b.memorizeNonIntegrity
    plmnSelection := a.plmnSelection || b.plmnSelection
    searchSuitableCell := a.searchSuitableCell || b.searchSuitableCell
    disableEutra := a.disableEutra || b.disableEutra
    enableN1 := a.enableN1 || b.enableN1
    legacyHandled := a.legacyHandled || b.legacyHandled
    fiveGHandled := a.fiveGHandled || b.fiveGHandled }

/-- Legacy (A/Gb, Iu) and 5GMM handling is delegated. -/
def delegated (c : RejectCtx) : AttachRejectEffect :=
  { legacyHandled := c.supportsAgbIu, fiveGHandled := c.singleReg }

/-- The S&F monitoring list part of the S&F satellite operation parameters. -/
inductive SfListUpdate where
  | newList (entries : List Nat)
  | deleteStored
  deriving DecidableEq, Repr

/-- S&F satellite operation parameters: a wait time, a monitoring list update, or both. -/
structure SfRejectParams where
  waitTime : Option Nat := none
  listUpdate : Option SfListUpdate := none
  deriving DecidableEq, Repr

/-- The contents of an ATTACH REJECT message. -/
structure AttachRejectMsg where
  emmCause : Nat
  /-- ESM cause of the PDN CONNECTIVITY REJECT carried in the ESM message container. -/
  pdnRejectEsmCause : Option Nat := none
  extendedEutranNotAllowed : Bool := false
  t3346 : Option Nat := none
  sf : Option SfRejectParams := none
  atucCurrentPlmnRestricted : List Nat := []
  integrityProtected : Bool := false
  deriving DecidableEq, Repr

/-- A request that cannot be accepted is answered with ATTACH REJECT and an EMM cause. -/
@[req "REQ-24301-5.5.1.2.5-001"]
def mmeAnswerAttach (rejectCause : Option Nat) : Option AttachRejectMsg :=
  rejectCause.map fun c => { emmCause := c }

/-- Why the default bearer part of an attach fails. -/
inductive DefaultBearerFailure where
  | bearerSetup
  | esmProcedure
  | operatorBarring
  deriving DecidableEq, Repr

/-- Without EMM-REGISTERED without PDN connection, a failed default bearer rejects the attach:
with #19 and the PDN CONNECTIVITY REJECT, or, for ESM cause #29 and by operator policy, with #15
and optionally the Extended EMM cause "E-UTRAN not allowed". -/
@[req "REQ-24301-5.5.1.2.5-003" "REQ-24301-5.5.1.2.5-004" "REQ-24301-5.5.1.2.5-005" "REQ-24301-5.5.1.2.5-006"]
def mmePdnAttachReject (ueSupportsNoPdn mmeSupportsNoPdn includedPdnRequest : Bool)
    (failure : Option DefaultBearerFailure) (esmCause : Nat) (policyUses15 addsExtendedCause : Bool) :
    Option AttachRejectMsg :=
  if !(ueSupportsNoPdn && mmeSupportsNoPdn) && includedPdnRequest && failure.isSome then
    if esmCause == 29 && policyUses15 then
      some { emmCause := 15, extendedEutranNotAllowed := addsExtendedCause }
    else some { emmCause := 19, pdnRejectEsmCause := some esmCause }
  else none

/-- Congestion control, NB-S1 operator determined barring and service gap control give #22 with
T3346 (for the service gap, optionally the remaining time of T3447). -/
@[req "REQ-24301-5.5.1.2.5-007" "REQ-24301-5.5.1.2.5-008" "REQ-24301-5.5.1.2.5-009"]
def mmeCongestionReject (nasCongestion nbS1 operatorBarring serviceGap assignsRemaining : Bool)
    (backoff t3447Remaining : Nat) : Option AttachRejectMsg :=
  if nasCongestion || (nbS1 && operatorBarring) then some { emmCause := 22, t3346 := some backoff }
  else if serviceGap then
    some { emmCause := 22, t3346 := if assignsRemaining then some t3447Remaining else none }
  else none

/-- Network side: congestion control, NB-S1 operator determined barring and the service gap
timer give #22 (with T3346); core network redirection gives #31. -/
@[req "REQ-24301-5.5.1.2.5-011"]
def mmeAttachRejectCause (congestion nbBarring serviceGap redirection : Bool) : Option Nat :=
  if congestion || nbBarring || serviceGap then some 22
  else if redirection then some 31 else none

@[req "REQ-24301-5.5.1.2.5-010"]
def mmeMayAddExtendedCiot (ciotIncompatible : Bool) (cause : Nat) : Bool := ciotIncompatible && cause == 15

/-- The S&F satellite operation parameters IE that the MME may include: a wait time duration, a
monitoring list or the deletion of the previous one, or both. No IE with neither to provide. -/
@[req "REQ-24301-5.5.1.2.5-016"]
def mmeSfRejectIe (waitTime : Option Nat) (listUpdate : Option SfListUpdate) :
    Option SfRejectParams :=
  if waitTime.isNone && listUpdate.isNone then none else some { waitTime, listUpdate }

/-- An S&F capable UE rejected for lack of a feeder link gets #83 and optionally the S&F
parameters. -/
@[req "REQ-24301-5.5.1.2.5-012" "REQ-24301-5.5.1.2.5-013" "REQ-24301-5.5.1.2.5-014" "REQ-24301-5.5.1.2.5-015"]
def mmeSfAttachReject (ueSf mmeSfMode noFeederLink : Bool) (params : Option SfRejectParams) :
    Option AttachRejectMsg :=
  if ueSf && mmeSfMode && noFeederLink then some { emmCause := 83, sf := params } else none

@[req "REQ-24301-5.5.1.2.5-017"]
def mmeCauseNot83WithoutSf (ueSf : Bool) (cause : Nat) : Bool := ueSf || cause != 83

/-- Disaster roaming that the MME does not support for the determined PLMN gives #80. -/
@[req "REQ-24301-5.5.1.2.5-018"]
def mmeDisasterReject (disasterAttach supportsDisasterRoaming : Bool) : Option Nat :=
  if disasterAttach && !supportsDisasterRoaming then some 80 else none

/-- #78 when the request comes over satellite access, or over non-satellite access from a UE with
NonSATLSP to a PLMN with the satellite features, and the location is not allowed. -/
@[req "REQ-24301-5.5.1.2.5-019"]
def mmeLocationReject (satelliteCell plmnHasSatelliteFeatures ueNonSatLsp locationNotAllowed : Bool) :
    Option AttachRejectMsg :=
  if (satelliteCell || (plmnHasSatelliteFeatures && ueNonSatLsp)) && locationNotAllowed then
    some { emmCause := 78 }
  else none

/-- ATUC: an integrity protected #15 with the utilization control IE of type "current PLMN" that
restricts the access technology of the cell of the request (and possibly others). -/
@[req "REQ-24301-5.5.1.2.5-020" "REQ-24301-5.5.1.2.5-021" "REQ-24301-5.5.3.2.5-019"
  "REQ-24301-5.5.3.2.5-020"]
def mmeAtucReject (ueSupportsAtuc disasterAttach operatorPolicyApplies secureExchange : Bool)
    (cellAccessTechnology : Nat) (otherRestricted : List Nat) : Option AttachRejectMsg :=
  if ueSupportsAtuc && !disasterAttach && operatorPolicyApplies && secureExchange then
    some { emmCause := 15, integrityProtected := true,
            atucCurrentPlmnRestricted := cellAccessTechnology :: otherRestricted }
  else none

/-- How the UE takes a received reject. -/
structure RejectReception where
  stopsT3410 : Bool
  entersMmIdle : Bool := false
  discards : Bool
  deriving DecidableEq, Repr

/-- T3410 stops for a protected message or a cause other than #25; an unprotected #25 or #78 is
discarded. The two rules overlap for an unprotected #78 (finding F24301-02): discarding wins. -/
@[req "REQ-24301-5.5.1.2.5-022" "REQ-24301-5.5.1.2.5-023"]
def ueOnAttachRejectReceived (integrityProtected : Bool) (cause : Nat) : RejectReception :=
  let discard := !integrityProtected && (cause == 25 || cause == 78)
  { stopsT3410 := !discard && (integrityProtected || cause != 25), discards := discard }

/-- The Forbidden TAI(s) IEs of the reject. -/
structure ForbiddenTaiIes where
  roaming : List Nat := []
  regional : List Nat := []
  deriving DecidableEq, Repr

/-- Several TAIs from satellite E-UTRAN that are all forbidden are reported in the roaming IE, the
regional provision IE, or both. -/
@[req "REQ-24301-5.5.1.2.5-024" "REQ-24301-5.5.1.2.5-025" "REQ-24301-5.5.1.2.5-026" "REQ-24301-5.5.1.2.5-027"]
def mmeForbiddenTaiReport (fromSatellite : Bool) (tais : List Nat) (forRoaming forRegional : Nat → Bool) :
    ForbiddenTaiIes :=
  if fromSatellite && 1 < tais.length && tais.all (fun t => forRoaming t || forRegional t) then
    { roaming := tais.filter forRoaming, regional := tais.filter forRegional }
  else {}

/-- Over satellite access the TAIs of the serving and equivalent PLMNs are added to the list; an
ATUC IE suppresses the roaming list. -/
@[req "REQ-24301-5.5.1.2.5-028" "REQ-24301-5.5.1.2.5-029"]
def ueRejectForbiddenTais (viaSatellite : Bool) (stored received : List (Nat × Nat)) (plmns : List Nat)
    (atucPresent roaming : Bool) : List (Nat × Nat) :=
  if !viaSatellite || (roaming && atucPresent) then stored
  else stored ++ received.filter (fun t => plmns.contains t.1 && !stored.contains t)

/-- #3, #6, #8: EU3, identities deleted, USIM invalid for EPS and non-EPS, equivalent PLMNs deleted,
EMM-DEREGISTERED.NO-IMSI. -/
@[req "REQ-24301-5.5.1.2.5-031" "REQ-24301-5.5.1.2.5-033"]
def c368State (cause : Nat) : AttachRejectEffect :=
  if cause == 3 || cause == 6 || cause == 8 then
    { eu := some 3, deletesIdentity := true, usimInvalidEps := true, usimInvalidNonEps := true,
      deletesEplmn := true, state := .deregNoImsi }
  else {}

/-- The events after which a USIM considered invalid is used again. -/
inductive UsimRevalidation where
  | switchOff
  | uiccRemoved
  | t3245Expiry
  deriving DecidableEq, Repr

/-- For which services the USIM is invalid, and until when. -/
structure UsimInvalidity where
  eps : Bool
  nonEps : Bool
  endsOn : List UsimRevalidation := [.switchOff, .uiccRemoved, .t3245Expiry]
  deriving DecidableEq, Repr

/-- #3, #6, #8: the USIM is invalid for EPS and non-EPS services. -/
@[req "REQ-24301-5.5.1.2.5-032"]
def c368UsimInvalidity (cause : Nat) : Option UsimInvalidity :=
  if cause == 3 || cause == 6 || cause == 8 then some { eps := true, nonEps := true } else none

/-- #7: the USIM is invalid for EPS services. -/
@[req "REQ-24301-5.5.1.2.5-040"]
def c7UsimInvalidity (cause : Nat) : Option UsimInvalidity :=
  if cause == 7 then some { eps := true, nonEps := false } else none

/-- The 5GMM state a single-registration UE enters with the explicit 5GMM handling of a cause. -/
inductive FiveGmmState where
  | deregistered
  deriving DecidableEq, Repr

/-- The explicit 5GMM handling of a cause by a single-registration UE. -/
structure FiveGmmSet where
  /-- The 5GMM state: every cause handled this way enters 5GMM-DEREGISTERED. -/
  state : FiveGmmState
  /-- The 5GS update status: 2 for 5U2 NOT UPDATED, 3 for 5U3 ROAMING NOT ALLOWED. -/
  updateStatus : Nat
  /-- 5G-GUTI, last visited registered TAI, TAI list and ngKSI. -/
  deletesIdentity : Bool
  resetsRegistrationCounter : Bool
  deriving DecidableEq, Repr

/-- #3, #6, #8: maintained counters set to their maximum after an integrity check, legacy handling,
and for #3 and #6 the 5GMM parameters in single-registration mode. -/
@[req "REQ-24301-5.5.1.2.5-034" "REQ-24301-5.5.1.2.5-035" "REQ-24301-5.5.1.2.5-036" "REQ-24301-5.5.1.2.5-037"]
def c368Counters (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 3 || cause == 6 || cause == 8 then
    { counterGprsMax := c.integrityOk && c.gprsCounter,
      counterNonGprsMax := c.integrityOk && c.nonGprsCounter,
      legacyHandled := c.supportsAgbIu, fiveGHandled := c.singleReg && (cause == 3 || cause == 6) }
  else {}

/-- #8 in 5GMM: 5U3 and the 5G identities deleted. -/
@[req "REQ-24301-5.5.1.2.5-038" "REQ-24301-5.5.3.2.5-040" "REQ-24301-5.5.3.3.5-020"]
def c8FiveGs (cause : Nat) (singleReg : Bool) : Option FiveGmmSet :=
  if cause == 8 && singleReg then
    some { state := .deregistered, updateStatus := 3, deletesIdentity := true, resetsRegistrationCounter := false }
  else none

/-- #7: EU3, identities deleted, USIM invalid for EPS, EMM-DEREGISTERED, GPRS counter maximum. -/
@[req "REQ-24301-5.5.1.2.5-039" "REQ-24301-5.5.1.2.5-041" "REQ-24301-5.5.1.2.5-042"]
def c7State (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 7 then
    { eu := some 3, deletesIdentity := true, usimInvalidEps := true, state := .dereg,
      counterGprsMax := c.integrityOk && c.gprsCounter }
  else {}

/-- #7: legacy and 5GMM handling. -/
@[req "REQ-24301-5.5.1.2.5-043" "REQ-24301-5.5.1.2.5-044"]
def c7Delegated (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 7 then delegated c else {}

/-- #11 and #35: EU3, identities and equivalent PLMNs deleted, attach counter reset. -/
@[req "REQ-24301-5.5.1.2.5-045" "REQ-24301-5.5.1.2.5-046"]
def c1135State (cause : Nat) : AttachRejectEffect :=
  if cause == 11 || cause == 35 then
    { eu := some 3, deletesIdentity := true, deletesEplmn := true, resetsAttachCounter := true }
  else {}

/-- #11 and #35 in S1 mode: forbidden PLMN list, T3245, PLMN-SEARCH and PLMN selection; in S101
mode the forbidden list for attach in S101 mode and NO-CELL-AVAILABLE. -/
@[req "REQ-24301-5.5.1.2.5-047" "REQ-24301-5.5.1.2.5-048" "REQ-24301-5.5.1.2.5-049" "REQ-24301-5.5.1.2.5-050"]
def c1135Plmn (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause != 11 && cause != 35 then {}
  else if c.s101 then
    { forbiddenPlmnS101 := true, state := .deregNoCellAvailable, startsT3245 := c.t3245Configured }
  else { forbiddenPlmn := true, state := .deregPlmnSearch, startsT3245 := c.t3245Configured,
         plmnSelection := true, counterPlmnMax := c.integrityOk && c.plmnCounter }

/-- #11 and #35: legacy handling; for #11 the 5GMM parameters in single-registration mode. -/
@[req "REQ-24301-5.5.1.2.5-051" "REQ-24301-5.5.1.2.5-052"]
def c1135Delegated (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 11 || cause == 35 then
    { legacyHandled := c.supportsAgbIu, fiveGHandled := c.singleReg && cause == 11 }
  else {}

/-- #35 in 5GMM: 5U3, identities deleted, registration attempt counter reset. -/
@[req "REQ-24301-5.5.1.2.5-053" "REQ-24301-5.5.1.2.5-054" "REQ-24301-5.5.3.2.5-066" "REQ-24301-5.5.3.2.5-067"]
def c35FiveGs (cause : Nat) (singleReg : Bool) : Option FiveGmmSet :=
  if cause == 35 && singleReg then
    some { state := .deregistered, updateStatus := 3, deletesIdentity := true, resetsRegistrationCounter := true }
  else none

/-- #12: EU3, identities deleted, counter reset; S1 mode stores the TAI as forbidden for regional
provision and enters LIMITED-SERVICE; S101 mode stores the PLMN. -/
@[req "REQ-24301-5.5.1.2.5-055" "REQ-24301-5.5.1.2.5-056" "REQ-24301-5.5.1.2.5-057" "REQ-24301-5.5.1.2.5-058"]
def c12State (cause : Nat) (c : RejectCtx) (integrityProtected : Bool) : AttachRejectEffect :=
  if cause != 12 then {}
  else if c.s101 then
    { eu := some 3, deletesIdentity := true, resetsAttachCounter := true,
      forbiddenPlmnS101 := true, state := .deregNoCellAvailable }
  else { eu := some 3, deletesIdentity := true, resetsAttachCounter := true,
         storeTaiRegional := true, state := .deregLimitedService,
         memorizeNonIntegrity := !integrityProtected }

/-- #12: legacy and 5GMM handling. -/
@[req "REQ-24301-5.5.1.2.5-060" "REQ-24301-5.5.1.2.5-061"]
def c12Delegated (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 12 then delegated c else {}

/-- In S101 mode (#12, #13, #14, #15, #36): the PLMN joins the list of forbidden PLMNs for attach
in S101 mode, NO-CELL-AVAILABLE is entered and T3245 starts when configured. -/
@[req "REQ-24301-5.5.1.2.5-059" "REQ-24301-5.5.1.2.5-068" "REQ-24301-5.5.1.2.5-077" "REQ-24301-5.5.1.2.5-093"]
def s101Reject (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if c.s101 && (cause == 12 || cause == 13 || cause == 14 || cause == 15 || cause == 36) then
    { forbiddenPlmnS101 := true, state := .deregNoCellAvailable, startsT3245 := c.t3245Configured }
  else {}

/-- #13: EU3, identities and equivalent PLMNs deleted, counter reset; the TAI is stored as
forbidden for roaming; LIMITED-SERVICE or optionally PLMN-SEARCH, otherwise a PLMN selection. -/
@[req "REQ-24301-5.5.1.2.5-062" "REQ-24301-5.5.1.2.5-063" "REQ-24301-5.5.1.2.5-064" "REQ-24301-5.5.1.2.5-065"]
def c13State (cause : Nat) (c : RejectCtx) (integrityProtected : Bool) : AttachRejectEffect :=
  if cause == 13 then
    { eu := some 3, deletesIdentity := true, deletesEplmn := true, resetsAttachCounter := true,
      storeTaiRoaming := !c.s101, memorizeNonIntegrity := !c.s101 && !integrityProtected,
      forbiddenPlmnS101 := c.s101 }
  else {}

/-- #13: LIMITED-SERVICE or, optionally, PLMN-SEARCH. -/
@[req "REQ-24301-5.5.1.2.5-066"]
def c13State2 (cause : Nat) (c : RejectCtx) (optionalPlmnSearch : Bool) : AttachRejectEffect :=
  if cause != 13 then {}
  else if c.s101 then { state := .deregNoCellAvailable }
  else { state := if optionalPlmnSearch then .deregPlmnSearch else .deregLimitedService }

/-- #13 in S1 mode: a PLMN selection, unless the UE is registered in N1 mode in dual-registration
mode. -/
@[req "REQ-24301-5.5.1.2.5-067"]
def c13PlmnSelection (cause : Nat) (s101 registeredInN1 dualRegistration : Bool) :
    AttachRejectEffect :=
  if cause == 13 then { plmnSelection := !s101 && !(registeredInN1 && dualRegistration) } else {}

/-- #13: legacy and 5GMM handling. -/
@[req "REQ-24301-5.5.1.2.5-069" "REQ-24301-5.5.1.2.5-070"]
def c13Delegated (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 13 then delegated c else {}

/-- #14: EU3, identities and equivalent PLMNs deleted, counter reset; the PLMN is stored in the
forbidden PLMNs for GPRS service (S1 mode), PLMN-SEARCH with T3245 and PLMN selection. -/
@[req "REQ-24301-5.5.1.2.5-071" "REQ-24301-5.5.1.2.5-072" "REQ-24301-5.5.1.2.5-073" "REQ-24301-5.5.1.2.5-074"]
def c14State (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause != 14 then {}
  else if c.s101 then
    { eu := some 3, deletesIdentity := true, deletesEplmn := true, resetsAttachCounter := true }
  else { eu := some 3, deletesIdentity := true, deletesEplmn := true, resetsAttachCounter := true,
         forbiddenPlmnGprs := true, state := .deregPlmnSearch, startsT3245 := c.t3245Configured }

/-- #14: a PLMN selection (S1 mode) and the A/Gb or Iu handling of TS 24.008. -/
@[req "REQ-24301-5.5.1.2.5-075" "REQ-24301-5.5.1.2.5-078"]
def c14Rest (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 14 then { plmnSelection := !c.s101, legacyHandled := c.supportsAgbIu } else {}

/-- #14 in S1 mode: an integrity protected reject sets a maintained PLMN-specific PS-attempt
counter to its maximum. -/
@[req "REQ-24301-5.5.1.2.5-076"]
def c14SetsPsAttemptCounterMax (cause : Nat) (c : RejectCtx) (maintainsCounter : Bool) : Bool :=
  cause == 14 && !c.s101 && c.integrityOk && maintainsCounter

/-- #14 in 5GMM: 5U3, identities deleted, registration attempt counter reset. -/
@[req "REQ-24301-5.5.1.2.5-079" "REQ-24301-5.5.1.2.5-080" "REQ-24301-5.5.3.2.5-097" "REQ-24301-5.5.3.2.5-098"]
def c14FiveGs (cause : Nat) (singleReg : Bool) : Option FiveGmmSet :=
  if cause == 14 && singleReg then
    some { state := .deregistered, updateStatus := 3, deletesIdentity := true, resetsRegistrationCounter := true }
  else none

/-- #15: EU3, identities deleted, attach attempt counter reset. -/
@[req "REQ-24301-5.5.1.2.5-081" "REQ-24301-5.5.1.2.5-082"]
def c15State (cause : Nat) : AttachRejectEffect :=
  if cause == 15 then { eu := some 3, deletesIdentity := true, resetsAttachCounter := true } else {}

/-- What the UE does with a received access technology utilization control IE. -/
inductive AtucHandling where
  | storeWithCurrentPlmn
  | ignore
  deriving DecidableEq, Repr

/-- #15: the IE of type "current PLMN" of an integrity checked reject is stored with the current
PLMN; otherwise the IE is ignored. -/
@[req "REQ-24301-5.5.1.2.5-083" "REQ-24301-5.5.1.2.5-084"]
def c15Atuc (cause : Nat) (present typeCurrentPlmn integrityOk : Bool) : Option AtucHandling :=
  if cause != 15 || !present then none
  else if typeCurrentPlmn && integrityOk then some .storeWithCurrentPlmn else some .ignore

/-- #15: the current TAI is stored as forbidden for roaming unless a protected reject carries
"Satellite E-UTRAN not allowed in PLMN" or the utilization control IE. -/
def c15StoresTai (cause : Nat) (integrityProtected satelliteNotAllowed atucIncluded : Bool) : Bool :=
  cause == 15 && (!satelliteNotAllowed || !integrityProtected) &&
    (!atucIncluded || !integrityProtected)

/-- #15: the current TAI joins the list of forbidden tracking areas for roaming when
`c15StoresTai` says so and it is not in that list yet. -/
@[req "REQ-24301-5.5.1.2.5-085"]
def c15StoreCurrentTai (lists : AttachAccept.ForbiddenTaiLists) (tai : Nat × Nat) (cause : Nat)
    (integrityProtected satelliteNotAllowed atucIncluded : Bool) : AttachAccept.ForbiddenTaiLists :=
  if c15StoresTai cause integrityProtected satelliteNotAllowed atucIncluded &&
      !lists.forRoaming.contains tai then
    { lists with forRoaming := lists.forRoaming ++ [tai] }
  else lists

/-- #15: LIMITED-SERVICE; a stored TAI of an unprotected reject is memorized as such. -/
@[req "REQ-24301-5.5.1.2.5-086" "REQ-24301-5.5.1.2.5-087"]
def c15Tai (cause : Nat) (c : RejectCtx) (integrityProtected satelliteNotAllowed atucIncluded : Bool) :
    AttachRejectEffect :=
  if cause == 15 then
    let stores := !c.s101 && c15StoresTai cause integrityProtected satelliteNotAllowed atucIncluded
    { storeTaiRoaming := stores, memorizeNonIntegrity := stores && !integrityProtected,
      state := if c.s101 then .deregNoCellAvailable else .deregLimitedService }
  else {}

/-- Values of the Extended EMM cause IE. -/
inductive ExtendedEmmCause where
  | eutranNotAllowed
  | nbIotNotAllowed
  | satelliteEutranNotAllowed
  deriving DecidableEq, Repr

/-- Where the UE searches for a suitable cell. -/
inductive CellSearch where
  | geranUtranNgran
  | eutran
  | otherTrackingArea
  | otherTrackingOrLocationArea
  | otherLocationAreaOr5gsTrackingArea
  deriving DecidableEq, Repr

/-- The reaction to the Extended EMM cause. -/
structure ExtendedReaction where
  disablesEutra : Bool := false
  mayDisableNbIot : Bool := false
  disablesSatelliteEutran : Bool := false
  search : Option CellSearch := none
  deriving DecidableEq, Repr

/-- #15 with the Extended EMM cause: E-UTRA disabling in WB-S1 mode, NB-IoT disabling in NB-S1
mode, satellite E-UTRAN disabling when configured and protected (else the value is ignored), each
followed by its cell search. -/
@[req "REQ-24301-5.5.1.2.5-088" "REQ-24301-5.5.1.2.5-090" "REQ-24301-5.5.1.2.5-091"]
def c15Extended (cause : Nat) (wbS1 nbS1 eutraDisablingSupported eutraDisablingEnabled
    satelliteDisablingConfigured integrityOk : Bool) (extended : Option ExtendedEmmCause) :
    ExtendedReaction :=
  if cause != 15 then {} else
  match extended with
  | some .eutranNotAllowed =>
    if wbS1 && eutraDisablingSupported && eutraDisablingEnabled then
      { disablesEutra := true, search := some .geranUtranNgran }
    else {}
  | some .nbIotNotAllowed => if nbS1 then { mayDisableNbIot := true, search := some .eutran } else {}
  | some .satelliteEutranNotAllowed =>
    if satelliteDisablingConfigured && integrityOk then
      { disablesSatelliteEutran := true, search := some .otherTrackingArea }
    else { search := some .otherTrackingArea }
  | none => {}

/-- #15 in NB-S1 mode with "NB-IoT not allowed": the UE chooses whether to disable the NB-IoT
capability and search E-UTRAN. -/
@[req "REQ-24301-5.5.1.2.5-089"]
def c15NbIot (cause : Nat) (nbS1 disables : Bool) (extended : Option ExtendedEmmCause) :
    ExtendedReaction :=
  if cause == 15 && nbS1 && extended == some .nbIotNotAllowed && disables then
    { mayDisableNbIot := true, search := some .eutran }
  else {}

/-- #15 in S1 mode when no Extended EMM cause value applies: the search is for a suitable cell in
another tracking area or in another location area. -/
@[req "REQ-24301-5.5.1.2.5-092"]
def c15DefaultSearch (cause : Nat) (s101 extendedValueApplies : Bool) : Option CellSearch :=
  if cause == 15 && !s101 && !extendedValueApplies then some .otherTrackingOrLocationArea else none

/-- #15 in S1 mode when no Extended EMM cause value applies: another tracking or location area is
searched; legacy and 5GMM handling. -/
@[req "REQ-24301-5.5.1.2.5-094" "REQ-24301-5.5.1.2.5-095"]
def c15Search (cause : Nat) (c : RejectCtx) (extendedValueApplies : Bool) : AttachRejectEffect :=
  if cause == 15 then
    AttachRejectEffect.merge
      { searchSuitableCell := !c.s101 && !extendedValueApplies, forbiddenPlmnS101 := c.s101 }
      (delegated c)
  else {}

/-- #22: a usable T3346 value is required, else the case is abnormal (5.5.1.2.6). -/
def t3346Usable (present : Bool) (value : Nat) (deactivated : Bool) : Bool :=
  present && value != 0 && !deactivated

/-- How a UE handles #22, depending on the T3346 value IE. -/
inductive C22Case where
  | proceed
  | abnormalCase
  deriving DecidableEq, Repr

/-- #22: the UE proceeds with a T3346 value that is present, neither zero nor deactivated; any
other case is an abnormal case (5.5.1.2.6). -/
@[req "REQ-24301-5.5.1.2.5-096"]
def c22Handling (cause : Nat) (value : Option Nat) (deactivated : Bool) : Option C22Case :=
  if cause != 22 then none
  else if value.any (fun v => t3346Usable true v deactivated) then some .proceed
  else some .abnormalCase

/-- #22 with a usable T3346 value: abort, reset the counter, EU2, ATTEMPTING-TO-ATTACH. -/
@[req "REQ-24301-5.5.1.2.5-097"]
def c22State (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 22 && c.t3346.any (fun v => t3346Usable true v c.t3346Deactivated) then
    { eu := some 2, resetsAttachCounter := true, state := .deregAttemptingToAttach }
  else {}

/-- #22: T3346 started with the received value when integrity protected, else with a random value
of the default range. -/
def t3346Start (cause : Nat) (integrityProtected : Bool) (received random : Nat) : Option Nat :=
  if cause == 22 then some (if integrityProtected then received else random) else none

/-- An action on timer T3346. -/
inductive T3346Action where
  | stop
  | start (value : Nat)
  deriving DecidableEq, Repr

/-- #22: a running T3346 is stopped before it is started again. -/
@[req "REQ-24301-5.5.3.2.5-116" "REQ-24301-5.5.3.3.5-099"]
def c22T3346Actions (cause : Nat) (running integrityProtected : Bool) (received random : Nat) :
    List T3346Action :=
  match t3346Start cause integrityProtected received random with
  | some v => (if running then [.stop] else []) ++ [.start v]
  | none => []

/-- #22 with a usable T3346 value: a running T3346 is stopped, then started with the received
value when the reject is integrity protected and with a random value otherwise. -/
@[req "REQ-24301-5.5.1.2.5-098" "REQ-24301-5.5.1.2.5-099" "REQ-24301-5.5.1.2.5-100"]
def c22T3346OnReject (cause : Nat) (value : Option Nat) (deactivated running integrityProtected : Bool)
    (random : Nat) : List T3346Action :=
  if value.any (fun v => t3346Usable true v deactivated) then
    c22T3346Actions cause running integrityProtected (value.getD 0) random
  else []

/-- #22: legacy and 5GMM handling. -/
def c22Delegated (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 22 then delegated c else {}

/-- #22 with a usable T3346 value: the legacy handling and, in single-registration mode, the 5GMM
handling. -/
@[req "REQ-24301-5.5.1.2.5-101" "REQ-24301-5.5.1.2.5-102"]
def c22DelegatedWhenProceeding (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if c22Handling cause c.t3346 c.t3346Deactivated == some .proceed then c22Delegated cause c else {}

/-- #25 from a CSG cell, integrity protected: EU3, counter reset, LIMITED-SERVICE. -/
@[req "REQ-24301-5.5.1.2.5-103" "REQ-24301-5.5.1.2.5-104"]
def c25State (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 25 && c.csgCell && !c.notProtected then
    { eu := some 3, resetsAttachCounter := true, state := .deregLimitedService }
  else {}

/-- #25: the CSG leaves the Allowed CSG list. -/
@[req "REQ-24301-5.5.1.2.5-105"]
def c25Csg (cause : Nat) (c : RejectCtx) (allowed : List (Nat × Nat)) (csgId plmn : Nat) :
    List (Nat × Nat) :=
  if cause == 25 && c.csgCell && !c.notProtected then allowed.filter (fun e => e != (csgId, plmn))
  else allowed

/-- #25: a suitable cell is searched; A/Gb or Iu handling of TS 24.008. -/
@[req "REQ-24301-5.5.1.2.5-107" "REQ-24301-5.5.1.2.5-108"]
def c25Delegated (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 25 && c.csgCell && !c.notProtected then
    AttachRejectEffect.merge { searchSuitableCell := true } (delegated c)
  else {}

/-- #25 in 5GMM: 5U3 and registration attempt counter reset. -/
@[req "REQ-24301-5.5.1.2.5-109"]
def c25FiveGs (cause : Nat) (csgCell singleReg : Bool) : Option FiveGmmSet :=
  if cause == 25 && csgCell && singleReg then
    some { state := .deregistered, updateStatus := 3, deletesIdentity := false, resetsRegistrationCounter := true }
  else none

/-- #31 in a UE that indicated CIoT optimizations and N1 mode: EU3, identities deleted, counter
reset, N1 mode enabled, E-UTRA disabled, NO-CELL-AVAILABLE, 5GMM handling. -/
@[req "REQ-24301-5.5.1.2.5-110" "REQ-24301-5.5.1.2.5-111" "REQ-24301-5.5.1.2.5-112" "REQ-24301-5.5.1.2.5-113"]
def c31State (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 31 && c.ciotAndN1Indicated then
    { eu := some 3, deletesIdentity := true, resetsAttachCounter := true, enableN1 := true,
      disableEutra := true, state := .deregNoCellAvailable, fiveGHandled := c.singleReg }
  else {}

/-- #36: EU3, identities and equivalent PLMNs deleted, counter reset, forbidden PLMN list with
T3245, PLMN-SEARCH and PLMN selection. -/
@[req "REQ-24301-5.5.1.2.5-114" "REQ-24301-5.5.1.2.5-115" "REQ-24301-5.5.1.2.5-116" "REQ-24301-5.5.1.2.5-117"]
def c36State (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 36 then
    { eu := some 3, deletesIdentity := true, deletesEplmn := true, resetsAttachCounter := true,
      forbiddenPlmn := !c.s101, forbiddenPlmnS101 := c.s101,
      state := if c.s101 then .deregNoCellAvailable else .deregPlmnSearch,
      startsT3245 := c.t3245Configured && !c.s101, plmnSelection := !c.s101 }
  else {}

/-- #36: maintained PLMN counter set to its maximum (S1 mode); 5GMM handling. -/
@[req "REQ-24301-5.5.1.2.5-118" "REQ-24301-5.5.1.2.5-120"]
def c36Rest (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 36 then
    { counterPlmnMax := !c.s101 && c.integrityOk && c.plmnCounter, fiveGHandled := c.singleReg }
  else {}

/-- #36 in S101 mode. -/
@[req "REQ-24301-5.5.1.2.5-119"]
def c36S101 (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 36 then s101Reject cause c else {}

/-- #42: EU2, identities and equivalent PLMNs deleted, counter 5, E-UTRA disabled, PLMN-SEARCH and
PLMN selection. -/
@[req "REQ-24301-5.5.1.2.5-121" "REQ-24301-5.5.1.2.5-123"]
def c42State (cause : Nat) : AttachRejectEffect :=
  if cause == 42 then
    { eu := some 2, deletesIdentity := true, deletesEplmn := true, setsAttachCounter5 := true,
      disableEutra := true, state := .deregPlmnSearch, plmnSelection := true }
  else {}

/-- #42: the seconds during which the timer runs and E-UTRA stays disabled: twice T, or an
implementation value when the higher priority PLMN search is disabled. -/
@[req "REQ-24301-5.5.1.2.5-122" "REQ-24301-5.5.3.2.5-144" "REQ-24301-5.5.3.3.5-133"]
def c42EutraDisabledFor (cause : Nat) (tValue : Option Nat) (implementationValue : Nat) :
    Option Nat :=
  if cause != 42 then none else
  match tValue with
  | some t => some (2 * t)
  | none => some implementationValue

/-- The GMM state the UE enters with the explicit GMM handling of #42. -/
inductive GmmState where
  | deregistered
  deriving DecidableEq, Repr

/-- The explicit GMM handling of #42 in A/Gb or Iu mode. -/
structure GmmSet where
  /-- The GMM state: GMM-DEREGISTERED. -/
  state : GmmState
  /-- The GPRS update status: 2 for GU2 NOT UPDATED. -/
  updateStatus : Nat
  /-- P-TMSI, P-TMSI signature, RAI and GPRS ciphering key sequence number. -/
  deletesIdentity : Bool
  deriving DecidableEq, Repr

/-- #42 in A/Gb or Iu mode: GU2 and the GPRS identities deleted. -/
@[req "REQ-24301-5.5.1.2.5-124" "REQ-24301-5.5.3.2.5-146"]
def c42Gmm (cause : Nat) (supportsAgbIu : Bool) : Option GmmSet :=
  if cause == 42 && supportsAgbIu then some { state := .deregistered, updateStatus := 2, deletesIdentity := true } else none

/-- #42 in 5GMM: 5U2 and the 5G identities deleted. -/
@[req "REQ-24301-5.5.1.2.5-125" "REQ-24301-5.5.3.2.5-147" "REQ-24301-5.5.3.3.5-136"]
def c42FiveGs (cause : Nat) (singleReg : Bool) : Option FiveGmmSet :=
  if cause == 42 && singleReg then
    some { state := .deregistered, updateStatus := 2, deletesIdentity := true, resetsRegistrationCounter := false }
  else none

/-- #78 from a cell not deployed with the satellite features is an abnormal case. -/
@[req "REQ-24301-5.5.1.2.5-126"]
def c78IsAbnormal (cause : Nat) (cellHasSatelliteFeatures : Bool) : Bool :=
  cause == 78 && !cellHasSatelliteFeatures

/-- #78 from a cell with satellite features, integrity protected: EU3, equivalent PLMNs and
identities deleted, counter reset, PLMN-SEARCH and PLMN selection; 5GMM handling of TS 24.501. -/
@[req "REQ-24301-5.5.1.2.5-127" "REQ-24301-5.5.1.2.5-128" "REQ-24301-5.5.1.2.5-130"]
def c78State (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 78 && c.satelliteFeaturesCell && !c.notProtected then
    { eu := some 3, deletesIdentity := true, deletesEplmn := true, resetsAttachCounter := true,
      state := .deregPlmnSearch, plmnSelection := true, fiveGHandled := c.singleReg }
  else {}

/-- The lists of PLMNs not allowed at the present UE location. -/
inductive NotAllowedList where
  | plmnsNotAllowedAtLocation
  | lspPlmnsNotAllowedAtLocation
  deriving DecidableEq, Repr

/-- An entry stored for #78, with its timer instance. -/
structure NotAllowedEntry where
  list : NotAllowedList
  plmn : Nat
  /-- The E-UTRAN access technology of a PLMN/access technology combination. -/
  eutranCombination : Bool
  location : Option Nat
  startsTimer : Bool := true
  deriving DecidableEq, Repr

/-- #78: what the UE stores, by the access the reject was received on. -/
def c78Stores (cause : Nat) (satelliteAccess : Bool) (plmn : Nat) (location : Option Nat) :
    Option NotAllowedEntry :=
  if cause != 78 then none
  else if satelliteAccess then
    some { list := .plmnsNotAllowedAtLocation, plmn, eutranCombination := false, location }
  else some { list := .lspPlmnsNotAllowedAtLocation, plmn, eutranCombination := true, location }

/-- #78 from an integrity protected reject of a cell with the satellite features: the entry the
UE stores. Another cell is an abnormal case. -/
@[req "REQ-24301-5.5.1.2.5-129"]
def c78StoresEntry (cause : Nat) (c : RejectCtx) (satelliteAccess : Bool) (plmn : Nat)
    (location : Option Nat) : Option NotAllowedEntry :=
  if c.satelliteFeaturesCell && !c.notProtected then c78Stores cause satelliteAccess plmn location
  else none

/-- #80 after a disaster roaming attach: abort, EU2, PLMN-SEARCH, identities deleted, counter
reset. -/
@[req "REQ-24301-5.5.1.2.5-131" "REQ-24301-5.5.1.2.5-132" "REQ-24301-5.5.1.2.5-133"]
def disasterState (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 80 && c.disasterAttach then
    { eu := some 2, deletesIdentity := true, resetsAttachCounter := true, state := .deregPlmnSearch }
  else {}

/-- #80: whether disaster roaming attach may be tried again: not on the PLMN for the determined
PLMN with disaster condition for the chosen 12 to 24 hours, not on the PLMN at all for disaster
roaming for the chosen 3 to 10 minutes. -/
def disasterAttachAllowed (cause : Nat) (samePlmn sameDeterminedPlmn : Bool)
    (elapsedMin pairPeriodMin plmnPeriodMin : Nat) : Bool :=
  cause != 80 ||
    (!(samePlmn && sameDeterminedPlmn && elapsedMin < max 720 (min pairPeriodMin 1440)) &&
      !(samePlmn && elapsedMin < max 3 (min plmnPeriodMin 10)))

/-- #80 received after a disaster roaming attach: whether that attach may be tried again. Without
"disaster roaming attach" in the request the reject is an abnormal case. -/
@[req "REQ-24301-5.5.1.2.5-134" "REQ-24301-5.5.1.2.5-135"]
def disasterRetryAllowed (cause : Nat) (c : RejectCtx) (samePlmn sameDeterminedPlmn : Bool)
    (elapsedMin pairPeriodMin plmnPeriodMin : Nat) : Option Bool :=
  if cause == 80 && c.disasterAttach then
    some (disasterAttachAllowed cause samePlmn sameDeterminedPlmn elapsedMin pairPeriodMin
      plmnPeriodMin)
  else none

/-- #80: PLMN selection, maintained PLMN counter maximum, 5GMM handling. -/
@[req "REQ-24301-5.5.1.2.5-136" "REQ-24301-5.5.1.2.5-137" "REQ-24301-5.5.1.2.5-138"]
def disasterRest (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 80 && c.disasterAttach then
    { plmnSelection := true, counterPlmnMax := c.integrityOk && c.plmnCounter,
      fiveGHandled := c.singleReg }
  else {}

/-- #83 from an S&F satellite cell in a UE supporting S&F: abort, reset the counter, EU2,
ATTEMPTING-TO-ATTACH. -/
@[req "REQ-24301-5.5.1.2.5-139"]
def c83State (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  if cause == 83 && c.sfSupported && c.sfCell then
    { eu := some 2, resetsAttachCounter := true, state := .deregAttemptingToAttach }
  else {}

/-- The S&F timer actions on a reject. -/
structure SfTimerActions where
  stopsT3451AndT3452 : Bool := false
  startsT3452 : Option Nat := none
  deriving DecidableEq, Repr

/-- #83: a non-zero S&F wait time restarts T3452: with that value for a protected reject, otherwise
with the value for unprotected messages of clause 4.11.5.2. -/
def sfTimersAfterReject (cause : Nat) (ueSf : Bool) (waitTime : Option Nat)
    (integrityProtected : Bool) (unprotectedValue : Nat) : SfTimerActions :=
  match waitTime with
  | some (w + 1) =>
    if cause == 83 && ueSf then
      { stopsT3451AndT3452 := true,
        startsT3452 := some (if integrityProtected then w + 1 else unprotectedValue) }
    else {}
  | _ => {}

/-- #83 from an S&F satellite cell: the timer actions of a UE supporting S&F. A reject from another
cell is an abnormal case. -/
@[req "REQ-24301-5.5.1.2.5-140" "REQ-24301-5.5.1.2.5-141"]
def sfTimersAfterSfCellReject (cause : Nat) (c : RejectCtx) (waitTime : Option Nat)
    (unprotectedValue : Nat) : SfTimerActions :=
  if c.sfCell then
    sfTimersAfterReject cause c.sfSupported waitTime (!c.notProtected) unprotectedValue
  else {}

/-- #83 in 5GMM: 5U2 and registration attempt counter reset. -/
def c83FiveGs (cause : Nat) (singleReg : Bool) : Option FiveGmmSet :=
  if cause == 83 && singleReg then
    some { state := .deregistered, updateStatus := 2, deletesIdentity := false, resetsRegistrationCounter := true }
  else none

/-- #83 from an S&F satellite cell in a UE supporting S&F: the 5GMM handling. -/
@[req "REQ-24301-5.5.1.2.5-143"]
def c83FiveGsFromSfCell (cause : Nat) (c : RejectCtx) : Option FiveGmmSet :=
  if c.sfSupported && c.sfCell then c83FiveGs cause c.singleReg else none

/-- The reject effect of a cause, composed from the pieces above. -/
def attachRejectEffectFor (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  let parts : List AttachRejectEffect :=
    match cause with
    | 3 | 6 => [c368State cause, c368Counters cause c]
    | 8 => [c368State cause, c368Counters cause c,
        { fiveGHandled := (c8FiveGs cause c.singleReg).isSome }]
    | 7 => [c7State cause c, c7Delegated cause c]
    | 11 | 35 => [c1135State cause, c1135Plmn cause c, c1135Delegated cause c]
    | 12 => [c12State cause c c.notProtected.not, c12Delegated cause c, s101Reject cause c]
    | 13 => [c13State cause c c.notProtected.not, c13State2 cause c false,
        c13PlmnSelection cause c.s101 false false, c13Delegated cause c, s101Reject cause c]
    | 14 => [c14State cause c, c14Rest cause c, delegated c, s101Reject cause c]
    | 15 => [c15State cause, c15Tai cause c c.notProtected.not false false,
        c15Search cause c false, s101Reject cause c]
    | 22 => [c22State cause c, c22Delegated cause c]
    | 25 => [c25State cause c, c25Delegated cause c]
    | 31 => [c31State cause c]
    | 36 => [c36State cause c, c36Rest cause c, c36S101 cause c]
    | 42 => [c42State cause, delegated c]
    | 78 => [c78State cause c]
    | 80 => [disasterState cause c, disasterRest cause c]
    | 83 => [c83State cause c, delegated c]
    | _ => []
  parts.foldl AttachRejectEffect.merge {}

end FiveGLean.TS24301.AttachReject
