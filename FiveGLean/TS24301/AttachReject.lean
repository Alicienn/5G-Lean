/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachAccept

/-!
# TS 24.301 clause 5.5.1.2.5: attach not accepted by the network (ATTACH REJECT)

Computable model of the network side (choice of the EMM cause) and of the UE reaction per EMM
cause: update status, deleted identities, counters, forbidden lists, EMM substate, PLMN selection,
T3346, CSG list and the handling of unprotected rejects. Handling "as specified in TS 24.008 or
TS 24.501" is recorded as a delegation flag. Every `@[req]` declaration cites at most four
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

/-- Network side: a reject caused by the PDN connectivity reject is combined with it and uses
EMM cause #19; with ESM cause #29 and operator policy the cause is #15 and the Extended EMM cause
IE "E-UTRAN not allowed" may be included. -/
@[req "REQ-24301-5.5.1.2.5-001" "REQ-24301-5.5.1.2.5-002" "REQ-24301-5.5.1.2.5-003" "REQ-24301-5.5.1.2.5-004"]
def mmeCauseForPdnReject (esmCause29 : Bool) : Nat := if esmCause29 then 15 else 19

@[req "REQ-24301-5.5.1.2.5-005" "REQ-24301-5.5.1.2.5-006"]
def mmeMayAddExtendedCause (esmCause29 : Bool) : Bool := esmCause29

/-- Network side: congestion control, NB-S1 operator determined barring and the service gap
timer give #22 (with T3346); CIoT incompatibility gives #15; core network redirection gives #31. -/
@[req "REQ-24301-5.5.1.2.5-007" "REQ-24301-5.5.1.2.5-008" "REQ-24301-5.5.1.2.5-009" "REQ-24301-5.5.1.2.5-011"]
def mmeAttachRejectCause (congestion nbBarring serviceGap redirection : Bool) : Option Nat :=
  if congestion || nbBarring || serviceGap then some 22
  else if redirection then some 31 else none

@[req "REQ-24301-5.5.1.2.5-010"]
def mmeMayAddExtendedCiot (ciotIncompatible : Bool) (cause : Nat) : Bool := ciotIncompatible && cause == 15

/-- S&F satellite operation: #83 without a feeder link when the UE supports S&F, with a wait time,
a monitoring list, a deletion indication or both a wait time and the list; never #83 otherwise. -/
@[req "REQ-24301-5.5.1.2.5-012" "REQ-24301-5.5.1.2.5-013" "REQ-24301-5.5.1.2.5-014" "REQ-24301-5.5.1.2.5-015"]
def mmeSfRejectCause (ueSf mmeSfMode noFeederLink : Bool) : Option Nat :=
  if ueSf && mmeSfMode && noFeederLink then some 83 else none

@[req "REQ-24301-5.5.1.2.5-016" "REQ-24301-5.5.1.2.5-017"]
def mmeCauseNot83WithoutSf (ueSf : Bool) (cause : Nat) : Bool := ueSf || cause != 83

/-- Disaster roaming not supported for the determined PLMN, or the UE is where the network may not
operate (cause #78). -/
@[req "REQ-24301-5.5.1.2.5-018" "REQ-24301-5.5.1.2.5-019"]
def mmeRejectNotAllowed (disasterUnsupported notAllowedLocation : Bool) : Option Nat :=
  if notAllowedLocation then some 78 else if disasterUnsupported then some 80 else none

/-- ATUC reject: integrity protected, #15, ATUC IE with "current PLMN" restricting the serving RAT. -/
@[req "REQ-24301-5.5.1.2.5-020" "REQ-24301-5.5.1.2.5-021"]
def atucRejectCorrect (integrityProtected : Bool) (cause : Nat) (typeCurrentPlmn servingRatRestricted : Bool) :
    Bool :=
  integrityProtected && cause == 15 && typeCurrentPlmn && servingRatRestricted

/-- On receipt the UE stops T3410 when the message is integrity protected or the cause is not #25;
an unprotected #25 or #78 is discarded. -/
@[req "REQ-24301-5.5.1.2.5-022" "REQ-24301-5.5.1.2.5-023"]
def ueOnAttachRejectReceived (integrityProtected : Bool) (cause : Nat) : Bool × Bool :=
  let discard := !integrityProtected && (cause == 25 || cause == 78)
  (!discard && (integrityProtected || cause != 25), discard)

/-- The MME reports forbidden TAIs when all received TAIs are forbidden; the UE stores the ones of
the serving or equivalent PLMNs (roaming TAIs only without an ATUC IE). -/
@[req "REQ-24301-5.5.1.2.5-024" "REQ-24301-5.5.1.2.5-025" "REQ-24301-5.5.1.2.5-026" "REQ-24301-5.5.1.2.5-027"]
def mmeReportsAllForbidden (tais : List Nat) (forbidden : Nat → Bool) : Bool :=
  !tais.isEmpty && tais.all forbidden

@[req "REQ-24301-5.5.1.2.5-028" "REQ-24301-5.5.1.2.5-029"]
def ueRejectForbiddenTais (stored received : List (Nat × Nat)) (plmns : List Nat) (atucPresent roaming : Bool) :
    List (Nat × Nat) :=
  if roaming && atucPresent then stored
  else stored ++ received.filter (fun t => plmns.contains t.1 && !stored.contains t)

/-- The UE acts on the EMM cause value. -/
@[req "REQ-24301-5.5.1.2.5-030"]
def actsOnCause (cause : Nat) : Bool := cause != 0

/-- #3, #6, #8: EU3, identities deleted, USIM invalid for EPS and non-EPS, equivalent PLMNs deleted,
EMM-DEREGISTERED.NO-IMSI. -/
@[req "REQ-24301-5.5.1.2.5-031" "REQ-24301-5.5.1.2.5-032" "REQ-24301-5.5.1.2.5-033"]
def c368State (_c : RejectCtx) : AttachRejectEffect :=
  { eu := some 3, deletesIdentity := true, usimInvalidEps := true, usimInvalidNonEps := true,
    deletesEplmn := true, state := .deregNoImsi }

@[req "REQ-24301-5.5.1.2.5-034" "REQ-24301-5.5.1.2.5-035" "REQ-24301-5.5.1.2.5-036" "REQ-24301-5.5.1.2.5-037"]
def c368Counters (c : RejectCtx) : AttachRejectEffect :=
  { counterGprsMax := c.integrityOk, counterNonGprsMax := c.integrityOk,
    legacyHandled := c.supportsAgbIu, fiveGHandled := c.singleReg }

@[req "REQ-24301-5.5.1.2.5-038"]
def c8FiveGs (c : RejectCtx) : AttachRejectEffect := { fiveGHandled := c.singleReg }

/-- #7: EU3, identities deleted, USIM invalid for EPS, EMM-DEREGISTERED. -/
@[req "REQ-24301-5.5.1.2.5-039" "REQ-24301-5.5.1.2.5-040" "REQ-24301-5.5.1.2.5-041" "REQ-24301-5.5.1.2.5-042"]
def c7State (c : RejectCtx) : AttachRejectEffect :=
  { eu := some 3, deletesIdentity := true, usimInvalidEps := true, state := .dereg,
    counterGprsMax := c.integrityOk }

@[req "REQ-24301-5.5.1.2.5-043" "REQ-24301-5.5.1.2.5-044"]
def c7Delegated (c : RejectCtx) : AttachRejectEffect := delegated c

/-- #11 and #35: EU3, identities and equivalent PLMNs deleted, attach counter reset. -/
@[req "REQ-24301-5.5.1.2.5-045" "REQ-24301-5.5.1.2.5-046"]
def c1135State (_c : RejectCtx) : AttachRejectEffect :=
  { eu := some 3, deletesIdentity := true, deletesEplmn := true, resetsAttachCounter := true }

/-- #11 and #35 in S1 mode: forbidden PLMN list, T3245, PLMN-SEARCH and PLMN selection; in S101
mode the forbidden list for attach in S101 mode and NO-CELL-AVAILABLE. -/
@[req "REQ-24301-5.5.1.2.5-047" "REQ-24301-5.5.1.2.5-048" "REQ-24301-5.5.1.2.5-049" "REQ-24301-5.5.1.2.5-050"]
def c1135Plmn (c : RejectCtx) : AttachRejectEffect :=
  if c.s101 then { forbiddenPlmnS101 := true, state := .deregNoCellAvailable, startsT3245 := c.t3245Configured }
  else { forbiddenPlmn := true, state := .deregPlmnSearch, startsT3245 := c.t3245Configured,
         plmnSelection := true, counterPlmnMax := c.integrityOk }

@[req "REQ-24301-5.5.1.2.5-051" "REQ-24301-5.5.1.2.5-052" "REQ-24301-5.5.1.2.5-053" "REQ-24301-5.5.1.2.5-054"]
def c1135Delegated (c : RejectCtx) : AttachRejectEffect :=
  { legacyHandled := c.supportsAgbIu, fiveGHandled := c.singleReg, resetsAttachCounter := c.singleReg }

/-- #12: EU3, identities deleted, counter reset; S1 mode stores the TAI as forbidden for regional
provision and enters LIMITED-SERVICE; S101 mode stores the PLMN. -/
@[req "REQ-24301-5.5.1.2.5-055" "REQ-24301-5.5.1.2.5-056" "REQ-24301-5.5.1.2.5-057" "REQ-24301-5.5.1.2.5-058"]
def c12State (c : RejectCtx) (integrityProtected : Bool) : AttachRejectEffect :=
  if c.s101 then { eu := some 3, deletesIdentity := true, resetsAttachCounter := true,
                   forbiddenPlmnS101 := true, state := .deregNoCellAvailable }
  else { eu := some 3, deletesIdentity := true, resetsAttachCounter := true,
         storeTaiRegional := true, state := .deregLimitedService,
         memorizeNonIntegrity := !integrityProtected }

@[req "REQ-24301-5.5.1.2.5-059" "REQ-24301-5.5.1.2.5-060" "REQ-24301-5.5.1.2.5-061"]
def c12Delegated (c : RejectCtx) : AttachRejectEffect := delegated c

/-- #13: EU3, identities and equivalent PLMNs deleted, counter reset; the TAI is stored as
forbidden for roaming; LIMITED-SERVICE or optionally PLMN-SEARCH, otherwise a PLMN selection. -/
@[req "REQ-24301-5.5.1.2.5-062" "REQ-24301-5.5.1.2.5-063" "REQ-24301-5.5.1.2.5-064" "REQ-24301-5.5.1.2.5-065"]
def c13State (c : RejectCtx) (integrityProtected : Bool) : AttachRejectEffect :=
  { eu := some 3, deletesIdentity := true, deletesEplmn := true, resetsAttachCounter := true,
    storeTaiRoaming := !c.s101, memorizeNonIntegrity := !c.s101 && !integrityProtected,
    forbiddenPlmnS101 := c.s101 }

@[req "REQ-24301-5.5.1.2.5-066" "REQ-24301-5.5.1.2.5-067" "REQ-24301-5.5.1.2.5-068"]
def c13State2 (c : RejectCtx) (optionalPlmnSearch : Bool) : AttachRejectEffect :=
  if c.s101 then { state := .deregNoCellAvailable }
  else { state := if optionalPlmnSearch then .deregPlmnSearch else .deregLimitedService,
         plmnSelection := optionalPlmnSearch }

@[req "REQ-24301-5.5.1.2.5-069" "REQ-24301-5.5.1.2.5-070"]
def c13Delegated (c : RejectCtx) : AttachRejectEffect := delegated c

/-- #14: EU3, identities and equivalent PLMNs deleted, counter reset; the PLMN is stored in the
forbidden PLMNs for GPRS service (S1 mode), PLMN-SEARCH with T3245 and PLMN selection. -/
@[req "REQ-24301-5.5.1.2.5-071" "REQ-24301-5.5.1.2.5-072" "REQ-24301-5.5.1.2.5-073" "REQ-24301-5.5.1.2.5-074"]
def c14State (c : RejectCtx) : AttachRejectEffect :=
  if c.s101 then { eu := some 3, deletesIdentity := true, deletesEplmn := true,
                   resetsAttachCounter := true }
  else { eu := some 3, deletesIdentity := true, deletesEplmn := true, resetsAttachCounter := true,
         forbiddenPlmnGprs := true, state := .deregPlmnSearch, startsT3245 := c.t3245Configured }

@[req "REQ-24301-5.5.1.2.5-075" "REQ-24301-5.5.1.2.5-076" "REQ-24301-5.5.1.2.5-077" "REQ-24301-5.5.1.2.5-078"]
def c14Rest (c : RejectCtx) : AttachRejectEffect :=
  if c.s101 then { forbiddenPlmnS101 := true, state := .deregNoCellAvailable,
                   legacyHandled := c.supportsAgbIu }
  else { plmnSelection := true, counterPlmnMax := c.integrityOk, legacyHandled := c.supportsAgbIu }

@[req "REQ-24301-5.5.1.2.5-079" "REQ-24301-5.5.1.2.5-080"]
def c14FiveGs (c : RejectCtx) : AttachRejectEffect :=
  { fiveGHandled := c.singleReg, resetsAttachCounter := c.singleReg }

/-- #15: EU3, identities deleted, counter reset, the TAI forbidden for roaming, LIMITED-SERVICE; the
ATUC IE is stored when its type is "current PLMN" and the message passed the integrity check,
otherwise ignored. -/
@[req "REQ-24301-5.5.1.2.5-081" "REQ-24301-5.5.1.2.5-082" "REQ-24301-5.5.1.2.5-083" "REQ-24301-5.5.1.2.5-084"]
def c15State (_c : RejectCtx) (atucCurrentPlmn integrityOk : Bool) : AttachRejectEffect :=
  { eu := some 3, deletesIdentity := true, resetsAttachCounter := true,
    storeTaiRoaming := !(atucCurrentPlmn && integrityOk) }

@[req "REQ-24301-5.5.1.2.5-085" "REQ-24301-5.5.1.2.5-086" "REQ-24301-5.5.1.2.5-087"]
def c15Tai (c : RejectCtx) (integrityProtected : Bool) : AttachRejectEffect :=
  { storeTaiRoaming := true, memorizeNonIntegrity := !integrityProtected,
    state := if c.s101 then .deregNoCellAvailable else .deregLimitedService }

/-- #15 with the Extended EMM cause: E-UTRA is disabled for "E-UTRAN not allowed" when allowed,
NB-IoT may be disabled, satellite E-UTRA is disabled when configured; else another tracking area
or location area is searched. -/
@[req "REQ-24301-5.5.1.2.5-088" "REQ-24301-5.5.1.2.5-089" "REQ-24301-5.5.1.2.5-090" "REQ-24301-5.5.1.2.5-091"]
def c15Extended (wbS1 nbS1 eutraDisablingAllowed satelliteDisablingAllowed integrityOk : Bool)
    (extended : Option Nat) : AttachRejectEffect :=
  match extended with
  | some 0 => if wbS1 && eutraDisablingAllowed then { disableEutra := true } else {}
  | some 1 => if nbS1 then { searchSuitableCell := true } else {}
  | some 2 => if satelliteDisablingAllowed && integrityOk then { disableEutra := true }
              else { searchSuitableCell := true }
  | _ => {}

@[req "REQ-24301-5.5.1.2.5-092" "REQ-24301-5.5.1.2.5-093" "REQ-24301-5.5.1.2.5-094" "REQ-24301-5.5.1.2.5-095"]
def c15Search (c : RejectCtx) : AttachRejectEffect :=
  AttachRejectEffect.merge { searchSuitableCell := !c.s101, forbiddenPlmnS101 := c.s101 } (delegated c)

/-- #22: a usable T3346 value is required, else the case is abnormal (5.5.1.2.6). -/
@[req "REQ-24301-5.5.1.2.5-096"]
def t3346Usable (present : Bool) (value : Nat) (deactivated : Bool) : Bool :=
  present && value != 0 && !deactivated

/-- #22: abort, reset the counter, EU2, ATTEMPTING-TO-ATTACH; T3346 stopped and restarted. -/
@[req "REQ-24301-5.5.1.2.5-097" "REQ-24301-5.5.1.2.5-098"]
def c22State (_c : RejectCtx) : AttachRejectEffect :=
  { eu := some 2, resetsAttachCounter := true, state := .deregAttemptingToAttach }

@[req "REQ-24301-5.5.1.2.5-099" "REQ-24301-5.5.1.2.5-100"]
def t3346Start (integrityProtected : Bool) (received random : Nat) : Nat :=
  if integrityProtected then received else random

@[req "REQ-24301-5.5.1.2.5-101" "REQ-24301-5.5.1.2.5-102"]
def c22Delegated (c : RejectCtx) : AttachRejectEffect := delegated c

/-- #25: EU3, counter reset, LIMITED-SERVICE; the CSG leaves the Allowed CSG list and a suitable
cell is searched. -/
@[req "REQ-24301-5.5.1.2.5-103" "REQ-24301-5.5.1.2.5-104"]
def c25State (_c : RejectCtx) : AttachRejectEffect :=
  { eu := some 3, resetsAttachCounter := true, state := .deregLimitedService }

@[req "REQ-24301-5.5.1.2.5-105" "REQ-24301-5.5.1.2.5-106" "REQ-24301-5.5.1.2.5-107"]
def c25Csg (allowed : List (Nat × Nat)) (csgId plmn : Nat) : List (Nat × Nat) :=
  allowed.filter (fun e => e != (csgId, plmn))

@[req "REQ-24301-5.5.1.2.5-108" "REQ-24301-5.5.1.2.5-109"]
def c25Delegated (c : RejectCtx) : AttachRejectEffect :=
  AttachRejectEffect.merge { searchSuitableCell := true } (delegated c)

/-- #31: EU3, identities deleted, counter reset, N1 mode enabled, E-UTRA disabled, NO-CELL-AVAILABLE. -/
@[req "REQ-24301-5.5.1.2.5-110" "REQ-24301-5.5.1.2.5-111" "REQ-24301-5.5.1.2.5-112" "REQ-24301-5.5.1.2.5-113"]
def c31State (c : RejectCtx) : AttachRejectEffect :=
  { eu := some 3, deletesIdentity := true, resetsAttachCounter := true, enableN1 := true,
    disableEutra := true, state := .deregNoCellAvailable, fiveGHandled := c.singleReg }

/-- #36: EU3, identities and equivalent PLMNs deleted, counter reset, forbidden PLMN list with
T3245, PLMN-SEARCH and PLMN selection. -/
@[req "REQ-24301-5.5.1.2.5-114" "REQ-24301-5.5.1.2.5-115" "REQ-24301-5.5.1.2.5-116" "REQ-24301-5.5.1.2.5-117"]
def c36State (c : RejectCtx) : AttachRejectEffect :=
  { eu := some 3, deletesIdentity := true, deletesEplmn := true, resetsAttachCounter := true,
    forbiddenPlmn := !c.s101, forbiddenPlmnS101 := c.s101,
    state := if c.s101 then .deregNoCellAvailable else .deregPlmnSearch,
    startsT3245 := c.t3245Configured && !c.s101, plmnSelection := !c.s101 }

@[req "REQ-24301-5.5.1.2.5-118" "REQ-24301-5.5.1.2.5-119" "REQ-24301-5.5.1.2.5-120"]
def c36Rest (c : RejectCtx) : AttachRejectEffect :=
  { counterPlmnMax := c.integrityOk, forbiddenPlmnS101 := c.s101, fiveGHandled := c.singleReg }

/-- #42: EU2, identities and equivalent PLMNs deleted, counter 5, E-UTRA disabled for twice T,
PLMN-SEARCH. -/
@[req "REQ-24301-5.5.1.2.5-121" "REQ-24301-5.5.1.2.5-122" "REQ-24301-5.5.1.2.5-123"]
def c42State (_c : RejectCtx) : AttachRejectEffect :=
  { eu := some 2, deletesIdentity := true, deletesEplmn := true, setsAttachCounter5 := true,
    disableEutra := true, state := .deregPlmnSearch, plmnSelection := true }

@[req "REQ-24301-5.5.1.2.5-124" "REQ-24301-5.5.1.2.5-125"]
def c42Delegated (c : RejectCtx) : AttachRejectEffect := delegated c

/-- #42 from a cell not deployed with satellite features is an abnormal case. -/
@[req "REQ-24301-5.5.1.2.5-126"]
def c42IsAbnormal (cellHasSatelliteFeatures : Bool) : Bool := !cellHasSatelliteFeatures

/-- #78: EU3, equivalent PLMNs and identities deleted, counter reset; data stored. -/
@[req "REQ-24301-5.5.1.2.5-127" "REQ-24301-5.5.1.2.5-128" "REQ-24301-5.5.1.2.5-129" "REQ-24301-5.5.1.2.5-130"]
def c78State (c : RejectCtx) : AttachRejectEffect :=
  { eu := some 3, deletesIdentity := true, deletesEplmn := true, resetsAttachCounter := true,
    fiveGHandled := c.singleReg }

/-- Disaster roaming reject: abort, EU2, PLMN-SEARCH, identities deleted, counter reset. -/
@[req "REQ-24301-5.5.1.2.5-131" "REQ-24301-5.5.1.2.5-132" "REQ-24301-5.5.1.2.5-133"]
def disasterState (_c : RejectCtx) : AttachRejectEffect :=
  { eu := some 2, deletesIdentity := true, resetsAttachCounter := true, state := .deregPlmnSearch }

/-- No disaster roaming attach on the PLMN for 12 to 24 hours (determined PLMN) or 3 to 10 minutes. -/
@[req "REQ-24301-5.5.1.2.5-134" "REQ-24301-5.5.1.2.5-135"]
def disasterBlockMinutes (determinedPlmn : Bool) : Nat × Nat :=
  if determinedPlmn then (12 * 60, 24 * 60) else (3, 10)

@[req "REQ-24301-5.5.1.2.5-136" "REQ-24301-5.5.1.2.5-137" "REQ-24301-5.5.1.2.5-138"]
def disasterRest (c : RejectCtx) : AttachRejectEffect :=
  { plmnSelection := true, counterPlmnMax := c.integrityOk, fiveGHandled := c.singleReg }

/-- #83: abort, reset the counter, EU2, ATTEMPTING-TO-ATTACH. -/
@[req "REQ-24301-5.5.1.2.5-139"]
def c83State (_c : RejectCtx) : AttachRejectEffect :=
  { eu := some 2, resetsAttachCounter := true, state := .deregAttemptingToAttach }

/-- S&F wait time: T3451 and T3452 stop; T3452 starts with the wait time if integrity protected,
or as specified for an unprotected message. -/
@[req "REQ-24301-5.5.1.2.5-140" "REQ-24301-5.5.1.2.5-141" "REQ-24301-5.5.1.2.5-142"]
def sfTimersAfterReject (integrityProtected : Bool) (waitTime : Nat) (unprotectedValue : Nat) : Nat :=
  if integrityProtected then waitTime else unprotectedValue

@[req "REQ-24301-5.5.1.2.5-143"]
def c83FiveGs (c : RejectCtx) : AttachRejectEffect := { fiveGHandled := c.singleReg, resetsAttachCounter := c.singleReg }

/-- The reject effect of a cause, composed from the pieces above. -/
def attachRejectEffectFor (cause : Nat) (c : RejectCtx) : AttachRejectEffect :=
  let parts : List AttachRejectEffect :=
    match cause with
    | 3 | 6 => [c368State c, c368Counters c]
    | 8 => [c368State c, c368Counters c, c8FiveGs c]
    | 7 => [c7State c, c7Delegated c]
    | 11 | 35 => [c1135State c, c1135Plmn c, c1135Delegated c]
    | 12 => [c12State c false, c12Delegated c]
    | 13 => [c13State c false, c13State2 c false, c13Delegated c]
    | 14 => [c14State c, c14Rest c, c14FiveGs c]
    | 22 => [c22State c, c22Delegated c]
    | 25 => [c25State c, c25Delegated c]
    | 31 => [c31State c]
    | 36 => [c36State c, c36Rest c]
    | 42 => [c42State c, c42Delegated c]
    | 78 => [c78State c]
    | 83 => [c83State c, c83FiveGs c]
    | _ => []
  parts.foldl AttachRejectEffect.merge {}

end FiveGLean.TS24301.AttachReject
