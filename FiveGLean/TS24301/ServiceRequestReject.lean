/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.ServiceRequest
import FiveGLean.TS24301.AttachReject

/-!
# TS 24.301 clause 5.6.1.5: service request not accepted (SERVICE REJECT), causes #3 to #15

Computable model of the SERVICE REJECT: what the MME sends, and the actions of the UE for the EMM
causes up to #15. Every UE rule takes the received EMM cause and returns `none` for another cause,
so that its condition is part of the declaration. The handling "as specified in TS 24.008 / TS
24.501" is modelled as delegation flags. The later causes are in `ServiceRequestReject2`, the
variants for emergency bearer services and RLOS (5.6.1.5A, 5.6.1.5B) and the protocol error
handling (5.6.1.7) in `ServiceRequestReject3`. Every `@[req]` declaration cites at most four
requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.ServiceRequestReject

open FiveGLean.Spec
open FiveGLean.TS24301.AttachReject (SfRejectParams SfListUpdate)

/-! ## MME side -/

/-- The contents of a SERVICE REJECT message. -/
structure MmeReject where
  cause : Nat
  t3346 : Option Nat := none
  t3442 : Option Nat := none
  t3448 : Option Nat := none
  sf : Option SfRejectParams := none
  /-- Value of the disaster return wait range IE. -/
  disasterWait : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- A service request that cannot be accepted is answered with a SERVICE REJECT and its cause. -/
@[req "REQ-24301-5.6.1.5-001"]
def mmeAnswerService (canAccept : Bool) (cause : Nat) : Option MmeReject :=
  if canAccept then none else some { cause := cause }

/-- A change of T3412, of the PSM usage or of T3324 of a UE allowed to use PSM: the MME may reject
with #10. `chooses` is the MME decision; `none` means that the rule does not reject. -/
@[req "REQ-24301-5.6.1.5-002"]
def timerChangeReject (changesT3412 changesPsmUsage changesT3324 psmAllowed chooses : Bool) :
    Option MmeReject :=
  if (changesT3412 || ((changesPsmUsage || changesT3324) && psmAllowed)) && chooses then
    some { cause := 10 }
  else none

/-- Core network redirection for CIoT optimizations: cause #31. -/
@[req "REQ-24301-5.6.1.5-003"]
def redirectionReject (rejectedForCiotRedirection : Bool) : Option MmeReject :=
  if rejectedForCiotRedirection then some { cause := 31 } else none

/-- Exemption in area A': the MME is configured to exempt, the request is for mobile originating
CS fallback in EMM-IDLE mode, and the UE indicated support of eNodeB based access control during
an attach or tracking area update. -/
@[req "REQ-24301-5.6.1.5-005" "REQ-24301-5.6.1.5-006" "REQ-24301-5.6.1.5-007"]
def exemptFromAccessControl
    (configuredToExempt inAreaAPrime moCsfb idle ueIndicatedSupport : Bool) : Bool :=
  configuredToExempt && inAreaAPrime && moCsfb && idle && ueIndicatedSupport

/-- MME based access control: a mobile originating CS fallback request in a configured area A that
is not exempted is rejected with #39. -/
@[req "REQ-24301-5.6.1.5-004"]
def csfbAccessControlReject (configuredForAreaA inAreaA moCsfb exempted : Bool) :
    Option MmeReject :=
  if configuredForAreaA && inAreaA && moCsfb && !exempted then some { cause := 39 } else none

/-- Cause #39 always carries a T3442 value. -/
@[req "REQ-24301-5.6.1.5-008"]
def t3442Included (cause : Nat) : Bool := cause == 39

/-- A mobile terminating CS fallback call aborted by the network during establishment: #39 with
T3442 set to zero. -/
@[req "REQ-24301-5.6.1.5-009"]
def mtCsfbAbortedReject (abortedDuringEstablishment : Bool) : Option MmeReject :=
  if abortedDuringEstablishment then some { cause := 39, t3442 := some 0 } else none

/-- A UE with only LIPA PDN connections whose request is not accepted for the reasons of clause
5.6.1.4: #10, or #40 for a CS or 1xCS fallback. -/
@[req "REQ-24301-5.6.1.5-010"]
def lipaOnlyReject (onlyLipa notAcceptedPer5614 csfbOrOnex : Bool) : Option MmeReject :=
  if onlyLipa && notAcceptedPer5614 then some { cause := if csfbOrOnex then 40 else 10 } else none

/-- What the MME does for a UE with only SIPTO at the local network connections left. -/
inductive SiptoAnswer where
  | reject (cause : Nat)
  /-- Abort the service request and send a DETACH REQUEST with "re-attach required". -/
  | abortAndDetachReattachRequired
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.5-011"]
def siptoOnlyAnswer (onlySiptoLocal notAcceptedPer5614 csfbOrOnex : Bool) : Option SiptoAnswer :=
  if onlySiptoLocal && notAcceptedPer5614 then
    some (if csfbOrOnex then .reject 40 else .abortAndDetachReattachRequired)
  else none

/-- General NAS level congestion control of a mobile originated request: #22 with T3346. -/
@[req "REQ-24301-5.6.1.5-012"]
def generalCongestionReject (mobileOriginated congestionControl : Bool) (t3346 : Nat) :
    Option MmeReject :=
  if mobileOriginated && congestionControl then some { cause := 22, t3346 := some t3346 } else none

/-- NB-S1 mode operator determined barring of a mobile originated request: #22 with T3346. -/
@[req "REQ-24301-5.6.1.5-013"]
def nbS1BarringReject (nbS1 mobileOriginated operatorBarring : Bool) (t3346 : Nat) :
    Option MmeReject :=
  if nbS1 && mobileOriginated && operatorBarring then some { cause := 22, t3346 := some t3346 }
  else none

/-- Service gap control, T3447 running: #22, and the MME may assign T3346 with the remaining time
of T3447. -/
@[req "REQ-24301-5.6.1.5-014"]
def serviceGapReject (mobileOriginated t3447Running : Bool) (remaining : Nat) (assigns : Bool) :
    Option MmeReject :=
  if mobileOriginated && t3447Running then
    some { cause := 22, t3346 := if assigns then some remaining else none }
  else none

/-- CONTROL PLANE SERVICE REQUEST with an ESM DATA TRANSPORT message whose release assistance
indication does not announce the end of the data, a UE supporting the control plane back-off
timer and congestion control activated: #22 with T3448. -/
@[req "REQ-24301-5.6.1.5-015"]
def cpsrCongestionReject (withEsmDataTransport noFurtherData supportsT3448 activates : Bool)
    (t3448 : Nat) : Option MmeReject :=
  if withEsmDataTransport && !noFurtherData && supportsT3448 && activates then
    some { cause := 22, t3448 := some t3448 }
  else none

/-- EMM TRANSPORT with a data container whose DDX field does not announce the end of the data,
under the same conditions: #22 with T3448. -/
@[req "REQ-24301-5.6.1.5-016"]
def emmTransportCongestionReject (withDataContainer noFurtherData supportsT3448 activates : Bool)
    (t3448 : Nat) : Option MmeReject :=
  if withDataContainer && !noFurtherData && supportsT3448 && activates then
    some { cause := 22, t3448 := some t3448 }
  else none

/-- Request via satellite E-UTRAN, or via a cell with satellite features from a UE that indicated
NonSATLSP supported, from a location where the network may not operate: #78. -/
@[req "REQ-24301-5.6.1.5-017"]
def outsideLocationReject
    (viaSatellite viaCellWithSatelliteFeatures nonSatLspSupported locationNotAllowed : Bool) :
    Option MmeReject :=
  if (viaSatellite || (viaCellWithSatelliteFeatures && nonSatLspSupported)) && locationNotAllowed
  then some { cause := 78 } else none

/-- An integrity protected #15 with the Access technology utilization control IE. -/
structure MmeAtucReject where
  cause : Nat
  integrityProtected : Bool
  /-- The IE restricts the access technology of the E-UTRAN cell of the request. -/
  eutranRestricted : Bool
  deriving DecidableEq, Repr

/-- Access technology utilization control: the UE supports it, is not attached for disaster
roaming, the operator policy applies and NAS security is established. -/
@[req "REQ-24301-5.6.1.5-019" "REQ-24301-5.6.1.5-020"]
def atucReject (ueSupports disasterRoaming policyApplies secureNas : Bool) : Option MmeAtucReject :=
  if ueSupports && !disasterRoaming && policyApplies && secureNas then
    some { cause := 15, integrityProtected := true, eutranRestricted := true }
  else none

/-- A UE attached for a disaster condition that no longer applies, whose PLMN of the MME is
forbidden: the network may reject with #11 and may include a disaster return wait range. -/
@[req "REQ-24301-5.6.1.5-021"]
def disasterPlmnReject (supportsMintEps attachedForDisaster noLongerApplicableInPlmn
    plmnForbidden chooses : Bool) (waitRange : Option (Nat × Nat)) : Option MmeReject :=
  if supportsMintEps && attachedForDisaster && noLongerApplicableInPlmn && plmnForbidden &&
      chooses then
    some { cause := 11, disasterWait := waitRange }
  else none

/-- A disaster condition that no longer applies at the location of the UE: #13, optionally with a
disaster return wait range. -/
@[req "REQ-24301-5.6.1.5-022"]
def disasterLocationReject (supportsMintEps attachedForDisaster noLongerApplicableAtLocation : Bool)
    (waitRange : Option (Nat × Nat)) : Option MmeReject :=
  if supportsMintEps && attachedForDisaster && noLongerApplicableAtLocation then
    some { cause := 13, disasterWait := waitRange }
  else none

/-- S&F mode without a feeder link, for a UE supporting S&F: #83, optionally with the S&F
parameters: a wait time, a monitoring list or the deletion of the stored one, or both. -/
@[req "REQ-24301-5.6.1.5-030" "REQ-24301-5.6.1.5-031" "REQ-24301-5.6.1.5-032"
  "REQ-24301-5.6.1.5-033"]
def sfReject (ueSupportsSf sfMode noFeederLink : Bool) (params : Option SfRejectParams) :
    Option MmeReject :=
  if ueSupportsSf && sfMode && noFeederLink then some { cause := 83, sf := params } else none

/-- A wait time and a list update may be sent together. -/
@[req "REQ-24301-5.6.1.5-034"]
theorem sfReject_both (wait : Nat) (update : SfListUpdate) :
    sfReject true true true (some { waitTime := some wait, listUpdate := some update }) =
      some { cause := 83, sf := some { waitTime := some wait, listUpdate := some update } } := rfl

/-- A UE that does not support S&F operation never gets #83. -/
@[req "REQ-24301-5.6.1.5-035"]
def causeAllowedFor (cause : Nat) (ueSupportsSf : Bool) : Bool := cause != 83 || ueSupportsSf

/-! ## UE side: discarding, timers and forbidden tracking areas -/

/-- #25 or #78 without integrity protection are discarded. -/
@[req "REQ-24301-5.6.1.5-023"]
def discardsUnprotected (integrity : Bool) (cause : Nat) : Bool :=
  !integrity && (cause == 25 || cause == 78)

/-- A TAI received in a forbidden TAI list, with whether it belongs to the serving PLMN or an
equivalent one. -/
structure ReceivedTai where
  tai : Nat
  servingOrEquivalentPlmn : Bool
  deriving DecidableEq, Repr

/-- The TAIs of the serving or an equivalent PLMN that are not yet stored. -/
def addOwnTais (stored : List Nat) (received : List ReceivedTai) : List Nat :=
  received.foldl
    (fun acc r => if r.servingOrEquivalentPlmn && !acc.contains r.tai then acc ++ [r.tai] else acc)
    stored

/-- Via satellite E-UTRAN, without an access technology utilization control IE, the received
forbidden TAIs for roaming are added to the list. -/
@[req "REQ-24301-5.6.1.5-028"]
def storeForbiddenRoaming (viaSatellite atucIncluded : Bool) (received : List ReceivedTai)
    (stored : List Nat) : List Nat :=
  if viaSatellite && !atucIncluded then addOwnTais stored received else stored

/-- Via satellite E-UTRAN the received forbidden TAIs for regional provision are added to the
list. -/
@[req "REQ-24301-5.6.1.5-029"]
def storeForbiddenRegional (viaSatellite : Bool) (received : List ReceivedTai)
    (stored : List Nat) : List Nat :=
  if viaSatellite then addOwnTais stored received else stored

/-! ## UE side: state and effects -/

/-- EMM states entered by the UE on a reject. -/
inductive SrState where
  | deregNoImsi | deregNormal | deregPlmnSearch | deregLimited | deregistered
  | regNormal | regLimited | regPlmnSearch | regAttemptingToUpdate | registered | unchanged
  deriving DecidableEq, Repr

/-- EPS update status values set by the reject. -/
inductive SrEu where
  | eu2 | eu3
  deriving DecidableEq, Repr

/-- What a single-registration UE does with its 5GMM state and 5GS update status. -/
inductive FiveGAction where
  | none | perTs24501 | deregU3 | deregU2 | registeredU3 | registeredU2 | deregistered
  deriving DecidableEq, Repr

/-- Effects of a SERVICE REJECT on the UE. -/
structure SrEffect where
  eu : Option SrEu := none
  state : SrState := .unchanged
  fiveG : FiveGAction := .none
  deletesIdentity : Bool := false
  deletes5gIdentity : Bool := false
  deletesEplmn : Bool := false
  deletesMappedContext : Bool := false
  usimInvalidEps : Bool := false
  usimInvalidNonEps : Bool := false
  counterGprsMax : Bool := false
  counterNonGprsMax : Bool := false
  counterPlmnMax : Bool := false
  legacyHandled : Bool := false
  forbiddenPlmn : Bool := false
  startsT3245 : Bool := false
  storesTaiRoaming : Bool := false
  storesTaiRegional : Bool := false
  removesTaiFromList : Bool := false
  memorizesNonIntegrity : Bool := false
  storesAtuc : Bool := false
  storesDisasterWait : Bool := false
  plmnSelection : Bool := false
  csPsUpdateU2 : Bool := false
  selectsGeranUtran : Bool := false
  neverReselectEutra : Bool := false
  resetsCounter : Bool := false
  disablesEutra : Bool := false
  enablesN1 : Bool := false
  startsT3442 : Bool := false
  excludesPlmnRat : Bool := false
  searchesOtherTa : Bool := false
  abortsProcedure : Bool := false
  stopsSrTimers : Bool := false
  cancelsOnexActions : Bool := false
  deriving DecidableEq, Repr

/-- On receipt in EMM-SERVICE-REQUEST-INITIATED with integrity protection or a cause other than
#25, the UE resets the service request attempt counter and stops T3417, T3417ext and
T3417ext-mt. -/
@[req "REQ-24301-5.6.1.5-018"]
def onRejectReceived (serviceRequestInitiated integrity : Bool) (cause : Nat) : Option SrEffect :=
  if serviceRequestInitiated && (integrity || cause != 25) then
    some { resetsCounter := true, stopsSrTimers := true }
  else none

/-- Context of the UE when the SERVICE REJECT arrives. -/
structure SrCtx where
  integrity : Bool := true
  csfb : Bool := false
  csfbCancelled : Bool := false
  onexCsfb : Bool := false
  dualRxTx : Bool := false
  supportsEnhanced1xCsfb : Bool := false
  emergencyPdn : Bool := false
  csPsMode : Bool := false
  aGbOrIu : Bool := false
  singleReg : Bool := false
  keepsGprsCounter : Bool := false
  keepsNonGprsCounter : Bool := false
  keepsPlmnCounter : Bool := false
  t3245Configured : Bool := false
  disasterWaitIe : Bool := false
  supportsMintEps : Bool := false
  deriving DecidableEq, Repr

/-- Plan for the CS fallback handling that several causes share. -/
structure CsfbPlan where
  selectsGeranUtran : Bool := false
  noAbortIfCellFound : Bool := false
  abortIfNoCell : Bool := false
  selectsCdma : Bool := false
  newAttach : Bool := false
  deriving DecidableEq, Repr

/-- CS fallback in progress and not cancelled: select GERAN or UTRAN; with a suitable cell the
MM and CC procedures continue without an abort indication, otherwise the abort is indicated. -/
def csfbRatPlan (c : SrCtx) : CsfbPlan :=
  if c.csfb && !c.csfbCancelled then
    { selectsGeranUtran := true, noAbortIfCellFound := true, abortIfNoCell := true }
  else {}

/-! ### EMM causes #3, #6 and #8 -/

def is368 (cause : Nat) : Bool := cause == 3 || cause == 6 || cause == 8

/-- EU3, identities and equivalent PLMNs deleted, EMM-DEREGISTERED.NO-IMSI. -/
@[req "REQ-24301-5.6.1.5-037" "REQ-24301-5.6.1.5-039"]
def e368State (cause : Nat) : Option SrEffect :=
  if is368 cause then
    some { eu := some .eu3, deletesIdentity := true, usimInvalidEps := true,
           deletesEplmn := true, state := .deregNoImsi }
  else none

/-- An integrity checked reject sets the maintained "invalid for GPRS" and "invalid for non-GPRS"
counters to the maximum. -/
@[req "REQ-24301-5.6.1.5-040" "REQ-24301-5.6.1.5-043"]
def e368Counters (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if is368 cause then
    some { counterGprsMax := c.integrity && c.keepsGprsCounter,
           counterNonGprsMax := c.integrity && c.keepsNonGprsCounter }
  else none

/-- A/Gb or Iu handling; in single-registration mode #3 and #6 follow TS 24.501 and #8 sets
5GMM-DEREGISTERED and 5U3 and deletes the 5G identities. -/
@[req "REQ-24301-5.6.1.5-041" "REQ-24301-5.6.1.5-044" "REQ-24301-5.6.1.5-045"]
def e368Delegation (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if is368 cause then
    some { legacyHandled := c.aGbOrIu,
           fiveG := if !c.singleReg then .none else if cause == 8 then .deregU3 else .perTs24501,
           deletes5gIdentity := c.singleReg && cause == 8 }
  else none

/-! ### EMM cause #7 -/

/-- EU3, identities deleted, EMM-DEREGISTERED, and the maintained GPRS counter at its maximum. -/
@[req "REQ-24301-5.6.1.5-046" "REQ-24301-5.6.1.5-048" "REQ-24301-5.6.1.5-049"]
def e7State (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if cause == 7 then
    some { eu := some .eu3, deletesIdentity := true, usimInvalidEps := true,
           state := .deregistered, counterGprsMax := c.integrity && c.keepsGprsCounter }
  else none

/-- A UE in CS/PS mode 1 or 2 sets U2, selects GERAN or UTRAN and does not reselect E-UTRAN. -/
@[req "REQ-24301-5.6.1.5-050" "REQ-24301-5.6.1.5-051"]
def e7CsPs (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if cause == 7 && c.csPsMode then
    some { csPsUpdateU2 := true, selectsGeranUtran := true, neverReselectEutra := true }
  else none

@[req "REQ-24301-5.6.1.5-052" "REQ-24301-5.6.1.5-053"]
def e7Delegation (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if cause == 7 then
    some { legacyHandled := c.aGbOrIu, fiveG := if c.singleReg then .perTs24501 else .none }
  else none

/-! ### EMM cause #9 -/

/-- EU2, identities deleted, EMM-DEREGISTERED.NORMAL-SERVICE. -/
@[req "REQ-24301-5.6.1.5-054" "REQ-24301-5.6.1.5-055"]
def e9State (cause : Nat) : Option SrEffect :=
  if cause == 9 then
    some { eu := some .eu2, deletesIdentity := true, state := .deregNormal }
  else none

/-- CS fallback not cancelled: select GERAN or UTRAN, indicate the abort only without a suitable
cell. -/
@[req "REQ-24301-5.6.1.5-056" "REQ-24301-5.6.1.5-057" "REQ-24301-5.6.1.5-058"]
def e9Csfb (c : SrCtx) (cause : Nat) : Option CsfbPlan :=
  if cause == 9 && c.csfb && !c.csfbCancelled then
    some { selectsGeranUtran := true, noAbortIfCellFound := true, abortIfNoCell := true }
  else none

/-- 1xCS fallback selects cdma2000 1x, with a new attach for dual Rx/Tx and enhanced 1xCS
fallback; another reason than CS fallback, 1xCS fallback or an emergency PDN connection attaches
again. -/
@[req "REQ-24301-5.6.1.5-059" "REQ-24301-5.6.1.5-060" "REQ-24301-5.6.1.5-061"]
def e9Onex (c : SrCtx) (cause : Nat) : Option CsfbPlan :=
  if cause != 9 then none
  else if c.onexCsfb then some { selectsCdma := true, newAttach := c.dualRxTx && c.supportsEnhanced1xCsfb }
  else if !c.csfb && !c.emergencyPdn then some { newAttach := true }
  else none

@[req "REQ-24301-5.6.1.5-062" "REQ-24301-5.6.1.5-063" "REQ-24301-5.6.1.5-064"]
def e9Delegation (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if cause == 9 then
    some { legacyHandled := c.aGbOrIu, csPsUpdateU2 := c.csPsMode,
           fiveG := if c.singleReg then .perTs24501 else .none }
  else none

/-! ### EMM cause #10 -/

/-- EMM-DEREGISTERED.NORMAL-SERVICE; mapped and partial native contexts deleted. -/
@[req "REQ-24301-5.6.1.5-065" "REQ-24301-5.6.1.5-066"]
def e10State (cause : Nat) : Option SrEffect :=
  if cause == 10 then some { state := .deregNormal, deletesMappedContext := true } else none

@[req "REQ-24301-5.6.1.5-067" "REQ-24301-5.6.1.5-068" "REQ-24301-5.6.1.5-069"]
def e10Csfb (c : SrCtx) (cause : Nat) : Option CsfbPlan :=
  if cause == 10 && c.csfb && !c.csfbCancelled then
    some { selectsGeranUtran := true, noAbortIfCellFound := true, abortIfNoCell := true }
  else none

@[req "REQ-24301-5.6.1.5-070" "REQ-24301-5.6.1.5-071" "REQ-24301-5.6.1.5-072"]
def e10Onex (c : SrCtx) (cause : Nat) : Option CsfbPlan :=
  if cause != 10 then none
  else if c.onexCsfb then some { selectsCdma := true, newAttach := c.dualRxTx && c.supportsEnhanced1xCsfb }
  else if !c.csfb && !c.emergencyPdn then some { newAttach := true }
  else none

@[req "REQ-24301-5.6.1.5-073" "REQ-24301-5.6.1.5-074" "REQ-24301-5.6.1.5-075"]
def e10Delegation (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if cause == 10 then
    some { legacyHandled := c.aGbOrIu, csPsUpdateU2 := c.csPsMode,
           fiveG := if c.singleReg then .perTs24501 else .none }
  else none

/-! ### EMM causes #11 and #35 -/

def is1135 (cause : Nat) : Bool := cause == 11 || cause == 35

/-- EU3, identities and equivalent PLMNs deleted, EMM-DEREGISTERED.PLMN-SEARCH. -/
@[req "REQ-24301-5.6.1.5-076" "REQ-24301-5.6.1.5-077"]
def e11State (cause : Nat) : Option SrEffect :=
  if is1135 cause then
    some { eu := some .eu3, deletesIdentity := true, deletesEplmn := true,
           state := .deregPlmnSearch }
  else none

/-- The PLMN is forbidden (with T3245 when configured), an integrity checked reject sets the PLMN
counter to the maximum, and a PLMN selection follows. -/
@[req "REQ-24301-5.6.1.5-078" "REQ-24301-5.6.1.5-079" "REQ-24301-5.6.1.5-080"]
def e11Lists (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if is1135 cause then
    some { forbiddenPlmn := true, startsT3245 := c.t3245Configured,
           counterPlmnMax := c.integrity && c.keepsPlmnCounter, plmnSelection := true }
  else none

/-- A/Gb or Iu handling; in single-registration mode #11 follows TS 24.501 and #35 sets
5GMM-DEREGISTERED and 5U3 and deletes the 5G identities. -/
@[req "REQ-24301-5.6.1.5-081" "REQ-24301-5.6.1.5-082" "REQ-24301-5.6.1.5-083"]
def e11Delegation (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if is1135 cause then
    some { legacyHandled := c.aGbOrIu,
           fiveG := if !c.singleReg then .none else if cause == 35 then .deregU3 else .perTs24501,
           deletes5gIdentity := c.singleReg && cause == 35 }
  else none

/-- #11 with a disaster return wait range IE, for a UE supporting MINT-EPS: the stored range is
replaced. -/
@[req "REQ-24301-5.6.1.5-084"]
def e11DisasterWait (cause : Nat) (supportsMintEps : Bool) (stored received : Option (Nat × Nat)) :
    Option (Nat × Nat) :=
  if cause == 11 && supportsMintEps && received.isSome then received else stored

/-! ### EMM cause #12 -/

/-- EU3, identities deleted, EMM-DEREGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24301-5.6.1.5-085" "REQ-24301-5.6.1.5-086"]
def e12State (cause : Nat) : Option SrEffect :=
  if cause == 12 then
    some { eu := some .eu3, deletesIdentity := true, state := .deregLimited }
  else none

/-- The current TAI is forbidden for regional provision, memorized as such without integrity
protection. -/
@[req "REQ-24301-5.6.1.5-087" "REQ-24301-5.6.1.5-088"]
def e12Forbidden (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if cause == 12 then
    some { storesTaiRegional := true, memorizesNonIntegrity := !c.integrity }
  else none

/-- A mobile originated CS fallback not cancelled: select GERAN or UTRAN, indicate the abort only
without a suitable cell. -/
@[req "REQ-24301-5.6.1.5-089" "REQ-24301-5.6.1.5-090" "REQ-24301-5.6.1.5-091"]
def e12Csfb (c : SrCtx) (mobileOriginated : Bool) (cause : Nat) : Option CsfbPlan :=
  if cause == 12 && c.csfb && mobileOriginated && !c.csfbCancelled then
    some { selectsGeranUtran := true, noAbortIfCellFound := true, abortIfNoCell := true }
  else none

@[req "REQ-24301-5.6.1.5-092" "REQ-24301-5.6.1.5-093"]
def e12Delegation (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if cause == 12 then
    some { legacyHandled := c.aGbOrIu, fiveG := if c.singleReg then .perTs24501 else .none }
  else none

/-! ### EMM cause #13 -/

/-- EU3 and EMM-REGISTERED.PLMN-SEARCH. -/
@[req "REQ-24301-5.6.1.5-094" "REQ-24301-5.6.1.5-095"]
def e13State (cause : Nat) : Option SrEffect :=
  if cause == 13 then some { eu := some .eu3, state := .regPlmnSearch } else none

/-- The current TAI is forbidden for roaming and removed from the TAI list, memorized as such
without integrity protection. -/
@[req "REQ-24301-5.6.1.5-096" "REQ-24301-5.6.1.5-097"]
def e13Forbidden (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if cause == 13 then
    some { storesTaiRoaming := true, removesTaiFromList := true,
           memorizesNonIntegrity := !c.integrity }
  else none

@[req "REQ-24301-5.6.1.5-098" "REQ-24301-5.6.1.5-099" "REQ-24301-5.6.1.5-100"]
def e13Delegation (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if cause == 13 then
    some { plmnSelection := true, legacyHandled := c.aGbOrIu,
           fiveG := if c.singleReg then .perTs24501 else .none }
  else none

/-- A disaster return wait range IE received by a UE supporting MINT-EPS with #13 replaces the
stored range. -/
@[req "REQ-24301-5.6.1.5-101"]
def e13DisasterWait (cause : Nat) (supportsMintEps : Bool) (stored received : Option (Nat × Nat)) :
    Option (Nat × Nat) :=
  if cause == 13 && supportsMintEps && received.isSome then received else stored

/-! ### EMM cause #15 -/

/-- EMM-REGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24301-5.6.1.5-102"]
def e15State (cause : Nat) : Option SrEffect :=
  if cause == 15 then some { state := .regLimited } else none

/-- Without forbidden roaming TAIs in the message, and without an ATUC IE or without integrity
protection, the current TAI is stored as forbidden for roaming and removed from the TAI list; it is
memorized as such without integrity protection. -/
@[req "REQ-24301-5.6.1.5-103" "REQ-24301-5.6.1.5-104"]
def e15Forbidden (cause : Nat) (roamingTaiIe atucIe integrity : Bool) : Option SrEffect :=
  if cause == 15 then
    let stores := !roamingTaiIe && (!atucIe || !integrity)
    some { storesTaiRoaming := stores, removesTaiFromList := stores,
           memorizesNonIntegrity := stores && !integrity }
  else none

/-- A successfully integrity checked ATUC IE is stored for the current PLMN, replacing the stored
one; otherwise it is ignored. -/
@[req "REQ-24301-5.6.1.5-105"]
def e15Atuc (cause : Nat) (plmn : Nat) (atuc : Option Nat) (integrity : Bool)
    (stored : List (Nat × Nat)) : List (Nat × Nat) :=
  match atuc with
  | some info =>
    if cause == 15 && integrity then stored.filter (·.1 != plmn) ++ [(plmn, info)] else stored
  | none => stored

@[req "REQ-24301-5.6.1.5-106" "REQ-24301-5.6.1.5-107" "REQ-24301-5.6.1.5-108"]
def e15Csfb (c : SrCtx) (mobileOriginated : Bool) (cause : Nat) : Option CsfbPlan :=
  if cause == 15 && c.csfb && mobileOriginated && !c.csfbCancelled then
    some { selectsGeranUtran := true, noAbortIfCellFound := true, abortIfNoCell := true }
  else none

/-- A request not for mobile originated CS fallback searches a cell in another tracking or
location area; A/Gb or Iu and single-registration handling. -/
@[req "REQ-24301-5.6.1.5-109" "REQ-24301-5.6.1.5-110" "REQ-24301-5.6.1.5-111"]
def e15Delegation (c : SrCtx) (mobileOriginated : Bool) (cause : Nat) : Option SrEffect :=
  if cause == 15 then
    some { searchesOtherTa := !(c.csfb && mobileOriginated), legacyHandled := c.aGbOrIu,
           fiveG := if c.singleReg then .perTs24501 else .none }
  else none

end FiveGLean.TS24301.ServiceRequestReject
