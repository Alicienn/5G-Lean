/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.ServiceRequest

/-!
# TS 24.301 clause 5.6.1.5: service request not accepted (SERVICE REJECT)

Computable model of the SERVICE REJECT: the EMM cause chosen by the MME, the integrity protection
rules on the UE side, and the actions of the UE for each EMM cause, expressed as an `SrEffect`
record built from small partial effects that are merged per cause. The handling "as specified in
TS 24.008 / TS 24.501" is modelled as delegation flags. The variants for emergency bearer services
and for RLOS (5.6.1.5A, 5.6.1.5B) and the protocol error handling (5.6.1.7) are in
`ServiceRequestReject2`. Every `@[req]` declaration cites at most four requirements, all of which
it encodes.
-/

namespace FiveGLean.TS24301.ServiceRequestReject

open FiveGLean.Spec

/-! ## MME side -/

/-- The SERVICE REJECT always carries an EMM cause. -/
def rejectCause (cause : Nat) : Option Nat := some cause

@[req "REQ-24301-5.6.1.5-001"]
theorem rejectCause_some (cause : Nat) : (rejectCause cause).isSome = true := rfl

/-- Local policy change of T3412 or of the PSM parameters: the MME may answer with #10. -/
@[req "REQ-24301-5.6.1.5-002"]
def mayRejectForTimerChange (changesT3412 changesPsm : Bool) : Option Nat :=
  if changesT3412 || changesPsm then some 10 else none

/-- Core network redirection for CIoT optimizations: cause #31. -/
@[req "REQ-24301-5.6.1.5-003"]
def redirectionCause : Nat := 31

/-- MME based access control for mobile originating CS fallback in area A: cause #39. -/
@[req "REQ-24301-5.6.1.5-004"]
def csfbAccessControlCause (inAreaA : Bool) : Option Nat := if inAreaA then some 39 else none

/-- Exemption in area A': EMM-IDLE request and the UE supports eNodeB based access control. -/
@[req "REQ-24301-5.6.1.5-005" "REQ-24301-5.6.1.5-006" "REQ-24301-5.6.1.5-007"]
def csfbExempt (inAreaAPrime idle ueSupportsEnbAccessControl : Bool) : Bool :=
  inAreaAPrime && idle && ueSupportsEnbAccessControl

/-- Cause #39 always carries a T3442 value. -/
@[req "REQ-24301-5.6.1.5-008"]
def t3442Included (cause : Nat) : Bool := cause == 39

/-- An aborted mobile terminating CS fallback call is rejected with cause #39. -/
@[req "REQ-24301-5.6.1.5-009"]
def mtCsfbAbortedCause : Nat := 39

/-- Service request from a UE with only LIPA PDN connections: #10, or #40 for CS fallback. -/
@[req "REQ-24301-5.6.1.5-010"]
def lipaRejectCause (csfbOrOnex : Bool) : Nat := if csfbOrOnex then 40 else 10

/-- Only SIPTO at the local network connections left: #40 for CS fallback, otherwise a DETACH
REQUEST with "re-attach required" instead of a reject. -/
inductive SiptoAnswer where
  | reject (cause : Nat)
  | detachReattachRequired
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.5-011"]
def siptoAnswer (csfbOrOnex : Bool) : SiptoAnswer :=
  if csfbOrOnex then .reject 40 else .detachReattachRequired

/-- Congestion control, operator barring in NB-S1 mode and service gap control give cause #22.
The T3346 value is mandatory except for service gap control, where it may be the remaining T3447. -/
inductive MoCongestionReason where
  | generalCongestion
  | nbS1OperatorBarring
  | serviceGapControl
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.5-012" "REQ-24301-5.6.1.5-013" "REQ-24301-5.6.1.5-014"]
def congestionCause (_r : MoCongestionReason) : Nat := 22

/-- T3346 assignment: mandatory for congestion and barring, optional for service gap control. -/
def t3346Mandatory : MoCongestionReason → Bool
  | .serviceGapControl => false
  | _ => true

/-- Control plane data back-off timer T3448 is assigned for the two CIoT congestion cases. -/
@[req "REQ-24301-5.6.1.5-015" "REQ-24301-5.6.1.5-016"]
def cpDataBackoff (releaseAssistanceNoFurtherData ueSupportsT3448 congestionControlActive : Bool) :
    Option Nat :=
  if !releaseAssistanceNoFurtherData && ueSupportsT3448 && congestionControlActive then some 22 else none

/-- Outside the permitted location, derived from the user location information: cause #78. -/
@[req "REQ-24301-5.6.1.5-017"]
def outsideLocationCause (locationNotAllowed : Bool) : Option Nat :=
  if locationNotAllowed then some 78 else none

/-- Access technology utilization control: integrity protected reject with #15 when the UE
supports it, is not attached for disaster roaming, policy applies and security is established. -/
@[req "REQ-24301-5.6.1.5-019" "REQ-24301-5.6.1.5-020"]
def atucReject (ueSupports notDisasterRoaming policyApplies secureNas : Bool) : Option (Nat × Bool) :=
  if ueSupports && notDisasterRoaming && policyApplies && secureNas then some (15, true) else none

/-- Disaster condition ended: #11 (may, forbidden PLMN) or #13 (shall, current location). -/
@[req "REQ-24301-5.6.1.5-021" "REQ-24301-5.6.1.5-022"]
def disasterEndCause (locationNoLongerApplicable plmnForbidden : Bool) : Option Nat :=
  if locationNoLongerApplicable then some 13 else if plmnForbidden then some 11 else none

/-- On receipt in EMM-SERVICE-REQUEST-INITIATED with integrity protection or a cause other
than #25 the UE resets the counter and stops T3417, T3417ext and T3417ext-mt. -/
@[req "REQ-24301-5.6.1.5-018"]
def stopsServiceRequestTimers (integrity : Bool) (cause : Nat) : Bool := integrity || cause != 25

/-- #25 or #78 without integrity protection are discarded. -/
@[req "REQ-24301-5.6.1.5-023"]
def discardsUnprotected (integrity : Bool) (cause : Nat) : Bool :=
  !integrity && (cause == 25 || cause == 78)

/-- Satellite E-UTRAN with all TAIs forbidden: the MME includes them in the roaming list, the
regional list, or both. -/
@[req "REQ-24301-5.6.1.5-024" "REQ-24301-5.6.1.5-025" "REQ-24301-5.6.1.5-026" "REQ-24301-5.6.1.5-027"]
def forbiddenTaiLists (allForbiddenRoaming allForbiddenRegional : Bool) : Bool × Bool :=
  (allForbiddenRoaming, allForbiddenRegional)

/-- Forbidden TAIs received are stored; roaming TAIs only without a usable ATUC IE. -/
@[req "REQ-24301-5.6.1.5-028" "REQ-24301-5.6.1.5-029"]
def storeReceivedForbidden (roamingIe atucIe regionalIe : Bool) : Bool × Bool :=
  (roamingIe && !atucIe, regionalIe)

/-- S&F mode: for a UE that supports S&F the MME rejects with #83 and may include the S&F
satellite operation parameters (wait time, monitoring list, deletion of the list, or both). -/
@[req "REQ-24301-5.6.1.5-030" "REQ-24301-5.6.1.5-031" "REQ-24301-5.6.1.5-032" "REQ-24301-5.6.1.5-033"]
def feederLinkReject (ueSupportsSf sfMode needsFeeder : Bool) : Option Nat :=
  if ueSupportsSf && sfMode && needsFeeder then some 83 else none

/-- A UE that does not support S&F operation never gets #83. -/
@[req "REQ-24301-5.6.1.5-034" "REQ-24301-5.6.1.5-035"]
def causeAllowedFor (cause : Nat) (ueSupportsSf : Bool) : Bool := cause != 83 || ueSupportsSf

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
  neverReselectEutra : Bool := false
  resetsCounter : Bool := false
  disablesEutra : Bool := false
  enablesN1 : Bool := false
  startsT3442 : Bool := false
  excludesPlmnRat : Bool := false
  removesCsgEntry : Bool := false
  searchesOtherTa : Bool := false
  deriving DecidableEq, Repr

/-- Combination of two partial effects: later fields win, flags accumulate. -/
def SrEffect.merge (a b : SrEffect) : SrEffect where
  eu := b.eu <|> a.eu
  state := if b.state == .unchanged then a.state else b.state
  fiveG := if b.fiveG == .none then a.fiveG else b.fiveG
  deletesIdentity := a.deletesIdentity || b.deletesIdentity
  deletesEplmn := a.deletesEplmn || b.deletesEplmn
  deletesMappedContext := a.deletesMappedContext || b.deletesMappedContext
  usimInvalidEps := a.usimInvalidEps || b.usimInvalidEps
  usimInvalidNonEps := a.usimInvalidNonEps || b.usimInvalidNonEps
  counterGprsMax := a.counterGprsMax || b.counterGprsMax
  counterNonGprsMax := a.counterNonGprsMax || b.counterNonGprsMax
  counterPlmnMax := a.counterPlmnMax || b.counterPlmnMax
  legacyHandled := a.legacyHandled || b.legacyHandled
  forbiddenPlmn := a.forbiddenPlmn || b.forbiddenPlmn
  startsT3245 := a.startsT3245 || b.startsT3245
  storesTaiRoaming := a.storesTaiRoaming || b.storesTaiRoaming
  storesTaiRegional := a.storesTaiRegional || b.storesTaiRegional
  removesTaiFromList := a.removesTaiFromList || b.removesTaiFromList
  memorizesNonIntegrity := a.memorizesNonIntegrity || b.memorizesNonIntegrity
  storesAtuc := a.storesAtuc || b.storesAtuc
  storesDisasterWait := a.storesDisasterWait || b.storesDisasterWait
  plmnSelection := a.plmnSelection || b.plmnSelection
  csPsUpdateU2 := a.csPsUpdateU2 || b.csPsUpdateU2
  neverReselectEutra := a.neverReselectEutra || b.neverReselectEutra
  resetsCounter := a.resetsCounter || b.resetsCounter
  disablesEutra := a.disablesEutra || b.disablesEutra
  enablesN1 := a.enablesN1 || b.enablesN1
  startsT3442 := a.startsT3442 || b.startsT3442
  excludesPlmnRat := a.excludesPlmnRat || b.excludesPlmnRat
  removesCsgEntry := a.removesCsgEntry || b.removesCsgEntry
  searchesOtherTa := a.searchesOtherTa || b.searchesOtherTa

/-- Context of the UE when the SERVICE REJECT arrives. -/
structure SrCtx where
  integrity : Bool := true
  csfb : Bool := false
  csfbCancelled : Bool := false
  onexCsfb : Bool := false
  dualRxTxEnhanced : Bool := false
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

/-- 1xCS fallback selects cdma2000 1x (a new attach with dual Rx/Tx and enhanced 1xCS fallback);
any other reason, except an emergency PDN connection, triggers a new attach. -/
def onexAndAttachPlan (c : SrCtx) : CsfbPlan :=
  if c.onexCsfb then { selectsCdma := true, newAttach := c.dualRxTxEnhanced }
  else if !c.csfb && !c.emergencyPdn then { newAttach := true }
  else {}

/-- Combined plan. -/
def combinedPlan (c : SrCtx) : CsfbPlan :=
  let a := csfbRatPlan c
  let b := onexAndAttachPlan c
  { selectsGeranUtran := a.selectsGeranUtran, noAbortIfCellFound := a.noAbortIfCellFound,
    abortIfNoCell := a.abortIfNoCell, selectsCdma := b.selectsCdma, newAttach := b.newAttach }

/-- Common helpers for the delegation to the 2G/3G and 5GS procedures. -/
def legacyFlag (c : SrCtx) : SrEffect := { legacyHandled := c.aGbOrIu }

def fiveGFlag (c : SrCtx) (a : FiveGAction) : SrEffect :=
  if c.singleReg then { fiveG := a } else {}

def csPsFlag (c : SrCtx) : SrEffect := { csPsUpdateU2 := c.csPsMode }

def counterGprsFlag (c : SrCtx) : SrEffect := { counterGprsMax := c.integrity && c.keepsGprsCounter }

def counterNonGprsFlag (c : SrCtx) : SrEffect :=
  { counterNonGprsMax := c.integrity && c.keepsNonGprsCounter }

def counterPlmnFlag (c : SrCtx) : SrEffect := { counterPlmnMax := c.integrity && c.keepsPlmnCounter }

/-! ### EMM causes #3, #6 and #8 -/

@[req "REQ-24301-5.6.1.5-036" "REQ-24301-5.6.1.5-037"]
def e368Identity : SrEffect := { eu := some .eu3, deletesIdentity := true }

@[req "REQ-24301-5.6.1.5-038"]
def e368UsimEps : SrEffect := { usimInvalidEps := true }

@[req "REQ-24301-5.6.1.5-039"]
def e368State : SrEffect := { deletesEplmn := true, state := .deregNoImsi }

@[req "REQ-24301-5.6.1.5-040" "REQ-24301-5.6.1.5-043"]
def e368Counters (c : SrCtx) : SrEffect := (counterGprsFlag c).merge (counterNonGprsFlag c)

@[req "REQ-24301-5.6.1.5-041"]
def e368Legacy (c : SrCtx) : SrEffect := legacyFlag c

@[req "REQ-24301-5.6.1.5-042"]
def e368UsimNonEps : SrEffect := { usimInvalidNonEps := true }

@[req "REQ-24301-5.6.1.5-044" "REQ-24301-5.6.1.5-045"]
def e368FiveG (c : SrCtx) (cause : Nat) : SrEffect :=
  fiveGFlag c (if cause == 8 then .deregU3 else .perTs24501)

def effect368 (c : SrCtx) (cause : Nat) : SrEffect :=
  [e368UsimEps, e368State, e368Counters c, e368Legacy c, e368UsimNonEps, e368FiveG c cause].foldl
    SrEffect.merge e368Identity

/-! ### EMM cause #7 -/

@[req "REQ-24301-5.6.1.5-046"]
def e7Identity : SrEffect := { eu := some .eu3, deletesIdentity := true }

@[req "REQ-24301-5.6.1.5-047" "REQ-24301-5.6.1.5-048"]
def e7UsimState : SrEffect := { usimInvalidEps := true, state := .deregistered }

@[req "REQ-24301-5.6.1.5-049"]
def e7Counter (c : SrCtx) : SrEffect := counterGprsFlag c

@[req "REQ-24301-5.6.1.5-050"]
def e7CsPs (c : SrCtx) : SrEffect := csPsFlag c

@[req "REQ-24301-5.6.1.5-051"]
def e7NoReselect : SrEffect := { neverReselectEutra := true }

@[req "REQ-24301-5.6.1.5-052" "REQ-24301-5.6.1.5-053"]
def e7Delegation (c : SrCtx) : SrEffect := (legacyFlag c).merge (fiveGFlag c .perTs24501)

def effect7 (c : SrCtx) : SrEffect :=
  [e7UsimState, e7Counter c, e7CsPs c, e7NoReselect, e7Delegation c].foldl SrEffect.merge e7Identity

/-! ### EMM cause #9 -/

@[req "REQ-24301-5.6.1.5-054" "REQ-24301-5.6.1.5-055"]
def e9State : SrEffect := { eu := some .eu2, deletesIdentity := true, state := .deregNormal }

@[req "REQ-24301-5.6.1.5-056" "REQ-24301-5.6.1.5-057" "REQ-24301-5.6.1.5-058"]
def e9Csfb (c : SrCtx) : CsfbPlan := csfbRatPlan c

@[req "REQ-24301-5.6.1.5-059" "REQ-24301-5.6.1.5-060" "REQ-24301-5.6.1.5-061"]
def e9Onex (c : SrCtx) : CsfbPlan := onexAndAttachPlan c

@[req "REQ-24301-5.6.1.5-062" "REQ-24301-5.6.1.5-063" "REQ-24301-5.6.1.5-064"]
def e9Delegation (c : SrCtx) : SrEffect :=
  [csPsFlag c, fiveGFlag c .perTs24501].foldl SrEffect.merge (legacyFlag c)

def effect9 (c : SrCtx) : SrEffect := e9State.merge (e9Delegation c)

/-! ### EMM cause #10 -/

@[req "REQ-24301-5.6.1.5-065" "REQ-24301-5.6.1.5-066"]
def e10State : SrEffect := { state := .deregNormal, deletesMappedContext := true }

@[req "REQ-24301-5.6.1.5-067" "REQ-24301-5.6.1.5-068" "REQ-24301-5.6.1.5-069"]
def e10Csfb (c : SrCtx) : CsfbPlan := csfbRatPlan c

@[req "REQ-24301-5.6.1.5-070" "REQ-24301-5.6.1.5-071" "REQ-24301-5.6.1.5-072"]
def e10Onex (c : SrCtx) : CsfbPlan := onexAndAttachPlan c

@[req "REQ-24301-5.6.1.5-073" "REQ-24301-5.6.1.5-074" "REQ-24301-5.6.1.5-075"]
def e10Delegation (c : SrCtx) : SrEffect :=
  [csPsFlag c, fiveGFlag c .perTs24501].foldl SrEffect.merge (legacyFlag c)

def effect10 (c : SrCtx) : SrEffect := e10State.merge (e10Delegation c)

/-! ### EMM causes #11 and #35 -/

@[req "REQ-24301-5.6.1.5-076"]
def e11Identity : SrEffect := { eu := some .eu3, deletesIdentity := true }

@[req "REQ-24301-5.6.1.5-077"]
def e11State : SrEffect := { deletesEplmn := true, state := .deregPlmnSearch }

@[req "REQ-24301-5.6.1.5-078"]
def e11Forbidden (c : SrCtx) : SrEffect := { forbiddenPlmn := true, startsT3245 := c.t3245Configured }

@[req "REQ-24301-5.6.1.5-079" "REQ-24301-5.6.1.5-080"]
def e11Selection (c : SrCtx) : SrEffect := (counterPlmnFlag c).merge { plmnSelection := true }

@[req "REQ-24301-5.6.1.5-081" "REQ-24301-5.6.1.5-082" "REQ-24301-5.6.1.5-083"]
def e11Delegation (c : SrCtx) (cause : Nat) : SrEffect :=
  (legacyFlag c).merge (fiveGFlag c (if cause == 35 then .deregU3 else .perTs24501))

@[req "REQ-24301-5.6.1.5-084"]
def e11DisasterWait (c : SrCtx) (cause : Nat) : SrEffect :=
  { storesDisasterWait := cause == 11 && c.disasterWaitIe && c.supportsMintEps }

def effect11 (c : SrCtx) (cause : Nat) : SrEffect :=
  [e11State, e11Forbidden c, e11Selection c, e11Delegation c cause, e11DisasterWait c cause].foldl
    SrEffect.merge e11Identity

/-! ### EMM cause #12 -/

@[req "REQ-24301-5.6.1.5-085" "REQ-24301-5.6.1.5-086"]
def e12Identity : SrEffect :=
  { eu := some .eu3, deletesIdentity := true, state := .deregLimited }

@[req "REQ-24301-5.6.1.5-087" "REQ-24301-5.6.1.5-088"]
def e12Forbidden (c : SrCtx) : SrEffect :=
  { storesTaiRegional := true, memorizesNonIntegrity := !c.integrity }

@[req "REQ-24301-5.6.1.5-089" "REQ-24301-5.6.1.5-090" "REQ-24301-5.6.1.5-091"]
def e12Csfb (c : SrCtx) : CsfbPlan := csfbRatPlan c

@[req "REQ-24301-5.6.1.5-092" "REQ-24301-5.6.1.5-093"]
def e12Delegation (c : SrCtx) : SrEffect := (legacyFlag c).merge (fiveGFlag c .perTs24501)

def effect12 (c : SrCtx) : SrEffect :=
  [e12Forbidden c, e12Delegation c].foldl SrEffect.merge e12Identity

/-! ### EMM cause #13 -/

@[req "REQ-24301-5.6.1.5-094" "REQ-24301-5.6.1.5-095"]
def e13State : SrEffect := { eu := some .eu3, state := .regPlmnSearch }

@[req "REQ-24301-5.6.1.5-096" "REQ-24301-5.6.1.5-097"]
def e13Forbidden (c : SrCtx) : SrEffect :=
  { storesTaiRoaming := true, removesTaiFromList := true, memorizesNonIntegrity := !c.integrity }

@[req "REQ-24301-5.6.1.5-098" "REQ-24301-5.6.1.5-099" "REQ-24301-5.6.1.5-100"]
def e13Delegation (c : SrCtx) : SrEffect :=
  [fiveGFlag c .perTs24501, { plmnSelection := true }].foldl SrEffect.merge (legacyFlag c)

@[req "REQ-24301-5.6.1.5-101"]
def e13DisasterWait (c : SrCtx) : SrEffect :=
  { storesDisasterWait := c.disasterWaitIe && c.supportsMintEps }

def effect13 (c : SrCtx) : SrEffect :=
  [e13Forbidden c, e13Delegation c, e13DisasterWait c].foldl SrEffect.merge e13State

/-! ### EMM cause #15 -/

/-- The current TAI is stored as forbidden for roaming when no forbidden TAI IE is present and
the ATUC IE is absent or the message is not integrity protected. -/
@[req "REQ-24301-5.6.1.5-102" "REQ-24301-5.6.1.5-103"]
def e15Forbidden (forbiddenTaiIe atucIe integrity : Bool) : SrEffect :=
  { state := .regLimited,
    storesTaiRoaming := !forbiddenTaiIe && (!atucIe || !integrity),
    removesTaiFromList := !forbiddenTaiIe && (!atucIe || !integrity) }

@[req "REQ-24301-5.6.1.5-104"]
def e15Memorize (stored integrity : Bool) : SrEffect :=
  { memorizesNonIntegrity := stored && !integrity }

@[req "REQ-24301-5.6.1.5-105"]
def e15Atuc (atucIe integrity : Bool) : SrEffect := { storesAtuc := atucIe && integrity }

@[req "REQ-24301-5.6.1.5-106" "REQ-24301-5.6.1.5-107" "REQ-24301-5.6.1.5-108"]
def e15Csfb (c : SrCtx) : CsfbPlan := csfbRatPlan c

@[req "REQ-24301-5.6.1.5-109" "REQ-24301-5.6.1.5-110" "REQ-24301-5.6.1.5-111"]
def e15Delegation (c : SrCtx) : SrEffect :=
  [fiveGFlag c .perTs24501, { searchesOtherTa := !c.csfb }].foldl SrEffect.merge (legacyFlag c)

def effect15 (c : SrCtx) (forbiddenTaiIe atucIe : Bool) : SrEffect :=
  let f := e15Forbidden forbiddenTaiIe atucIe c.integrity
  [e15Memorize f.storesTaiRoaming c.integrity, e15Atuc atucIe c.integrity, e15Delegation c].foldl
    SrEffect.merge f

end FiveGLean.TS24301.ServiceRequestReject
