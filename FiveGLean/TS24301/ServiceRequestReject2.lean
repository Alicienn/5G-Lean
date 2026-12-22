/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.ServiceRequestReject

/-!
# TS 24.301 clause 5.6.1.5 (continued): reject causes #18 to #83

Continues `ServiceRequestReject` with the UE actions for EMM causes #18, #22 (T3346 and T3448
handling), #25, #31, #36, #39, #40, #42, #78 and #83. Every `@[req]` declaration cites at most
four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.ServiceRequestReject

open FiveGLean.Spec

/-- Presence and value class of a timer IE of the SERVICE REJECT message. -/
inductive TimerIe where
  | absent | zeroOrDeactivated | value
  deriving DecidableEq, Repr

/-- How a back-off timer is started on a reject. -/
inductive TimerStart where
  | none | ieValue | randomDefault
  deriving DecidableEq, Repr

/-! ### EMM cause #18 -/

/-- CS fallback related request: the MM sublayer is informed and CS fallback is not attempted
again until the combined tracking area updating completed. -/
@[req "REQ-24301-5.6.1.5-112"]
def e18Csfb (csfb : Bool) : Bool × Bool := (csfb, csfb)

@[req "REQ-24301-5.6.1.5-113" "REQ-24301-5.6.1.5-114"]
def e18State : SrEffect := { state := .regNormal, csPsUpdateU2 := true }

/-- CS/PS mode 1 with "IMS voice not available" and a CS fallback request: select GERAN or UTRAN
and disable the E-UTRA capability. -/
@[req "REQ-24301-5.6.1.5-115"]
def e18ImsVoiceUnavailable (mode1 imsVoiceUnavailable csfb : Bool) : Bool × Bool :=
  let b := mode1 && imsVoiceUnavailable && csfb
  (b, b)

/-- In CS/PS mode 1 or 2 the UE may notify that the CS domain is not available. -/
@[req "REQ-24301-5.6.1.5-116"]
def e18MayNotify (csPsMode : Bool) : Bool := csPsMode

/-- 1xCS fallback: the upper layer actions are cancelled and the UE is in NORMAL-SERVICE. -/
@[req "REQ-24301-5.6.1.5-117"]
def e18Onex (onex : Bool) : Bool × Option SrState := (onex, if onex then some .regNormal else none)

/-! ### EMM cause #22 -/

/-- The T3346 value IE must be present and neither zero nor deactivated; otherwise it is an
abnormal case. -/
@[req "REQ-24301-5.6.1.5-118"]
def t3346Applies (ie : TimerIe) : Bool := ie == .value

/-- A rejected request that is not for an emergency PDN connection aborts the procedure. -/
@[req "REQ-24301-5.6.1.5-119"]
def e22Abort (emergencyPdnRequest : Bool) : SrEffect :=
  if emergencyPdnRequest then {} else { state := .registered }

/-- T3346 is stopped if running, then started with the IE value when integrity protected and with
a random value from the default range otherwise. -/
@[req "REQ-24301-5.6.1.5-120" "REQ-24301-5.6.1.5-121" "REQ-24301-5.6.1.5-122"]
def t3346Start (integrity : Bool) : Bool × TimerStart :=
  (true, if integrity then .ieValue else .randomDefault)

/-- CS fallback in CS/PS mode 1 and not cancelled: select GERAN or UTRAN, with an abort indication
only without a suitable cell. -/
@[req "REQ-24301-5.6.1.5-123" "REQ-24301-5.6.1.5-124" "REQ-24301-5.6.1.5-125"]
def e22Csfb (c : SrCtx) : CsfbPlan := if c.csPsMode then csfbRatPlan c else {}

/-- CS fallback for an emergency call: the UE may select GERAN or UTRAN and the EMM sublayer does
not indicate an abort. -/
@[req "REQ-24301-5.6.1.5-126" "REQ-24301-5.6.1.5-127"]
def e22CsfbEmergency (csfbEmergency cancelled : Bool) : Bool × Bool :=
  (csfbEmergency && !cancelled, true)

/-- 1xCS fallback selects cdma2000 1x (the UE may do so for an emergency call). -/
@[req "REQ-24301-5.6.1.5-128" "REQ-24301-5.6.1.5-129"]
def e22Onex (onex onexEmergency : Bool) : Bool × Bool := (onex, onexEmergency)

/-- A mobile originating control plane request in EMM-CONNECTED mode with the "active" flag is
aborted. -/
@[req "REQ-24301-5.6.1.5-130"]
def abortsConnectedMo (connected mobileOriginating active : Bool) : Bool :=
  connected && mobileOriginating && active

/-- An MO MMTEL voice or video call gets a notification of the congestion. -/
@[req "REQ-24301-5.6.1.5-131"]
def notifiesMmtelCongestion (mmtelVoiceOrVideo : Bool) : Bool := mmtelVoiceOrVideo

/-- A/Gb or Iu mode and single registration: handling per TS 24.008 and TS 24.501. -/
@[req "REQ-24301-5.6.1.5-132" "REQ-24301-5.6.1.5-142"]
def e22Delegation (c : SrCtx) : SrEffect := (legacyFlag c).merge (fiveGFlag c .perTs24501)

/-- Actions on T3448 for control plane CIoT EPS optimization. -/
structure T3448Action where
  stopsRunning : Bool := false
  userDataUnsuccessful : Bool := false
  start : TimerStart := .none
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.5-133" "REQ-24301-5.6.1.5-134" "REQ-24301-5.6.1.5-135"]
def t3448Nonzero (cp : Bool) (ie : TimerIe) : Option T3448Action :=
  if cp && ie == .value then some { stopsRunning := true, userDataUnsuccessful := true } else none

@[req "REQ-24301-5.6.1.5-136" "REQ-24301-5.6.1.5-137"]
def t3448StartRule (integrity : Bool) : TimerStart := if integrity then .ieValue else .randomDefault

@[req "REQ-24301-5.6.1.5-138" "REQ-24301-5.6.1.5-139" "REQ-24301-5.6.1.5-140"]
def t3448Zero (cp : Bool) (ie : TimerIe) : Option T3448Action :=
  if cp && ie == .zeroOrDeactivated then some { stopsRunning := true, userDataUnsuccessful := true }
  else none

/-- A missing T3448 value IE with control plane CIoT optimization is an abnormal case. -/
@[req "REQ-24301-5.6.1.5-141"]
def t3448Abnormal (cp : Bool) (ie : TimerIe) : Bool := cp && ie == .absent

/-! ### EMM cause #25 -/

@[req "REQ-24301-5.6.1.5-143" "REQ-24301-5.6.1.5-144"]
def e25State : SrEffect := { eu := some .eu3, state := .regLimited }

/-- The CSG ID entry is removed from the Allowed CSG list; the Operator CSG list is handled per
TS 23.122. -/
@[req "REQ-24301-5.6.1.5-145" "REQ-24301-5.6.1.5-146"]
def e25Csg (inAllowedList inOperatorList : Bool) : Bool × Bool := (inAllowedList, inOperatorList)

@[req "REQ-24301-5.6.1.5-147"]
def e25SearchesSuitableCell : Bool := true

@[req "REQ-24301-5.6.1.5-148" "REQ-24301-5.6.1.5-149"]
def e25Delegation (c : SrCtx) : SrEffect := (legacyFlag c).merge (fiveGFlag c .registeredU3)

def effect25 (c : SrCtx) : SrEffect := e25State.merge (e25Delegation c)

/-! ### EMM cause #31 -/

@[req "REQ-24301-5.6.1.5-150" "REQ-24301-5.6.1.5-151"]
def e31State : SrEffect := { eu := some .eu3, resetsCounter := true, state := .regLimited }

@[req "REQ-24301-5.6.1.5-152" "REQ-24301-5.6.1.5-153"]
def e31Delegation (c : SrCtx) : SrEffect :=
  (fiveGFlag c .perTs24501).merge { enablesN1 := true, disablesEutra := true }

def effect31 (c : SrCtx) : SrEffect := e31State.merge (e31Delegation c)

/-! ### EMM cause #36 -/

@[req "REQ-24301-5.6.1.5-154"]
def e36Identity : SrEffect := { eu := some .eu3, deletesIdentity := true }

@[req "REQ-24301-5.6.1.5-155"]
def e36State : SrEffect := { deletesEplmn := true, state := .deregPlmnSearch }

@[req "REQ-24301-5.6.1.5-156"]
def e36Forbidden (c : SrCtx) : SrEffect := { forbiddenPlmn := true, startsT3245 := c.t3245Configured }

@[req "REQ-24301-5.6.1.5-157" "REQ-24301-5.6.1.5-158"]
def e36Selection (c : SrCtx) : SrEffect := (counterPlmnFlag c).merge { plmnSelection := true }

@[req "REQ-24301-5.6.1.5-159"]
def e36Delegation (c : SrCtx) : SrEffect := fiveGFlag c .perTs24501

def effect36 (c : SrCtx) : SrEffect :=
  [e36State, e36Forbidden c, e36Selection c, e36Delegation c].foldl SrEffect.merge e36Identity

/-! ### EMM cause #39 -/

/-- A non-zero T3442 value starts the timer and the UE enters NORMAL-SERVICE; zero does not
start it. -/
@[req "REQ-24301-5.6.1.5-160" "REQ-24301-5.6.1.5-161"]
def e39Timer (t3442Value : Nat) : SrEffect :=
  if t3442Value != 0 then { startsT3442 := true, state := .regNormal } else {}

/-- Until T3442 expires or a TRACKING AREA UPDATE REQUEST is sent, no EXTENDED SERVICE REQUEST for
mobile originating CS fallback is sent, except for emergency calls. -/
@[req "REQ-24301-5.6.1.5-162"]
def e39Blocks (emergency t3442Running tauSent : Bool) : Bool := !emergency && t3442Running && !tauSent

/-! ### EMM cause #40 -/

@[req "REQ-24301-5.6.1.5-163" "REQ-24301-5.6.1.5-164"]
def e40State : SrEffect := { state := .deregNormal, deletesMappedContext := true }

@[req "REQ-24301-5.6.1.5-165" "REQ-24301-5.6.1.5-166" "REQ-24301-5.6.1.5-167"]
def e40Csfb (c : SrCtx) : CsfbPlan := csfbRatPlan c

@[req "REQ-24301-5.6.1.5-168" "REQ-24301-5.6.1.5-169" "REQ-24301-5.6.1.5-170"]
def e40Onex (c : SrCtx) : CsfbPlan := onexAndAttachPlan c

@[req "REQ-24301-5.6.1.5-171" "REQ-24301-5.6.1.5-172" "REQ-24301-5.6.1.5-173"]
def e40Delegation (c : SrCtx) : SrEffect :=
  [csPsFlag c, fiveGFlag c .deregistered].foldl SrEffect.merge (legacyFlag c)

def effect40 (c : SrCtx) : SrEffect := e40State.merge (e40Delegation c)

/-! ### EMM cause #42 -/

@[req "REQ-24301-5.6.1.5-174"]
def e42Identity : SrEffect := { eu := some .eu2, deletesIdentity := true, deletesEplmn := true }

/-- An implementation specific timer of 2 times T runs, and the PLMN and RAT combination is not a
candidate for PLMN selection meanwhile. -/
@[req "REQ-24301-5.6.1.5-175" "REQ-24301-5.6.1.5-176"]
def e42Timer (t : Nat) : Nat × Bool := (2 * t, true)

@[req "REQ-24301-5.6.1.5-177" "REQ-24301-5.6.1.5-178"]
def e42Delegation (c : SrCtx) : SrEffect := (legacyFlag c).merge (fiveGFlag c .deregU2)

def effect42 (c : SrCtx) : SrEffect :=
  { e42Identity.merge (e42Delegation c) with excludesPlmnRat := true }

/-! ### EMM cause #78 -/

/-- Received from a cell that is not satellite capable: abnormal case. -/
@[req "REQ-24301-5.6.1.5-179"]
def e78Abnormal (satelliteFeaturesDeployed : Bool) : Bool := !satelliteFeaturesDeployed

@[req "REQ-24301-5.6.1.5-180" "REQ-24301-5.6.1.5-181"]
def e78State : SrEffect :=
  { eu := some .eu3, deletesIdentity := true, deletesEplmn := true, resetsCounter := true }

/-- The PLMN or the PLMN/access technology combination is stored in the list of "(LSP) PLMNs not
allowed to operate at the present UE location"; the UE then selects a PLMN. -/
@[req "REQ-24301-5.6.1.5-182"]
def e78Store (lspCombination : Bool) : Bool × Bool × SrEffect :=
  (!lspCombination, lspCombination, { state := .deregPlmnSearch, plmnSelection := true })

@[req "REQ-24301-5.6.1.5-183"]
def e78Delegation (c : SrCtx) : SrEffect := fiveGFlag c .perTs24501

def effect78 (c : SrCtx) : SrEffect :=
  (e78State.merge (e78Store false).2.2).merge (e78Delegation c)

/-! ### EMM cause #83 -/

@[req "REQ-24301-5.6.1.5-184"]
def e83State : SrEffect := { resetsCounter := true, state := .registered }

/-- Timer T3452 on an S&F wait time: stop T3451 and T3452, then start T3452 with the IE value
when the message is integrity protected, or as specified for unprotected messages otherwise. -/
inductive SfTimer where
  | none | waitTime | unprotectedRule
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.5-185" "REQ-24301-5.6.1.5-186"]
def sfWaitTimer (waitPresent nonZero integrity : Bool) : SfTimer :=
  if waitPresent && nonZero then (if integrity then .waitTime else .unprotectedRule) else .none

@[req "REQ-24301-5.6.1.5-187"]
def handlesOtherSfInfo (ieReceived : Bool) : Bool := ieReceived

@[req "REQ-24301-5.6.1.5-188"]
def e83Delegation (c : SrCtx) : SrEffect := fiveGFlag c .registeredU2

def effect83 (c : SrCtx) : SrEffect := e83State.merge (e83Delegation c)

/-- UE effect for the EMM causes whose handling is a record of flags; causes handled by their own
functions above (#22, #39) are not covered here. -/
def effectForCause (c : SrCtx) (cause : Nat) : Option SrEffect :=
  match cause with
  | 3 => some (effect368 c 3)
  | 6 => some (effect368 c 6)
  | 8 => some (effect368 c 8)
  | 7 => some (effect7 c)
  | 9 => some (effect9 c)
  | 10 => some (effect10 c)
  | 11 => some (effect11 c 11)
  | 35 => some (effect11 c 35)
  | 12 => some (effect12 c)
  | 13 => some (effect13 c)
  | 25 => some (effect25 c)
  | 31 => some (effect31 c)
  | 36 => some (effect36 c)
  | 40 => some (effect40 c)
  | 42 => some (effect42 c)
  | 78 => some (effect78 c)
  | 83 => some (effect83 c)
  | _ => none

end FiveGLean.TS24301.ServiceRequestReject
