/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.ServiceRequestReject

/-!
# TS 24.301 clause 5.6.1.5 (continued): reject causes #18 to #83

Continues `ServiceRequestReject` with the UE actions for EMM causes #18, #22 (T3346 and T3448
handling), #25, #31, #36, #39, #40, #42, #78 and #83. Every UE rule takes the received EMM cause
and returns `none` for another cause. Every `@[req]` declaration cites at most four requirements,
all of which it encodes.
-/

namespace FiveGLean.TS24301.ServiceRequestReject

open FiveGLean.Spec

/-- Presence and value class of a timer IE of the SERVICE REJECT message. -/
inductive TimerIe where
  | absent | zeroOrDeactivated | value
  deriving DecidableEq, Repr

/-- Where the duration of a started back-off timer comes from. -/
inductive TimerStart where
  | ieValue | randomDefault
  deriving DecidableEq, Repr

/-! ### EMM cause #18 -/

/-- The UE enters EMM-REGISTERED.NORMAL-SERVICE and sets the update status to U2. -/
@[req "REQ-24301-5.6.1.5-113" "REQ-24301-5.6.1.5-114"]
def e18State (cause : Nat) : Option SrEffect :=
  if cause == 18 then some { state := .regNormal, csPsUpdateU2 := true } else none

/-- CS/PS mode 1 with "IMS voice not available" and a CS fallback request: select GERAN or UTRAN
and disable the E-UTRA capability. -/
@[req "REQ-24301-5.6.1.5-115"]
def e18ImsVoiceUnavailable (cause : Nat) (csPsMode1 imsVoiceNotAvailable csfb : Bool) :
    Option SrEffect :=
  if cause == 18 && csPsMode1 && imsVoiceNotAvailable && csfb then
    some { selectsGeranUtran := true, disablesEutra := true }
  else none

/-- 1xCS fallback: the upper layer actions are cancelled and the UE enters
EMM-REGISTERED.NORMAL-SERVICE. -/
@[req "REQ-24301-5.6.1.5-117"]
def e18Onex (cause : Nat) (onex : Bool) : Option SrEffect :=
  if cause == 18 && onex then some { cancelsOnexActions := true, state := .regNormal } else none

/-! ### EMM cause #22 -/

/-- How the UE treats a reject. -/
inductive Handling where
  | proceed | abnormalCase
  deriving DecidableEq, Repr

/-- The UE proceeds only with a T3346 value IE that is neither zero nor deactivated; otherwise it
is an abnormal case. -/
@[req "REQ-24301-5.6.1.5-118"]
def cause22Handling (cause : Nat) (t3346 : TimerIe) : Option Handling :=
  if cause == 22 then some (if t3346 == .value then .proceed else .abnormalCase) else none

/-- Whether the rules of cause #22 apply to the message. -/
def proceeds22 (cause : Nat) (t3346 : TimerIe) : Bool := cause22Handling cause t3346 == some .proceed

/-- A rejected request that is not for an emergency PDN connection is aborted, the UE enters
EMM-REGISTERED and stops T3417, T3417ext and T3417ext-mt. -/
@[req "REQ-24301-5.6.1.5-119"]
def e22Abort (cause : Nat) (t3346 : TimerIe) (emergencyPdnRequest : Bool) : Option SrEffect :=
  if proceeds22 cause t3346 && !emergencyPdnRequest then
    some { abortsProcedure := true, state := .registered, stopsSrTimers := true }
  else none

/-- What happens to a back-off timer. -/
structure BackoffAction where
  stopsRunning : Bool
  /-- Duration of the new start, with where it comes from. -/
  start : Option (TimerStart × Nat)
  deriving DecidableEq, Repr

/-- T3346 is stopped if running, then started with the IE value when integrity protected and with
a random value from the default range otherwise. -/
@[req "REQ-24301-5.6.1.5-120" "REQ-24301-5.6.1.5-121" "REQ-24301-5.6.1.5-122"]
def t3346Restart (cause : Nat) (t3346 : TimerIe) (integrity : Bool) (ieValue randomValue : Nat) :
    Option BackoffAction :=
  if proceeds22 cause t3346 then
    some { stopsRunning := true,
           start := some (if integrity then (.ieValue, ieValue)
             else (.randomDefault, randomValue)) }
  else none

/-- CS fallback not cancelled in CS/PS mode 1: select GERAN or UTRAN, with an abort indication
only without a suitable cell. -/
@[req "REQ-24301-5.6.1.5-123" "REQ-24301-5.6.1.5-124" "REQ-24301-5.6.1.5-125"]
def e22Csfb (c : SrCtx) (csPsMode1 : Bool) (cause : Nat) (t3346 : TimerIe) : Option CsfbPlan :=
  if proceeds22 cause t3346 && c.csfb && !c.csfbCancelled && csPsMode1 then
    some { selectsGeranUtran := true, noAbortIfCellFound := true, abortIfNoCell := true }
  else none

/-- CS fallback for an emergency call not cancelled: the UE may select GERAN or UTRAN and the EMM
sublayer does not indicate an abort. -/
@[req "REQ-24301-5.6.1.5-126" "REQ-24301-5.6.1.5-127"]
def e22CsfbEmergency (c : SrCtx) (emergencyCall selects : Bool) (cause : Nat) (t3346 : TimerIe) :
    Option CsfbPlan :=
  if proceeds22 cause t3346 && c.csfb && emergencyCall && !c.csfbCancelled then
    some { selectsGeranUtran := selects, noAbortIfCellFound := true, abortIfNoCell := false }
  else none

/-- A mobile originating control plane request in EMM-CONNECTED mode with the "active" flag is
aborted. -/
@[req "REQ-24301-5.6.1.5-130"]
def e22ConnectedMo (cause : Nat) (t3346 : TimerIe)
    (connected moServiceType activeFlag : Bool) : Option SrEffect :=
  if proceeds22 cause t3346 && connected && moServiceType && activeFlag then
    some { abortsProcedure := true }
  else none

/-- A/Gb or Iu mode and single registration: handling per TS 24.008 and TS 24.501. -/
@[req "REQ-24301-5.6.1.5-132" "REQ-24301-5.6.1.5-142"]
def e22Delegation (c : SrCtx) (cause : Nat) (t3346 : TimerIe) : Option SrEffect :=
  if proceeds22 cause t3346 then
    some { legacyHandled := c.aGbOrIu, fiveG := if c.singleReg then .perTs24501 else .none }
  else none

/-- Actions on T3448 for control plane CIoT EPS optimization. -/
structure T3448Action where
  timer : BackoffAction
  userDataUnsuccessful : Bool
  deriving DecidableEq, Repr

/-- A T3448 value that is neither zero nor deactivated: stop T3448, consider the user data
transport unsuccessful, and start T3448 with the IE value when integrity protected. -/
@[req "REQ-24301-5.6.1.5-133" "REQ-24301-5.6.1.5-134" "REQ-24301-5.6.1.5-135"
  "REQ-24301-5.6.1.5-136"]
def t3448OnValue (cause : Nat) (t3346 : TimerIe) (cpCiot : Bool) (t3448 : TimerIe)
    (integrity : Bool) (ieValue randomValue : Nat) : Option T3448Action :=
  if proceeds22 cause t3346 && cpCiot && t3448 == .value then
    some { timer := { stopsRunning := true,
                      start := some (if integrity then (.ieValue, ieValue)
                        else (.randomDefault, randomValue)) },
           userDataUnsuccessful := true }
  else none

/-- Without integrity protection T3448 is started with a random value. -/
@[req "REQ-24301-5.6.1.5-137"]
theorem t3448_unprotected_random (ieValue randomValue : Nat) :
    (t3448OnValue 22 .value true .value false ieValue randomValue).map (·.timer.start) =
      some (some (.randomDefault, randomValue)) := rfl

/-- A zero or deactivated T3448 value: stop T3448 and consider the transport unsuccessful,
without starting it. -/
@[req "REQ-24301-5.6.1.5-138" "REQ-24301-5.6.1.5-139" "REQ-24301-5.6.1.5-140"]
def t3448OnZero (cause : Nat) (t3346 : TimerIe) (cpCiot : Bool) (t3448 : TimerIe) :
    Option T3448Action :=
  if proceeds22 cause t3346 && cpCiot && t3448 == .zeroOrDeactivated then
    some { timer := { stopsRunning := true, start := none }, userDataUnsuccessful := true }
  else none

/-- A missing T3448 value IE with control plane CIoT optimization is an abnormal case. -/
@[req "REQ-24301-5.6.1.5-141"]
def t3448Missing (cause : Nat) (t3346 : TimerIe) (cpCiot : Bool) (t3448 : TimerIe) :
    Option Handling :=
  if proceeds22 cause t3346 && cpCiot && t3448 == .absent then some .abnormalCase else none

/-! ### EMM cause #25 -/

/-- From a CSG cell: EU3 and EMM-REGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24301-5.6.1.5-143" "REQ-24301-5.6.1.5-144"]
def e25State (cause : Nat) (csgCell : Bool) : Option SrEffect :=
  if cause == 25 && csgCell then some { eu := some .eu3, state := .regLimited } else none

@[req "REQ-24301-5.6.1.5-148" "REQ-24301-5.6.1.5-149"]
def e25Delegation (c : SrCtx) (cause : Nat) (csgCell : Bool) : Option SrEffect :=
  if cause == 25 && csgCell then
    some { legacyHandled := c.aGbOrIu, fiveG := if c.singleReg then .registeredU3 else .none }
  else none

/-! ### EMM cause #31 -/

/-- From a UE that indicated CIoT support: EU3, attempt counter reset,
EMM-REGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24301-5.6.1.5-150" "REQ-24301-5.6.1.5-151"]
def e31State (cause : Nat) (indicatedCiot : Bool) : Option SrEffect :=
  if cause == 31 && indicatedCiot then
    some { eu := some .eu3, resetsCounter := true, state := .regLimited }
  else none

/-- N1 mode is enabled if it was disabled, E-UTRA is disabled, and single-registration handling
follows TS 24.501. -/
@[req "REQ-24301-5.6.1.5-152" "REQ-24301-5.6.1.5-153"]
def e31Modes (c : SrCtx) (cause : Nat) (indicatedCiot n1Disabled : Bool) : Option SrEffect :=
  if cause == 31 && indicatedCiot then
    some { enablesN1 := n1Disabled, disablesEutra := true,
           fiveG := if c.singleReg then .perTs24501 else .none }
  else none

/-! ### EMM cause #36 -/

/-- EU3, identities and equivalent PLMNs deleted, EMM-DEREGISTERED.PLMN-SEARCH. -/
@[req "REQ-24301-5.6.1.5-154" "REQ-24301-5.6.1.5-155"]
def e36State (cause : Nat) : Option SrEffect :=
  if cause == 36 then
    some { eu := some .eu3, deletesIdentity := true, deletesEplmn := true,
           state := .deregPlmnSearch }
  else none

/-- The PLMN is forbidden (with T3245 when configured), an integrity checked reject sets the PLMN
counter to the maximum, and a PLMN selection follows. -/
@[req "REQ-24301-5.6.1.5-156" "REQ-24301-5.6.1.5-157" "REQ-24301-5.6.1.5-158"]
def e36Lists (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if cause == 36 then
    some { forbiddenPlmn := true, startsT3245 := c.t3245Configured,
           counterPlmnMax := c.integrity && c.keepsPlmnCounter, plmnSelection := true }
  else none

@[req "REQ-24301-5.6.1.5-159"]
def e36Delegation (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if cause == 36 then some { fiveG := if c.singleReg then .perTs24501 else .none } else none

/-! ### EMM cause #39 -/

/-- A non-zero T3442 value starts the timer and the UE enters EMM-REGISTERED.NORMAL-SERVICE; zero
does not start it. -/
@[req "REQ-24301-5.6.1.5-160" "REQ-24301-5.6.1.5-161"]
def e39Timer (cause : Nat) (t3442Value : Nat) : Option SrEffect :=
  if cause != 39 then none
  else if t3442Value != 0 then some { startsT3442 := true, state := .regNormal }
  else some {}

/-- Until T3442 expires or a TRACKING AREA UPDATE REQUEST is sent, no EXTENDED SERVICE REQUEST
for mobile originating CS fallback is sent, except for emergency calls. -/
@[req "REQ-24301-5.6.1.5-162"]
def e39BlocksEsr (moCsfb emergencyCall t3442Running tauSent : Bool) : Bool :=
  moCsfb && !emergencyCall && t3442Running && !tauSent

/-! ### EMM cause #40 -/

/-- EMM-DEREGISTERED.NORMAL-SERVICE; mapped and partial native contexts deleted. -/
@[req "REQ-24301-5.6.1.5-163" "REQ-24301-5.6.1.5-164"]
def e40State (cause : Nat) : Option SrEffect :=
  if cause == 40 then some { state := .deregNormal, deletesMappedContext := true } else none

@[req "REQ-24301-5.6.1.5-165" "REQ-24301-5.6.1.5-166" "REQ-24301-5.6.1.5-167"]
def e40Csfb (c : SrCtx) (cause : Nat) : Option CsfbPlan :=
  if cause == 40 && c.csfb && !c.csfbCancelled then
    some { selectsGeranUtran := true, noAbortIfCellFound := true, abortIfNoCell := true }
  else none

@[req "REQ-24301-5.6.1.5-168" "REQ-24301-5.6.1.5-169" "REQ-24301-5.6.1.5-170"]
def e40Onex (c : SrCtx) (cause : Nat) : Option CsfbPlan :=
  if cause != 40 then none
  else if c.onexCsfb then some { selectsCdma := true, newAttach := c.dualRxTx && c.supportsEnhanced1xCsfb }
  else if !c.csfb && !c.emergencyPdn then some { newAttach := true }
  else none

/-- A UE supporting A/Gb or Iu mode handles the GMM state as for the GMM cause #10 of TS 24.008:
the result is the cause value whose handling applies. -/
@[req "REQ-24301-5.6.1.5-171"]
def e40LegacyCause (c : SrCtx) (cause : Nat) : Option Nat :=
  if cause == 40 && c.aGbOrIu then some 10 else none

/-- U2 in CS/PS mode and 5GMM-DEREGISTERED in single-registration mode. -/
@[req "REQ-24301-5.6.1.5-172" "REQ-24301-5.6.1.5-173"]
def e40Delegation (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if cause == 40 then
    some { csPsUpdateU2 := c.csPsMode, fiveG := if c.singleReg then .deregistered else .none }
  else none

/-! ### EMM cause #42 -/

/-- EU2; identities and equivalent PLMNs deleted. -/
@[req "REQ-24301-5.6.1.5-174"]
def e42Identity (cause : Nat) : Option SrEffect :=
  if cause == 42 then
    some { eu := some .eu2, deletesIdentity := true, deletesEplmn := true }
  else none

/-- The implementation specific timer and the exclusion of the PLMN and RAT combination. -/
structure PlmnRatExclusion where
  timer : Nat
  excluded : Bool
  deriving DecidableEq, Repr

/-- A timer of 2 times T is started, and the PLMN and RAT combination is no candidate for PLMN
selection while it runs. -/
@[req "REQ-24301-5.6.1.5-175" "REQ-24301-5.6.1.5-176"]
def e42Exclusion (cause t : Nat) (timerRunning : Bool) : Option PlmnRatExclusion :=
  if cause == 42 then some { timer := 2 * t, excluded := timerRunning } else none

/-- The GMM and MM states and identities of A/Gb or Iu mode. -/
structure LegacyReset where
  gmmDeregistered : Bool := true
  gprsStatusGu2 : Bool := true
  mmStatusU2 : Bool := true
  deletesGmmIdentities : Bool := true
  deletesMmIdentities : Bool := true
  deriving DecidableEq, Repr

/-- A UE supporting A/Gb or Iu mode resets its GMM and MM states and identities. -/
@[req "REQ-24301-5.6.1.5-177"]
def e42Legacy (c : SrCtx) (cause : Nat) : Option LegacyReset :=
  if cause == 42 && c.aGbOrIu then some {} else none

@[req "REQ-24301-5.6.1.5-178"]
def e42FiveG (c : SrCtx) (cause : Nat) : Option SrEffect :=
  if cause == 42 && c.singleReg then some { fiveG := .deregU2, deletes5gIdentity := true }
  else none

/-! ### EMM cause #78 -/

/-- From a cell not deployed with specific satellite features it is an abnormal case. -/
@[req "REQ-24301-5.6.1.5-179"]
def e78Handling (cause : Nat) (satelliteFeaturesDeployed : Bool) : Option Handling :=
  if cause == 78 then some (if satelliteFeaturesDeployed then .proceed else .abnormalCase)
  else none

/-- EU3, identities and equivalent PLMNs deleted and the attempt counter reset. -/
@[req "REQ-24301-5.6.1.5-180" "REQ-24301-5.6.1.5-181"]
def e78State (cause : Nat) (satelliteFeaturesDeployed : Bool) : Option SrEffect :=
  if e78Handling cause satelliteFeaturesDeployed == some .proceed then
    some { eu := some .eu3, deletesIdentity := true, deletesEplmn := true, resetsCounter := true }
  else none

/-- The list in which a PLMN is stored as not allowed at the present location. -/
inductive LocationList where
  | plmnsNotAllowed | lspPlmnsNotAllowed
  deriving DecidableEq, Repr

structure LocationStore where
  list : LocationList
  /-- The current geographical location, when it is known. -/
  location : Option Nat
  startsTimerInstance : Bool
  effect : SrEffect
  deriving DecidableEq, Repr

/-- For satellite E-UTRAN access the PLMN identity, or the PLMN and access technology
combination, is stored with the known location, a timer instance starts and a PLMN selection
follows. -/
@[req "REQ-24301-5.6.1.5-182"]
def e78Store (cause : Nat) (satelliteFeaturesDeployed satelliteAccess lspList : Bool)
    (location : Option Nat) : Option LocationStore :=
  if e78Handling cause satelliteFeaturesDeployed == some .proceed && satelliteAccess then
    some { list := if lspList then .lspPlmnsNotAllowed else .plmnsNotAllowed, location,
           startsTimerInstance := true,
           effect := { state := .deregPlmnSearch, plmnSelection := true } }
  else none

@[req "REQ-24301-5.6.1.5-183"]
def e78Delegation (c : SrCtx) (cause : Nat) (satelliteFeaturesDeployed : Bool) :
    Option SrEffect :=
  if e78Handling cause satelliteFeaturesDeployed == some .proceed then
    some { fiveG := if c.singleReg then .perTs24501 else .none }
  else none

/-! ### EMM cause #83 -/

/-- #83 is handled by a UE supporting S&F, from a satellite cell in S&F mode. -/
def proceeds83 (cause : Nat) (supportsSf sfCell : Bool) : Bool := cause == 83 && supportsSf && sfCell

/-- The request is aborted, the attempt counter reset and EMM-REGISTERED entered. -/
@[req "REQ-24301-5.6.1.5-184"]
def e83State (cause : Nat) (supportsSf sfCell : Bool) : Option SrEffect :=
  if proceeds83 cause supportsSf sfCell then
    some { abortsProcedure := true, resetsCounter := true, state := .registered }
  else none

/-- Actions on T3451 and T3452 for an S&F wait time. -/
inductive SfTimerStart where
  | waitTime (value : Nat)
  /-- As specified in clause 4.11.5.2 for a message without integrity protection. -/
  | unprotectedRule
  deriving DecidableEq, Repr

structure SfTimerAction where
  stopsT3451 : Bool
  stopsT3452 : Bool
  startsT3452 : SfTimerStart
  deriving DecidableEq, Repr

/-- A present, non-zero wait time: stop T3451 and T3452 and start T3452, with the wait time when
integrity protected and as for an unprotected message otherwise. -/
@[req "REQ-24301-5.6.1.5-185" "REQ-24301-5.6.1.5-186"]
def sfWaitTimer (cause : Nat) (supportsSf sfCell : Bool) (waitTime : Option Nat)
    (integrity : Bool) : Option SfTimerAction :=
  match waitTime with
  | some v =>
    if proceeds83 cause supportsSf sfCell && v != 0 then
      some { stopsT3451 := true, stopsT3452 := true,
             startsT3452 := if integrity then .waitTime v else .unprotectedRule }
    else none
  | none => none

@[req "REQ-24301-5.6.1.5-188"]
def e83Delegation (c : SrCtx) (cause : Nat) (supportsSf sfCell : Bool) : Option SrEffect :=
  if proceeds83 cause supportsSf sfCell && c.singleReg then
    some { fiveG := .registeredU2, resetsCounter := true }
  else none

end FiveGLean.TS24301.ServiceRequestReject
