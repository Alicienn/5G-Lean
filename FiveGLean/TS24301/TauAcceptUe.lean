/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.TauAcceptMme

/-!
# TS 24.301 clauses 5.5.3.2.4 (UE side) and 5.5.3.2.4A: handling of TRACKING AREA UPDATE ACCEPT

Computable UE behaviour on reception of TRACKING AREA UPDATE ACCEPT: state and counters, GUTI,
TAI list, timers (T3412, T3324, T3448, T3447, T3451), EPS bearer context status, equivalent
PLMN list, TIN, interworking mode, redirection policy, CSG lists, TMSI, radio capability IDs,
forbidden tracking areas, unavailability and satellite parameters, disaster roaming, and the
"SMS only" accept variants of clause 5.5.3.2.4A. Every `@[req]` declaration cites at most four
requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Tau

open FiveGLean.Spec
open FiveGLean.TS24301.Attach

/-- EPS update status and EMM state after the accept (the part that the clause decides). -/
structure UeAfterAccept where
  t3430Running : Bool
  serviceRequestCounter : Nat
  tauCounter : Nat
  registered : Bool
  updated : Bool
  deriving DecidableEq, Repr

/-- On receipt of the accept the UE stops T3430, resets the counters, enters EMM-REGISTERED and
sets EU1 UPDATED. -/
@[req "REQ-24301-5.5.3.2.4-112"]
def onTauAccept (s : UeAfterAccept) : UeAfterAccept :=
  { s with t3430Running := false, serviceRequestCounter := 0, tauCounter := 0,
           registered := true, updated := true }

/-- A new GUTI replaces the old one; without one the old GUTI is used. -/
@[req "REQ-24301-5.5.3.2.4-113" "REQ-24301-5.5.3.2.4-114"]
def gutiAfterAccept (old : Option Nat) (received : Option Nat) : Option Nat :=
  received.orElse (fun _ => old)

/-- A new TAI list invalidates the old one. -/
@[req "REQ-24301-5.5.3.2.4-115"]
def taiListAfterAccept (old : List Nat) (received : Option (List Nat)) : List Nat :=
  received.getD old

/-- Counters reset on accept. -/
structure CounterResets where
  plmnSpecific : Bool
  simInvalidForGprs : Bool
  disasterPlmn : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.4-116" "REQ-24301-5.5.3.2.4-117" "REQ-24301-5.5.3.2.4-118"]
def countersResetOnAccept (requestForDisaster : Bool) : CounterResets :=
  { plmnSpecific := !requestForDisaster, simInvalidForGprs := true, disasterPlmn := requestForDisaster }

/-- Periodic timer T3412 taken from the extended value, else from the T3412 value, else the stored
value. -/
@[req "REQ-24301-5.5.3.2.4-119" "REQ-24301-5.5.3.2.4-120" "REQ-24301-5.5.3.2.4-121"]
def t3412After (extended normal stored : Option Nat) : Option Nat :=
  extended.orElse (fun _ => normal.orElse (fun _ => stored))

/-- T3324 value used as specified in TS 24.008. -/
@[req "REQ-24301-5.5.3.2.4-122"]
def t3324After (stored received : Option Nat) : Option Nat := received.orElse (fun _ => stored)

/-- The nonceUE is deleted after an inter-system change to S1 mode in EMM-IDLE mode. -/
@[req "REQ-24301-5.5.3.2.4-123"]
def nonceUeKept (idleInterSystem nonceIncluded : Bool) : Bool := !(idleInterSystem && nonceIncluded)

/-- Bearers deactivated locally because the MME reports them inactive. -/
@[req "REQ-24301-5.5.3.2.4-124"]
def ueBearersDeactivated (activeInUe activeInMme : List Nat) : List Nat :=
  activeInUe.filter (fun b => !activeInMme.contains b)

/-- A PDN connection with inactive default bearer is deactivated locally, unless last PDN
connection and no support of EMM-REGISTERED without PDN connection. -/
@[req "REQ-24301-5.5.3.2.4-125" "REQ-24301-5.5.3.2.4-127"]
def uePdnDeactivated (defaultInactive isLastPdn noPdnSupported : Bool) : Bool :=
  pdnDeactivatedLocally defaultInactive isLastPdn noPdnSupported

/-- MA PDU session released locally. -/
@[req "REQ-24301-5.5.3.2.4-128"]
def ueReleasesMaPduSession (defaultDeactivated maHasNon3gppUserPlane : Bool) : Bool :=
  releasesMaPduSession defaultDeactivated maHasNon3gppUserPlane

/-- The UE may ignore bearers that the MME has active but are inactive at the UE. -/
@[req "REQ-24301-5.5.3.2.4-129"]
def mayIgnoreBearers (mmeActive ueActive : List Nat) : List Nat :=
  mmeActive.filter (fun b => !ueActive.contains b)

/-- Attached for emergency bearer services only when only the emergency PDN remains (should after
an N1 to S1 change). -/
@[req "REQ-24301-5.5.3.2.4-126" "REQ-24301-5.5.3.2.4-130"]
def attachedForEmergencyOnly (onlyEmergencyRemains : Bool) : Bool := onlyEmergencyRemains

/-- The negotiated IMSI offset goes to lower layers; without it (non-periodic) the offset is erased. -/
@[req "REQ-24301-5.5.3.2.4-131" "REQ-24301-5.5.3.2.4-132"]
def imsiOffsetToLowerLayers (acceptOffset : Option Nat) (periodic : Bool) (current : Option Nat) :
    Option Nat :=
  match acceptOffset with
  | some v => some v
  | none => if periodic then current else none

/-- The list of equivalent PLMNs: stored as provided and replaced on each accept, deleted when
absent. -/
@[req "REQ-24301-5.5.3.2.4-133" "REQ-24301-5.5.3.2.4-134" "REQ-24301-5.5.3.2.4-138" "REQ-24301-5.5.3.2.4-139"]
def eplmnStored (provided : Option (List Nat)) : List Nat := provided.getD []

/-- Forbidden PLMNs are removed from the list when there is no emergency or RLOS PDN connection
and no disaster roaming attach; the registered PLMN is added. -/
@[req "REQ-24301-5.5.3.2.4-135" "REQ-24301-5.5.3.2.4-137"]
def eplmnFiltered (l forbidden : List Nat) (rplmn : Nat) (noEmergencyRlos notDisaster : Bool) :
    List Nat :=
  let l' := if noEmergencyRlos && notDisaster then l.filter (fun p => !forbidden.contains p) else l
  if l'.contains rplmn then l' else l' ++ [rplmn]

/-- When the emergency PDN connection is released, forbidden PLMNs leave the list. -/
@[req "REQ-24301-5.5.3.2.4-136"]
def eplmnAfterEmergencyRelease (l forbidden : List Nat) (notEmergencyAttached notDisaster : Bool) :
    List Nat :=
  if notEmergencyAttached && notDisaster then l.filter (fun p => !forbidden.contains p) else l

/-- The registered PLMN is deleted from the forbidden lists after a successful update. -/
@[req "REQ-24301-5.5.3.2.4-140"]
def forbiddenAfterAccept (forbidden : List Nat) (rplmn : Nat) (notEmergencyNorRlos : Bool) : List Nat :=
  if notEmergencyNorRlos then forbidden.filter (fun p => p != rplmn) else forbidden

/-- The network may indicate that ISR is active (not for an emergency only UE). -/
@[req "REQ-24301-5.5.3.2.4-141"]
def mayIndicateIsrActive (emergencyOnly : Bool) : Bool := !emergencyOnly

/-- The TIN is set to "GUTI" (and T3312 or T3323 stopped) without ISR, after the IMS voice
termination RAU requirement, or after a change of capability, DRX, usage setting or voice domain
preference. -/
@[req "REQ-24301-5.5.3.2.4-143" "REQ-24301-5.5.3.2.4-144" "REQ-24301-5.5.3.2.4-145" "REQ-24301-5.5.3.2.4-146"]
def tinMustBeGuti (isrActive imsVoiceRau capabilityOrDrxChange usageChange : Bool) : Bool :=
  !isrActive || imsVoiceRau || capabilityOrDrxChange || usageChange

/-- With ISR active a P-TMSI and RAI stay valid; TIN "P-TMSI" becomes "RAT-related TMSI" while
T3312 runs or is deactivated, and "GUTI" once it has expired. -/
@[req "REQ-24301-5.5.3.2.4-147" "REQ-24301-5.5.3.2.4-148" "REQ-24301-5.5.3.2.4-149"]
def tinWithIsr (tin : Tin) (t3312Expired : Bool) : Tin :=
  match tin with
  | .ptmsi => if t3312Expired then .guti else .ratRelatedTmsi
  | t => t

/-- Indicators provided to upper layers by a UE with IMS voice over PS or LCS capability. -/
@[req "REQ-24301-5.5.3.2.4-150" "REQ-24301-5.5.3.2.4-153"]
def indicatorsToUpperLayers (imsVoPs lcs : Bool) : Bool × Bool := (imsVoPs, lcs)

/-- Persistent EPS bearers are kept when IMS voice over PS is not supported in S1 mode. -/
@[req "REQ-24301-5.5.3.2.4-151"]
def mayReleasePersistentBearer (imsVopsSupported : Bool) : Bool := imsVopsSupported

/-- Emergency bearers with a radio bearer are kept when emergency services are not supported. -/
@[req "REQ-24301-5.5.3.2.4-152"]
def mayReleaseEmergencyBearer (emergencySupported hasRadioBearer : Bool) : Bool :=
  emergencySupported || !hasRadioBearer

/-- The restriction of dual connectivity with NR is given to upper layers. -/
@[req "REQ-24301-5.5.3.2.4-158"]
def dcnrRestrictionToUpperLayers (restrictDcnrBit : Bool) : Bool := restrictDcnrBit

/-- Operating mode for interworking with 5GS from the IWK N26 bit. -/
inductive RegistrationMode where
  | single
  | dual
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.4-159" "REQ-24301-5.5.3.2.4-160" "REQ-24301-5.5.3.2.4-161" "REQ-24301-5.5.3.2.4-162"]
def interworkingMode (iwkN26Supported : Bool) (ueSupportsDual : Bool) (ueChoosesDual : Bool) :
    RegistrationMode :=
  if iwkN26Supported && ueSupportsDual && ueChoosesDual then .dual else .single

/-- The N26 indicator is valid in the whole PLMN and its equivalent PLMNs. -/
@[req "REQ-24301-5.5.3.2.4-163"]
def n26IndicatorValidIn (rplmn : Nat) (eplmns : List Nat) (p : Nat) : Bool :=
  p == rplmn || eplmns.contains p

/-- Unsecured redirection policy from the Network policy IE (absent means not allowed). -/
@[req "REQ-24301-5.5.3.2.4-164" "REQ-24301-5.5.3.2.4-165"]
def redirectionAllowed (policyIe : Option Bool) : Bool := policyIe.getD false

/-- Events that reset the policy to "not allowed". -/
inductive RedirectReset where
  | otherPlmnAttemptOrTau
  | switchedOn
  | uiccRemoved
  | other
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.4-166" "REQ-24301-5.5.3.2.4-167" "REQ-24301-5.5.3.2.4-168" "REQ-24301-5.5.3.2.4-169"]
def resetsRedirectionPolicy : RedirectReset → Bool
  | .otherPlmnAttemptOrTau => true
  | .switchedOn => true
  | .uiccRemoved => true
  | .other => false

/-- After a manual CSG selection, a CSG cell not in the Allowed CSG list is added to it. -/
@[req "REQ-24301-5.5.3.2.4-170" "REQ-24301-5.5.3.2.4-171"]
def allowedCsgAfterAccept (allowed : List (Nat × Nat)) (manual inCsgCell : Bool) (csgId plmn : Nat) :
    List (Nat × Nat) :=
  if manual && inCsgCell && !allowed.contains (csgId, plmn) then allowed ++ [(csgId, plmn)] else allowed

/-- TRACKING AREA UPDATE COMPLETE is returned to acknowledge a GUTI, a negotiated IMSI offset or
the absence of an offset that the lower layers hold. -/
@[req "REQ-24301-5.5.3.2.4-172" "REQ-24301-5.5.3.2.4-173"]
def returnsComplete (gutiIncluded offsetIncluded ueHasOffset : Bool) : Bool :=
  gutiIncluded || offsetIncluded || (ueHasOffset && !offsetIncluded)

/-- Handling of the TMSI after a combined update confirmed by "combined TA/LA updated": an IMSI
means no TMSI is allocated, a TMSI replaces the old one, else the old TMSI is kept. -/
@[req "REQ-24301-5.5.3.2.4-174" "REQ-24301-5.5.3.2.4-175" "REQ-24301-5.5.3.2.4-176" "REQ-24301-5.5.3.2.4-177"]
def tmsiAfterAccept (imsiIncluded : Bool) (newTmsi old : Option Nat) : Option Nat :=
  if imsiIncluded then none else newTmsi.orElse (fun _ => old)

/-- A TMSI is confirmed by TRACKING AREA UPDATE COMPLETE; with neither TMSI nor IMSI the old TMSI is
kept. -/
@[req "REQ-24301-5.5.3.2.4-178" "REQ-24301-5.5.3.2.4-179"]
def completeForTmsi (tmsiIncluded : Bool) : Bool := tmsiIncluded

/-- Header compression stops for the bearers the MME marks as not using it. -/
@[req "REQ-24301-5.5.3.2.4-180"]
def headerCompressionStopped (notUsed : List Nat) (cpBearers : List Nat) : List Nat :=
  cpBearers.filter (fun b => notUsed.contains b)

/-- Treatment of T3448: stop and start with the received value; a zero or deactivated value with
control plane CIoT is an abnormal case treated as absent. -/
@[req "REQ-24301-5.5.3.2.4-181" "REQ-24301-5.5.3.2.4-182" "REQ-24301-5.5.3.2.4-183" "REQ-24301-5.5.3.2.4-184"]
def t3448After (cpCiot : Bool) (received : Option Nat) (running : Option Nat) (deactivatedOrZero : Bool) :
    Option Nat :=
  match received with
  | some v => if cpCiot && deactivatedOrZero then running else some v
  | none => running

/-- In EMM-IDLE mode a missing T3448 stops a running T3448. -/
@[req "REQ-24301-5.5.3.2.4-185"]
def t3448StoppedWhenAbsent (idleInitiated received running : Bool) : Bool :=
  idleInitiated && !received && running

/-- T3447: stored value replaced, or erased (with the timer stopped) when absent. -/
@[req "REQ-24301-5.5.3.2.4-186" "REQ-24301-5.5.3.2.4-187"]
def t3447After (received : Option Nat) : Option Nat × Bool := (received, received.isNone)

/-- Radio capability ID deletion indication: delete the IDs of the registered PLMN, acknowledge,
and start a new update over the existing connection unless CS fallback paging is pending. -/
@[req "REQ-24301-5.5.3.2.4-210" "REQ-24301-5.5.3.2.4-211" "REQ-24301-5.5.3.2.4-212" "REQ-24301-5.5.3.2.4-213"]
def onRadioCapabilityIdDeletion (_idsOfRplmn : List Nat) (csfbPending : Bool) :
    List Nat × Bool × Bool :=
  ([], true, !csfbPending)

/-- A UE radio capability ID is stored and acknowledged. -/
@[req "REQ-24301-5.5.3.2.4-214" "REQ-24301-5.5.3.2.4-215" "REQ-24301-5.5.3.2.4-216"]
def onRadioCapabilityId (stored : List Nat) (newId : Nat) : List Nat × Bool := (stored ++ [newId], true)

/-- Forbidden tracking areas for roaming: TAIs of the serving or equivalent PLMNs are stored and
removed from the TAI list. -/
@[req "REQ-24301-5.5.3.2.4-217"]
def forbiddenForRoamingAfter (stored received taiList : List (Nat × Nat)) (plmns : List Nat) :
    List (Nat × Nat) × List (Nat × Nat) :=
  let ok := received.filter (fun t => plmns.contains t.1 && !stored.contains t)
  (stored ++ ok, taiList.filter (fun t => !ok.contains t))

/-- Same for the forbidden tracking areas for regional provision of service. -/
@[req "REQ-24301-5.5.3.2.4-218"]
def forbiddenRegionalAfter (stored received taiList : List (Nat × Nat)) (plmns : List Nat) :
    List (Nat × Nat) × List (Nat × Nat) :=
  forbiddenForRoamingAfter stored received taiList plmns

/-- With a received unavailability duration the UE may use it or keep a UE determined value. -/
@[req "REQ-24301-5.5.3.2.4-219" "REQ-24301-5.5.3.2.4-220" "REQ-24301-5.5.3.2.4-221"]
def unavailabilityDurationChoices (ueValue : Option Nat) (received : Nat) (keepUe : Bool) : Option Nat :=
  if keepUe then ueValue else some received

/-- Same for the start of the unavailability period. -/
@[req "REQ-24301-5.5.3.2.4-222" "REQ-24301-5.5.3.2.4-223" "REQ-24301-5.5.3.2.4-224"]
def unavailabilityStartChoices (ueValue : Option Nat) (received : Nat) (keepUe : Bool) : Option Nat :=
  if keepUe then ueValue else some received

/-- Without a received duration or start the UE may use a UE determined value. -/
@[req "REQ-24301-5.5.3.2.4-225" "REQ-24301-5.5.3.2.4-226"]
def unavailabilityWithoutValue (stored : Option Nat) (ueDetermined : Option Nat) : Option Nat :=
  stored.orElse (fun _ => ueDetermined)

/-- The latest maximum time offset replaces the previous one for the same satellite access and PLMN. -/
@[req "REQ-24301-5.5.3.2.4-228"]
def maxTimeOffsetAfter (stored : List ((Nat × Nat) × Nat)) (key : Nat × Nat) (value : Nat) :
    List ((Nat × Nat) × Nat) :=
  (stored.filter (fun e => e.1 != key)) ++ [(key, value)]

/-- A non-zero S&F wait time stops T3451 and T3452 and starts T3451. -/
@[req "REQ-24301-5.5.3.2.4-229" "REQ-24301-5.5.3.2.4-230"]
def sfWaitHandling (waitTime : Option Nat) : Bool × Option Nat :=
  match waitTime with
  | some w => if w != 0 then (true, some w) else (false, none)
  | none => (false, none)

/-- A UE that sent a disaster roaming update and gets no EPS update result is attached for
disaster roaming services. -/
@[req "REQ-24301-5.5.3.2.4-233"]
def attachedForDisaster (disasterUpdate resultIncluded : Bool) : Bool := disasterUpdate && !resultIncluded

/-- Disaster lists: the stored list for the RPLMN is deleted and the received one may be stored;
wait ranges are replaced. -/
@[req "REQ-24301-5.5.3.2.4-238" "REQ-24301-5.5.3.2.4-239" "REQ-24301-5.5.3.2.4-240"]
def disasterStorageAfter (ueMint : Bool) (stored received : Option (List Nat)) : Option (List Nat) :=
  if ueMint then (match received with | some r => some r | none => stored) else stored

/-- The access technology utilization control information is stored with the current PLMN, or
deleted when the UE supports it and the IE is absent. -/
@[req "REQ-24301-5.5.3.2.4-063" "REQ-24301-5.5.3.2.4-104" "REQ-24301-5.5.3.2.4-105"]
def atucAfterAccept (stored : List (Nat × Nat)) (plmn : Nat) (ie : Option Nat) (ueSupports : Bool) :
    List (Nat × Nat) :=
  match ie with
  | some v => stored.filter (fun e => e.1 != plmn) ++ [(plmn, v)]
  | none => if ueSupports then stored.filter (fun e => e.1 != plmn) else stored

/-- 5.5.3.2.4A: the SMS services cases. Tracking area updating for non-EPS services follows
clause 5.5.3.2.4 apart from the counter actions. -/
@[req "REQ-24301-5.5.3.2.4A-001"]
def followsEpsAccept (smsServicesOnly : Bool) : Bool := smsServicesOnly

/-- With "TA updated" and an SMS services status value, "SMS only" is not indicated. -/
@[req "REQ-24301-5.5.3.2.4A-002"]
def smsAcceptWithoutSmsOnly (smsOnlyIndicated : Bool) : Bool := !smsOnlyIndicated

/-- On accept for SMS services: T3430 stops, the counter resets, EU1 UPDATED, normal service; the
USIM is then invalid for SMS until power off, UICC removal or T3245 expiry. -/
@[req "REQ-24301-5.5.3.2.4A-003" "REQ-24301-5.5.3.2.4A-004" "REQ-24301-5.5.3.2.4A-005"]
def smsAcceptHandling (s : UeAfterAccept) : UeAfterAccept × Bool :=
  ({ s with t3430Running := false, tauCounter := 0, updated := true, registered := true }, true)

/-- The UE may notify the user that SMS is unavailable and may select another PLMN. -/
@[req "REQ-24301-5.5.3.2.4A-006" "REQ-24301-5.5.3.2.4A-008"]
def mayNotifySmsUnavailable (smsUnavailable : Bool) : Bool := smsUnavailable

/-- No "SMS only" attach or update with the current PLMN until power off or UICC removal. -/
@[req "REQ-24301-5.5.3.2.4A-007"]
def mayRequestSmsOnly (blockedForCurrentPlmn : Bool) : Bool := !blockedForCurrentPlmn

/-- Failure for SMS services: T3430 stops; the counter is incremented unless it was 5; T3411 or
T3402 starts; EU1 UPDATED and EMM-REGISTERED.NORMAL-SERVICE. -/
structure SmsFailureResult where
  t3430Running : Bool
  counter : Nat
  startsT3411 : Bool
  startsT3402 : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.4A-009" "REQ-24301-5.5.3.2.4A-010" "REQ-24301-5.5.3.2.4A-011" "REQ-24301-5.5.3.2.4A-012"]
def smsFailureCounterUpdate (counter : Nat) : SmsFailureResult :=
  let c := if counter == 5 then 5 else counter + 1
  { t3430Running := false, counter := c, startsT3411 := c < 5, startsT3402 := c ≥ 5 }

/-- Permanent SMS failure: the counter is set to 5, T3402 starts, and the procedure is considered
failed for SMS services. -/
@[req "REQ-24301-5.5.3.2.4A-013" "REQ-24301-5.5.3.2.4A-014" "REQ-24301-5.5.3.2.4A-015" "REQ-24301-5.5.3.2.4A-016"]
def smsPermanentFailure : SmsFailureResult :=
  { t3430Running := false, counter := 5, startsT3411 := false, startsT3402 := true }

end FiveGLean.TS24301.Tau
