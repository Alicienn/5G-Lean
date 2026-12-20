/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.TauRequest

/-!
# TS 24.301 clause 5.5.3.2.4 (network side): TRACKING AREA UPDATE ACCEPT built by the MME

Computable decisions of the MME when it accepts a tracking area update: GUTI and TAI list,
EPS network feature support bits, DRX and eDRX, WUS assistance, PSM timers, satellite
(S&F, unavailability) parameters, EPS bearer context status, ISR indication, MUSIM handling,
security procedures for inter-system changes and disaster roaming. The UE side behaviour is in
`TauAcceptUe.lean`. Every `@[req]` declaration cites at most four requirements, all of which
it encodes.
-/

namespace FiveGLean.TS24301.Tau

open FiveGLean.Spec
open FiveGLean.TS24301.Attach

/-- The MME sends TRACKING AREA UPDATE ACCEPT when it accepts the request. -/
@[req "REQ-24301-5.5.3.2.4-001"]
def mmeSendsAccept (accepted : Bool) : Bool := accepted

/-- Effect of assigning a new GUTI: it is included, T3450 starts and the state becomes
EMM-COMMON-PROCEDURE-INITIATED. -/
structure GutiAssignment where
  gutiIncluded : Bool
  startsT3450 : Bool
  commonProcedureState : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.4-002" "REQ-24301-5.5.3.2.4-003"]
def mmeGutiAssignment (assignsNewGuti : Bool) : GutiAssignment :=
  { gutiIncluded := assignsNewGuti, startsT3450 := assignsNewGuti,
    commonProcedureState := assignsNewGuti }

/-- Kind of a tracking area in a TAI list. -/
inductive TaMode where
  | nbS1
  | wbS1
  deriving DecidableEq, Repr

/-- A TAI list may be assigned, but never one that mixes NB-S1 and WB-S1 tracking areas. -/
@[req "REQ-24301-5.5.3.2.4-004" "REQ-24301-5.5.3.2.4-005"]
def taiListAssignable (l : List TaMode) : Bool :=
  !(l.contains .nbS1 && l.contains .wbS1)

/-- The MME stores all received octets of a capability IE, up to its maximum length. -/
@[req "REQ-24301-5.5.3.2.4-006"]
def storedCapabilityOctets (received : List UInt8) (maxLength : Nat) : List UInt8 :=
  received.take maxLength

/-- In NB-S1 mode the EMC BS bit is zero in the EPS network feature support IE. -/
@[req "REQ-24301-5.5.3.2.4-007"]
def emcBsBitNbS1 (nbS1 emergencySupported : Bool) : Bool :=
  if nbS1 then false else emergencySupported

/-- A UE radio capability information update needed IE deletes the stored radio capability. -/
@[req "REQ-24301-5.5.3.2.4-008"]
def keepsStoredRadioCapability (updateNeededIe : Bool) : Bool := !updateNeededIe

/-- A received UE specific DRX parameter replaces the stored one (WB-S1 mode). -/
@[req "REQ-24301-5.5.3.2.4-009"]
def storedDrx (stored received : Option Nat) : Option Nat := received.orElse (fun _ => stored)

/-- A requested NB-S1 DRX parameter is negotiated in the accept, and replaces the stored value. -/
@[req "REQ-24301-5.5.3.2.4-010" "REQ-24301-5.5.3.2.4-011"]
def negotiatedDrxNbS1 (stored requested negotiated : Option Nat) : Option Nat × Option Nat :=
  match requested with
  | some _ => (negotiated, negotiated.orElse (fun _ => stored))
  | none => (none, stored)

/-- Control plane CIoT EPS optimization indication and its overhead reduction variant. -/
@[req "REQ-24301-5.5.3.2.4-012" "REQ-24301-5.5.3.2.4-013"]
def cpCiotFeatureBits (ueOverheadReduction mmeAcceptsOverhead : Bool) : Bool × Bool :=
  (true, ueOverheadReduction && mmeAcceptsOverhead)

/-- "SMS only" accepted for an NB-S1 only UE that requested it: result "SMS only", type "TA updating". -/
@[req "REQ-24301-5.5.3.2.4-014"]
def smsOnlyAccepted (nbS1 ueRequestedSmsOnly ueNbS1Only mmeAccepts : Bool) : Bool :=
  nbS1 && ueRequestedSmsOnly && ueNbS1Only && mmeAccepts

/-- The extended DRX parameters IE is included only when requested and accepted. -/
@[req "REQ-24301-5.5.3.2.4-015"]
def extendedDrxIncluded (requested accepts : Bool) : Bool := requested && accepts

/-- Result of the WUS assistance handling. -/
structure WusOutcome where
  storesNegotiated : Bool
  includesNegotiated : Bool
  erasesNegotiated : Bool
  newGuti : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.4-016" "REQ-24301-5.5.3.2.4-017" "REQ-24301-5.5.3.2.4-018"]
def wusAssistanceOutcome (requestedIe accepts emergencyAttach hasStored : Bool) : WusOutcome :=
  if requestedIe && accepts then
    { storesNegotiated := true, includesNegotiated := !emergencyAttach,
      erasesNegotiated := false, newGuti := !emergencyAttach }
  else if !requestedIe && hasStored then
    { storesNegotiated := false, includesNegotiated := false, erasesNegotiated := true, newGuti := true }
  else { storesNegotiated := false, includesNegotiated := false, erasesNegotiated := false,
         newGuti := false }

/-- EMM-REGISTERED without PDN connection is indicated when both the UE and the MME support it,
and both use that information. -/
@[req "REQ-24301-5.5.3.2.4-019" "REQ-24301-5.5.3.2.4-020"]
def noPdnConnectionSupported (ue mme : Bool) : Bool := ue && mme

/-- Enhanced discontinuous coverage support. -/
@[req "REQ-24301-5.5.3.2.4-021"]
def edcSupportBit (ue mme : Bool) : Bool := ue && mme

/-- Items of the S&F satellite operation parameters IE. -/
structure SfParams where
  waitTime : Option Nat := none
  uplinkDelay : Option Nat := none
  monitoringList : Option (List Nat) := none
  deleteMonitoringList : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.4-023" "REQ-24301-5.5.3.2.4-024" "REQ-24301-5.5.3.2.4-025" "REQ-24301-5.5.3.2.4-026"]
def SfParams.items (p : SfParams) : Nat :=
  (if p.waitTime.isSome then 1 else 0) + (if p.uplinkDelay.isSome then 1 else 0) +
  (if p.monitoringList.isSome then 1 else 0) + (if p.deleteMonitoringList then 1 else 0)

/-- The IE may be sent to an S&F UE by an MME in S&F mode, in normal and periodic updates, with
any combination of the items. -/
@[req "REQ-24301-5.5.3.2.4-022" "REQ-24301-5.5.3.2.4-027"]
def sfParamsMayBeSent (ueSupportsSf mmeSfMode normalOrPeriodic : Bool) (p : SfParams) : Bool :=
  ueSupportsSf && mmeSfMode && normalOrPeriodic && p.items > 0

/-- MINT-EPS IEs the MME may include for a UE that supports MINT-EPS. -/
@[req "REQ-24301-5.5.3.2.4-028" "REQ-24301-5.5.3.2.4-029" "REQ-24301-5.5.3.2.4-030"]
def mintIesAllowed (ueMint : Bool) : Bool × Bool × Bool := (ueMint, ueMint, ueMint)

/-- Unavailability period duration: the UE value or the one determined from satellite coverage;
stored and sent in the Unavailability configuration IE. -/
@[req "REQ-24301-5.5.3.2.4-031" "REQ-24301-5.5.3.2.4-032" "REQ-24301-5.5.3.2.4-033" "REQ-24301-5.5.3.2.4-034"]
def unavailabilityDuration (fromUe fromCoverage : Option Nat) : Option Nat :=
  fromUe.orElse (fun _ => fromCoverage)

/-- Start of the unavailability period, from the UE or from coverage, stored and sent. -/
@[req "REQ-24301-5.5.3.2.4-035" "REQ-24301-5.5.3.2.4-036" "REQ-24301-5.5.3.2.4-037" "REQ-24301-5.5.3.2.4-038"]
def unavailabilityStart (fromUe fromCoverage : Option Nat) : Option Nat :=
  fromUe.orElse (fun _ => fromCoverage)

/-- Without a UE provided start, the start is the reception time of the request. -/
@[req "REQ-24301-5.5.3.2.4-039"]
def unavailabilityStartOrReceived (fromUe : Option Nat) (receivedAt : Nat) : Nat :=
  fromUe.getD receivedAt

/-- The UE is unreachable until a normal update without unavailability information, and the
connection is released at once when no start was provided. -/
@[req "REQ-24301-5.5.3.2.4-040" "REQ-24301-5.5.3.2.4-041"]
def unavailabilityReachability (providedInfo providedStart : Bool) : Bool × Bool :=
  (providedInfo, providedInfo && !providedStart)

/-- Bases for the periodic update, mobile reachable and implicit detach timers. -/
inductive TimerBasis where
  | duration
  | start
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.4-042" "REQ-24301-5.5.3.2.4-043" "REQ-24301-5.5.3.2.4-044" "REQ-24301-5.5.3.2.4-045"]
def timerBases (hasDuration hasStart : Bool) : List TimerBasis :=
  (if hasDuration then [TimerBasis.duration] else []) ++ (if hasStart then [TimerBasis.start] else [])

/-- Without the Unavailability information IE the stored value is deleted. -/
@[req "REQ-24301-5.5.3.2.4-046"]
def keepsStoredUnavailability (ueProvides : Bool) : Bool := ueProvides

/-- The mobile reachable and implicit detach timers may follow the S&F wait time. -/
@[req "REQ-24301-5.5.3.2.4-047"]
def timersFromSfWait (sfWait : Option Nat) : Option Nat := sfWait

/-- Bearer contexts that the MME deactivates locally because the UE reports them inactive. -/
@[req "REQ-24301-5.5.3.2.4-048"]
def bearersDeactivatedByStatus (activeInMme uePositive : List Nat) : List Nat :=
  activeInMme.filter (fun b => !uePositive.contains b)

/-- A PDN connection whose default bearer is inactive is deactivated locally unless it is the
last one and EMM-REGISTERED without PDN connection is not supported. -/
@[req "REQ-24301-5.5.3.2.4-049" "REQ-24301-5.5.3.2.4-050"]
def pdnDeactivatedLocally (defaultInactive isLastPdn noPdnSupported : Bool) : Bool :=
  defaultInactive && (!isLastPdn || noPdnSupported)

/-- A local release of an MA PDU session follows the local deactivation of its default bearer
when no non-3GPP user plane is established. -/
@[req "REQ-24301-5.5.3.2.4-051"]
def releasesMaPduSession (defaultDeactivated maHasNon3gppUserPlane : Bool) : Bool :=
  defaultDeactivated && !maHasNon3gppUserPlane

/-- The accept carries an EPS bearer context status IE when the request had one, unless no bearer
exists on the network side. -/
@[req "REQ-24301-5.5.3.2.4-052"]
def acceptHasBearerStatus (requestHadStatus anyBearer : Bool) : Bool := requestHadStatus && anyBearer

/-- A TAI list that spans at most one location area is advisable for periodic updates of a UE
attached for EPS and non-EPS services. -/
@[req "REQ-24301-5.5.3.2.4-053"]
def shouldLimitTaiListToOneLa (periodic combinedAttached : Bool) : Bool := periodic && combinedAttached

/-- "Combined TA/LA updated" is indicated after a periodic update when the location area update
succeeds. -/
@[req "REQ-24301-5.5.3.2.4-054" "REQ-24301-5.5.3.2.4-055" "REQ-24301-5.5.3.2.4-056"]
def combinedUpdateResult (periodic combinedAttached laUpdateOk : Bool) : Bool :=
  periodic && combinedAttached && laUpdateOk

/-- T3412 extended value only for UEs indicating support. -/
@[req "REQ-24301-5.5.3.2.4-057"]
def mayIncludeT3412Extended (ueSupportsExtended : Bool) : Bool := ueSupportsExtended

/-- T3324 only when requested and PSM is accepted; the requested T3412 value is taken into
account. -/
@[req "REQ-24301-5.5.3.2.4-058" "REQ-24301-5.5.3.2.4-059"]
def t3324Included (requested accepts : Bool) : Bool := requested && accepts

/-- ISR is not activated when a T3324 value other than deactivated is sent, or for a UE attached
for emergency bearer services only. -/
@[req "REQ-24301-5.5.3.2.4-060" "REQ-24301-5.5.3.2.4-066" "REQ-24301-5.5.3.2.4-142"]
def isrDeactivated (t3324Active emergencyOnly : Bool) : Bool := t3324Active || emergencyOnly

/-- The accept informs the UE of locally deactivated bearers (all without the "active" flag, those
with control plane only indication with it). -/
@[req "REQ-24301-5.5.3.2.4-061" "REQ-24301-5.5.3.2.4-062"]
def mustInformBearerDeactivation (activeFlag deactivatedAny deactivatedCpOnly : Bool) : Bool :=
  if activeFlag then deactivatedCpOnly else deactivatedAny

/-- An emergency PDN connection lets the MME accept the request for a UE not allowed in the TA,
deactivating non-emergency bearers in EMM-CONNECTED mode but never the emergency ones. -/
@[req "REQ-24301-5.5.3.2.4-064" "REQ-24301-5.5.3.2.4-065"]
def deactivatesNonEmergency (notAllowedInTa hasEmergencyPdn connected : Bool) (isEmergency : Bool) :
    Bool :=
  notAllowedInTa && hasEmergencyPdn && connected && !isEmergency

/-- Only the emergency PDN connection indicated active after N1 to S1 change: emergency only. -/
@[req "REQ-24301-5.5.3.2.4-067"]
def attachedForEmergencyOnlyAfterN1 (n1ToS1 onlyEmergencyActive : Bool) : Bool :=
  n1ToS1 && onlyEmergencyActive

/-- Rejection when no active bearer remains. -/
@[req "REQ-24301-5.5.3.2.4-068"]
def mmeAcceptsWithoutActiveBearers (noActiveBearer : Bool) : Bool := !noActiveBearer

/-- Action on a SIPTO at the local network PDN connection at completion of the procedure. -/
inductive SiptoAction where
  | detachReattach
  | deactivateReactivationRequested
  | none
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.4-069" "REQ-24301-5.5.3.2.4-070" "REQ-24301-5.5.3.2.4-071"]
def siptoAction (isLastPdn noPdnSupported : Bool) : SiptoAction :=
  if isLastPdn then (if noPdnSupported then .deactivateReactivationRequested else .detachReattach)
  else .deactivateReactivationRequested

/-- Bearer re-establishment according to the "active" flag and control plane CIoT use. -/
inductive Reestablish where
  | allActive
  | withoutControlPlaneOnly
  | nothing
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.4-072" "REQ-24301-5.5.3.2.4-073"]
def reestablishWhenActive (activeFlag cpCiotUsed : Bool) : Reestablish :=
  if !activeFlag then .nothing
  else if cpCiotUsed then .withoutControlPlaneOnly else .allActive

/-- With the "signalling active" flag and control plane CIoT, the NAS connection is not released
immediately. -/
@[req "REQ-24301-5.5.3.2.4-074"]
def keepsNasConnection (signallingActive cpCiotUsed : Bool) : Bool := signallingActive && cpCiotUsed

/-- Optional re-establishment for downlink data without "active" flag, except after a NAS
signalling connection release request. -/
@[req "REQ-24301-5.5.3.2.4-075" "REQ-24301-5.5.3.2.4-076"]
def mayReestablishForDownlink (activeFlag cpCiotUsed releaseRequest : Bool) : Reestablish :=
  if activeFlag || releaseRequest then .nothing
  else if cpCiotUsed then .withoutControlPlaneOnly else .allActive

/-- Extended protocol configuration options support, and the ePCO bit. -/
@[req "REQ-24301-5.5.3.2.4-077" "REQ-24301-5.5.3.2.4-078"]
def epcoBitAccept (mmeSupports ueIndicated : Bool) : Bool := mmeSupports && ueIndicated

/-- RestrictEC bit and header compression configuration status. -/
@[req "REQ-24301-5.5.3.2.4-079" "REQ-24301-5.5.3.2.4-080"]
def restrictEcBit (ueSupports networkRestricts : Bool) : Bool := ueSupports && networkRestricts

/-- T3448 is sent when the UE supports the back-off timer and congestion control applies. -/
@[req "REQ-24301-5.5.3.2.4-081"]
def t3448Included (ueSupportsBackoff congestionControl : Bool) : Bool :=
  ueSupportsBackoff && congestionControl

/-- RestrictDCNR bit. -/
@[req "REQ-24301-5.5.3.2.4-082"]
def restrictDcnrBit (ueSupportsDcnr networkRestricts : Bool) : Bool := ueSupportsDcnr && networkRestricts

/-- IWK N26 bit: "not supported" when the MME supports N26, "supported" when it does not. -/
@[req "REQ-24301-5.5.3.2.4-083" "REQ-24301-5.5.3.2.4-084" "REQ-24301-5.5.3.2.4-085"]
def iwkN26Bit (ueN1 mmeInterworks mmeSupportsN26 : Bool) : Option Bool :=
  if ueN1 && mmeInterworks then some (!mmeSupportsN26) else none

/-- Moving a PDN connection to N1 mode: reactivation requested at the end of the procedure. -/
@[req "REQ-24301-5.5.3.2.4-086"]
def mayDeactivateForInterworking (n1CapabilityNowSupported enableTransfer : Bool) : Bool :=
  n1CapabilityNowSupported && enableTransfer

/-- The redirection policy bit. -/
@[req "REQ-24301-5.5.3.2.4-087" "REQ-24301-5.5.3.2.4-088"]
def unsecuredRedirectionAllowed (allowedInPlmn : Bool) : Bool := allowedInPlmn

/-- Service gap time value as T3447. -/
@[req "REQ-24301-5.5.3.2.4-089"]
def t3447Value (ueSupportsSgc : Bool) (serviceGap : Option Nat) : Option Nat :=
  if ueSupportsSgc then serviceGap else none

/-- Feature bits set when both sides support and accept: 15 bearers, NAS signalling connection
release, paging indication for voice. -/
@[req "REQ-24301-5.5.3.2.4-090" "REQ-24301-5.5.3.2.4-091" "REQ-24301-5.5.3.2.4-092"]
def featureBitsA (ue15 net15 ueRel netRel uePagingVoice netPagingVoice : Bool) : Bool × Bool × Bool :=
  (ue15 && net15, ueRel && netRel, uePagingVoice && netPagingVoice)

/-- Reject paging request, paging restriction and paging timing collision control bits. -/
@[req "REQ-24301-5.5.3.2.4-093" "REQ-24301-5.5.3.2.4-094" "REQ-24301-5.5.3.2.4-095"]
def featureBitsB (ueRej netRej uePr netPr ueTc netTc : Bool) : Bool × Bool × Bool :=
  (ueRej && netRej, uePr && netPr, ueTc && netTc)

/-- Ciphering key data is returned when requested and valid data exists. -/
@[req "REQ-24301-5.5.3.2.4-096"]
def cipheringKeyDataIncluded (requested hasValidData : Bool) : Bool := requested && hasValidData

/-- A MUSIM UE that sends no paging restriction IE loses its stored restriction. -/
@[req "REQ-24301-5.5.3.2.4-097"]
def keepsPagingRestriction (musim restrictionIeIncluded : Bool) : Bool :=
  !(musim && !restrictionIeIncluded)

/-- Negotiated IMSI offset: the MME value if it differs, else the UE's value; an alternative IMSI
is computed and stored; a new GUTI is assigned. -/
@[req "REQ-24301-5.5.3.2.4-098" "REQ-24301-5.5.3.2.4-099" "REQ-24301-5.5.3.2.4-100" "REQ-24301-5.5.3.2.4-101"]
def negotiatedImsiOffset (requested : Nat) (mmeValue : Option Nat) : Nat :=
  match mmeValue with
  | some v => if v != requested then v else requested
  | none => requested

/-- Access technology utilization control IE, never restricting the current cell's technology. -/
@[req "REQ-24301-5.5.3.2.4-102" "REQ-24301-5.5.3.2.4-103"]
def atucIeIncluded (ueSupports networkApplies restrictsCurrentRat : Bool) : Bool :=
  ueSupports && networkApplies && !restrictsCurrentRat

/-- The stored alternative IMSI is erased when no IMSI offset was requested in a non-periodic
update; a new GUTI is assigned. -/
@[req "REQ-24301-5.5.3.2.4-106"]
def erasesAlternativeImsi (musim offsetRequested periodic hasStored : Bool) : Bool :=
  musim && !offsetRequested && !periodic && hasStored

/-- NAS signalling connection release after completion for a MUSIM UE that requests it. -/
@[req "REQ-24301-5.5.3.2.4-107"]
def releasesNasAfterTau (musimRequestsRelease mmeSupportsRelease : Bool) : Bool :=
  musimRequestsRelease && mmeSupportsRelease

/-- Paging restriction decision. -/
inductive PagingRestrictionDecision where
  | accepted
  | rejected
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.4-108" "REQ-24301-5.5.3.2.4-109"]
def storesPagingRestriction : PagingRestrictionDecision → Bool
  | .accepted => true
  | .rejected => false

@[req "REQ-24301-5.5.3.2.4-110" "REQ-24301-5.5.3.2.4-111"]
def discardsPagingRestriction : PagingRestrictionDecision → Bool
  | .accepted => false
  | .rejected => true

/-- Forbidden TAIs from satellite E-UTRAN: some but not all TAIs are forbidden, in the roaming
list, the regional provision list or both. -/
@[req "REQ-24301-5.5.3.2.4-154" "REQ-24301-5.5.3.2.4-155" "REQ-24301-5.5.3.2.4-156" "REQ-24301-5.5.3.2.4-157"]
def forbiddenTaisReported (forbiddenForRoaming forbiddenRegional total : Nat) : Bool :=
  (0 < forbiddenForRoaming && forbiddenForRoaming < total) ||
  (0 < forbiddenRegional && forbiddenRegional < total)

/-- The GUTI and the negotiated IMSI offset become valid once TRACKING AREA UPDATE COMPLETE is
received: T3450 stops. -/
@[req "REQ-24301-5.5.3.2.4-188" "REQ-24301-5.5.3.2.4-189"]
def completeReceived (gutiSent offsetSent : Bool) : Bool × Bool := (gutiSent, offsetSent)

/-- Handling of an eKSI for an A/Gb or Iu to S1 change in EMM-IDLE mode. -/
inductive SecurityAction where
  | useCurrentContext
  | mapNewContextAndSmc
  | rejectOrNone
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.4-190" "REQ-24301-5.5.3.2.4-191" "REQ-24301-5.5.3.2.4-192" "REQ-24301-5.5.3.2.4-193"]
def securityActionIdleFromGeranIu (ekSiIncluded canRetrieve validCksn hasAdditionalGuti : Bool) :
    SecurityAction :=
  if ekSiIncluded then
    (if canRetrieve && hasAdditionalGuti then .useCurrentContext
     else if validCksn then .mapNewContextAndSmc else .rejectOrNone)
  else .rejectOrNone

/-- Without valid eKSI but with a valid GPRS ciphering key sequence number: a mapped context. -/
@[req "REQ-24301-5.5.3.2.4-194"]
def securityActionNoEksi (validEksi validCksn : Bool) : SecurityAction :=
  if !validEksi && validCksn then .mapNewContextAndSmc else .rejectOrNone

/-- N1 to S1 in EMM-IDLE with a 5G NAS context: the actions of clause 4.4.2.3. -/
@[req "REQ-24301-5.5.3.2.4-195"]
def followsClause4423 (n1ToS1Idle ekSi5gNas : Bool) : Bool := n1ToS1Idle && ekSi5gNas

/-- Connected mode change from A/Gb or Iu or N1: integrity check with K'ASME and UE security
capability verification. -/
@[req "REQ-24301-5.5.3.2.4-196" "REQ-24301-5.5.3.2.4-197" "REQ-24301-5.5.3.2.4-202" "REQ-24301-5.5.3.2.4-203"]
def connectedChangeChecks (fromGeranIuOrN1 : Bool) : Bool × Bool := (fromGeranIuOrN1, fromGeranIuOrN1)

/-- Non-current native context: removed without a valid KSIASME, else the MME may run a security
mode control. -/
@[req "REQ-24301-5.5.3.2.4-198" "REQ-24301-5.5.3.2.4-199" "REQ-24301-5.5.3.2.4-201" "REQ-24301-5.5.3.2.4-204"]
def nonCurrentNativeHandling (validKsi : Bool) : Bool × Bool := (!validKsi, validKsi)

/-- Protection of the accept with the K'ASME based context, taking the mapped context into use. -/
@[req "REQ-24301-5.5.3.2.4-200" "REQ-24301-5.5.3.2.4-205" "REQ-24301-5.5.3.2.4-206" "REQ-24301-5.5.3.2.4-207"]
def protectsAcceptWithMapped (validKsi : Bool) : Bool := !validKsi

/-- The MME may send a UE radio capability ID or a deletion indication to a RACS UE in WB-S1;
the common procedure state follows. -/
@[req "REQ-24301-5.5.3.2.4-208" "REQ-24301-5.5.3.2.4-209"]
def mayIncludeRadioCapabilityId (wbS1 racs : Bool) : Bool := wbS1 && racs

/-- The maximum time offset for discontinuous coverage may be provided. -/
@[req "REQ-24301-5.5.3.2.4-227"]
def maximumTimeOffsetAllowed (ueEdc : Bool) : Bool := ueEdc

/-- Timers from the S&F wait time (T3412, eDRX, T3324). -/
@[req "REQ-24301-5.5.3.2.4-231"]
def sfDerivedTimers (sfWait : Option Nat) : Option Nat := sfWait

/-- No EPS update result for a disaster roaming update that is acceptable. -/
@[req "REQ-24301-5.5.3.2.4-232"]
def includesEpsUpdateResult (disasterUpdate disasterAttachable : Bool) : Bool :=
  !(disasterUpdate && disasterAttachable)

/-- The PLMN with disaster condition: the UE indicated one, or one in the Additional GUTI or EPS
mobile identity mapped from the 5G-GUTI, or one determined by agreement. -/
@[req "REQ-24301-5.5.3.2.4-234" "REQ-24301-5.5.3.2.4-235" "REQ-24301-5.5.3.2.4-236" "REQ-24301-5.5.3.2.4-237"]
def plmnWithDisasterCondition (ueIndicated additionalGutiPlmn identityPlmn agreementPlmn : Option Nat) :
    Option Nat :=
  ueIndicated.orElse (fun _ => additionalGutiPlmn.orElse (fun _ => identityPlmn.orElse (fun _ => agreementPlmn)))

/-- The MME erases the alternative IMSI on TRACKING AREA UPDATE COMPLETE when the UE had an
offset the accept does not contain. -/
@[req "REQ-24301-5.5.3.2.4-173"]
def mmeErasesAlternativeImsiOnComplete (ueHasOffset acceptHasOffset : Bool) : Bool :=
  ueHasOffset && !acceptHasOffset

end FiveGLean.TS24301.Tau
