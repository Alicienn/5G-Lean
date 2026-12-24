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
@[req "REQ-24301-5.5.3.2.4-005"]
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
def cpCiotFeatureBits (ueOverheadReduction mmeAcceptsOverhead : Bool) : Bool × Bool :=
  (true, ueOverheadReduction && mmeAcceptsOverhead)

/-- "SMS only" accepted for an NB-S1 only UE that requested it: result "SMS only", type "TA updating". -/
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

/-- What the MME does with the UE paging probability information. The erase rule takes priority
over the store rule when both apply (finding F24301-01). -/
@[req "REQ-24301-5.5.3.2.4-016" "REQ-24301-5.5.3.2.4-018"]
def wusAssistanceOutcome (ueSupports accepts requestedIe emergencyAttach hasStored : Bool) :
    WusOutcome :=
  if !requestedIe && hasStored then
    { storesNegotiated := false, includesNegotiated := false, erasesNegotiated := true, newGuti := true }
  else if ueSupports && accepts then
    { storesNegotiated := true, includesNegotiated := !emergencyAttach,
      erasesNegotiated := false, newGuti := !emergencyAttach }
  else { storesNegotiated := false, includesNegotiated := false, erasesNegotiated := false,
         newGuti := false }

/-- EMM-REGISTERED without PDN connection is indicated when both the UE and the MME support it,
and both use that information. -/
@[req "REQ-24301-5.5.3.2.4-019"]
def noPdnConnectionSupported (ue mme : Bool) : Bool := ue && mme

/-- Enhanced discontinuous coverage support. -/
@[req "REQ-24301-5.5.3.2.4-021"]
def edcSupportBit (ue mme : Bool) : Bool := ue && mme

/-- Items of the S&F satellite operation parameters IE: a wait time, an estimated uplink delivery
time, a monitoring list, or the indication to delete a previously received list. -/
@[req "REQ-24301-5.5.3.2.4-023" "REQ-24301-5.5.3.2.4-024" "REQ-24301-5.5.3.2.4-025" "REQ-24301-5.5.3.2.4-026"]
structure SfParams where
  waitTime : Option Nat := none
  uplinkDelay : Option Nat := none
  monitoringList : Option (List Nat) := none
  deleteMonitoringList : Bool := false
  deriving DecidableEq, Repr

def SfParams.items (p : SfParams) : Nat :=
  (if p.waitTime.isSome then 1 else 0) + (if p.uplinkDelay.isSome then 1 else 0) +
  (if p.monitoringList.isSome then 1 else 0) + (if p.deleteMonitoringList then 1 else 0)

/-- The IE may be sent to an S&F UE by an MME in S&F mode, in normal and periodic updates, with
any combination of the items. -/
@[req "REQ-24301-5.5.3.2.4-022" "REQ-24301-5.5.3.2.4-027"]
def sfParamsMayBeSent (ueSupportsSf mmeSfMode normalOrPeriodic : Bool) (p : SfParams) : Bool :=
  ueSupportsSf && mmeSfMode && normalOrPeriodic && p.items > 0

/-- The Unavailability information IE of the TRACKING AREA UPDATE REQUEST. -/
structure UnavailabilityIe where
  duration : Option Nat := none
  start : Option Nat := none
  deriving DecidableEq, Repr

/-- Where the MME takes a value from: the UE or the satellite coverage availability
information. -/
inductive ValueSource where
  | ue
  | coverage
  deriving DecidableEq, Repr

/-- For a request with the IE, the MME determines the unavailability period duration as the UE
value or the one it derives from satellite coverage. -/
@[req "REQ-24301-5.5.3.2.4-032" "REQ-24301-5.5.3.2.4-033"]
def unavailabilityDuration (ie : Option UnavailabilityIe) (source : ValueSource)
    (fromCoverage : Option Nat) : Option Nat :=
  ie.bind fun i => match source with
    | .ue => i.duration
    | .coverage => fromCoverage

/-- The same for the start of the unavailability period. -/
@[req "REQ-24301-5.5.3.2.4-036" "REQ-24301-5.5.3.2.4-037"]
def unavailabilityStart (ie : Option UnavailabilityIe) (source : ValueSource)
    (fromCoverage : Option Nat) : Option Nat :=
  ie.bind fun i => match source with
    | .ue => i.start
    | .coverage => fromCoverage

/-- For a request with the IE but without a start, the start is the time at which the MME
received the request. -/
@[req "REQ-24301-5.5.3.2.4-039"]
def unavailabilityStartOrReceived (ie : Option UnavailabilityIe) (receivedAt : Nat) :
    Option Nat :=
  ie.map fun i => i.start.getD receivedAt

/-- The MME releases the NAS signalling connection right after the update in which the UE
provided the information without a start. -/
@[req "REQ-24301-5.5.3.2.4-041"]
def releasesAfterUpdate (ie : Option UnavailabilityIe) : Bool :=
  ie.any fun i => i.start.isNone

/-- Bases for the periodic update, mobile reachable and implicit detach timers. -/
inductive TimerBasis where
  | duration
  | start
  deriving DecidableEq, Repr

def timerBases (hasDuration hasStart : Bool) : List TimerBasis :=
  (if hasDuration then [TimerBasis.duration] else []) ++ (if hasStart then [TimerBasis.start] else [])

/-- Without the Unavailability information IE the stored value is deleted. -/
def keepsStoredUnavailability (ueProvides : Bool) : Bool := ueProvides

/-- The mobile reachable and implicit detach timers may follow the S&F wait time. -/
def timersFromSfWait (sfWait : Option Nat) : Option Nat := sfWait

/-- Bearer contexts that the MME deactivates locally because the UE reports them inactive. -/
def bearersDeactivatedByStatus (activeInMme uePositive : List Nat) : List Nat :=
  activeInMme.filter (fun b => !uePositive.contains b)

/-- A PDN connection whose default bearer is inactive is deactivated locally unless it is the
last one and EMM-REGISTERED without PDN connection is not supported. -/
@[req "REQ-24301-5.5.3.2.4-049" "REQ-24301-5.5.3.2.4-050"]
def pdnDeactivatedLocally (defaultInactive isLastPdn noPdnSupported : Bool) : Bool :=
  defaultInactive && (!isLastPdn || noPdnSupported)

/-- A local release of an MA PDU session follows the local deactivation of its default bearer
when no non-3GPP user plane is established. -/
def releasesMaPduSession (defaultDeactivated maHasNon3gppUserPlane : Bool) : Bool :=
  defaultDeactivated && !maHasNon3gppUserPlane

/-- The accept carries an EPS bearer context status IE when the request had one, unless no bearer
exists on the network side. -/
def acceptHasBearerStatus (requestHadStatus anyBearer : Bool) : Bool := requestHadStatus && anyBearer

/-- A TAI list that spans at most one location area is advisable for periodic updates of a UE
attached for EPS and non-EPS services. -/
def shouldLimitTaiListToOneLa (periodic combinedAttached : Bool) : Bool := periodic && combinedAttached

/-- "Combined TA/LA updated" is indicated after a periodic update when the location area update
succeeds. -/
@[req "REQ-24301-5.5.3.2.4-054" "REQ-24301-5.5.3.2.4-055" "REQ-24301-5.5.3.2.4-056"]
def combinedUpdateResult (periodic combinedAttached laUpdateOk : Bool) : Bool :=
  periodic && combinedAttached && laUpdateOk

/-- T3412 extended value only for UEs indicating support. -/
def mayIncludeT3412Extended (ueSupportsExtended : Bool) : Bool := ueSupportsExtended

/-- T3324 only when requested and PSM is accepted; the requested T3412 value is taken into
account. -/
@[req "REQ-24301-5.5.3.2.4-058"]
def t3324Included (requested accepts : Bool) : Bool := requested && accepts

/-- ISR is not activated when a T3324 value other than deactivated is sent, or for a UE attached
for emergency bearer services only. -/
@[req "REQ-24301-5.5.3.2.4-060" "REQ-24301-5.5.3.2.4-142"]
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
def mmeAcceptsWithoutActiveBearers (lipaBearersDeactivated noActiveBearerRemains : Bool) : Bool :=
  !(lipaBearersDeactivated && noActiveBearerRemains)

/-- A SIPTO at the local network PDN connection: with a collocated L-GW or with a stand-alone GW,
with the value stored in the bearer context and the one that the lower layer provides with the
request. -/
inductive SiptoConnection where
  | collocatedLGw (pgwAddress : Nat) (providedLGwAddress : Option Nat)
  | standaloneGw (lhnId : Nat) (providedLhnId : Option Nat)
  deriving DecidableEq, Repr

/-- The UE moved away from the gateway: the provided value differs or none is provided. -/
def SiptoConnection.moved : SiptoConnection → Bool
  | .collocatedLGw stored provided | .standaloneGw stored provided => provided != some stored

/-- Action on such a connection once the tracking area updating procedure is complete. -/
inductive SiptoAction where
  | detachReattachRequired
  | deactivateDefaultBearer (esmCause : Nat)
  deriving DecidableEq, Repr

/-- For an accepted request from a UE that moved away from the gateway of such a connection: the
last PDN connection is handled by a detach with "re-attach required" unless the UE and the MME
support EMM-REGISTERED without PDN connection, in which case its default bearer is deactivated
with #39; with another, non-SIPTO connection left the default bearer of each SIPTO connection is
deactivated with #39. -/
@[req "REQ-24301-5.5.3.2.4-069" "REQ-24301-5.5.3.2.4-070" "REQ-24301-5.5.3.2.4-071"]
def siptoAction (accepted : Bool) (c : SiptoConnection)
    (isLastPdn ueSupportsNoPdn mmeSupportsNoPdn otherNonSiptoRemains : Bool) :
    Option SiptoAction :=
  if !accepted || !c.moved then none
  else if isLastPdn then
    if ueSupportsNoPdn && mmeSupportsNoPdn then some (.deactivateDefaultBearer 39)
    else some .detachReattachRequired
  else if otherNonSiptoRemains then some (.deactivateDefaultBearer 39)
  else none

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
def mayReestablishForDownlink (activeFlag cpCiotUsed releaseRequest : Bool) : Reestablish :=
  if activeFlag || releaseRequest then .nothing
  else if cpCiotUsed then .withoutControlPlaneOnly else .allActive

/-- Extended protocol configuration options support, and the ePCO bit. -/
@[req "REQ-24301-5.5.3.2.4-078"]
def epcoBitAccept (mmeSupports ueIndicated : Bool) : Bool := mmeSupports && ueIndicated

/-- RestrictEC bit and header compression configuration status. -/
@[req "REQ-24301-5.5.3.2.4-079"]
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
def mayDeactivateForInterworking (n1CapabilityNowSupported enableTransfer : Bool) : Bool :=
  n1CapabilityNowSupported && enableTransfer

/-- The redirection policy bit. -/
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
def featureBitsB (ueRej netRej mmeSetsRelease uePr netPr ueTc netTc : Bool) : Bool × Bool × Bool :=
  (ueRej && netRej, uePr && (ueRej && netRej || mmeSetsRelease) && netPr, ueTc && netTc)

/-- Ciphering key data is returned when requested and valid data exists. -/
@[req "REQ-24301-5.5.3.2.4-096"]
def cipheringKeyDataIncluded (requested hasValidData : Bool) : Bool := requested && hasValidData

/-- A MUSIM UE that sends no paging restriction IE loses its stored restriction. -/
@[req "REQ-24301-5.5.3.2.4-097"]
def keepsPagingRestriction (musim restrictionIeIncluded : Bool) : Bool :=
  !(musim && !restrictionIeIncluded)

/-- Negotiated IMSI offset: the MME value if it differs, else the UE's value; an alternative IMSI
is computed and stored; a new GUTI is assigned. -/
@[req "REQ-24301-5.5.3.2.4-099" "REQ-24301-5.5.3.2.4-100"]
def negotiatedImsiOffset (requested : Nat) (mmeValue : Option Nat) : Nat :=
  match mmeValue with
  | some v => if v != requested then v else requested
  | none => requested

/-- Access technology utilization control IE, never restricting the current cell's technology. -/
@[req "REQ-24301-5.5.3.2.4-102"]
def atucIeIncluded (ueSupports networkApplies : Bool) : Bool := ueSupports && networkApplies

/-- The access technology of the E-UTRAN cell of the request is not indicated as restricted. -/
@[req "REQ-24301-5.5.3.2.4-103"]
def atucRestrictedTechnologies (wanted : List Nat) (currentAccessTechnology : Nat) : List Nat :=
  wanted.filter (· != currentAccessTechnology)

/-- The stored alternative IMSI is erased when no IMSI offset was requested in a non-periodic
update; a new GUTI is assigned. -/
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

def storesPagingRestriction : PagingRestrictionDecision → Bool
  | .accepted => true
  | .rejected => false

@[req "REQ-24301-5.5.3.2.4-111"]
def discardsPagingRestriction : PagingRestrictionDecision → Bool
  | .accepted => false
  | .rejected => true

/-- Forbidden TAIs from satellite E-UTRAN: some but not all TAIs are forbidden, in the roaming
list, the regional provision list or both. -/
@[req "REQ-24301-5.5.3.2.4-154"]
def forbiddenTaisReported (forbiddenForRoaming forbiddenRegional : List Nat) (total : Nat) :
    Option (List Nat × List Nat) :=
  let n := forbiddenForRoaming.length + forbiddenRegional.length
  if 0 < n && n < total then some (forbiddenForRoaming, forbiddenRegional) else none

/-- The GUTI and the negotiated IMSI offset become valid once TRACKING AREA UPDATE COMPLETE is
received: T3450 stops. -/
def completeReceived (gutiSent offsetSent : Bool) : Bool × Bool := (gutiSent, offsetSent)

/-- Handling of an eKSI for an A/Gb or Iu to S1 change in EMM-IDLE mode. -/
inductive SecurityAction where
  | useCurrentContext
  | mapNewContextAndSmc
  | rejectOrNone
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.4-190" "REQ-24301-5.5.3.2.4-191" "REQ-24301-5.5.3.2.4-192" "REQ-24301-5.5.3.2.4-193"]
def securityActionIdleFromGeranIu (ekSiIncluded canRetrieve validCksn hasAdditionalGuti
    treatsAsNotRetrieved : Bool) : SecurityAction :=
  if ekSiIncluded then
    (if canRetrieve && !(!hasAdditionalGuti && treatsAsNotRetrieved) then .useCurrentContext
     else if validCksn then .mapNewContextAndSmc else .rejectOrNone)
  else .rejectOrNone

/-- Without valid eKSI but with a valid GPRS ciphering key sequence number: a mapped context. -/
@[req "REQ-24301-5.5.3.2.4-194"]
def securityActionNoEksi (validEksi validCksn : Bool) : SecurityAction :=
  if !validEksi && validCksn then .mapNewContextAndSmc else .rejectOrNone

/-- N1 to S1 in EMM-IDLE with a 5G NAS context: the actions of clause 4.4.2.3. -/
@[req "REQ-24301-5.5.3.2.4-195"]
def followsClause4423 (n1ToS1Idle ekSi5gNas : Bool) : Bool := n1ToS1Idle && ekSi5gNas

/-- Non-current native context: removed without a valid KSIASME, else the MME may run a security
mode control. -/
@[req "REQ-24301-5.5.3.2.4-199" "REQ-24301-5.5.3.2.4-201"]
def nonCurrentNativeHandling (validKsi : Bool) : Bool × Bool := (!validKsi, validKsi)

/-- Protection of the accept with the K'ASME based context, taking the mapped context into use. -/
@[req "REQ-24301-5.5.3.2.4-200" "REQ-24301-5.5.3.2.4-206"]
def protectsAcceptWithMapped (validKsi : Bool) : Bool := !validKsi

/-- The MME may send a UE radio capability ID or a deletion indication to a RACS UE in WB-S1;
the common procedure state follows. -/
@[req "REQ-24301-5.5.3.2.4-208"]
def mayIncludeRadioCapabilityId (wbS1 racs : Bool) : Bool := wbS1 && racs

/-- The maximum time offset for discontinuous coverage may be provided. -/
def maximumTimeOffsetAllowed (ueEdc : Bool) : Bool := ueEdc

/-- Timers from the S&F wait time (T3412, eDRX, T3324). -/
def sfDerivedTimers (sfWait : Option Nat) : Option Nat := sfWait

/-- No EPS update result for a disaster roaming update that is acceptable. -/
@[req "REQ-24301-5.5.3.2.4-232"]
def includesEpsUpdateResult (disasterUpdate disasterAttachable : Bool) : Bool :=
  !(disasterUpdate && disasterAttachable)

/-- A GUTI of the request, with the PLMN that assigned it. -/
structure DisasterGuti where
  plmn : Nat
  mappedFrom5g : Bool
  sameCountry : Bool
  deriving DecidableEq, Repr

/-- The PLMN with disaster condition: the UE indicated one, or one in the Additional GUTI or EPS
mobile identity mapped from the 5G-GUTI, or one determined by agreement. -/
@[req "REQ-24301-5.5.3.2.4-234" "REQ-24301-5.5.3.2.4-235" "REQ-24301-5.5.3.2.4-236" "REQ-24301-5.5.3.2.4-237"]
def plmnWithDisasterCondition (ueIndicated : Option Nat)
    (additionalGuti identityGuti : Option DisasterGuti) (agreement : Option Nat) : Option Nat :=
  match ueIndicated with
  | some p => some p
  | none =>
    match additionalGuti.or identityGuti with
    | some g => if g.mappedFrom5g && g.sameCountry then some g.plmn else agreement
    | none => agreement

/-- The MME erases the alternative IMSI on TRACKING AREA UPDATE COMPLETE when the UE had an
offset the accept does not contain. -/
def mmeErasesAlternativeImsiOnComplete (ueHasOffset acceptHasOffset : Bool) : Bool :=
  ueHasOffset && !acceptHasOffset

end FiveGLean.TS24301.Tau
