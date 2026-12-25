/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachRequest

/-!
# TS 24.301 clause 5.5.1.2.4: attach accepted by the network (ATTACH ACCEPT)

Computable model of the MME and UE behaviour around ATTACH ACCEPT: skipped checks for emergency
and RLOS attach, the PDN connectivity and dummy ESM message rules, the negotiation of capability
bits of the EPS network feature support IE, DRX, eDRX, PSM, WUS and IMSI offset parameters, the TAI
list, GUTI and TMSI-like identity handling, timers (T3410, T3412, T3324, T3447, T3448, T3450,
T3451), equivalent PLMNs, forbidden tracking areas, the redirection policy, CSG lists, access
technology utilization control, counters, radio capability IDs, unavailability and satellite
parameters and disaster roaming. Every `@[req]` declaration cites at most four requirements, all
of which it encodes.
-/

namespace FiveGLean.TS24301.AttachAccept

open FiveGLean.Spec
open FiveGLean.TS24301.Attach

/-- The MME skips the mobility, access, regional, subscription and CSG checks for an emergency
attach (unless local regulations restrict) and for RLOS access (no access, regional or
subscription checks). -/
@[req "REQ-24301-5.5.1.2.4-001" "REQ-24301-5.5.1.2.4-003"]
def mmeChecksRestrictions (emergency rlos restrictedByRegulation : Bool) : Bool :=
  !((emergency && !restrictedByRegulation) || rlos)

/-- Subscribed APN based congestion control is not applied to an emergency attach. -/
@[req "REQ-24301-5.5.1.2.4-002"]
def appliesApnCongestionControl (emergencyAttach congested : Bool) : Bool :=
  congested && !emergencyAttach

/-- State after an accepted attach: ATTACH ACCEPT sent and T3450 started. -/
structure MmeAcceptStart where
  sendsAccept : Bool
  t3450Running : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.4-004"]
def mmeAcceptStart (accepted : Bool) : MmeAcceptStart :=
  { sendsAccept := accepted, t3450Running := accepted }

/-- An accepted attach with a PDN CONNECTIVITY REQUEST carries the default bearer activation. -/
def includesDefaultBearerRequest (pdnRequested : Bool) : Bool := pdnRequested

/-- ESM message that goes with the ATTACH ACCEPT of an attach that requested PDN
connectivity. -/
inductive AcceptEsmMessage where
  | esmDummyMessage
  | activateDefaultBearerContextRequest
  deriving DecidableEq, Repr

/-- What the MME sends, and whether it discards the ESM message container of the request. -/
structure PdnRequestAnswer where
  esm : AcceptEsmMessage
  discardsRequestContainer : Bool
  deriving DecidableEq, Repr

/-- The answer of the MME to an accepted attach that carried a PDN CONNECTIVITY REQUEST: an ESM
DUMMY MESSAGE, discarding the request, when the UE indicated support of EMM-REGISTERED without PDN
connection, the MME supports it and the subscription restricts the PDN connection, and neither the
attach type nor the request type is an emergency or RLOS one; otherwise the default bearer. -/
@[req "REQ-24301-5.5.1.2.4-006" "REQ-24301-5.5.1.2.4-007" "REQ-24301-5.5.1.2.4-008" "REQ-24301-5.5.1.2.4-009"]
def answerToPdnRequest (ueIndicatedNoPdn mmeSupportsNoPdn pdnRestrictedBySubscription
    emergencyOrRlosAttachType emergencyHandoverOrRlosRequestType : Bool) : PdnRequestAnswer :=
  if ueIndicatedNoPdn && mmeSupportsNoPdn && pdnRestrictedBySubscription
      && !emergencyOrRlosAttachType && !emergencyHandoverOrRlosRequestType then
    { esm := .esmDummyMessage, discardsRequestContainer := true }
  else { esm := .activateDefaultBearerContextRequest, discardsRequestContainer := false }

/-- Dedicated bearers may be activated by the network in WB-S1 mode and never in NB-S1 mode. -/
@[req "REQ-24301-5.5.1.2.4-010" "REQ-24301-5.5.1.2.4-011"]
def mayActivateDedicatedBearers (wbS1 nbS1 : Bool) : Bool := wbS1 && !nbS1

/-- With EMM-REGISTERED without PDN connection on both sides and an ESM DUMMY MESSAGE in the
request, the accept carries an ESM DUMMY MESSAGE. -/
@[req "REQ-24301-5.5.1.2.4-012"]
def dummyMessageReturned (ue mme dummyReceived : Bool) : Bool := ue && mme && dummyReceived

/-- In NB-S1 mode the EMC BS bit is zero. -/
@[req "REQ-24301-5.5.1.2.4-014"]
def emcBsBit (nbS1 emergencySupported : Bool) : Bool := !nbS1 && emergencySupported

/-- The MME stores all received octets of the UE and MS network capability IEs, up to the
maximum length. -/
@[req "REQ-24301-5.5.1.2.4-015"]
def storedCapabilityOctets (received : List UInt8) (maxLength : Nat) : List UInt8 :=
  received.take maxLength

/-- The UE specific DRX parameter the MME stores, and the one it uses for the downlink transfer
of signalling and user data in the mode concerned. -/
structure DrxStored where
  stored : Option Nat
  usedForDownlink : Option Nat
  deriving DecidableEq, Repr

/-- A received UE specific DRX parameter replaces the stored one, and in WB-S1 mode the MME uses
it for the downlink transfer. -/
@[req "REQ-24301-5.5.1.2.4-016"]
def mmeStoredDrx (stored received : Option Nat) (inWbS1 : Bool) : DrxStored :=
  let kept := received.orElse (fun _ => stored)
  { stored := kept, usedForDownlink := if inWbS1 then kept else none }

/-- The Negotiated DRX parameter in NB-S1 mode IE sent to the UE, and the parameter the MME
stores afterwards. -/
structure NbDrxOutcome where
  provided : Option Nat
  stored : Option Nat
  usedForDownlinkInNbS1 : Option Nat
  deriving DecidableEq, Repr

/-- NB-S1 DRX: the negotiated DRX parameter is returned, replaces the stored one and is used for
the downlink transfer. -/
@[req "REQ-24301-5.5.1.2.4-017" "REQ-24301-5.5.1.2.4-018"]
def mmeNegotiatedNbDrx (stored requested : Option Nat) (negotiated : Nat) (nbS1 : Bool) :
    NbDrxOutcome :=
  if nbS1 && requested.isSome then ⟨some negotiated, some negotiated, some negotiated⟩
  else ⟨none, stored, if nbS1 then stored else none⟩

/-- What the ATTACH ACCEPT message says when "SMS only" is accepted. -/
structure SmsOnlyAccept where
  smsOnlyIndicated : Bool
  attachResultEpsOnly : Bool
  deriving DecidableEq, Repr

/-- NB-S1 only UE requesting "SMS only" that the MME accepts: "SMS only" and "EPS only". -/
@[req "REQ-24301-5.5.1.2.4-019"]
def smsOnlyAccepted (nbS1Only requestedSmsOnly acceptsSmsOnly : Bool) : Option SmsOnlyAccept :=
  if nbS1Only && requestedSmsOnly && acceptsSmsOnly then
    some { smsOnlyIndicated := true, attachResultEpsOnly := true }
  else none

/-- eDRX parameters are included only if requested and accepted. -/
@[req "REQ-24301-5.5.1.2.4-020"]
def includesExtendedDrx (requested supportedAndAccepted : Bool) : Bool :=
  requested && supportedAndAccepted

/-- The UE paging probability information the MME stores, and the value it sends in the
Negotiated WUS assistance information IE. -/
structure WusAtAttach where
  stored : Nat
  negotiatedIe : Option Nat
  deriving DecidableEq, Repr

/-- The MME may take the requested paging probability into account in determining the negotiated
one. -/
@[req "REQ-24301-5.5.1.2.4-022" "REQ-24301-5.5.3.2.4-017"]
def negotiatedPagingProbability (usesRequested : Bool) (requested : Option Nat)
    (localChoice : Nat) : Nat :=
  if usesRequested then requested.getD localChoice else localChoice

/-- When the UE supports WUS assistance and the MME supports and accepts it, the determined value
is stored and, outside an emergency attach, sent to the UE. -/
@[req "REQ-24301-5.5.1.2.4-021"]
def wusAssistanceAtAttach (ueSupports mmeAccepts emergencyAttach : Bool) (determined : Nat) :
    Option WusAtAttach :=
  if ueSupports && mmeAccepts then
    some { stored := determined,
           negotiatedIe := if emergencyAttach then none else some determined }
  else none

/-- Radio mode of a tracking area. -/
inductive AreaMode where
  | nbS1
  | wbS1
  deriving DecidableEq, Repr

/-- The MME does not assign a TAI list that contains both NB-S1 and WB-S1 tracking areas. -/
@[req "REQ-24301-5.5.1.2.4-024"]
def taiListAssignable (areas : List AreaMode) : Bool :=
  !areas.isEmpty && !(areas.contains .nbS1 && areas.contains .wbS1)

/-- The UE replaces its TAI list with the received one. -/
def ueTaiListAfterAccept (_old received : List Nat) : List Nat := received

/-- The T3412 extended value IE may be included only when the UE indicated support of the
extended periodic timer. -/
@[req "REQ-24301-5.5.1.2.4-026"]
def mayIncludeT3412Extended (ueSupportsExtended mmeChooses : Bool) : Bool :=
  ueSupportsExtended && mmeChooses

/-- The T3324 value IE is included only when the UE sent it and the MME supports and accepts
PSM. -/
@[req "REQ-24301-5.5.1.2.4-027"]
def includesT3324 (t3324Requested psmSupportedAndAccepted : Bool) : Bool :=
  t3324Requested && psmSupportedAndAccepted

/-- The MME selects T3412. The selection is given the value the UE requested when PSM is
accepted and the UE sent one, and may weigh it against local configuration and subscription data. -/
@[req "REQ-24301-5.5.1.2.4-028" "REQ-24301-5.5.3.2.4-059"]
def t3412Provided (psmAccepted : Bool) (requested : Option Nat) (select : Option Nat → Nat) : Nat :=
  select (if psmAccepted then requested else none)

/-- Bits of the EPS network feature support IE decided by this clause. -/
structure EpsNetFeatures where
  emmRegWithoutPdn : Bool := false
  cpCiot : Bool := false
  cpCiotOverheadReduction : Bool := false
  enhancedDiscontinuousCoverage : Bool := false
  epco : Bool := false
  restrictEc : Bool := false
  restrictDcnr : Bool := false
  iwkN26WithoutN26 : Option Bool := none
  nasConnectionRelease : Bool := false
  pagingIndicationVoice : Bool := false
  rejectPagingRequest : Bool := false
  pagingRestriction : Bool := false
  pagingTimingCollision : Bool := false
  fifteenBearers : Bool := false
  deriving DecidableEq, Repr

/-- EMM-REGISTERED without PDN connection is indicated when both sides support it. -/
@[req "REQ-24301-5.5.1.2.4-029"]
def setEmmRegWithoutPdn (f : EpsNetFeatures) (ue mme : Bool) : EpsNetFeatures :=
  { f with emmRegWithoutPdn := ue && mme }

/-- Control plane CIoT EPS optimization and its overhead reduction. -/
@[req "REQ-24301-5.5.1.2.4-031" "REQ-24301-5.5.1.2.4-032" "REQ-24301-5.5.3.2.4-012" "REQ-24301-5.5.3.2.4-013"]
def setCpCiot (f : EpsNetFeatures) (ueRequestsCp ueSupportsCp mmeAccepts ueOverhead
    mmeOverhead : Bool) : EpsNetFeatures :=
  let accepted := ueRequestsCp && ueSupportsCp && mmeAccepts
  { f with cpCiot := accepted,
           cpCiotOverheadReduction := accepted && ueOverhead && mmeOverhead }

/-- Enhanced discontinuous coverage. -/
@[req "REQ-24301-5.5.1.2.4-033"]
def setEdc (f : EpsNetFeatures) (ue mme : Bool) : EpsNetFeatures :=
  { f with enhancedDiscontinuousCoverage := ue && mme }

/-- The features that oblige the MME to support the Extended protocol configuration options
IE. -/
@[req "REQ-24301-5.5.1.2.4-034" "REQ-24301-5.5.3.2.4-077"]
def mmeShallSupportEpco (nbS1 nonIpOrEthernet interworkingWith5gs uasServices
    enforcesDnsOverTls : Bool) : Bool :=
  nbS1 || nonIpOrEthernet || interworkingWith5gs || uasServices || enforcesDnsOverTls

/-- The ePCO bit is set when both sides support the IE. -/
@[req "REQ-24301-5.5.1.2.4-035"]
def setEpco (f : EpsNetFeatures) (ue mme : Bool) : EpsNetFeatures := { f with epco := ue && mme }

/-- Restriction of enhanced coverage and of dual connectivity with NR. -/
@[req "REQ-24301-5.5.1.2.4-036" "REQ-24301-5.5.1.2.4-038"]
def setRestrictions (f : EpsNetFeatures) (ueEc decideEc ueDcnr decideDcnr : Bool) :
    EpsNetFeatures :=
  { f with restrictEc := ueEc && decideEc, restrictDcnr := ueDcnr && decideDcnr }

/-- T3448 is included when the UE supports the control plane data back-off timer and the MME
applies congestion control to user data over the control plane. -/
@[req "REQ-24301-5.5.1.2.4-037"]
def includesT3448 (ueSupports congestionControl : Bool) : Bool := ueSupports && congestionControl

/-- The IWK N26 bit, which the MME may set only when the UE supports N1 mode and the MME supports interworking. -/
@[req "REQ-24301-5.5.1.2.4-039" "REQ-24301-5.5.1.2.4-040" "REQ-24301-5.5.1.2.4-041"]
def setIwkN26 (f : EpsNetFeatures) (ueN1 mmeInterworking mmeSetsBit mmeN26 : Bool) :
    EpsNetFeatures :=
  if ueN1 && mmeInterworking && mmeSetsBit then { f with iwkN26WithoutN26 := some (!mmeN26) }
  else f

/-- Ciphering key data is returned when requested and valid keys exist. -/
@[req "REQ-24301-5.5.1.2.4-042"]
def includesCipheringKeys (requested valid : Bool) : Bool := requested && valid

/-- NAS signalling connection release, paging indication for voice services, reject paging
request, paging restriction and paging timing collision control bits. -/
@[req "REQ-24301-5.5.1.2.4-043" "REQ-24301-5.5.1.2.4-044" "REQ-24301-5.5.1.2.4-045" "REQ-24301-5.5.1.2.4-046"]
def setPagingBitsA (f : EpsNetFeatures) (ueRel accRel uePiv accPiv ueRej accRej uePr accPr : Bool) :
    EpsNetFeatures :=
  { f with nasConnectionRelease := ueRel && accRel, pagingIndicationVoice := uePiv && accPiv,
           rejectPagingRequest := ueRej && accRej,
           pagingRestriction := uePr && accPr && (ueRej && accRej || ueRel && accRel) }

@[req "REQ-24301-5.5.1.2.4-047"]
def setPagingTimingCollision (f : EpsNetFeatures) (ue acc : Bool) : EpsNetFeatures :=
  { f with pagingTimingCollision := ue && acc }

/-- IMSI offset: the MME returns a different value if it has one, else the UE's value. -/
@[req "REQ-24301-5.5.1.2.4-048" "REQ-24301-5.5.1.2.4-049" "REQ-24301-5.5.1.2.4-050"]
def negotiatedImsiOffset (requested : Option Nat) (mmeValue : Option Nat) (mmeSupportsCollision : Bool) :
    Option Nat :=
  match requested with
  | none => none
  | some r => if mmeSupportsCollision then (match mmeValue with | some v => some v | none => some r)
              else none

/-- The alternative IMSI value in the UE context: erased without a Requested IMSI offset IE, else
calculated from the negotiated offset. -/
@[req "REQ-24301-5.5.1.2.4-051" "REQ-24301-5.5.1.2.4-052" "REQ-24301-5.5.3.2.4-101"]
def alternativeImsiAfter (requested negotiated stored : Option Nat) (alternative : Nat → Nat) :
    Option Nat :=
  if requested.isNone then none
  else match negotiated with
    | some v => some (alternative v)
    | none => stored

/-- The two values of the policy on unsecured redirection to GERAN or UTRAN. -/
inductive RedirPolicy where
  | notAllowed
  | allowed
  deriving DecidableEq, Repr

/-- The redir-policy bit the MME sends, according to what the current PLMN allows. -/
@[req "REQ-24301-5.5.1.2.4-053" "REQ-24301-5.5.1.2.4-054"]
def redirPolicy (unsecuredRedirectionAllowed : Bool) : RedirPolicy :=
  if unsecuredRedirectionAllowed then .allowed else .notAllowed

/-- The T3447 value IE, set to the service gap time value, may be included when the UE supports
service gap control and a value is available. -/
@[req "REQ-24301-5.5.1.2.4-055" "REQ-24301-5.5.1.2.4-056" "REQ-24301-5.5.1.2.4-057"]
def mayIncludeT3447 (ueSupports mmeIncludes : Bool) (serviceGapTime : Option Nat) : Option Nat :=
  if ueSupports && mmeIncludes then serviceGapTime else none

/-- 15 EPS bearer contexts signalling. -/
@[req "REQ-24301-5.5.1.2.4-058"]
def setFifteenBearers (f : EpsNetFeatures) (ue network : Bool) : EpsNetFeatures :=
  { f with fifteenBearers := ue && network }

/-- The Access technology utilization control IE is included when the UE supports it and the
network decides to apply it. -/
@[req "REQ-24301-5.5.1.2.4-059"]
def atucIncluded (ueSupports networkApplies : Bool) : Bool := ueSupports && networkApplies

/-- The restricted access technologies indicated never include the one of the cell on which the
ATTACH REQUEST message was received. -/
@[req "REQ-24301-5.5.1.2.4-060"]
def atucRestrictedRats (restrictedRats : List Nat) (servingRat : Nat) : List Nat :=
  restrictedRats.filter (· != servingRat)

/-- The list of PLMNs with associated access technology restrictions: the received information is
stored with the current PLMN, or the entry of that PLMN is deleted when the UE supports the
feature and none was received. -/
@[req "REQ-24301-5.5.1.2.4-061" "REQ-24301-5.5.1.2.4-062"]
def ueAtucStore (list : List (Nat × Nat)) (plmn : Nat) (received : Option Nat)
    (ueSupports : Bool) : List (Nat × Nat) :=
  match received with
  | some r => (plmn, r) :: list.filter (·.1 != plmn)
  | none => if ueSupports then list.filter (·.1 != plmn) else list

/-- GUTI reallocation: a new GUTI is allocated for an IMSI or IMEI, an invalid or foreign GUTI. -/
@[req "REQ-24301-5.5.1.2.4-065"]
def mmeAllocatesNewGuti (imsiOrImei invalid foreign : Bool) : Bool := imsiOrImei || invalid || foreign

/-- The UE uses a received GUTI, otherwise keeps the old one; TIN becomes GUTI with A/Gb or Iu. -/
@[req "REQ-24301-5.5.1.2.4-068" "REQ-24301-5.5.1.2.4-069" "REQ-24301-5.5.1.2.4-070"]
def ueGutiAfterAccept (old received : Option Nat) : Option Nat := received.orElse (fun _ => old)

@[req "REQ-24301-5.5.1.2.4-071"]
def tinAfterAttachAccept (supportsAgbOrIu : Bool) (old : Tin) : Tin :=
  if supportsAgbOrIu then .guti else old

/-- Periodic timer T3412: extended value if present, else the T3412 value. -/
@[req "REQ-24301-5.5.1.2.4-072" "REQ-24301-5.5.1.2.4-073"]
def ueT3412 (extended normal : Option Nat) : Option Nat := extended.orElse (fun _ => normal)

/-- A T3324 value is used as specified in TS 24.008. -/
@[req "REQ-24301-5.5.1.2.4-074"]
def ueT3324 (stored received : Option Nat) : Option Nat := received.orElse (fun _ => stored)

/-- A received DCN-ID is stored with the PLMN code of the registered PLMN. -/
@[req "REQ-24301-5.5.1.2.4-075" "REQ-24301-5.5.3.2.4-063"]
def dcnIdList (stored : List (Nat × Nat)) (received : Option Nat) (plmn : Nat) : List (Nat × Nat) :=
  match received with
  | some d => if stored.contains (d, plmn) then stored else stored ++ [(d, plmn)]
  | none => stored

/-- Equivalent PLMNs: stored as provided, minus forbidden ones (unless emergency, RLOS or disaster
roaming), plus the registered PLMN; replaced on each accept and deleted when absent. -/
@[req "REQ-24301-5.5.1.2.4-079" "REQ-24301-5.5.1.2.4-081"]
def ueEplmnList (received : Option (List Nat)) (forbidden : List Nat) (registered : Nat)
    (special : Bool) : List Nat :=
  match received with
  | none => []
  | some l =>
      let kept := if special then l else l.filter (fun p => !forbidden.contains p)
      if kept.contains registered then kept else kept ++ [registered]

/-- The MME may include a list of equivalent PLMNs in the ATTACH ACCEPT message. -/
@[req "REQ-24301-5.5.1.2.4-078"]
def mmeMayIncludeEplmnList (mmeIncludes : Bool) (equivalentPlmns : List Nat) : Option (List Nat) :=
  if mmeIncludes then some equivalentPlmns else none

/-- Unless the attach is for emergency bearer services, for access to RLOS or for disaster roaming
services, the UE removes from the received list the PLMN codes that are in a forbidden list. -/
@[req "REQ-24301-5.5.1.2.4-080"]
def ueEplmnWithoutForbidden (received forbidden : List Nat)
    (emergencyAttach rlosAttach disasterRoamingAttach : Bool) : List Nat :=
  if !emergencyAttach && !rlosAttach && !disasterRoamingAttach then
    received.filter (fun p => !forbidden.contains p)
  else received

@[req "REQ-24301-5.5.1.2.4-082" "REQ-24301-5.5.1.2.4-083"]
def ueEplmnReplaced (_stored : List Nat) (received : Option (List Nat)) : List Nat :=
  received.getD []

/-- Forbidden TAIs the MME reports from the satellite TAI list, split by kind (only when some but
not all are forbidden). -/
structure ForbiddenTais where
  roaming : List Nat
  regional : List Nat
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.4-084" "REQ-24301-5.5.1.2.4-085" "REQ-24301-5.5.1.2.4-086" "REQ-24301-5.5.1.2.4-087"]
def mmeForbiddenTaiReport (fromSatellite : Bool) (tais : List Nat)
    (forRoaming forRegional : Nat → Bool) : Option ForbiddenTais :=
  let bad := tais.filter (fun t => forRoaming t || forRegional t)
  if !fromSatellite || bad.isEmpty || bad.length == tais.length then none
  else some { roaming := tais.filter forRoaming, regional := tais.filter forRegional }

/-- An unavailability period: its duration and, optionally, its start. -/
structure Unavailability where
  duration : Nat
  start : Option Nat
  deriving DecidableEq, Repr

/-- What the MME stores, and what it puts in the Unavailability configuration IE. -/
structure UnavailabilityPlan where
  stored : Option Unavailability
  ie : Option Unavailability
  deriving DecidableEq, Repr

/-- When the UE and the MME support enhanced discontinuous coverage, a determined unavailability
period is stored and, over satellite E-UTRAN access, provided to the UE. -/
@[req "REQ-24301-5.5.1.2.4-088"]
def unavailabilityAtAttach (ueEdc mmeEdc satelliteAccess : Bool)
    (determined : Option Unavailability) : UnavailabilityPlan :=
  if ueEdc && mmeEdc then ⟨determined, if satelliteAccess then determined else none⟩
  else ⟨none, none⟩

/-- The S&F monitoring list, or the indication to delete a previously received one. -/
@[req "REQ-24301-5.6.1.4.2-038"
  "REQ-24301-5.6.1.4.3-017"]
inductive SfMonitoring where
  | list (entries : List Nat)
  | deletePrevious
  deriving DecidableEq, Repr

/-- The content of the S&F satellite operation parameters IE: any combination of a wait time, an
estimated uplink delivery time and the monitoring list item. -/
@[req "REQ-24301-5.6.1.4.2-039"]
structure SfParams where
  waitTime : Option Nat := none
  uplinkDeliveryTime : Option Nat := none
  monitoring : Option SfMonitoring := none
  deriving DecidableEq, Repr

/-- The MME may include the parameters when the UE supports S&F operation and the MME is in S&F
mode. -/
@[req "REQ-24301-5.5.1.2.4-089"]
def mayIncludeSfParams (ueSupports mmeInSfMode mmeIncludes : Bool) (p : SfParams) :
    Option SfParams :=
  if ueSupports && mmeInSfMode && mmeIncludes then some p else none

/-- The parameters the MME may provide to a UE supporting S&F operation when it is in S&F mode: any
combination of a wait time, an estimated uplink delivery time and the monitoring list item. -/
@[req "REQ-24301-5.5.1.2.4-090" "REQ-24301-5.5.1.2.4-091" "REQ-24301-5.5.1.2.4-094"]
def sfParamsProvided (ueSupports mmeInSfMode mmeIncludes : Bool)
    (waitTime uplinkDeliveryTime : Option Nat) (monitoring : Option SfMonitoring) :
    Option SfParams :=
  if ueSupports && mmeInSfMode && mmeIncludes then
    some { waitTime := waitTime, uplinkDeliveryTime := uplinkDeliveryTime, monitoring := monitoring }
  else none

/-- The S&F monitoring list item of the parameters: a new list, else possibly the indication to
delete the previously received one. -/
@[req "REQ-24301-5.5.1.2.4-092" "REQ-24301-5.5.1.2.4-093"]
def sfMonitoringProvided (ueSupports mmeInSfMode : Bool) (newList : Option (List Nat))
    (deletePrevious : Bool) : Option SfMonitoring :=
  if ueSupports && mmeInSfMode then
    match newList with
    | some entries => some (.list entries)
    | none => if deletePrevious then some .deletePrevious else none
  else none

/-- The registered PLMN is removed from the forbidden PLMN lists (not for emergency or RLOS). -/
@[req "REQ-24301-5.5.1.2.4-098"]
def forbiddenPlmnsAfterAccept (forbidden : List Nat) (registered : Nat) (emergencyOrRlos : Bool) :
    List Nat :=
  if emergencyOrRlos then forbidden else forbidden.filter (· != registered)

/-- Interworking with 5GS mode of operation. -/
inductive InterworkingMode where
  | single
  | dual
  deriving DecidableEq, Repr

/-- The registration modes a UE supporting N1 mode is allowed to operate in. -/
@[req "REQ-24301-5.5.1.2.4-103" "REQ-24301-5.5.1.2.4-104" "REQ-24301-5.5.1.2.4-105"]
def ueInterworkingMode (n1 : Bool) (iwkWithoutN26 : Option Bool) (supportsDual : Bool) :
    List InterworkingMode :=
  if !n1 then []
  else match iwkWithoutN26 with
       | some true => if supportsDual then [.dual, .single] else [.single]
       | _ => [.single]

/-- The stored interworking without N26 indicator, as seen in a PLMN: valid in the registered
PLMN and its equivalent PLMNs, unknown elsewhere. -/
@[req "REQ-24301-5.5.1.2.4-106"]
def storedN26Indicator (received : Bool) (registered : Nat) (eplmn : List Nat) (plmn : Nat) :
    Option Bool :=
  if plmn == registered || eplmn.contains plmn then some received else none

/-- The network policy the UE sets for the current PLMN and what it indicates to the lower
layers. -/
structure RedirUpdate where
  networkPolicy : RedirPolicy
  indicatedToLowerLayers : RedirPolicy
  deriving DecidableEq, Repr

/-- The policy follows the redir-policy bit; without a Network policy IE redirection is not
allowed. -/
@[req "REQ-24301-5.5.1.2.4-107" "REQ-24301-5.5.1.2.4-108"]
def ueRedirection (redirPolicyBit : Option RedirPolicy) : RedirUpdate :=
  let p := redirPolicyBit.getD .notAllowed
  ⟨p, p⟩

/-- The policy is reset to "not allowed" on a PLMN change, switch on or USIM removal. -/
def redirectionResetEvent (plmnChanged switchedOn uiccRemoved : Bool) : Bool :=
  plmnChanged || switchedOn || uiccRemoved

/-- On any of these events the UE sets the policy to "not allowed" and indicates it to the lower
layers. The events are an EPS attach or tracking area updating initiated in a PLMN other than the
one of the last successful one, switching on, and removal of the UICC containing the USIM. -/
@[req "REQ-24301-5.5.1.2.4-109" "REQ-24301-5.5.1.2.4-110" "REQ-24301-5.5.1.2.4-111" "REQ-24301-5.5.1.2.4-112"]
def ueRedirectionOnEvent (procedureInPlmnOtherThanLastSuccessful switchedOn uiccRemoved : Bool) :
    Option RedirUpdate :=
  if redirectionResetEvent procedureInPlmnOtherThanLastSuccessful switchedOn uiccRemoved then some ⟨.notAllowed, .notAllowed⟩
  else none

/-- An entry of the Allowed CSG list. `namesInLists` below stands for the HNB names present in
the Operator CSG list or the Allowed CSG list. -/
structure CsgEntry where
  csg : Nat
  plmn : Nat
  hnbName : Option Nat
  deriving DecidableEq, Repr

/-- After a manual CSG selection the CSG is added to the Allowed CSG list when missing. -/
@[req "REQ-24301-5.5.1.2.4-113" "REQ-24301-5.5.1.2.4-114"]
def allowedCsgAfterAccept (allowed : List CsgEntry) (csg plmn : Nat) (manual inCsgCell : Bool)
    (hnbName : Option Nat) (namesInLists : List Nat) (ueAddsName : Bool) : List CsgEntry :=
  if manual && inCsgCell && !allowed.any (fun e => e.csg == csg && e.plmn == plmn) then
    allowed ++
      [{ csg, plmn,
         hnbName := if ueAddsName then hnbName.filter (fun n => !namesInLists.contains n)
                    else none }]
  else allowed

/-- The UE forwards the default bearer request to ESM and answers with ATTACH COMPLETE. -/
structure UeAfterAttachAccept where
  attachCounter : Nat
  registered : Bool
  updated : Bool
  completeSent : Bool
  forwardedToEsm : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.4-117"]
def ueOnAttachAccept (requestedPdn defaultBearerActivated : Bool) : UeAfterAttachAccept :=
  { attachCounter := 0, registered := true, updated := true,
    completeSent := requestedPdn && defaultBearerActivated, forwardedToEsm := requestedPdn }

/-- A UE that requested PDN connectivity forwards to the ESM sublayer the default bearer request
combined with the ATTACH ACCEPT. -/
@[req "REQ-24301-5.5.1.2.4-115"]
def ueForwardsToEsm (acceptCombinedWithDefaultBearerRequest requestedPdn : Bool) : Bool :=
  acceptCombinedWithDefaultBearerRequest && requestedPdn

/-- ESM message carried by the ATTACH COMPLETE. -/
inductive CompleteEsmMessage where
  | activateDefaultBearerContextAccept
  | esmDummyMessage
  deriving DecidableEq, Repr

/-- The ESM message the UE sends with ATTACH COMPLETE: an ESM DUMMY MESSAGE when both ends support
EMM-REGISTERED without PDN connection and the accept carried one, the default bearer context accept
once the ESM sublayer indicates the activation; `none` while there is nothing to send. -/
@[req "REQ-24301-5.5.1.2.4-116" "REQ-24301-5.5.1.2.4-118"]
def ueAttachCompleteEsm (ueSupportsNoPdn mmeSupportsNoPdn acceptCarriesEsmDummy
    defaultBearerActivationIndicated : Bool) : Option CompleteEsmMessage :=
  if ueSupportsNoPdn && mmeSupportsNoPdn && acceptCarriesEsmDummy then some .esmDummyMessage
  else if defaultBearerActivationIndicated then some .activateDefaultBearerContextAccept
  else none

/-- Which counters the UE resets on ATTACH ACCEPT. -/
structure CounterResets where
  plmnSpecific : Bool
  simUsimInvalidForGprs : Bool
  disasterPlmnSpecific : Bool
  deriving DecidableEq, Repr

/-- PLMN specific counters are reset (unless the attach is for disaster roaming), a maintained
GPRS invalid counter is reset, and disaster roaming resets the counter of the determined PLMN. -/
@[req "REQ-24301-5.5.1.2.4-119" "REQ-24301-5.5.1.2.4-120" "REQ-24301-5.5.1.2.4-121"]
def countersReset (maintainsPlmnCounters maintainsSimCounter disasterRoaming : Bool) :
    CounterResets :=
  ⟨maintainsPlmnCounters && !disasterRoaming, maintainsSimCounter, disasterRoaming⟩

/-- The MME state after ATTACH COMPLETE. -/
structure MmeAfterComplete where
  t3450Running : Bool
  registered : Bool
  gutiValid : Bool
  deriving DecidableEq, Repr

/-- On ATTACH COMPLETE the MME stops T3450, enters EMM-REGISTERED and the GUTI becomes valid. -/
@[req "REQ-24301-5.5.1.2.4-124"]
def mmeOnAttachComplete (_t3450Running : Bool) : MmeAfterComplete :=
  { t3450Running := false, registered := true, gutiValid := true }

/-- T3448: stopped and restarted with the received value; a zero or deactivated value under CP
CIoT is treated as absent. -/
@[req "REQ-24301-5.5.1.2.4-125" "REQ-24301-5.5.1.2.4-126" "REQ-24301-5.5.1.2.4-127" "REQ-24301-5.5.1.2.4-128"]
def ueT3448After (running received : Option Nat) (deactivated cpCiot : Bool) : Option Nat :=
  match received with
  | some v => if cpCiot && (v == 0 || deactivated) then running else some v
  | none => running

/-- The stored T3447 value and the value the running T3447 timer was started with. -/
structure T3447State where
  stored : Option Nat
  running : Option Nat
  deriving DecidableEq, Repr

/-- T3447: the new value replaces the stored one; without it the stored value is erased and the
timer stopped. -/
@[req "REQ-24301-5.5.1.2.4-129" "REQ-24301-5.5.1.2.4-130" "REQ-24301-5.5.3.2.4-186" "REQ-24301-5.5.3.2.4-187"]
def ueT3447After (sgcIndicated : Bool) (s : T3447State) (received : Option Nat) : T3447State :=
  if !sgcIndicated then s
  else match received with
    | some v => { s with stored := some v }
    | none => ⟨none, none⟩

/-- RACS: the radio capability ID IE or the deletion indication may be included. -/
@[req "REQ-24301-5.5.1.2.4-131"]
def mayIncludeRadioCapabilityId (wbS1 racsSupported : Bool) : Bool := wbS1 && racsSupported

/-- A UE radio capability ID stored for a PLMN, network assigned or not. -/
structure RadioCapId where
  plmn : Nat
  networkAssigned : Bool
  value : Nat
  deriving DecidableEq, Repr

/-- A tracking area updating procedure the UE has to initiate after an attach: once the attach is
completed, over the existing NAS signalling connection. -/
inductive FollowUpTau where
  | afterAttachOnExistingConnection
  deriving DecidableEq, Repr

/-- The stored IDs after a deletion indication, and the tracking area updating procedure that
follows the attach, if any. -/
structure RadioCapDeletion where
  ids : List RadioCapId
  tau : Option FollowUpTau
  deriving DecidableEq, Repr

/-- In WB-S1 mode with the RACS bit set, a deletion indication deletes the network assigned IDs of
the registered PLMN and a tracking area updating procedure follows. -/
@[req "REQ-24301-5.5.1.2.4-132"]
def ueOnRadioCapIdDeletion (ids : List RadioCapId) (registeredPlmn : Nat)
    (wbS1 racsSet deletionRequested : Bool) : RadioCapDeletion :=
  if wbS1 && racsSet && deletionRequested then
    ⟨ids.filter (fun i => !(i.networkAssigned && i.plmn == registeredPlmn)),
      some .afterAttachOnExistingConnection⟩
  else ⟨ids, none⟩

/-- In WB-S1 mode with the RACS bit set, a radio capability ID received in the accept is stored. -/
@[req "REQ-24301-5.5.1.2.4-133"]
def ueStoredRadioCapId (wbS1 racsSet : Bool) (stored received : Option Nat) : Option Nat :=
  if wbS1 && racsSet then received.orElse (fun _ => stored) else stored

/-- TAIs received for one list of forbidden tracking areas are stored if they belong to the serving
or an equivalent PLMN and are not stored yet. -/
def ueForbiddenTaiStore (stored received : List (Nat × Nat)) (plmns : List Nat) : List (Nat × Nat) :=
  stored ++ received.filter (fun t => plmns.contains t.1 && !stored.contains t)

/-- The two lists of forbidden tracking areas, each TAI as a PLMN identity and a tracking area
code. -/
structure ForbiddenTaiLists where
  forRoaming : List (Nat × Nat) := []
  forRegionalProvision : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- The TAIs of each IE of the accept are stored in the list the IE is for; the TAIs of other PLMNs
are ignored. -/
@[req "REQ-24301-5.5.1.2.4-134" "REQ-24301-5.5.1.2.4-135"]
def ueStoreForbiddenTaiIes (lists : ForbiddenTaiLists) (roamingIe regionalIe : List (Nat × Nat))
    (servingAndEquivalentPlmns : List Nat) : ForbiddenTaiLists :=
  { forRoaming := ueForbiddenTaiStore lists.forRoaming roamingIe servingAndEquivalentPlmns
    forRegionalProvision :=
      ueForbiddenTaiStore lists.forRegionalProvision regionalIe servingAndEquivalentPlmns }

/-- The UE may use the received or a UE determined unavailability duration. -/
@[req "REQ-24301-5.5.1.2.4-136" "REQ-24301-5.5.1.2.4-137" "REQ-24301-5.5.1.2.4-138"]
def unavailabilityValue (received : Option Nat) (ueDetermined : Nat) (useReceived : Bool) : Nat :=
  match received with
  | some r => if useReceived then r else ueDetermined
  | none => ueDetermined

/-- The UE may use the received start of the unavailability period or a UE determined one. -/
@[req "REQ-24301-5.5.1.2.4-139" "REQ-24301-5.5.1.2.4-140" "REQ-24301-5.5.1.2.4-141"]
def unavailabilityStart (receivedStart : Option Nat) (ueDeterminedStart : Nat)
    (useReceived : Bool) : Nat :=
  match receivedStart with
  | some r => if useReceived then r else ueDeterminedStart
  | none => ueDeterminedStart

/-- The values T3451 and T3452 are running with, if they run. -/
structure SfUeTimers where
  t3451 : Option Nat
  t3452 : Option Nat
  deriving DecidableEq, Repr

/-- With a non-zero S&F wait time the UE stops T3451 and T3452 and starts T3451 with it. -/
def ueSfWaitTime (s : SfUeTimers) (wait : Option Nat) : SfUeTimers :=
  match wait with
  | some w => if w == 0 then s else ⟨some w, none⟩
  | none => s

/-- A UE supporting S&F satellite operation that receives the S&F satellite operation parameters
applies the wait time in them. -/
@[req "REQ-24301-5.5.1.2.4-142" "REQ-24301-5.5.3.2.4-229"]
def ueOnSfParameters (ueSupportsSf : Bool) (s : SfUeTimers) (wait : Option Nat) : SfUeTimers :=
  if ueSupportsSf then ueSfWaitTime s wait else s

/-- Where the MME takes the PLMN with disaster condition from. -/
inductive DisasterPlmnSource where
  | ueDetermined
  | additionalGuti
  | epsMobileIdentity
  | agreement
  deriving DecidableEq, Repr

/-- The Additional GUTI IE of the ATTACH REQUEST: not included, included without a GUTI mapped from
a 5G-GUTI, or with one whose PLMN is or is not of the country of the PLMN providing disaster
roaming. -/
inductive AdditionalGutiIe where
  | notIncluded
  | notMappedFrom5gGuti
  | mappedFrom5gGuti (sameCountry : Bool)
  deriving DecidableEq, Repr

/-- The source for a disaster roaming attach. `identityGuti` is `some` when the EPS mobile identity
holds a GUTI mapped from a 5G-GUTI, `true` for a PLMN of the country of the PLMN providing disaster
roaming. A PLMN of another country leads to the roaming agreement only if E-UTRAN broadcasts the
disaster roaming indication. `none`: the sentence gives no source. -/
@[req "REQ-24301-5.5.1.2.4-146" "REQ-24301-5.5.1.2.4-147" "REQ-24301-5.5.1.2.4-148" "REQ-24301-5.5.1.2.4-149"]
def disasterPlmnSource (disasterRoamingAttach ueDeterminedPlmnIe : Bool)
    (additionalGuti : AdditionalGutiIe) (identityGuti : Option Bool)
    (broadcastsDisasterRoaming : Bool) : Option DisasterPlmnSource :=
  let otherCountry := if broadcastsDisasterRoaming then some DisasterPlmnSource.agreement else none
  if !disasterRoamingAttach then none
  else if ueDeterminedPlmnIe then some .ueDetermined
  else match additionalGuti with
    | .mappedFrom5gGuti sameCountry =>
        if sameCountry then some .additionalGuti else otherCountry
    | .notMappedFrom5gGuti => none
    | .notIncluded => match identityGuti with
      | some true => some .epsMobileIdentity
      | some false => otherCountry
      | none => none

/-- Disaster roaming attach: no EPS attach result IE. -/
@[req "REQ-24301-5.5.1.2.4-150"]
def includesEpsAttachResult (disasterRoamingAttach canAttach : Bool) : Bool :=
  !(disasterRoamingAttach && canAttach)

/-- A UE that asked for a disaster roaming attach and receives no EPS attach result IE considers
itself attached for disaster roaming services. -/
@[req "REQ-24301-5.5.1.2.4-151"]
def ueConsidersDisasterAttached (indicatedDisasterRoaming resultIncluded : Bool) : Bool :=
  indicatedDisasterRoaming && !resultIncluded

/-- The lists of PLMNs to be used in disaster condition, each stored with a PLMN ID: the entry of
the registered PLMN is deleted and the received list may be stored. -/
@[req "REQ-24301-5.5.1.2.4-152"]
def ueMintPlmnList (stored : List (Nat × List Nat)) (rplmn : Nat) (received : Option (List Nat))
    (ueMint stores : Bool) : List (Nat × List Nat) :=
  match received with
  | some l =>
      if !ueMint then stored
      else if stores then (rplmn, l) :: stored.filter (·.1 != rplmn)
      else stored.filter (·.1 != rplmn)
  | none => stored

/-- The disaster roaming wait range and the disaster return wait range stored in the ME. -/
structure DisasterWaitRanges where
  roaming : Option Nat := none
  return_ : Option Nat := none
  deriving DecidableEq, Repr

/-- A UE supporting MINT-EPS replaces each stored wait range by the one received in the IE for it. -/
@[req "REQ-24301-5.5.1.2.4-153" "REQ-24301-5.5.1.2.4-154"]
def ueDisasterWaitRanges (stored : DisasterWaitRanges) (roamingIe returnIe : Option Nat)
    (ueMint : Bool) : DisasterWaitRanges :=
  if ueMint then
    { roaming := roamingIe.orElse (fun _ => stored.roaming)
      return_ := returnIe.orElse (fun _ => stored.return_) }
  else stored

end FiveGLean.TS24301.AttachAccept
