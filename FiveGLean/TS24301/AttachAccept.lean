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
def appliesApnCongestionControl (emergencyAttach : Bool) : Bool := !emergencyAttach

/-- State after an accepted attach: ATTACH ACCEPT sent and T3450 started. -/
structure MmeAcceptStart where
  sendsAccept : Bool
  t3450Running : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.4-004"]
def mmeAcceptStart (accepted : Bool) : MmeAcceptStart :=
  { sendsAccept := accepted, t3450Running := accepted }

/-- An accepted attach with a PDN CONNECTIVITY REQUEST carries the default bearer activation. -/
@[req "REQ-24301-5.5.1.2.4-005"]
def includesDefaultBearerRequest (pdnRequested : Bool) : Bool := pdnRequested

/-- The attach may be accepted without a PDN connection when the UE supports EMM-REGISTERED
without PDN connection, the MME supports it and the PDN connection is restricted by subscription,
and neither the attach type nor the request type is emergency or RLOS. -/
@[req "REQ-24301-5.5.1.2.4-006" "REQ-24301-5.5.1.2.4-007" "REQ-24301-5.5.1.2.4-008" "REQ-24301-5.5.1.2.4-009"]
def mayAcceptWithoutPdn (ueSupports mmeSupportsAndRestricted emergencyOrRlosAttach
    emergencyOrRlosRequest : Bool) : Bool :=
  ueSupports && mmeSupportsAndRestricted && !emergencyOrRlosAttach && !emergencyOrRlosRequest

/-- Dedicated bearers may be activated by the network in WB-S1 mode and never in NB-S1 mode. -/
@[req "REQ-24301-5.5.1.2.4-010" "REQ-24301-5.5.1.2.4-011"]
def mayActivateDedicatedBearers (wbS1 nbS1 : Bool) : Bool := wbS1 && !nbS1

/-- With EMM-REGISTERED without PDN connection on both sides and an ESM DUMMY MESSAGE in the
request, the accept carries an ESM DUMMY MESSAGE. -/
@[req "REQ-24301-5.5.1.2.4-012" "REQ-24301-5.5.1.2.4-118"]
def dummyMessageReturned (ue mme dummyReceived : Bool) : Bool := ue && mme && dummyReceived

/-- The MME deletes the stored UE radio capability information or ID. -/
@[req "REQ-24301-5.5.1.2.4-013"]
def mmeStoredRadioCapability (_stored : Option Nat) : Option Nat := none

/-- In NB-S1 mode the EMC BS bit is zero. -/
@[req "REQ-24301-5.5.1.2.4-014"]
def emcBsBit (nbS1 emergencySupported : Bool) : Bool := !nbS1 && emergencySupported

/-- The MME stores all received octets of the UE and MS network capability IEs, up to the
maximum length. -/
@[req "REQ-24301-5.5.1.2.4-015"]
def storedCapabilityOctets (received : List UInt8) (maxLength : Nat) : List UInt8 :=
  received.take maxLength

/-- The received UE specific DRX parameter replaces the stored one. -/
@[req "REQ-24301-5.5.1.2.4-016"]
def mmeStoredDrx (stored received : Option Nat) : Option Nat := received.orElse (fun _ => stored)

/-- NB-S1 DRX: the negotiated DRX parameter is returned and replaces the stored one. -/
@[req "REQ-24301-5.5.1.2.4-017" "REQ-24301-5.5.1.2.4-018"]
def mmeNegotiatedNbDrx (stored requested : Option Nat) (nbS1 : Bool) :
    Option Nat × Option Nat :=
  if nbS1 && requested.isSome then (requested, requested) else (none, stored)

/-- NB-S1 only UE requesting "SMS only" that the MME accepts: "SMS only" and "EPS only". -/
@[req "REQ-24301-5.5.1.2.4-019"]
def smsOnlyAccepted (nbS1Only requestedSmsOnly acceptsSmsOnly : Bool) : Bool :=
  nbS1Only && requestedSmsOnly && acceptsSmsOnly

/-- eDRX parameters are included only if requested and accepted. -/
@[req "REQ-24301-5.5.1.2.4-020"]
def includesExtendedDrx (requested supportedAndAccepted : Bool) : Bool :=
  requested && supportedAndAccepted

/-- Negotiated WUS assistance information is stored and returned unless the attach is for
emergency bearer services. -/
@[req "REQ-24301-5.5.1.2.4-021" "REQ-24301-5.5.1.2.4-022"]
def includesNegotiatedWus (requested emergency : Bool) : Bool := requested && !emergency

/-- A TAI list of tracking areas of one mode only is assigned (`true` for NB-S1 areas). -/
@[req "REQ-24301-5.5.1.2.4-023" "REQ-24301-5.5.1.2.4-024"]
def taiListAssignable (areas : List Bool) : Bool :=
  !areas.isEmpty && !(areas.any id && areas.any not)

/-- The UE replaces its TAI list with the received one. -/
@[req "REQ-24301-5.5.1.2.4-025"]
def ueTaiListAfterAccept (_old received : List Nat) : List Nat := received

/-- T3412 extended value only when the UE indicated support; T3324 only when requested and PSM is
accepted. -/
@[req "REQ-24301-5.5.1.2.4-026" "REQ-24301-5.5.1.2.4-027"]
def includesPsmTimers (ueExtendedT3412 t3324Requested psmAccepted : Bool) : Bool × Bool :=
  (ueExtendedT3412 && psmAccepted, t3324Requested && psmAccepted)

/-- The MME takes the requested T3412 extended value into account when PSM is accepted. -/
@[req "REQ-24301-5.5.1.2.4-028"]
def t3412Provided (psmAccepted : Bool) (requested default : Nat) : Nat :=
  if psmAccepted then requested else default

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
@[req "REQ-24301-5.5.1.2.4-029" "REQ-24301-5.5.1.2.4-030"]
def setEmmRegWithoutPdn (f : EpsNetFeatures) (ue mme : Bool) : EpsNetFeatures :=
  { f with emmRegWithoutPdn := ue && mme }

/-- Control plane CIoT EPS optimization and its overhead reduction. -/
@[req "REQ-24301-5.5.1.2.4-031" "REQ-24301-5.5.1.2.4-032"]
def setCpCiot (f : EpsNetFeatures) (ueCp mmeCp ueOverhead mmeOverhead : Bool) : EpsNetFeatures :=
  { f with cpCiot := ueCp && mmeCp, cpCiotOverheadReduction := ueOverhead && mmeOverhead }

/-- Enhanced discontinuous coverage. -/
@[req "REQ-24301-5.5.1.2.4-033"]
def setEdc (f : EpsNetFeatures) (ue mme : Bool) : EpsNetFeatures :=
  { f with enhancedDiscontinuousCoverage := ue && mme }

/-- The MME must support the ePCO IE for several features and sets the ePCO bit when both sides
support it. -/
@[req "REQ-24301-5.5.1.2.4-034" "REQ-24301-5.5.1.2.4-035"]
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

/-- The IWK N26 bit, set only when the UE supports N1 mode and the MME supports interworking. -/
@[req "REQ-24301-5.5.1.2.4-039" "REQ-24301-5.5.1.2.4-040" "REQ-24301-5.5.1.2.4-041"]
def setIwkN26 (f : EpsNetFeatures) (ueN1 mmeInterworking mmeN26 : Bool) : EpsNetFeatures :=
  if ueN1 && mmeInterworking then { f with iwkN26WithoutN26 := some (!mmeN26) } else f

/-- Ciphering key data is returned when requested and valid keys exist. -/
@[req "REQ-24301-5.5.1.2.4-042"]
def includesCipheringKeys (requested valid : Bool) : Bool := requested && valid

/-- NAS signalling connection release, paging indication for voice services, reject paging
request, paging restriction and paging timing collision control bits. -/
@[req "REQ-24301-5.5.1.2.4-043" "REQ-24301-5.5.1.2.4-044" "REQ-24301-5.5.1.2.4-045" "REQ-24301-5.5.1.2.4-046"]
def setPagingBitsA (f : EpsNetFeatures) (ueRel accRel uePiv accPiv ueRej accRej uePr accPr : Bool) :
    EpsNetFeatures :=
  { f with nasConnectionRelease := ueRel && accRel, pagingIndicationVoice := uePiv && accPiv,
           rejectPagingRequest := ueRej && accRej, pagingRestriction := uePr && accPr }

@[req "REQ-24301-5.5.1.2.4-047"]
def setPagingTimingCollision (f : EpsNetFeatures) (ue acc : Bool) : EpsNetFeatures :=
  { f with pagingTimingCollision := ue && acc }

/-- IMSI offset: the MME returns a different value if it has one, else the UE's value, and stores
an alternative IMSI. Without a requested offset the stored alternative IMSI is erased. -/
@[req "REQ-24301-5.5.1.2.4-048" "REQ-24301-5.5.1.2.4-049" "REQ-24301-5.5.1.2.4-050" "REQ-24301-5.5.1.2.4-051"]
def negotiatedImsiOffset (requested : Option Nat) (mmeValue : Option Nat) (mmeSupportsCollision : Bool) :
    Option Nat :=
  match requested with
  | none => none
  | some r => if mmeSupportsCollision then (match mmeValue with | some v => some v | none => some r)
              else none

@[req "REQ-24301-5.5.1.2.4-052"]
def alternativeImsiAfter (requested : Option Nat) (stored : Option Nat) : Option Nat :=
  if requested.isNone then none else stored

/-- The redirection policy bit. -/
@[req "REQ-24301-5.5.1.2.4-053" "REQ-24301-5.5.1.2.4-054"]
def redirPolicyNotAllowed (unsecuredRedirectionAllowed : Bool) : Bool := !unsecuredRedirectionAllowed

/-- T3447 (service gap time) may be included when the UE supports service gap control and a value
is available. -/
@[req "REQ-24301-5.5.1.2.4-055" "REQ-24301-5.5.1.2.4-056" "REQ-24301-5.5.1.2.4-057"]
def mayIncludeT3447 (ueSupports valueAvailable : Bool) : Bool := ueSupports && valueAvailable

/-- 15 EPS bearer contexts signalling. -/
@[req "REQ-24301-5.5.1.2.4-058"]
def setFifteenBearers (f : EpsNetFeatures) (ue network : Bool) : EpsNetFeatures :=
  { f with fifteenBearers := ue && network }

/-- Access technology utilization control is included when requested and decided; it never
restricts the access technology of the serving cell. -/
@[req "REQ-24301-5.5.1.2.4-059" "REQ-24301-5.5.1.2.4-060"]
def atucIncluded (ueSupports networkApplies : Bool) (restrictedRats : List Nat) (servingRat : Nat) :
    Bool :=
  ueSupports && networkApplies && !restrictedRats.contains servingRat

/-- The UE stores the received ATUC with the PLMN, or deletes the stored information when it
supports ATUC and none was received. -/
@[req "REQ-24301-5.5.1.2.4-061" "REQ-24301-5.5.1.2.4-062"]
def ueAtucStore (stored : Option Nat) (received : Option Nat) (ueSupports : Bool) : Option Nat :=
  match received with
  | some r => some r
  | none => if ueSupports then none else stored

/-- T3410 stops on receipt of the accept. -/
@[req "REQ-24301-5.5.1.2.4-063"]
def t3410AfterAccept (_running : Bool) : Bool := false

/-- GUTI reallocation: a new GUTI is allocated for an IMSI or IMEI, an invalid or foreign GUTI. -/
@[req "REQ-24301-5.5.1.2.4-064" "REQ-24301-5.5.1.2.4-065"]
def mmeAllocatesNewGuti (imsiOrImei invalid foreign : Bool) : Bool := imsiOrImei || invalid || foreign

/-- The accept carries the new GUTI and the TAI list; the MME enters EMM-COMMON-PROCEDURE-INITIATED. -/
@[req "REQ-24301-5.5.1.2.4-066" "REQ-24301-5.5.1.2.4-067"]
def mmeAfterGutiAllocation (allocated : Bool) : Bool × Bool := (allocated, allocated)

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
@[req "REQ-24301-5.5.1.2.4-075"]
def dcnIdList (stored : List (Nat × Nat)) (received : Option Nat) (plmn : Nat) : List (Nat × Nat) :=
  match received with
  | some d => if stored.contains (d, plmn) then stored else stored ++ [(d, plmn)]
  | none => stored

/-- IMSI offset forwarded to or erased from the lower layers by a MUSIM UE. -/
@[req "REQ-24301-5.5.1.2.4-076" "REQ-24301-5.5.1.2.4-077"]
def lowerLayerImsiOffset (received : Option Nat) : Option Nat := received

/-- Equivalent PLMNs: stored as provided, minus forbidden ones (unless emergency, RLOS or disaster
roaming), plus the registered PLMN; replaced on each accept and deleted when absent. -/
@[req "REQ-24301-5.5.1.2.4-078" "REQ-24301-5.5.1.2.4-079" "REQ-24301-5.5.1.2.4-080" "REQ-24301-5.5.1.2.4-081"]
def ueEplmnList (received : Option (List Nat)) (forbidden : List Nat) (registered : Nat)
    (special : Bool) : List Nat :=
  match received with
  | none => []
  | some l =>
      let kept := if special then l else l.filter (fun p => !forbidden.contains p)
      if kept.contains registered then kept else kept ++ [registered]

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
def mmeForbiddenTaiReport (tais : List Nat) (forRoaming forRegional : Nat → Bool) : Option ForbiddenTais :=
  let bad := tais.filter (fun t => forRoaming t || forRegional t)
  if bad.isEmpty || bad.length == tais.length then none
  else some { roaming := tais.filter forRoaming, regional := tais.filter forRegional }

/-- Unavailability configuration is provided over satellite E-UTRAN when the UE and the MME
support enhanced discontinuous coverage and a period can be determined. -/
@[req "REQ-24301-5.5.1.2.4-088"]
def includesUnavailabilityConfig (ueEdc mmeEdc periodKnown satelliteAccess : Bool) : Bool :=
  ueEdc && mmeEdc && periodKnown && satelliteAccess

/-- Optional S&F satellite operation parameters. -/
@[req "REQ-24301-5.5.1.2.4-089" "REQ-24301-5.5.1.2.4-090" "REQ-24301-5.5.1.2.4-091" "REQ-24301-5.5.1.2.4-092"]
def mayIncludeSfParams (ueSupports mmeInSfMode : Bool) : Bool := ueSupports && mmeInSfMode

@[req "REQ-24301-5.5.1.2.4-093" "REQ-24301-5.5.1.2.4-094"]
def sfParamsCombination (waitTime uplinkDelay monitoringList deleteList : Bool) : Bool :=
  waitTime || uplinkDelay || monitoringList || deleteList

/-- MINT-EPS information elements may be included for a UE that supports MINT-EPS. -/
@[req "REQ-24301-5.5.1.2.4-095" "REQ-24301-5.5.1.2.4-096" "REQ-24301-5.5.1.2.4-097"]
def mayIncludeMintIes (ueMint : Bool) : Bool := ueMint

/-- The registered PLMN is removed from the forbidden PLMN lists (not for emergency or RLOS). -/
@[req "REQ-24301-5.5.1.2.4-098"]
def forbiddenPlmnsAfterAccept (forbidden : List Nat) (registered : Nat) (emergencyOrRlos : Bool) :
    List Nat :=
  if emergencyOrRlos then forbidden else forbidden.filter (· != registered)

/-- IMS voice, emergency, LCS and DCNR restriction indications are given to the upper layers. -/
@[req "REQ-24301-5.5.1.2.4-099" "REQ-24301-5.5.1.2.4-100" "REQ-24301-5.5.1.2.4-101"]
def indicationsToUpperLayers (imsVoiceCapable lcsCapable restrictDcnr : Bool) : Bool × Bool × Bool :=
  (imsVoiceCapable, lcsCapable, restrictDcnr)

/-- Interworking with 5GS mode of operation. -/
inductive InterworkingMode where
  | single
  | dual
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.4-102" "REQ-24301-5.5.1.2.4-103" "REQ-24301-5.5.1.2.4-104" "REQ-24301-5.5.1.2.4-105"]
def ueInterworkingMode (n1 : Bool) (iwkWithoutN26 : Option Bool) (supportsDual : Bool) :
    Option InterworkingMode :=
  if !n1 then none
  else match iwkWithoutN26 with
       | some true => some (if supportsDual then .dual else .single)
       | _ => some .single

/-- The N26 indicator is valid in the PLMN and its equivalent PLMNs. -/
@[req "REQ-24301-5.5.1.2.4-106"]
def n26IndicatorValid (registered : Nat) (eplmn : List Nat) (plmn : Nat) : Bool :=
  plmn == registered || eplmn.contains plmn

/-- Network policy on unsecured redirection: allowed only when the bit says so. -/
@[req "REQ-24301-5.5.1.2.4-107" "REQ-24301-5.5.1.2.4-108"]
def ueRedirectionAllowed (policyIe : Option Bool) : Bool :=
  match policyIe with
  | some allowed => allowed
  | none => false

/-- The policy is reset to "not allowed" on a PLMN change, switch on or USIM removal. -/
@[req "REQ-24301-5.5.1.2.4-109" "REQ-24301-5.5.1.2.4-110" "REQ-24301-5.5.1.2.4-111" "REQ-24301-5.5.1.2.4-112"]
def redirectionResetEvent (plmnChanged switchedOn uiccRemoved : Bool) : Bool :=
  plmnChanged || switchedOn || uiccRemoved

/-- After a manual CSG selection the CSG is added to the Allowed CSG list when missing. -/
@[req "REQ-24301-5.5.1.2.4-113" "REQ-24301-5.5.1.2.4-114"]
def allowedCsgAfterAccept (allowed : List (Nat × Nat)) (csg plmn : Nat) (manual inCsgCell : Bool) :
    List (Nat × Nat) :=
  if manual && inCsgCell && !allowed.contains (csg, plmn) then allowed ++ [(csg, plmn)] else allowed

/-- The UE forwards the default bearer request to ESM and answers with ATTACH COMPLETE. -/
structure UeAfterAttachAccept where
  attachCounter : Nat
  registered : Bool
  updated : Bool
  completeSent : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.4-115" "REQ-24301-5.5.1.2.4-116" "REQ-24301-5.5.1.2.4-117"]
def ueOnAttachAccept (requestedPdn defaultBearerActivated : Bool) : UeAfterAttachAccept :=
  { attachCounter := 0, registered := true, updated := true,
    completeSent := requestedPdn && defaultBearerActivated }

/-- PLMN specific counters are reset (unless the attach is for disaster roaming), the GPRS
invalid counter is reset, and disaster roaming resets the counter of the determined PLMN. -/
@[req "REQ-24301-5.5.1.2.4-119" "REQ-24301-5.5.1.2.4-120" "REQ-24301-5.5.1.2.4-121"]
def countersReset (plmnSpecific disasterRoaming : Bool) : Bool × Bool × Bool :=
  (plmnSpecific && !disasterRoaming, true, disasterRoaming)

/-- Dedicated bearer requests received during the attach go to ESM and are answered after it. -/
@[req "REQ-24301-5.5.1.2.4-122" "REQ-24301-5.5.1.2.4-123"]
def dedicatedBearerRequestsHandled (requestedPdn attachComplete : Bool) : Bool × Bool :=
  (requestedPdn, attachComplete)

/-- On ATTACH COMPLETE the MME stops T3450, enters EMM-REGISTERED and the GUTI becomes valid. -/
@[req "REQ-24301-5.5.1.2.4-124"]
def mmeOnAttachComplete (_t3450 : Bool) : Bool × Bool × Bool := (false, true, true)

/-- T3448: stopped and restarted with the received value; a zero or deactivated value under CP
CIoT is treated as absent. -/
@[req "REQ-24301-5.5.1.2.4-125" "REQ-24301-5.5.1.2.4-126" "REQ-24301-5.5.1.2.4-127" "REQ-24301-5.5.1.2.4-128"]
def ueT3448After (received : Option Nat) (deactivated cpCiot : Bool) : Option Nat :=
  match received with
  | some v => if cpCiot && (v == 0 || deactivated) then none else some v
  | none => none

/-- T3447: the new value replaces the stored one; without it the stored value is erased and the
timer stopped. -/
@[req "REQ-24301-5.5.1.2.4-129" "REQ-24301-5.5.1.2.4-130"]
def ueT3447After (received : Option Nat) : Option Nat × Bool :=
  (received, received.isNone)

/-- RACS: the radio capability ID IE or the deletion indication may be included. -/
@[req "REQ-24301-5.5.1.2.4-131"]
def mayIncludeRadioCapabilityId (wbS1 racsSupported : Bool) : Bool := wbS1 && racsSupported

/-- On a deletion indication the UE deletes the network assigned IDs and runs a TAU afterwards. -/
@[req "REQ-24301-5.5.1.2.4-132"]
def ueOnRadioCapIdDeletion (ids : List Nat) (deletionRequested : Bool) : List Nat × Bool :=
  if deletionRequested then ([], true) else (ids, false)

/-- A received radio capability ID is stored. -/
@[req "REQ-24301-5.5.1.2.4-133"]
def ueStoredRadioCapId (stored received : Option Nat) : Option Nat := received.orElse (fun _ => stored)

/-- Forbidden TAIs received in the accept are stored if they belong to the serving or equivalent
PLMNs and are not stored yet. -/
@[req "REQ-24301-5.5.1.2.4-134" "REQ-24301-5.5.1.2.4-135"]
def ueForbiddenTaiStore (stored received : List (Nat × Nat)) (plmns : List Nat) : List (Nat × Nat) :=
  stored ++ received.filter (fun t => plmns.contains t.1 && !stored.contains t)

/-- The UE may use the received or a UE determined unavailability duration and start. -/
@[req "REQ-24301-5.5.1.2.4-136" "REQ-24301-5.5.1.2.4-137" "REQ-24301-5.5.1.2.4-138"]
def unavailabilityValue (received : Option Nat) (ueDetermined : Nat) (useReceived : Bool) : Nat :=
  match received with
  | some r => if useReceived then r else ueDetermined
  | none => ueDetermined

/-- Same choice for the start of the unavailability period. -/
@[req "REQ-24301-5.5.1.2.4-139" "REQ-24301-5.5.1.2.4-140" "REQ-24301-5.5.1.2.4-141"]
def unavailabilityStart (received : Option Nat) (ueDetermined : Nat) (useReceived : Bool) : Nat :=
  unavailabilityValue received ueDetermined useReceived

/-- With a non-zero S&F wait time the UE stops T3451 and T3452 and starts T3451 with it. -/
@[req "REQ-24301-5.5.1.2.4-142" "REQ-24301-5.5.1.2.4-143"]
def ueSfWaitTime (wait : Option Nat) : Option Nat :=
  match wait with
  | some w => if w == 0 then none else some w
  | none => none

/-- The MME may derive its reachability timers and the PSM and eDRX values from the S&F wait time. -/
@[req "REQ-24301-5.5.1.2.4-144" "REQ-24301-5.5.1.2.4-145"]
def mmeMayDeriveTimersFromSf (waitTimeProvided : Bool) : Bool := waitTimeProvided

/-- How the MME determines the PLMN with disaster condition. -/
inductive DisasterPlmnSource where
  | ueDetermined
  | additionalGuti
  | epsMobileIdentity
  | agreement
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.4-146" "REQ-24301-5.5.1.2.4-147" "REQ-24301-5.5.1.2.4-148" "REQ-24301-5.5.1.2.4-149"]
def disasterPlmnSource (ueIe additionalGutiMapped identityGutiMapped : Bool) : DisasterPlmnSource :=
  if ueIe then .ueDetermined
  else if additionalGutiMapped then .additionalGuti
  else if identityGutiMapped then .epsMobileIdentity
  else .agreement

/-- Disaster roaming attach: no EPS attach result IE, and the UE then considers itself attached for
disaster roaming. -/
@[req "REQ-24301-5.5.1.2.4-150" "REQ-24301-5.5.1.2.4-151"]
def includesEpsAttachResult (disasterRoamingAttach canAttach : Bool) : Bool :=
  !(disasterRoamingAttach && canAttach)

/-- MINT-EPS: the lists and ranges received replace the stored ones. -/
@[req "REQ-24301-5.5.1.2.4-152" "REQ-24301-5.5.1.2.4-153" "REQ-24301-5.5.1.2.4-154"]
def ueMintStore {α : Type} (stored : Option α) (received : Option α) (ueMint : Bool) : Option α :=
  if ueMint then received.orElse (fun _ => stored) else stored

end FiveGLean.TS24301.AttachAccept
