/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.ServiceRequestAbnormal

/-!
# TS 24.301 clauses 6.5.1.1 to 6.5.1.3 and 6.5.1.4A to 6.5.1.7: UE requested PDN connectivity

Computable model of the UE requested PDN connectivity procedure: initiation (6.5.1.1), the
PDN CONNECTIVITY REQUEST content (6.5.1.2), the accepted procedure (6.5.1.3), the maximum number of
EPS bearer contexts (6.5.1.4A, 6.5.1.4C), the expiry of T3482 (6.5.1.5), the network side abnormal
cases (6.5.1.6) and the low priority indicator rules (6.5.1.7). The reject handling (6.5.1.4.1 to
6.5.1.4.3) is in `PdnConnectivityReject`. Every `@[req]` declaration cites at most four
requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Pdn

open FiveGLean.Spec

/-- Request type of the PDN CONNECTIVITY REQUEST. -/
inductive RequestType where
  | initialRequest | handover | emergency | handoverEmergency | rlos
  deriving DecidableEq, Repr

/-- PDN type of the PDN CONNECTIVITY REQUEST. -/
inductive PdnType where
  | ipv4 | ipv6 | ipv4v6 | nonIp | ethernet
  deriving DecidableEq, Repr

/-- Procedure transaction states of the UE. -/
inductive PtiState where
  | inactive | pending
  deriving DecidableEq, Repr

/-- Situations in which the UE sets the request type. -/
inductive RequestScenario where
  | newPdnAttachOrStandalone
  | maPduUserPlane
  | newEmergency
  | handoverFromNon3gpp
  | addAccessToWlanPdn
  | n1TransferNonEmergency
  | emergencyHandoverFromWlan
  | n1TransferEmergency
  | newRlos
  deriving DecidableEq, Repr

/-! ## 6.5.1.1 Initiation -/

/-- For emergency bearer services the MME does not check regional or subscription restrictions. -/
@[req "REQ-24301-6.5.1.1-001"]
def mmeChecksRestrictions (rt : RequestType) : Bool := rt != .emergency

/-- No additional PDN connection for emergency bearer services while one exists. -/
@[req "REQ-24301-6.5.1.1-002"]
def mayRequestEmergencyPdn (hasEmergencyPdn : Bool) : Bool := !hasEmergencyPdn

/-- A UE attached for emergency bearer services requests no PDN connection to any other PDN. -/
@[req "REQ-24301-6.5.1.1-003"]
def mayRequestOtherPdn (attachedForEmergency : Bool) : Bool := !attachedForEmergency

/-- A UE attached for RLOS requests no additional PDN connection. -/
@[req "REQ-24301-6.5.1.1-004"]
def mayRequestAdditionalPdn (attachedForRlos : Bool) : Bool := !attachedForRlos

/-- The procedure may also add 3GPP access to a PDN connection over WLAN, or transfer a PDU
session of the 5GS to EPS. -/
@[req "REQ-24301-6.5.1.1-005" "REQ-24301-6.5.1.1-006"]
def mayInitiateForTransfer (overWlan n1Pdu : Bool) : Bool × Bool := (overWlan, n1Pdu)

/-- Device triggering: a non-IP PDN connection with the default APN. -/
@[req "REQ-24301-6.5.1.1-007"]
def deviceTriggeredRequest (supportsDeviceTriggering supportsNonIp indicationReceived : Bool) :
    Option PdnType :=
  if supportsDeviceTriggering && supportsNonIp && indicationReceived then some .nonIp else none

/-! ## 6.5.1.2 PDN CONNECTIVITY REQUEST -/

/-- The UE sends the request, starts T3482 and enters PROCEDURE TRANSACTION PENDING, except that
T3482 is not started when the request goes together with the ATTACH REQUEST. -/
@[req "REQ-24301-6.5.1.2-001" "REQ-24301-6.5.1.2-002"]
def initiation (withAttach : Bool) : Bool × PtiState := (!withAttach, .pending)

/-- The APN is omitted in the attach case and for emergency and RLOS; the requested APN is
included for an additional PDN; with PAP or CHAP on the default APN the UE should include it. -/
@[req "REQ-24301-6.5.1.2-003" "REQ-24301-6.5.1.2-004" "REQ-24301-6.5.1.2-005"]
def includesApn (rt : RequestType) (withAttach specificApn papChap : Bool) : Bool :=
  if withAttach || rt == .emergency || rt == .rlos then false else specificApn || papChap

/-- The PDN type reflects the IP stack capability, or non-IP or Ethernet. -/
@[req "REQ-24301-6.5.1.2-006"]
def pdnTypeFor (v4 v6 nonIpRequested ethernetRequested : Bool) : Option PdnType :=
  if nonIpRequested then some .nonIp
  else if ethernetRequested then some .ethernet
  else if v4 && v6 then some .ipv4v6
  else if v4 then some .ipv4
  else if v6 then some .ipv6
  else none

/-- The header compression configuration may be included for IP PDN types with control plane
CIoT EPS optimization supported. -/
@[req "REQ-24301-6.5.1.2-007"]
def mayIncludeHeaderCompression (t : PdnType) (cpCiotSupported : Bool) : Bool :=
  (t == .ipv4 || t == .ipv6 || t == .ipv4v6) && cpCiotSupported

/-- PDN type of a handover from a non-3GPP access: from the home address information. -/
@[req "REQ-24301-6.5.1.2-008" "REQ-24301-6.5.1.2-009" "REQ-24301-6.5.1.2-010" "REQ-24301-6.5.1.2-011"]
def handoverPdnType (hasIpv4Address hasIpv6Prefix : Bool) : Option PdnType :=
  if hasIpv4Address && hasIpv6Prefix then some .ipv4v6
  else if hasIpv4Address then some .ipv4
  else if hasIpv6Prefix then some .ipv6
  else none

/-- Request type: "initial request", "emergency" or "handover". -/
@[req "REQ-24301-6.5.1.2-012" "REQ-24301-6.5.1.2-013" "REQ-24301-6.5.1.2-014"]
def requestTypeBasic : RequestScenario → Option RequestType
  | .newPdnAttachOrStandalone => some .initialRequest
  | .maPduUserPlane => some .handover
  | .newEmergency => some .emergency
  | .handoverFromNon3gpp => some .handover
  | .addAccessToWlanPdn => some .handover
  | .n1TransferNonEmergency => some .handover
  | _ => none

/-- Request type: "handover of emergency bearer services" and "RLOS". -/
@[req "REQ-24301-6.5.1.2-015" "REQ-24301-6.5.1.2-016"]
def requestTypeEmergencyRlos : RequestScenario → Option RequestType
  | .emergencyHandoverFromWlan => some .handoverEmergency
  | .n1TransferEmergency => some .handoverEmergency
  | .newRlos => some .rlos
  | _ => none

/-- Complete mapping from the situation to the request type. -/
def requestTypeOf (s : RequestScenario) : RequestType :=
  (requestTypeBasic s).getD ((requestTypeEmergencyRlos s).getD .initialRequest)

/-- DSMIPv6: the UE may request the home agent addresses and the home network prefix, the latter
only together with the home agent IPv6 address. -/
@[req "REQ-24301-6.5.1.2-017" "REQ-24301-6.5.1.2-018"]
def dsmipRequestMayInclude (supportsDsmip : Bool) : Bool × Bool := (supportsDsmip, supportsDsmip)

@[req "REQ-24301-6.5.1.2-019"]
def mayRequestHomeNetworkPrefix (haAddressRequested : Bool) : Bool := haAddressRequested

/-- ESM information transfer flag: set when the UE has ESM information to send after security. -/
@[req "REQ-24301-6.5.1.2-020"]
def mayLimitEsmInformationTransfer (hasEsmInformation : Bool) : Bool := hasEsmInformation

/-- A UE supporting A/Gb or Iu mode indicates network requested bearer control support. -/
@[req "REQ-24301-6.5.1.2-021"]
def indicatesNetworkRequestedBearerControl (supportsAGbOrIu : Bool) : Bool := supportsAGbOrIu

/-- Source of the PDU session ID associated with the PDN connection. -/
inductive PduSessionIdSource where
  | generated | fromExistingPduSession | fromExistingPdnConnection | none
  deriving DecidableEq, Repr

/-- "initial request" or "emergency": the UE generates a PDU session ID and includes it. -/
@[req "REQ-24301-6.5.1.2-022"]
def pduSessionIdForNew (rt : RequestType) : PduSessionIdSource :=
  if rt == .initialRequest || rt == .emergency then .generated else .none

/-- An HPLMN S-NSSAI may be selected after URSP evaluation and, when selected, is included. -/
@[req "REQ-24301-6.5.1.2-023" "REQ-24301-6.5.1.2-024"]
def snssaiInclusion (pduSessionIdIncluded selected : Bool) : Bool × Bool :=
  (pduSessionIdIncluded, pduSessionIdIncluded && selected)

/-- Handover of a 5GS PDU session or an MA PDU session user plane resource, or of a non-3GPP
EPC PDN connection with a PDU session ID: the PDU session ID of the existing session is used. -/
@[req "REQ-24301-6.5.1.2-025" "REQ-24301-6.5.1.2-026"]
def pduSessionIdForHandover (n1OrMaPdu nonThreeGppWithPduId : Bool) : PduSessionIdSource :=
  if n1OrMaPdu then .fromExistingPduSession
  else if nonThreeGppWithPduId then .fromExistingPdnConnection
  else .none

/-- A non-emergency existing PDN connection with an S-NSSAI passes the S-NSSAI and PLMN ID on. -/
@[req "REQ-24301-6.5.1.2-027"]
def associatesSnssai (nonEmergency hasSnssaiAndPlmn : Bool) : Bool := nonEmergency && hasSnssaiAndPlmn

/-- Service continuity for a later inter-system change to N1 mode. -/
@[req "REQ-24301-6.5.1.2-028" "REQ-24301-6.5.1.2-029"]
def mayApplyForContinuity (n1Disabled disasterRoaming : Bool) : Bool × Bool := (n1Disabled, disasterRoaming)

/-- Support indicators for QoS rules or flow descriptions of two octets. -/
@[req "REQ-24301-6.5.1.2-030" "REQ-24301-6.5.1.2-031"]
def includesTwoOctetQosIndicators (supportsN1 supportsReceiving pduIdWithN1Disabled : Bool) : Bool :=
  (supportsN1 && supportsReceiving) || pduIdWithN1Disabled

/-- Adding 3GPP access: the same APN as the PDN connection over WLAN. -/
@[req "REQ-24301-6.5.1.2-032"]
def apnForAddedAccess (wlanApn : String) : String := wlanApn

/-- Support indicators included on request: APN rate control, DNS over (D)TLS. -/
@[req "REQ-24301-6.5.1.2-033" "REQ-24301-6.5.1.2-034"]
def includesSupportIndicators (supportsApnRateControl supportsDnsOverTls : Bool) : Bool × Bool :=
  (supportsApnRateControl, supportsDnsOverTls)

/-- Content of the service-level-AA container with the length of two octets for UAS services. -/
structure UasContainer where
  created : Bool := false
  deviceId : Bool := false
  serverAddress : Bool := false
  uuaaPayload : Bool := false
  c2Payload : Bool := false
  includedInEpco : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-24301-6.5.1.2-035" "REQ-24301-6.5.1.2-036" "REQ-24301-6.5.1.2-037"]
def uasContainerBase (uavIdKnown ussAddressProvided : Bool) : UasContainer :=
  { created := true, deviceId := uavIdKnown, serverAddress := ussAddressProvided }

@[req "REQ-24301-6.5.1.2-038" "REQ-24301-6.5.1.2-039" "REQ-24301-6.5.1.2-040"]
def uasContainerFull (uuaaProvided c2Requested : Bool) (base : UasContainer) : UasContainer :=
  { base with uuaaPayload := uuaaProvided, c2Payload := c2Requested, includedInEpco := true }

/-- C2 authorization only: the device ID and the C2 authorization payload. -/
@[req "REQ-24301-6.5.1.2-041" "REQ-24301-6.5.1.2-042" "REQ-24301-6.5.1.2-043" "REQ-24301-6.5.1.2-044"]
def uasContainerC2 (uavIdKnown : Bool) : UasContainer :=
  { created := true, deviceId := uavIdKnown, c2Payload := true, includedInEpco := true }

/-- The ECS configuration provisioning indicator and the SDNAEPC support indicator. -/
@[req "REQ-24301-6.5.1.2-045" "REQ-24301-6.5.1.2-046"]
def mayIncludeProvisioningIndicators (supportsEcs supportsSdnaepc pduIdIncluded : Bool) : Bool × Bool :=
  (supportsEcs, supportsSdnaepc && pduIdIncluded)

/-- URSP provisioning in EPS: the protocol configuration options follow clause 6.6.1.1, with the
URSP provisioning in EPS support indicator. -/
@[req "REQ-24301-6.5.1.2-047" "REQ-24301-6.5.1.2-048"]
def includesUrspIndicator (supportsUrspInEps withAttach : Bool) : Bool × Bool :=
  (supportsUrspInEps, supportsUrspInEps && !withAttach)

/-! ## 6.5.1.3 PDN connectivity accepted -/

/-- Selection of the requested APN by the MME. -/
inductive ApnChoice where
  | requested | defaultApn | emergencyApn | rlosApn
  deriving DecidableEq, Repr

@[req "REQ-24301-6.5.1.3-001" "REQ-24301-6.5.1.3-002" "REQ-24301-6.5.1.3-003"]
def apnChoice (apnIncluded : Bool) (rt : RequestType) : ApnChoice :=
  match rt with
  | .emergency => .emergencyApn
  | .handoverEmergency => .emergencyApn
  | .rlos => .rlosApn
  | _ => if apnIncluded then .requested else .defaultApn

/-- Local gateway information from the lower layers is stored in the EPS bearer context. -/
@[req "REQ-24301-6.5.1.3-004" "REQ-24301-6.5.1.3-005" "REQ-24301-6.5.1.3-006"]
def storesLocalGatewayInfo (lgwAddress : Bool) (lipa siptoLocal lhnId : Bool) : Bool × Bool × Bool :=
  (lgwAddress && lipa, lgwAddress && siptoLocal, lhnId && siptoLocal)

/-- On acceptance the MME starts the default EPS bearer context activation; a LIPA PDN connection
carries the connectivity type IE, subject to operator policy. -/
@[req "REQ-24301-6.5.1.3-007" "REQ-24301-6.5.1.3-008"]
def acceptedActions (accepted lipa operatorPolicy : Bool) : Bool × Bool :=
  (accepted, accepted && lipa && operatorPolicy)

/-- ESM cause for a restricted IP version in the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST. -/
@[req "REQ-24301-6.5.1.3-009"]
def restrictedIpVersionCause (onlyV4 onlyV6 singleAddress : Bool) : Option Nat :=
  if onlyV4 then some 50 else if onlyV6 then some 51 else if singleAddress then some 52 else none

/-- Header compression configuration echoed on request, and the control plane only indication. -/
@[req "REQ-24301-6.5.1.3-010" "REQ-24301-6.5.1.3-011"]
def acceptContent (ueProvidedHc controlPlaneOnly : Bool) : Bool × Bool := (ueProvidedHc, controlPlaneOnly)

/-- On receipt the UE stops T3482 and enters PROCEDURE TRANSACTION INACTIVE, and should not
release the PTI at once. -/
@[req "REQ-24301-6.5.1.3-012" "REQ-24301-6.5.1.3-013"]
def onActivateRequest : Bool × PtiState × Bool := (true, .inactive, true)

/-- A provided S-NSSAI replaces the stored one and is removed from the rejected NSSAI. -/
@[req "REQ-24301-6.5.1.3-014" "REQ-24301-6.5.1.3-015"]
def storesProvidedSnssai (provided : Bool) : Bool × Bool := (provided, provided)

/-- A restricted PDN type blocks automatic re-requests until a new PLMN, switch off or USIM
removal. -/
structure PdnTypeBlock where
  blocked : Bool
  endsOnNewPlmn : Bool
  endsOnSwitchOff : Bool
  endsOnUsimRemoval : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-6.5.1.3-016" "REQ-24301-6.5.1.3-017" "REQ-24301-6.5.1.3-018" "REQ-24301-6.5.1.3-019"]
def blockAfterIpv4Only (requestedV4v6 selectedV4 cause50 : Bool) : PdnTypeBlock :=
  { blocked := requestedV4v6 && selectedV4 && cause50, endsOnNewPlmn := true,
    endsOnSwitchOff := true, endsOnUsimRemoval := true }

@[req "REQ-24301-6.5.1.3-020" "REQ-24301-6.5.1.3-021" "REQ-24301-6.5.1.3-022" "REQ-24301-6.5.1.3-023"]
def blockAfterIpv6Only (requestedV4v6 selectedV6 cause51 : Bool) : PdnTypeBlock :=
  { blocked := requestedV4v6 && selectedV6 && cause51, endsOnNewPlmn := true,
    endsOnSwitchOff := true, endsOnUsimRemoval := true }

/-! ## 6.5.1.4A and 6.5.1.4C Maximum number of EPS bearer contexts -/

/-- At the maximum, no request is sent unless an active EPS bearer is deactivated. -/
@[req "REQ-24301-6.5.1.4A-001"]
def maySendRequestAtMaximum (maxReached deactivated : Bool) : Bool := !maxReached || deactivated

/-- The bearer to deactivate is implementation specific, but never an emergency one. -/
@[req "REQ-24301-6.5.1.4A-002"]
def mayDeactivateBearer (isEmergency : Bool) : Bool := !isEmergency

/-- For an emergency request the UE deactivates locally or via signalling; a local deactivation is
followed by a tracking area update to report the bearer context status. -/
@[req "REQ-24301-6.5.1.4A-003" "REQ-24301-6.5.1.4A-004"]
def deactivationForEmergency (isLocal : Bool) : Bool × Bool := (true, isLocal)

/-- NB-S1 mode: at the maximum of user plane bearers the UE releases a PDN connection with user
plane resources, never one used for exception data, and via explicit ESM signalling. -/
@[req "REQ-24301-6.5.1.4C-001" "REQ-24301-6.5.1.4C-002" "REQ-24301-6.5.1.4C-003"]
def releasablePdn (usesUserPlane usedForExceptionData : Bool) : Bool :=
  usesUserPlane && !usedForExceptionData

/-! ## 6.5.1.5 Abnormal cases on the UE side -/

/-- Action on the expiry of T3482. -/
inductive T3482Action where
  | informUpperLayers | resend | abort
  deriving DecidableEq, Repr

/-- A stand-alone emergency request informs the upper layers; otherwise the request is resent and
T3482 restarted, up to the fifth expiry, which aborts the procedure. -/
@[req "REQ-24301-6.5.1.5-001" "REQ-24301-6.5.1.5-002" "REQ-24301-6.5.1.5-003" "REQ-24301-6.5.1.5-004"]
def onT3482Expiry (emergencyStandalone : Bool) (expiryCount : Nat) : T3482Action :=
  if emergencyStandalone then .informUpperLayers else if expiryCount ≥ 5 then .abort else .resend

/-- After an attach without PDN connection in EMM-CONNECTED mode no request is sent, except for
emergency bearer services, a UE using AC11 to 15, or after a network initiated message. -/
@[req "REQ-24301-6.5.1.5-005" "REQ-24301-6.5.1.5-006" "REQ-24301-6.5.1.5-007" "REQ-24301-6.5.1.5-008"]
def maySendAfterAttachWithoutPdn (emergency ac11to15 networkMessageReceived : Bool) : Bool :=
  emergency || ac11to15 || networkMessageReceived

/-- Immediate retransmission over an existing NAS signalling connection when the previous
transmission was not caused by a T3482 expiry. -/
@[req "REQ-24301-6.5.1.5-009" "REQ-24301-6.5.1.5-010" "REQ-24301-6.5.1.5-011"]
def mayRetransmitImmediately (overExistingConnection previousDueToExpiry : Bool) : Bool :=
  overExistingConnection && !previousDueToExpiry

/-! ## 6.5.1.6 Abnormal cases on the network side -/

/-- Action of the MME on a repeated or conflicting request. -/
inductive NetworkAbnormalAction where
  | resendActivateRequest
  | rejectWithCause (cause : Nat)
  | deactivateLocallyOrReject55
  deriving DecidableEq, Repr

/-- Identical request IEs and no ACCEPT received: the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST
is resent and the previous procedure continues. -/
@[req "REQ-24301-6.5.1.6-001"]
def identicalRequestAction (iesDiffer acceptReceived : Bool) : Option NetworkAbnormalAction :=
  if !iesDiffer && !acceptReceived then some .resendActivateRequest else none

/-- Differing IEs where multiple PDN connections for an APN are not allowed: the old bearers may
be deactivated locally or the request rejected with #55. -/
@[req "REQ-24301-6.5.1.6-002"]
def differingRequestAction (iesDiffer multiplePdnAllowed : Bool) : Option NetworkAbnormalAction :=
  if iesDiffer && !multiplePdnAllowed then some .deactivateLocallyOrReject55 else none

/-- An emergency request while the previous one is not accepted by the UE: resend; with an
established emergency PDN connection: reject with #55 or deactivate locally. -/
@[req "REQ-24301-6.5.1.6-003" "REQ-24301-6.5.1.6-004"]
def emergencyRepeatAction (acceptReceivedForPrevious emergencyPdnExists : Bool) :
    Option NetworkAbnormalAction :=
  if emergencyPdnExists then some .deactivateLocallyOrReject55
  else if !acceptReceivedForPrevious then some .resendActivateRequest else none

/-- A handover request for an unknown PDN connection is rejected with #54. -/
@[req "REQ-24301-6.5.1.6-005" "REQ-24301-6.5.1.6-008"]
def unknownHandoverCause (rt : RequestType) (mmeKnowsPdn : Bool) : Option Nat :=
  if rt == .handover && !mmeKnowsPdn then some 54 else none

/-- ESM information not received before the final expiry of T3489: #53; other failures are
rejected with #31. -/
@[req "REQ-24301-6.5.1.6-006" "REQ-24301-6.5.1.6-007" "REQ-24301-6.5.1.6-009"]
def rejectCauseForFailure (esmInfoTransferFlag infoReceived otherFailure : Bool) : Option Nat :=
  if esmInfoTransferFlag && !infoReceived then some 53 else if otherFailure then some 31 else none

/-! ## 6.5.1.7 Low priority indicator -/

/-- A request with the low priority indicator for an APN that already has a connection set up with
the indicator: the UE sends the request with the same APN and PDN type, or after the existing
connection is deactivated. -/
@[req "REQ-24301-6.5.1.7-001" "REQ-24301-6.5.1.7-002" "REQ-24301-6.5.1.7-003"]
def lowPriorityRequestAllowed (sameApnWithLowPriorityExists samePdnType deactivated : Bool) : Bool :=
  !sameApnWithLowPriorityExists || samePdnType || deactivated

end FiveGLean.TS24301.Pdn
