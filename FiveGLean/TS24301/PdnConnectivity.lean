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
  | maPduToBeEstablished
  | maPduAlreadyEstablished
  | newEmergency
  | handoverFromNon3gpp
  | addAccessToWlanPdn
  | n1TransferNonEmergency
  | emergencyHandoverFromWlan
  | n1TransferEmergency
  | newRlos
  deriving DecidableEq, Repr

/-! ## 6.5.1.1 Initiation -/

/-- The request is for emergency bearer services, new or handed over. -/
def forEmergency (rt : RequestType) : Bool := rt == .emergency || rt == .handoverEmergency

/-- For emergency bearer services the MME does not check regional or subscription restrictions. -/
@[req "REQ-24301-6.5.1.1-001"]
def mmeChecksRestrictions (rt : RequestType) : Bool := !forEmergency rt

/-- No additional PDN connection for emergency bearer services while one exists. -/
@[req "REQ-24301-6.5.1.1-002"]
def mayRequestEmergencyPdn (hasEmergencyPdn : Bool) : Bool := !hasEmergencyPdn

/-- A UE attached for emergency bearer services requests no PDN connection to any other PDN. -/
@[req "REQ-24301-6.5.1.1-003"]
def mayRequestOtherPdn (attachedForEmergency : Bool) : Bool := !attachedForEmergency

/-- A UE attached for RLOS requests no additional PDN connection. -/
@[req "REQ-24301-6.5.1.1-004"]
def mayRequestAdditionalPdn (attachedForRlos : Bool) : Bool := !attachedForRlos

/-- A PDN connection that the UE requests on its own. -/
structure TriggeredRequest where
  pdnType : PdnType
  defaultApn : Bool
  deriving DecidableEq, Repr

/-- Device triggering: a non-IP PDN connection with the default APN. -/
@[req "REQ-24301-6.5.1.1-007"]
def deviceTriggeredRequest (supportsDeviceTriggering supportsNonIp indicationReceived : Bool) :
    Option TriggeredRequest :=
  if supportsDeviceTriggering && supportsNonIp && indicationReceived then
    some { pdnType := .nonIp, defaultApn := true }
  else none

/-- What the UE does to request connectivity to a PDN. -/
structure Initiation where
  sendsPdnConnectivityRequest : Bool
  startsT3482 : Bool
  state : PtiState
  mayIncludeApn : Bool
  deriving DecidableEq, Repr

/-- The UE sends the request, starts T3482 and enters PROCEDURE TRANSACTION PENDING; with the
ATTACH REQUEST it does not start T3482 and leaves the APN out. -/
@[req "REQ-24301-6.5.1.2-001" "REQ-24301-6.5.1.2-002"]
def initiation (withAttach : Bool) : Initiation :=
  { sendsPdnConnectivityRequest := true
    startsT3482 := !withAttach
    state := .pending
    mayIncludeApn := !withAttach }

/-- The APN is omitted in the attach case and for emergency and RLOS; the requested APN is
included for an additional PDN; with PAP or CHAP on the default APN the UE should include it. -/
@[req "REQ-24301-6.5.1.2-003" "REQ-24301-6.5.1.2-004" "REQ-24301-6.5.1.2-005"]
def includesApn (rt : RequestType) (withAttach specificApn papChap : Bool) : Bool :=
  if withAttach || forEmergency rt || rt == .rlos then false else specificApn || papChap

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
  | .maPduToBeEstablished => some .initialRequest
  | .maPduAlreadyEstablished => some .handover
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

def mayRequestHomeNetworkPrefix (haAddressRequested : Bool) : Bool := haAddressRequested

/-- ESM information transfer flag: set when the UE has ESM information to send after security. -/
def mayLimitEsmInformationTransfer (hasEsmInformation : Bool) : Bool := hasEsmInformation

/-- A UE supporting A/Gb or Iu mode indicates network requested bearer control support. -/
def indicatesNetworkRequestedBearerControl (supportsAGbOrIu : Bool) : Bool := supportsAGbOrIu

/-- Source of the PDU session ID associated with the PDN connection. -/
inductive PduSessionIdSource where
  | generated | fromExistingPduSession | fromExistingPdnConnection
  deriving DecidableEq, Repr

/-- What a "handover" request transfers. -/
inductive TransferredConnection where
  /-- An existing PDU session in 5GS. -/
  | n1PduSession
  /-- A user-plane resource of an already established MA PDU session. -/
  | establishedMaPdu
  /-- An existing PDN connection in a non-3GPP access connected to the EPC. -/
  | nonThreeGppEpc (pduSessionId : Option Nat) (emergency : Bool) (snssaiAndPlmn : Option (Nat × Nat))
  /-- Nothing that carries a PDU session ID. -/
  | none
  deriving DecidableEq, Repr

/-- What the UE does with the PDU session ID of the PDN connection being established. -/
structure PduSessionIdHandling where
  source : PduSessionIdSource
  associatedWithPdnConnection : Bool
  includedInProtocolConfigurationOptions : Bool
  /-- S-NSSAI and PLMN ID taken over from the existing connection. -/
  associatedSnssaiAndPlmn : Option (Nat × Nat) := Option.none
  deriving DecidableEq, Repr

/-- A UE supporting N1 mode: a new PDU session ID for "initial request" and "emergency"; for the
two handover request types the ID of the transferred session or connection, with the S-NSSAI and
PLMN ID of a non-emergency non-3GPP connection. -/
@[req "REQ-24301-6.5.1.2-022" "REQ-24301-6.5.1.2-025" "REQ-24301-6.5.1.2-026"
  "REQ-24301-6.5.1.2-027"]
def pduSessionIdHandling (supportsN1 : Bool) (rt : RequestType) (transferred : TransferredConnection) :
    Option PduSessionIdHandling :=
  if !supportsN1 then Option.none
  else if rt == .initialRequest || rt == .emergency then
    some { source := .generated, associatedWithPdnConnection := true,
           includedInProtocolConfigurationOptions := true }
  else if rt == .handover || rt == .handoverEmergency then
    match transferred with
    | .n1PduSession | .establishedMaPdu =>
      some { source := .fromExistingPduSession, associatedWithPdnConnection := true,
             includedInProtocolConfigurationOptions := true }
    | .nonThreeGppEpc (some _) emergency snssaiAndPlmn =>
      some { source := .fromExistingPdnConnection, associatedWithPdnConnection := true,
             includedInProtocolConfigurationOptions := true,
             associatedSnssaiAndPlmn := if emergency then Option.none else snssaiAndPlmn }
    | .nonThreeGppEpc Option.none _ _ | .none => Option.none
  else Option.none

/-- Selection of an HPLMN S-NSSAI for a new PDN connection. -/
structure SnssaiSelection where
  maySelect : Bool
  /-- The selected S-NSSAI in the protocol configuration options of the request. -/
  includedInRequest : Option Nat
  deriving DecidableEq, Repr

/-- Once the generated PDU session ID is included, the UE may select an HPLMN S-NSSAI after
evaluating URSP rules, and includes the one it selects. -/
@[req "REQ-24301-6.5.1.2-023" "REQ-24301-6.5.1.2-024"]
def snssaiSelection (handling : PduSessionIdHandling) (urspEvaluated : Bool)
    (selected : Option Nat) : SnssaiSelection :=
  let may := handling.source == .generated && handling.includedInProtocolConfigurationOptions &&
    urspEvaluated
  { maySelect := may, includedInRequest := if may then selected else Option.none }

/-- The two-octet length formats of QoS rules and QoS flow descriptions. -/
structure TwoOctetSupport where
  qosRules : Bool
  qosFlowDescriptions : Bool
  deriving DecidableEq, Repr

/-- The support indicator of each two-octet format that the UE can receive, for a UE supporting
N1 mode, and also for one that provides the PDU session ID while its N1 mode capability is
disabled. -/
@[req "REQ-24301-6.5.1.2-030" "REQ-24301-6.5.1.2-031"]
def twoOctetIndicators (supportsN1 providesPduIdWithN1Disabled : Bool) (receives : TwoOctetSupport) :
    TwoOctetSupport :=
  let applies := supportsN1 || providesPduIdWithN1Disabled
  { qosRules := applies && receives.qosRules
    qosFlowDescriptions := applies && receives.qosFlowDescriptions }

/-- Adding 3GPP access: the same APN as the PDN connection over WLAN. -/
def apnForAddedAccess (wlanApn : String) : String := wlanApn

/-- What the UE requests the PDN connection for, as far as UAS is concerned. -/
inductive UasPurpose where
  /-- A procedure for UAS services. -/
  | uasServices
  /-- A procedure for C2 communication after the completion of the attach procedure. -/
  | c2AfterAttach
  | other
  deriving DecidableEq, Repr

/-- Value of the service-level-AA payload type parameter. -/
inductive AaPayloadType where
  | uuaa | c2Authorization
  deriving DecidableEq, Repr

/-- A service-level-AA payload parameter with its type. -/
structure AaPayload where
  type : AaPayloadType
  value : List UInt8
  deriving DecidableEq, Repr

/-- The service-level-AA container with the length of two octets. -/
structure UasContainer where
  deviceId : String
  serverAddress : Option String
  payloads : List AaPayload
  deriving DecidableEq, Repr

/-- A UE supporting UAS services, for UAS services: the container holds the CAA-level UAV ID, the
USS address when the upper layers provide it, and the payloads. -/
@[req "REQ-24301-6.5.1.2-035" "REQ-24301-6.5.1.2-036" "REQ-24301-6.5.1.2-037"]
def uasServicesContainer (supportsUas : Bool) (purpose : UasPurpose) (caaLevelUavId : String)
    (ussAddress : Option String) (payloads : List AaPayload) : Option UasContainer :=
  if supportsUas && purpose == .uasServices then
    some { deviceId := caaLevelUavId, serverAddress := ussAddress, payloads := payloads }
  else none

/-- Payloads for UAS services: the UUAA payload when the upper layer provides it and the C2
authorization payload when C2 authorization is requested. -/
@[req "REQ-24301-6.5.1.2-038" "REQ-24301-6.5.1.2-039"]
def uasServicesPayloads (supportsUas : Bool) (purpose : UasPurpose) (uuaa : Option (List UInt8))
    (c2Requested : Bool) (c2 : List UInt8) : List AaPayload :=
  if supportsUas && purpose == .uasServices then
    (uuaa.map fun v => ({ type := .uuaa, value := v } : AaPayload)).toList ++
      (if c2Requested then [{ type := .c2Authorization, value := c2 }] else [])
  else []

/-- For C2 communication after attach: the CAA-level UAV ID and the C2 authorization payload. -/
@[req "REQ-24301-6.5.1.2-041" "REQ-24301-6.5.1.2-042" "REQ-24301-6.5.1.2-043"]
def c2AfterAttachContainer (supportsUas : Bool) (purpose : UasPurpose) (caaLevelUavId : String)
    (c2 : List UInt8) : Option UasContainer :=
  if supportsUas && purpose == .c2AfterAttach then
    some { deviceId := caaLevelUavId, serverAddress := none
           payloads := [{ type := .c2Authorization, value := c2 }] }
  else none

/-- ESM messages that carry protocol configuration options to the network. -/
inductive PcoMessage where
  | pdnConnectivityRequest | esmInformationResponse
  deriving DecidableEq, Repr

/-- Messages whose Extended protocol configuration options IE may carry the created
container. -/
@[req "REQ-24301-6.5.1.2-040" "REQ-24301-6.5.1.2-044"]
def uasContainerMessages (supportsUas : Bool) : UasPurpose → List PcoMessage
  | .uasServices =>
    if supportsUas then [.pdnConnectivityRequest, .esmInformationResponse] else []
  | .c2AfterAttach => if supportsUas then [.pdnConnectivityRequest] else []
  | .other => []

/-- A UE supporting ECS configuration provisioning may include the indicator in the PDN
CONNECTIVITY REQUEST. -/
@[req "REQ-24301-6.5.1.2-045"]
def mayIncludeEcsIndicator (supportsEcsProvisioning : Bool) (m : PcoMessage) : Bool :=
  supportsEcsProvisioning && m == .pdnConnectivityRequest

/-- A network access identifier (RFC 7542). -/
structure Nai where
  text : String
  deriving DecidableEq, Repr

/-- Secondary DN authentication over EPC in the PDN CONNECTIVITY REQUEST. -/
structure SdnaepcContent where
  includesSupportIndicator : Bool
  /-- The DN-specific identity that the UE may include. -/
  permittedDnIdentity : Option Nai
  deriving DecidableEq, Repr

/-- With the PDU session ID included, the UE includes the SDNAEPC support indicator and, for a new
non-emergency PDN connection with a DN, may include its DN-specific identity. -/
@[req "REQ-24301-6.5.1.2-046"]
def sdnaepcContent (supportsSecondaryAuth pduIdIncluded newNonEmergencyDnConnection : Bool)
    (dnIdentity : Nai) : SdnaepcContent :=
  let indicator := supportsSecondaryAuth && pduIdIncluded
  { includesSupportIndicator := indicator
    permittedDnIdentity :=
      if indicator && newNonEmergencyDnConnection then some dnIdentity else none }

/-- An established PDN connection, as far as URSP provisioning is concerned. -/
structure EstablishedPdn where
  sentUrspIndicator : Bool
  receivedUrspIndicator : Bool
  defaultBearerAssociatedWithUrspIndicators : Bool
  deriving DecidableEq, Repr

/-- Protocol configuration options according to clause 6.6.1.1 and the indicator. -/
structure UrspContent where
  /-- Messages that may carry the protocol configuration options. -/
  messages : List PcoMessage
  includesUrspIndicator : Bool
  deriving DecidableEq, Repr

/-- URSP provisioning in EPS: with the ATTACH REQUEST always; otherwise when the MME supports the
extended protocol configuration options and no established PDN connection covers URSP. -/
@[req "REQ-24301-6.5.1.2-047" "REQ-24301-6.5.1.2-048"]
def urspContent (supportsUrspInEps withAttach mmeSupportsEpco : Bool)
    (established : List EstablishedPdn) : Option UrspContent :=
  if !supportsUrspInEps then none
  else if withAttach then
    some { messages := [.pdnConnectivityRequest, .esmInformationResponse]
           includesUrspIndicator := true }
  else if mmeSupportsEpco && !established.any (fun p =>
      (p.sentUrspIndicator && p.receivedUrspIndicator) ||
        p.defaultBearerAssociatedWithUrspIndicators) then
    some { messages := [.pdnConnectivityRequest], includesUrspIndicator := true }
  else none

/-! ## 6.5.1.3 PDN connectivity accepted -/

/-- Selection of the requested APN by the MME. -/
inductive ApnChoice where
  | requested
  | defaultApn
  | emergencyApn
  /-- The statically configured PDN GW for unauthenticated UEs. -/
  | staticPdnGwForUnauthenticated
  | rlosApn
  deriving DecidableEq, Repr

/-- The choices open to the MME for the requested APN. -/
@[req "REQ-24301-6.5.1.3-001" "REQ-24301-6.5.1.3-002" "REQ-24301-6.5.1.3-003"]
def apnChoices (apnIncluded : Bool) (rt : RequestType)
    (unauthenticatedWithStaticPdnGw : Bool) : List ApnChoice :=
  match rt with
  | .emergency | .handoverEmergency =>
    if unauthenticatedWithStaticPdnGw then [.emergencyApn, .staticPdnGwForUnauthenticated]
    else [.emergencyApn]
  | .rlos => [.rlosApn]
  | _ => if apnIncluded then [.requested] else [.defaultApn]

/-- What the lower layers provide together with the PDN CONNECTIVITY REQUEST. -/
structure LocalGatewayValues where
  lgwAddress : Option (List UInt8)
  siptoLgwAddress : Option (List UInt8)
  lhnId : Option (List UInt8)
  deriving DecidableEq, Repr

/-- The kind of PDN connection established due to the request. -/
inductive LocalPdnKind where
  | lipa | siptoAtLocalNetwork | other
  deriving DecidableEq, Repr

/-- The local gateway fields of the EPS bearer context in the MME. -/
structure LocalGatewayContext where
  pgwAddress : Option (List UInt8)
  lhnId : Option (List UInt8)
  deriving DecidableEq, Repr

/-- The values that the MME stores in the EPS bearer context of a LIPA or SIPTO at the local
network PDN connection. -/
@[req "REQ-24301-6.5.1.3-004" "REQ-24301-6.5.1.3-005" "REQ-24301-6.5.1.3-006"]
def storeLocalGatewayValues (kind : LocalPdnKind) (v : LocalGatewayValues)
    (context : LocalGatewayContext) : LocalGatewayContext :=
  match kind with
  | .lipa => { context with pgwAddress := v.lgwAddress.or context.pgwAddress }
  | .siptoAtLocalNetwork =>
    { pgwAddress := v.siptoLgwAddress.or context.pgwAddress
      lhnId := v.lhnId.or context.lhnId }
  | .other => context

/-- Restriction of the IP version when both an IPv4 address and an IPv6 prefix are requested. -/
inductive IpRestriction where
  | ipv4Only | ipv6Only | singleAddressBearersOnly
  deriving DecidableEq, Repr

/-- What the MME does on the PDN CONNECTIVITY REQUEST when it accepts the connectivity. -/
structure AcceptedActions where
  initiatesDefaultBearerActivation : Bool
  /-- Connectivity type IE "the PDN connection is considered a LIPA PDN connection". -/
  connectivityTypeLipa : Bool
  /-- ESM cause in the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST. -/
  esmCause : Option Nat
  deriving DecidableEq, Repr

/-- On acceptance the MME starts the default EPS bearer context activation; for a LIPA PDN
connection it includes the Connectivity type IE subject to operator policy; a restriction of the
IP version of a dual stack request is told by the ESM cause. -/
@[req "REQ-24301-6.5.1.3-007" "REQ-24301-6.5.1.3-008" "REQ-24301-6.5.1.3-009"]
def onConnectivityAccepted (accepted consideredLipa operatorPolicyAllows : Bool)
    (requested : PdnType) (restriction : Option IpRestriction) : Option AcceptedActions :=
  if accepted then
    some
      { initiatesDefaultBearerActivation := true
        connectivityTypeLipa := consideredLipa && operatorPolicyAllows
        esmCause :=
          if requested == .ipv4v6 then
            restriction.map fun
              | .ipv4Only => 50
              | .ipv6Only => 51
              | .singleAddressBearersOnly => 52
          else none }
  else none

/-- A procedure transaction of the UE. -/
structure Transaction where
  pti : Nat
  state : PtiState
  t3482Running : Bool
  /-- The PTI is still assigned to the procedure. -/
  ptiAssigned : Bool
  deriving DecidableEq, Repr

/-- On receipt of the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST for its PTI the UE stops T3482
and enters PROCEDURE TRANSACTION INACTIVE, without releasing the PTI at once. -/
@[req "REQ-24301-6.5.1.3-012" "REQ-24301-6.5.1.3-013"]
def onActivateDefaultRequest (receivedPti : Nat) (t : Transaction) : Transaction :=
  if t.ptiAssigned && receivedPti == t.pti then
    { t with t3482Running := false, state := .inactive, ptiAssigned := true }
  else t

/-- Events that end a restriction of the PDN type. -/
inductive PdnTypeEvent where
  | registeredNewPlmn | switchedOff | usimRemoved | other
  deriving DecidableEq, Repr

/-- After "IPv4v6" was answered with "IPv4" and ESM cause #50: whether the UE may automatically
send another request to the same APN, or without APN as before, for the given PDN type. -/
@[req "REQ-24301-6.5.1.3-016" "REQ-24301-6.5.1.3-017" "REQ-24301-6.5.1.3-018"
  "REQ-24301-6.5.1.3-019"]
def mayAutoRequestAfterIpv4Only (requested selected : PdnType) (cause : Option Nat)
    (previousApn apn : Option String) (pdnType : PdnType) (since : List PdnTypeEvent) : Bool :=
  !(requested == .ipv4v6 && selected == .ipv4 && cause == some 50 && apn == previousApn &&
    pdnType != .ipv4 && !since.contains .registeredNewPlmn && !since.contains .switchedOff &&
    !since.contains .usimRemoved)

/-- The same for "IPv4v6" answered with "IPv6" and ESM cause #51. -/
@[req "REQ-24301-6.5.1.3-020" "REQ-24301-6.5.1.3-021" "REQ-24301-6.5.1.3-022"
  "REQ-24301-6.5.1.3-023"]
def mayAutoRequestAfterIpv6Only (requested selected : PdnType) (cause : Option Nat)
    (previousApn apn : Option String) (pdnType : PdnType) (since : List PdnTypeEvent) : Bool :=
  !(requested == .ipv4v6 && selected == .ipv6 && cause == some 51 && apn == previousApn &&
    pdnType != .ipv6 && !since.contains .registeredNewPlmn && !since.contains .switchedOff &&
    !since.contains .usimRemoved)

/-! ## 6.5.1.4A and 6.5.1.4C Maximum number of EPS bearer contexts -/

/-- At the maximum, no request is sent unless an active EPS bearer is deactivated. -/
@[req "REQ-24301-6.5.1.4A-001"]
def maySendRequestAtMaximum (maxReached deactivated : Bool) : Bool := !maxReached || deactivated

/-- The bearer to deactivate is implementation specific, but never an emergency one. -/
@[req "REQ-24301-6.5.1.4A-002"]
def mayDeactivateBearer (isEmergency : Bool) : Bool := !isEmergency

/-- How the UE deactivates an EPS bearer context. -/
inductive DeactivationMethod where
  | locally | explicitSignalling
  deriving DecidableEq, Repr

/-- The deactivation that makes room for an emergency EPS bearer context. -/
structure EmergencyDeactivation where
  method : DeactivationMethod
  /-- Tracking area updating to indicate the EPS bearer context status to the network. -/
  performsTauWithBearerContextStatus : Bool
  deriving DecidableEq, Repr

/-- To request an emergency EPS bearer context the UE deactivates locally or via signalling; after
a local deactivation it performs tracking area updating. -/
@[req "REQ-24301-6.5.1.4A-003" "REQ-24301-6.5.1.4A-004"]
def emergencyDeactivation (needsToDeactivate : Bool) (method : DeactivationMethod) :
    Option EmergencyDeactivation :=
  if needsToDeactivate then
    some { method := method, performsTauWithBearerContextStatus := method == .locally }
  else none

/-- What the upper layers request user-plane resources for. -/
inductive ResourceRequest where
  | exceptionData | otherPdnConnection
  deriving DecidableEq, Repr

/-- A PDN connection in NB-S1 mode. -/
structure NbPdn where
  hasUserPlaneResources : Bool
  usedForExceptionData : Bool
  deriving DecidableEq, Repr

/-- The release of a PDN connection for the request of the upper layers. -/
structure NbRelease where
  mandatory : Bool
  viaExplicitEsmSignalling : Bool
  deriving DecidableEq, Repr

/-- NB-S1 mode at the maximum of user plane bearers: the UE releases a PDN connection with user
plane resources for exception data reporting, never one used for exception data, and via explicit
ESM signalling. For other requests the release is a choice of the UE. -/
@[req "REQ-24301-6.5.1.4C-001" "REQ-24301-6.5.1.4C-002" "REQ-24301-6.5.1.4C-003"]
def nbS1Release (nbS1 maxReached : Bool) (request : ResourceRequest) (p : NbPdn) :
    Option NbRelease :=
  if nbS1 && maxReached && p.hasUserPlaneResources && !p.usedForExceptionData then
    some { mandatory := request == .exceptionData, viaExplicitEsmSignalling := true }
  else none

/-! ## 6.5.1.5 Abnormal cases on the UE side -/

/-- What the UE may choose for a failed stand-alone emergency request. -/
inductive EmergencyFallback where
  | informUpperLayers
  /-- Detach locally, if not detached already, and attempt an attach for emergency bearer
  services. -/
  | detachLocallyAndAttachForEmergency
  deriving DecidableEq, Repr

/-- What the UE does when T3482 expires. -/
structure T3482Actions where
  /-- One of these is chosen. -/
  emergencyOptions : List EmergencyFallback := []
  resendsRequest : Bool := false
  resetsAndRestartsT3482 : Bool := false
  abortsProcedure : Bool := false
  releasesPti : Bool := false
  newState : Option PtiState := none
  deriving DecidableEq, Repr

/-- The `expiry`-th expiry of T3482. The first expiry of a stand-alone emergency request leaves a
choice; otherwise the request is resent up to four times and the fifth expiry aborts. -/
@[req "REQ-24301-6.5.1.5-001" "REQ-24301-6.5.1.5-002" "REQ-24301-6.5.1.5-003"
  "REQ-24301-6.5.1.5-004"]
def onT3482Expiry (rt : RequestType) (standalone : Bool) (expiry : Nat) : T3482Actions :=
  if expiry == 1 && standalone && (rt == .emergency || rt == .handoverEmergency) then
    { emergencyOptions := [.informUpperLayers, .detachLocallyAndAttachForEmergency] }
  else if expiry < 5 then { resendsRequest := true, resetsAndRestartsT3482 := true }
  else { abortsProcedure := true, releasesPti := true, newState := some .inactive }

/-- While T3447 runs, a UE in EMM-CONNECTED mode that attached without PDN connection sends no
PDN CONNECTIVITY REQUEST except for emergency bearer services, with AC11 to 15, or after a network
initiated message. -/
@[req "REQ-24301-6.5.1.5-005" "REQ-24301-6.5.1.5-006" "REQ-24301-6.5.1.5-007"
  "REQ-24301-6.5.1.5-008"]
def maySendWhileT3447Runs (t3447Running emmConnected attachedWithoutPdn emergencyRequested
    configuredForAc11to15 networkSignallingReceived : Bool) : Bool :=
  !(t3447Running && emmConnected && attachedWithoutPdn) || emergencyRequested ||
    configuredForAc11to15 || networkSignallingReceived

/-- Collision with the release of the NAS signalling connection: the UE may retransmit at once and
restart T3482 when the procedure began over an existing connection and the previous transmission
did not follow a T3482 expiry. -/
@[req "REQ-24301-6.5.1.5-009" "REQ-24301-6.5.1.5-010" "REQ-24301-6.5.1.5-011"]
def mayRetransmitAndRestartT3482 (connectionReleasedBeforeCompletion startedOverExistingConnection
    previousTransmissionDueToExpiry : Bool) : Bool :=
  connectionReleasedBeforeCompletion && startedOverExistingConnection &&
    !previousTransmissionDueToExpiry

/-! ## 6.5.1.6 Abnormal cases on the network side -/

/-- Action of the MME on a repeated or conflicting request. -/
inductive NetworkAbnormalAction where
  /-- Resend the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST and continue the previous
  procedure. -/
  | resendActivateRequest
  /-- Deactivate the existing bearers without notification and proceed with the request. -/
  | deactivateLocallyAndProceed
  | reject (cause : Nat)
  deriving DecidableEq, Repr

/-- A request with the APN and PDN type of an existing PDN connection: the permitted actions. -/
@[req "REQ-24301-6.5.1.6-001" "REQ-24301-6.5.1.6-002"]
def onSameApnAndPdnTypeRequest (sameAsExisting iesDiffer acceptReceived
    multiplePdnAllowedForApn : Bool) : List NetworkAbnormalAction :=
  if !sameAsExisting then []
  else if !iesDiffer && !acceptReceived then [.resendActivateRequest]
  else if iesDiffer && !multiplePdnAllowedForApn then [.deactivateLocallyAndProceed, .reject 55]
  else []

/-- A further request with request type "emergency". -/
@[req "REQ-24301-6.5.1.6-003" "REQ-24301-6.5.1.6-004"]
def onRepeatedEmergencyRequest (rt : RequestType)
    (previousEmergencyRequestUnaccepted emergencyPdnExists : Bool) : List NetworkAbnormalAction :=
  if rt != .emergency then []
  else if emergencyPdnExists then [.reject 55, .deactivateLocallyAndProceed]
  else if previousEmergencyRequestUnaccepted then [.resendActivateRequest]
  else []

/-- Rejection of a handover request for a PDN connection, or an emergency PDN GW, that the MME
does not know. -/
@[req "REQ-24301-6.5.1.6-005" "REQ-24301-6.5.1.6-008"]
def handoverRejectCause (rt : RequestType) (mmeKnowsPdn mmeKnowsServingEmergencyPdnGw
    emergencyPdnGwConfigured : Bool) : Option Nat :=
  match rt with
  | .handover => if !mmeKnowsPdn then some 54 else none
  | .handoverEmergency =>
    if !mmeKnowsServingEmergencyPdnGw || !emergencyPdnGwConfigured then some 54 else none
  | _ => none

/-- Missing ESM information gives #53; an additional request of a UE attached for emergency bearer
services or for RLOS gives #31. -/
@[req "REQ-24301-6.5.1.6-006" "REQ-24301-6.5.1.6-007" "REQ-24301-6.5.1.6-009"]
def failureRejectCause (esmInfoTransferFlag esmInfoReceived finalExpiryOfT3489 additionalRequest
    attachedForEmergency attachedForRlos : Bool) : Option Nat :=
  if esmInfoTransferFlag && finalExpiryOfT3489 && !esmInfoReceived then some 53
  else if additionalRequest && (attachedForEmergency || attachedForRlos) then some 31
  else none

/-! ## 6.5.1.7 Low priority indicator -/

/-- Value of the low priority indicator. -/
inductive LowPriority where
  | configuredForNasLowPriority | notConfiguredForNasLowPriority
  deriving DecidableEq, Repr

/-- What the UE may do when the upper layers request a second connection to an APN. -/
inductive LowPriorityOption where
  /-- A request with the APN and PDN type of the existing connection. -/
  | sameApnAndPdnType (apn : String) (pdnType : PdnType)
  /-- A request with the same APN after the existing connection is deactivated. -/
  | sameApnAfterDeactivation (apn : String)
  deriving DecidableEq, Repr

/-- A connection made with the low priority indicator set, and a new request for its APN without
it: the UE chooses one of these. -/
@[req "REQ-24301-6.5.1.7-001" "REQ-24301-6.5.1.7-002" "REQ-24301-6.5.1.7-003"]
def lowPriorityOptions (existingApn : String) (existingPdnType : PdnType)
    (existingIndicator : LowPriority) (requestedApn : String)
    (requestedIndicator : LowPriority) : List LowPriorityOption :=
  if existingIndicator == .configuredForNasLowPriority &&
      requestedIndicator == .notConfiguredForNasLowPriority && requestedApn == existingApn then
    [.sameApnAndPdnType existingApn existingPdnType, .sameApnAfterDeactivation existingApn]
  else []

end FiveGLean.TS24301.Pdn
