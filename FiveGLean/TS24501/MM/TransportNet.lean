/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.TransportUe
import FiveGLean.TS24501.MM.RegReject

/-!
# TS 24.501 clauses 5.4.5.3.1 to 5.4.5.3.3: network-initiated NAS transport

Clause 5.4.5.3.1 (purpose) has no requirement IDs: it lists the cases a) to n) that
clause 5.4.5.3.2 refines. The sentences of 5.4.5.3.2 about the cases e) to l2) and m3)
(uplink payloads that the AMF did not forward) are formalized here by `notFwdMsg`, on top
of `NotFwd` and `DlNasTransport.sendBack` of `TransportCore.lean`. The 5GMM cause of each
case is linked to `NotFwd.cause` there.

* AMF side (5.4.5.3.2): `DlRequest` is what the AMF has to send to the UE; `DlEnv.build`
  sets the IEs of the DL NAS TRANSPORT for each case.
* UE side (5.4.5.3.3): `ueHandle` handles a received DL NAS TRANSPORT. It returns the
  updated 5GMM context and a list of `DlAct`: the forwarding to the 5GSM sublayer, the SMS
  stack, the location services application, the ME (steering of roaming, UE parameters
  update, UICC), the upper layers, the timers to stop, or the discard of the content with
  its reason. Every payload gets a delivery or a discard (`ueHandle_total` in the proofs).
  Facts that depend on layers outside the model (integrity and counter checks of the
  SOR and UE parameters update containers, parsed fields of those containers, the
  registration state of the other access) are input flags (`SorFacts`, `UpuFacts`,
  `DlFacts`); "may" choices are `UeCfg` fields.
-/

namespace FiveGLean.TS24501.MM.Transport

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24501.IE FiveGLean.TS24501.IE.Mm2
  FiveGLean.TS24501.IE.Common2 FiveGLean.TS24501.Msg FiveGLean.TS24007

/-! ## AMF: what is sent -/

/-- What the AMF has to transport to the UE (the cases of clause 5.4.5.3.1). -/
inductive DlRequest where
  /-- a): a 5GSM message from an SMF; `skipAllowed` is the N1 SM delivery skip allowed
  indication. -/
  | n1Sm (msg : Bytes) (psi : PduSessionIdentity2) (skipAllowed : Bool)
  /-- b): an SMS payload from an SMSF. -/
  | sms (payload : Bytes)
  /-- c): an LPP message with the LCS correlation identifier of the LMF. -/
  | lpp (payload : Bytes) (lcsCorrelation : Bytes)
  /-- c1): an SLPP message with the LCS correlation identifier of the LMF. -/
  | slpp (payload : Bytes) (lcsCorrelation : Bytes)
  /-- d): steering of roaming information from the UDM. -/
  | sor (info : Bytes)
  /-- g): a UE policy container from the PCF. -/
  | uePolicy (container : Bytes)
  /-- e) to f), h) to i1), l1), l2), m3): an uplink payload that was not forwarded. -/
  | notForwarded (reason : NotFwd) (ul : UlNasTransport) (backoff : Option BackoffTimer)
  /-- j): UE parameters update data from the UDM. -/
  | ueParamsUpdate (data : Bytes)
  /-- k): a location services message from a location services application. -/
  | lcsApp (payload : Bytes)
  /-- k): a location services message from an LMF with its routing information. -/
  | lcsLmf (payload : Bytes) (routing : Bytes)
  /-- l): a user data container from an SMF. -/
  | ciot (data : Bytes) (psi : PduSessionIdentity2)
  /-- m): a service-level-AA payload from the UAS-NF during UUAA-MM. -/
  | serviceAa (container : Bytes)
  /-- m1): event notification indicators for the upper layers. -/
  | eventNotification (indicators : List EventIndicator)
  /-- m2): a UPP-CMI container from an LMF with its routing information. -/
  | uppCmi (container : Bytes) (routing : Bytes)
  /-- n): several of the above. -/
  | multiple (items : List DlRequest)
  deriving Repr

/-- Facts and options of the AMF for the construction. -/
structure DlEnv where
  /-- The UE is in 5GMM-CONNECTED mode over the access of the message. -/
  connected : Bool := true
  /-- The UE set the "EventNotification" bit of the 5GMM capability IE to "Event
  notification supported" in its last REGISTRATION REQUEST. -/
  ueEventNotification : Bool := true
  /-- The AMF uses the "may" to re-send an SMS over the other access after a failed
  delivery. -/
  resendSms : Bool := true
  /-- The UE is registered over both 3GPP access and non-3GPP access. -/
  registeredBoth : Bool := true
  deriving Repr

namespace DlEnv

/-- The messages of single payloads, with the IEs of the case. -/
def plain (t : PayloadType) (b : Bytes) : DlNasTransport :=
  { payloadType := t, payload := plainContainer b }

/-- Case a): the PDU session ID, "N1 SM information" and the 5GSM message. The message is
sent for a 5GSM message without the N1 SM delivery skip allowed indication, or with it for a
UE in 5GMM-CONNECTED mode; otherwise (skip allowed, UE not connected) nothing is sent. -/
@[req "REQ-24501-5.4.5.3.2-001" "REQ-24501-5.4.5.3.2-002" "REQ-24501-5.4.5.3.2-003"
  "REQ-24501-5.4.5.3.2-004"]
def buildN1Sm (e : DlEnv) (msg : Bytes) (psi : PduSessionIdentity2) (skipAllowed : Bool) :
    Option DlNasTransport :=
  if skipAllowed && !e.connected then none
  else some { plain .n1SmInformation msg with psi := some psi }

/-- Case b): "SMS" and the SMS payload. -/
@[req "REQ-24501-5.4.5.3.2-005" "REQ-24501-5.4.5.3.2-006" "REQ-24501-5.4.5.3.2-007"]
def buildSms (payload : Bytes) : DlNasTransport := plain .sms payload

/-- After a failed delivery of the SMS over one access the AMF may re-send it over the other
access (an option of the AMF), when the UE is registered over both accesses. -/
@[req "REQ-24501-5.4.5.3.2-008" "REQ-24501-5.4.5.3.2-009"]
def resendAccess (e : DlEnv) (failedOn : FiveGLean.TS24501.MM.Access) :
    Option FiveGLean.TS24501.MM.Access :=
  if e.resendSms && e.registeredBoth then
    match failedOn with
    | .threeGpp => some .nonThreeGpp
    | .nonThreeGpp => some .threeGpp
  else none

/-- The access type selection for the SMS payload when the selection is required (clause
5.4.5.3.2 case b, item c): non-3GPP access when the UE is registered over both accesses, SMS over
NAS is allowed, the UE is in MICO mode, and it is in 5GMM-IDLE mode over 3GPP access and in
5GMM-CONNECTED mode over non-3GPP access; otherwise the AMF selects either access (`none`). -/
def smsAccess (bothAccesses smsOverNasAllowed mico idle3gpp connectedNon3gpp : Bool) :
    Option FiveGLean.TS24501.MM.Access :=
  if bothAccesses && smsOverNasAllowed && mico && idle3gpp && connectedNon3gpp
  then some .nonThreeGpp else none

/-- Case c): "LPP message container", the payload and the LCS correlation identifier in the
Additional information IE. -/
@[req "REQ-24501-5.4.5.3.2-010" "REQ-24501-5.4.5.3.2-011" "REQ-24501-5.4.5.3.2-012"
  "REQ-24501-5.4.5.3.2-013"]
def buildLpp (payload corr : Bytes) : DlNasTransport :=
  { plain .lpp payload with additionalInfo := some corr }

/-- Case c1): "SLPP message container", the payload and the LCS correlation identifier. -/
@[req "REQ-24501-5.4.5.3.2-014" "REQ-24501-5.4.5.3.2-015" "REQ-24501-5.4.5.3.2-016"
  "REQ-24501-5.4.5.3.2-017"]
def buildSlpp (payload corr : Bytes) : DlNasTransport :=
  { plain .slpp payload with additionalInfo := some corr }

/-- Case d): "SOR transparent container" and the steering of roaming information. -/
@[req "REQ-24501-5.4.5.3.2-018" "REQ-24501-5.4.5.3.2-019" "REQ-24501-5.4.5.3.2-020"]
def buildSor (info : Bytes) : DlNasTransport := plain .sorTransparent info

/-- Case g): "UE policy container" and the container of the PCF. -/
@[req "REQ-24501-5.4.5.3.2-032" "REQ-24501-5.4.5.3.2-033" "REQ-24501-5.4.5.3.2-034"]
def buildUePolicy (c : Bytes) : DlNasTransport := plain .uePolicy c

/-- Case j): "UE parameters update transparent container" and the UE parameters update data. -/
@[req "REQ-24501-5.4.5.3.2-082" "REQ-24501-5.4.5.3.2-083" "REQ-24501-5.4.5.3.2-084"]
def buildUpu (d : Bytes) : DlNasTransport := plain .ueParametersUpdate d

/-- Case k), from a location services application: "Location services message container"
and the payload. -/
@[req "REQ-24501-5.4.5.3.2-085" "REQ-24501-5.4.5.3.2-086" "REQ-24501-5.4.5.3.2-087"]
def buildLcsApp (payload : Bytes) : DlNasTransport := plain .locationServices payload

/-- Case k), from an LMF: as above with the routing information of the LMF in the
Additional information IE. -/
@[req "REQ-24501-5.4.5.3.2-088" "REQ-24501-5.4.5.3.2-089" "REQ-24501-5.4.5.3.2-090"
  "REQ-24501-5.4.5.3.2-091"]
def buildLcsLmf (payload routing : Bytes) : DlNasTransport :=
  { plain .locationServices payload with additionalInfo := some routing }

/-- Case l): the PDU session ID, "CIoT user data container" and the user data container. -/
@[req "REQ-24501-5.4.5.3.2-092" "REQ-24501-5.4.5.3.2-093" "REQ-24501-5.4.5.3.2-094"
  "REQ-24501-5.4.5.3.2-095"]
def buildCiot (data : Bytes) (psi : PduSessionIdentity2) : DlNasTransport :=
  { plain .ciotUserData data with psi := some psi }

/-- Case m): "service-level-AA container" with the service-level-AA payload (and payload
type) received from the UAS-NF. -/
@[req "REQ-24501-5.4.5.3.2-106" "REQ-24501-5.4.5.3.2-107"]
def buildServiceAa (container : Bytes) : DlNasTransport := plain .serviceLevelAa container

/-- Case m1): "Event notification" and the event notification indicator, only for a UE that
set the "EventNotification" bit to "Event notification supported". -/
@[req "REQ-24501-5.4.5.3.2-108" "REQ-24501-5.4.5.3.2-109" "REQ-24501-5.4.5.3.2-110"]
def buildEvent (e : DlEnv) (ind : List EventIndicator) : Option DlNasTransport :=
  if e.ueEventNotification then
    some { payloadType := .eventNotification, payload := .events ind }
  else none

/-- Case m2): "UPP-CMI container", the container and the routing information of the LMF. -/
@[req "REQ-24501-5.4.5.3.2-111" "REQ-24501-5.4.5.3.2-112" "REQ-24501-5.4.5.3.2-113"
  "REQ-24501-5.4.5.3.2-114"]
def buildUpp (c routing : Bytes) : DlNasTransport :=
  { plain .uppCmi c with additionalInfo := some routing }

end DlEnv

/-! ## AMF: uplink payloads that were not forwarded -/

/-- How the Back-off timer value IE is used in a case. -/
inductive BackoffUse where
  | required
  | optional
  | absent
  deriving Repr, DecidableEq

namespace NotFwd

/-- Cases f), h4), h6) and l2) include the Back-off timer value IE; for e) with #91 the UE
uses it "if any"; for f) with T3447 congestion control the AMF may include it (clause
5.4.5.2.4; for CIoT user data, case l2, it always does, see `backoffUseFor`); the other cases
do not use it. -/
@[req "REQ-24501-5.4.5.3.2-031" "REQ-24501-5.4.5.3.2-060" "REQ-24501-5.4.5.3.2-071"]
def backoffUse : NotFwd → BackoffUse
  | .routing true => .optional
  | .congestion .t3447 => .optional
  | .congestion _ => .required
  | .maxUesSlice => .required
  | .outsideNsAoS => .required
  | _ => .absent

/-- How the Back-off timer value IE is used for a payload container type: the T3447 congestion
control reply is optional for a 5GSM message but always includes it for CIoT user data (case l2,
clause 5.4.5.2.4). -/
def backoffUseFor (n : NotFwd) (t : PayloadType) : BackoffUse :=
  match n, t with
  | .congestion .t3447, .ciotUserData => .required
  | _, _ => n.backoffUse

/-- The Back-off timer value IE of the message: only for the cases that use it. -/
def backoffIe (n : NotFwd) (t : PayloadType) (b : Option BackoffTimer) : Option BackoffTimer :=
  if n.backoffUseFor t == .absent then none else b

/-- The payload container types that a case admits for the returned payload: a 5GSM message
for the cases of 5GSM messages (and "CIoT user data container" for the congestion case l2), a CIoT user data container
for l1), a UPP-CMI container for m3). -/
def admits : NotFwd → PayloadType → Bool
  | .ciotRouting, t => t == .ciotUserData
  | .uppNotAuthorized, t => t == .uppCmi
  | .congestion _, t => t == .n1SmInformation || t == .ciotUserData
  | _, t => t == .n1SmInformation

/-- Cases e) to i1) and l1), l2) include the PDU session ID; m3) does not. -/
def includesPsi : NotFwd → Bool
  | .uppNotAuthorized => false
  | _ => true

end NotFwd

/-- The DL NAS TRANSPORT of the cases e) to l2) and m3) of clause 5.4.5.3.2: the payload
container type and the payload container of the returned uplink message, the PDU session ID
(not for m3), the 5GMM cause of the case (#90 or #91, #22, #67 or #69, #65, #92, #90, #90,
#69, #79, #69, #28, #78, #90, #22/#67/#69, #94) and the Back-off timer value IE where the
case includes it. `none` when the payload type does not fit the case, a PDU session ID is
missing, or a required back-off timer is not given. -/
@[req "REQ-24501-5.4.5.3.2-022" "REQ-24501-5.4.5.3.2-023" "REQ-24501-5.4.5.3.2-024"
  "REQ-24501-5.4.5.3.2-027" "REQ-24501-5.4.5.3.2-028" "REQ-24501-5.4.5.3.2-029"
  "REQ-24501-5.4.5.3.2-036" "REQ-24501-5.4.5.3.2-037" "REQ-24501-5.4.5.3.2-038"
  "REQ-24501-5.4.5.3.2-041" "REQ-24501-5.4.5.3.2-042" "REQ-24501-5.4.5.3.2-043"
  "REQ-24501-5.4.5.3.2-046" "REQ-24501-5.4.5.3.2-047" "REQ-24501-5.4.5.3.2-048"
  "REQ-24501-5.4.5.3.2-051" "REQ-24501-5.4.5.3.2-052" "REQ-24501-5.4.5.3.2-053"
  "REQ-24501-5.4.5.3.2-056" "REQ-24501-5.4.5.3.2-057" "REQ-24501-5.4.5.3.2-058"
  "REQ-24501-5.4.5.3.2-062" "REQ-24501-5.4.5.3.2-063" "REQ-24501-5.4.5.3.2-064"
  "REQ-24501-5.4.5.3.2-067" "REQ-24501-5.4.5.3.2-068" "REQ-24501-5.4.5.3.2-069"
  "REQ-24501-5.4.5.3.2-073" "REQ-24501-5.4.5.3.2-074" "REQ-24501-5.4.5.3.2-075"
  "REQ-24501-5.4.5.3.2-078" "REQ-24501-5.4.5.3.2-079" "REQ-24501-5.4.5.3.2-080"
  "REQ-24501-5.4.5.3.2-097" "REQ-24501-5.4.5.3.2-098" "REQ-24501-5.4.5.3.2-099"
  "REQ-24501-5.4.5.3.2-102" "REQ-24501-5.4.5.3.2-103" "REQ-24501-5.4.5.3.2-104"
  "REQ-24501-5.4.5.3.2-116" "REQ-24501-5.4.5.3.2-117" "REQ-24501-5.4.5.3.2-105"]
def notFwdMsg (n : NotFwd) (ul : UlNasTransport) (backoff : Option BackoffTimer) :
    Option DlNasTransport :=
  if !n.admits ul.payloadType || (n.includesPsi && ul.info.psi.isNone) ||
      (n.backoffUseFor ul.payloadType == .required && (n.backoffIe ul.payloadType backoff).isNone) then none
  else
    let m := DlNasTransport.sendBack n ul (n.backoffIe ul.payloadType backoff)
    some (if n.includesPsi then m else { m with psi := none })

/-! ## AMF: the single payload messages and "Multiple payloads" -/

/-- The entry of "Multiple payloads" for a DL NAS TRANSPORT: its payload container type,
the optional IEs of the case (PDU session ID, additional information, 5GMM cause, back-off
timer value, with the IEIs of table 9.11.3.39.1) and the contents. -/
def DlNasTransport.toEntry (m : DlNasTransport) : PayloadEntry where
  type := m.payloadType
  optionals :=
    (m.psi.map fun p => (⟨0x12, p.encode⟩ : OptionalIe)).toList ++
    (m.additionalInfo.map fun a => (⟨0x24, a⟩ : OptionalIe)).toList ++
    (m.cause.map fun c => (⟨0x58, [c.value]⟩ : OptionalIe)).toList ++
    (m.backoff.map fun t => (⟨0x37, t.encode⟩ : OptionalIe)).toList
  contents := m.payload.encode

namespace DlEnv

/-- The DL NAS TRANSPORT for a request of one payload type; `none` when nothing is to be
sent (cases a) and m1) conditions, a not forwarded payload that does not fit its case) or
for a nested "multiple" request. -/
def buildSingle (e : DlEnv) : DlRequest → Option DlNasTransport
  | .n1Sm msg psi skip => e.buildN1Sm msg psi skip
  | .sms p => some (buildSms p)
  | .lpp p c => some (buildLpp p c)
  | .slpp p c => some (buildSlpp p c)
  | .sor i => some (buildSor i)
  | .uePolicy c => some (buildUePolicy c)
  | .notForwarded n ul b => notFwdMsg n ul b
  | .ueParamsUpdate d => some (buildUpu d)
  | .lcsApp p => some (buildLcsApp p)
  | .lcsLmf p r => some (buildLcsLmf p r)
  | .ciot d psi => some (buildCiot d psi)
  | .serviceAa c => some (buildServiceAa c)
  | .eventNotification ind => e.buildEvent ind
  | .uppCmi c r => some (buildUpp c r)
  | .multiple _ => none

/-- Case n): "Multiple payloads"; each entry is built as for the cases a) to m3), with its
type, contents and optional IEs. All items must be buildable single payloads. -/
@[req "REQ-24501-5.4.5.3.2-119" "REQ-24501-5.4.5.3.2-120" "REQ-24501-5.4.5.3.2-121"
  "REQ-24501-5.4.5.3.2-122"]
def buildMultiple (e : DlEnv) (items : List DlRequest) : Option DlNasTransport :=
  match items.mapM e.buildSingle with
  | some ms => some { payloadType := .multiplePayloads, payload := .multiple (ms.map DlNasTransport.toEntry) }
  | none => none

/-- The DL NAS TRANSPORT that the AMF sends for a request. -/
def build (e : DlEnv) : DlRequest → Option DlNasTransport
  | .multiple items => e.buildMultiple items
  | r => e.buildSingle r

end DlEnv

/-! ## UE: inputs and outputs -/

/-- The indication that the UE passes to the 5GSM sublayer with a 5GSM message that was not
forwarded (clause 5.4.5.3.3 case g) and g1)). -/
inductive SmInd where
  | congestionDnn
  | restrictedServiceArea
  | maxPduSessions
  | congestionSnssaiDnn
  | congestionSnssai
  | plmnNotAllowedAtLocation
  | routingFailure
  | dnnNotSupported
  | insufficientUserPlane
  | uasNotAllowed
  | unexpectedCause
  deriving Repr, DecidableEq

/-- Why the UE discards the content of a DL NAS TRANSPORT. -/
inductive DiscardReason where
  /-- The SOR transparent container failed the integrity check or the SOR counter check. -/
  | sorCheckFailed
  /-- The UE parameters update container failed the integrity check or the counter check. -/
  | upuCheckFailed
  /-- A 5GMM cause IE came with a payload container type that has no case for it. -/
  | causeNotExpected
  /-- "Multiple payloads" without payload container entries. -/
  | emptyMultiple
  /-- An entry of "Multiple payloads" with the type "Multiple payloads". -/
  | nestedMultiple
  deriving Repr, DecidableEq

/-- The timers of the 5GSM sublayer that are stopped when a PDU session establishment gets
its answer. -/
inductive BackoffKey where
  | t3396 (dnn : Option Dnn)
  | t3584 (dnn : Option Dnn) (snssai : Option SNssai)
  | t3585 (snssai : Option SNssai)
  deriving Repr, DecidableEq

/-- Parsed facts of a SOR transparent container (the checks are done by the security
layer; the fields are read from the container). -/
structure SorFacts where
  /-- The container passes the integrity check and the SOR counter check. -/
  checksPass : Bool := true
  /-- The list type is "PLMN ID and access technology list" (otherwise "secured packet"). -/
  plmnList : Bool := true
  /-- A list of preferred PLMN/access technology combinations is provided. -/
  listProvided : Bool := true
  hasSnpnSi : Bool := false
  hasSnpnSiLs : Bool := false
  /-- SOR-CMCI present in plain text with "Store SOR-CMCI in ME". -/
  storeCmci : Bool := false
  ackRequested : Bool := false
  /-- The UICC returned status bytes that it received the secured packet successfully. -/
  uiccOk : Bool := false
  deriving Repr, DecidableEq

/-- Parsed facts of a UE parameters update transparent container and of the UE. -/
structure UpuFacts where
  checksPass : Bool := true
  /-- The UE supports UE parameters update header protection and the list includes the
  "protected UE parameters update header information" data set. -/
  protectedHeader : Bool := false
  routingIndicatorData : Bool := false
  defaultNssaiData : Bool := false
  disasterData : Bool := false
  meRoutingIndicatorData : Bool := false
  ackRequested : Bool := false
  regRequested : Bool := false
  uiccOk : Bool := false
  /-- The ME receives a REFRESH command from the UICC. -/
  refresh : Bool := false
  /-- The UE used the old default configured NSSAI to create the requested NSSAI and has
  an allowed NSSAI with S-NSSAIs missing from the new default configured NSSAI. -/
  oldDefaultNssaiUsed : Bool := false
  registered3gpp : Bool := false
  registeredNon3gpp : Bool := false
  /-- Registered over both accesses to the same PLMN or SNPN. -/
  sameNet : Bool := false
  emergency3gpp : Bool := false
  emergencyNon3gpp : Bool := false
  deriving Repr, DecidableEq

/-- Facts about the DL NAS TRANSPORT, the UE and the 5GSM sublayer. -/
structure DlFacts where
  /-- The access the message is received over. -/
  access : FiveGLean.TS24501.MM.Access := .threeGpp
  /-- Received via a 5G PLMN/access technology combination with specific satellite
  features. -/
  satelliteFeatures : Bool := false
  /-- The access technology is satellite NG-RAN (otherwise NG-RAN with satellite features). -/
  satelliteNgRan : Bool := false
  singleRegistration : Bool := false
  /-- The UE is not registering or has not registered to the same PLMN over non-3GPP
  access. -/
  notSamePlmnOtherAccess : Bool := true
  /-- The current geographical location, if known. -/
  location : Option Bytes := none
  /-- The DNN and S-NSSAI that the UE provided in the establishment of the PDU session of the
  message, if the PDU session is being established. -/
  provided : Option (Option Dnn × Option SNssai) := none
  sor : SorFacts := {}
  upu : UpuFacts := {}
  deriving Repr

/-- The "may" and implementation choices of the UE. -/
structure UeCfg where
  /-- The ME and UE capabilities that the SOR acknowledgement reports. -/
  sorEnv : UeBuildEnv

/-- The steps of the re-registration after a UE parameters update. -/
inductive ReReg where
  /-- C1) of case i) or iv): over 3GPP access. -/
  | via3gpp
  /-- C2): over non-3GPP access. -/
  | viaNon3gpp
  /-- C3) of case i): non-3GPP access with emergency services ongoing. -/
  | viaNon3gppAfterEmergency
  /-- C3) of case iv): both accesses to the same SNPN. -/
  | viaBoth
  deriving Repr, DecidableEq

/-- What the UE does with a received DL NAS TRANSPORT. -/
inductive DlAct where
  | stopT3346
  | toSms (payload : Bytes)
  | toLcs (type : PayloadType) (content : Bytes) (routing : Option Bytes)
  | lcsNotAuthorized
  | to5gsm (psi : Option PduSessionIdentity2) (msg : Bytes)
  | to5gsmNotFwd (ind : SmInd) (psi : Option PduSessionIdentity2) (msg : Bytes)
      (backoff : Option BackoffTimer)
  | stopTimers (keys : List BackoffKey)
  | uePolicy (container : Bytes)
  | upperLayers (type : PayloadType) (content : Bytes)
  /-- Case la): the CIoT user data was not forwarded due to an unexpected cause (to the upper
  layer, with the user data). -/
  | ciotUnexpectedCause (data : Bytes)
  | eventNotification (ind : List EventIndicator)
  -- steering of roaming (d)
  | sorStoreCounter
  | sorReplacePlmnList
  | sorSmsToUicc
  | sorReplaceSnpnSi
  | sorStoreCmci
  | sorReplaceSnpnSiLs
  | sorAck (support : SorSupport)
  | sorAnnexC
  -- UE parameters update (i)
  | upuStoreCounter
  | upuUseProtectedHeader
  | upuUseContainerHeader
  | upuSmsToUicc
  | upuAck
  | upuReplaceDefaultNssai
  /-- Delete the stored disaster roaming indications (enabled, applicability of the
  PLMN list, EPS) and store those of the UE parameters update data set. -/
  | upuStoreDisasterInfo
  | upuSetRoutingIndicator
  /-- Re-registration over one access after a REFRESH: `deleteGuti` is `true` when the 5G-GUTI
  is deleted right after the de-registration over this access, `false` when the deletion waits
  for the de-registration over the other access (`upuDeleteGutiAfterBoth`). -/
  | upuReRegistration (plan : ReReg) (deleteGuti : Bool)
  /-- The 5G-GUTI is deleted once the de-registrations over both accesses to the same PLMN or
  SNPN have completed. -/
  | upuDeleteGutiAfterBoth
  | upuMobilityRegistrationWhenIdle
  -- 5GMM
  | mobilityRegistrationNow
  | noUlTransportOfData
  | storeForbidden (l : Reg.Reject.ForbiddenList) (id : Bytes) (location : Option Bytes)
  | startLocationTimer
  | plmnSelection
  /-- Single-registration mode after cause #78: the EPS update status is set (to EU3 roaming not
  allowed). -/
  | epsUpdateStatusSet
  /-- Single-registration mode after cause #78: the 4G-GUTI, the last visited registered TAI,
  the TAI list and the eKSI are deleted. -/
  | epsDeleteIdentities
  /-- Single-registration mode after cause #78: the UE enters the state EMM-DEREGISTERED. -/
  | enterEmmDeregistered
  | discard (why : DiscardReason)
  deriving Repr, DecidableEq

namespace DlAct

/-- The action hands a payload over to an entity. -/
def isDelivery : DlAct → Bool
  | toSms _ | toLcs _ _ _ | lcsNotAuthorized | to5gsm _ _ | to5gsmNotFwd _ _ _ _
  | uePolicy _ | upperLayers _ _ | ciotUnexpectedCause _ | eventNotification _ | sorAnnexC | upuAck
  | upuSmsToUicc | upuReplaceDefaultNssai | upuStoreDisasterInfo | upuSetRoutingIndicator
  | upuMobilityRegistrationWhenIdle | upuReRegistration _ _ | upuStoreCounter => true
  | _ => false

def isDiscard : DlAct → Bool
  | discard _ => true
  | _ => false

end DlAct

/-- The timers T3396, T3584 and T3585 that are stopped for the DNN and S-NSSAI that the UE
provided (or their absence): four combinations, one rule. -/
@[req "REQ-24501-5.4.5.3.3-053" "REQ-24501-5.4.5.3.3-054" "REQ-24501-5.4.5.3.3-055"
  "REQ-24501-5.4.5.3.3-056"]
def timersToStop (dnn : Option Dnn) (snssai : Option SNssai) : List BackoffKey :=
  [.t3396 dnn, .t3584 dnn snssai, .t3585 snssai]

/-- The back-off timer value is ignored for cause #90 (and for the causes whose case
does not mention it). -/
def SmInd.usesBackoff : SmInd → Bool
  | .congestionDnn | .congestionSnssaiDnn | .congestionSnssai | .dnnNotSupported => true
  | _ => false

namespace Ue

open FiveGLean.TS24501.MM

/-- The 5GSM indication of a 5GMM cause of case g); causes other than the listed ones are
unexpected (case g1)). The satellite flag decides cause #78. -/
@[req "REQ-24501-5.4.5.3.3-018"]
def indOf (satelliteFeatures : Bool) (c : MmCause) : SmInd :=
  match c.value.toNat with
  | 22 => .congestionDnn
  | 28 => .restrictedServiceArea
  | 65 => .maxPduSessions
  | 67 => .congestionSnssaiDnn
  | 69 => .congestionSnssai
  | 78 => if satelliteFeatures then .plmnNotAllowedAtLocation else .unexpectedCause
  | 90 => .routingFailure
  | 91 => .dnnNotSupported
  | 92 => .insufficientUserPlane
  | 79 => .uasNotAllowed
  | _ => .unexpectedCause

/-- The bytes of a plain payload container (empty for the structured ones). -/
def plainBytes : PayloadContainer → Bytes
  | .plain b => b.bytes
  | _ => []

/-- The message of case g) and g1): the indication with the 5GSM message and, for the
causes whose case mentions it, the back-off timer value. -/
@[req "REQ-24501-5.4.5.3.3-027"]
def notFwdAct (f : DlFacts) (m : DlNasTransport) (c : MmCause) : DlAct :=
  let ind := indOf f.satelliteFeatures c
  .to5gsmNotFwd ind m.psi (match m.payload with | .plain b => b.bytes | _ => [])
    (if ind.usesBackoff then m.backoff else none)

/-- Cause #28: state 5GMM-REGISTERED.NON-ALLOWED-SERVICE (only applicable to 3GPP access) and,
over 3GPP access, the registration procedure for mobility and periodic registration update
without waiting for the release of the N1 NAS signalling connection. -/
def restrictedArea (f : DlFacts) (u : UeMm) : UeMm × List DlAct :=
  match f.access with
  | .threeGpp => (u.modAcc .threeGpp (fun d => { d with state := .registered .nonAllowedService }), [.mobilityRegistrationNow])
  | .nonThreeGpp => (u, [])

/-- The data of the access after cause #78: 5U3, last visited registered TAI and TAI list
deleted, 5G-GUTI and ngKSI deleted unless registered to the same PLMN over the other access,
state 5GMM-DEREGISTERED.PLMN-SEARCH. -/
def locUpd (f : DlFacts) (d : AccessData) : AccessData :=
  let d1 := Reg.Reject.delTai (Reg.Reject.set5U3 d)
  let d2 := if f.notSamePlmnOtherAccess then Reg.Reject.delGutiKsi d1 else d1
  { d2 with state := .deregistered .plmnSearch }

/-- Cause #78 from a PLMN/access technology combination with specific satellite features:
5U3, delete the last visited registered TAI and TAI list (and, if not registered to the same
PLMN over non-3GPP access, the equivalent PLMNs, 5G-GUTI and ngKSI), store the PLMN or the
PLMN/access technology combination with the location, start the timer, enter
5GMM-DEREGISTERED.PLMN-SEARCH and select a PLMN; in single-registration mode the EPS side
is reset too; no UL NAS TRANSPORT of the data types of 5.4.5.2.1 any more. -/
@[req "REQ-24501-5.4.5.3.3-019" "REQ-24501-5.4.5.3.3-020" "REQ-24501-5.4.5.3.3-021"
  "REQ-24501-5.4.5.3.3-022" "REQ-24501-5.4.5.3.3-023" "REQ-24501-5.4.5.3.3-024"
  "REQ-24501-5.4.5.3.3-025" "REQ-24501-5.4.5.3.3-026"]
def notAllowedAtLocation (f : DlFacts) (u : UeMm) : UeMm × List DlAct :=
  let u1 := u.modAcc f.access (locUpd f)
  let u2 := if f.notSamePlmnOtherAccess then { u1 with ePlmns := [] } else u1
  let l := if f.satelliteNgRan then Reg.Reject.ForbiddenList.plmnNotAllowedAtLocation
    else Reg.Reject.ForbiddenList.lspPlmnNotAllowedAtLocation
  (u2, [.noUlTransportOfData, .storeForbidden l u.servingNet f.location, .startLocationTimer,
        .plmnSelection] ++ (if f.singleRegistration then [.epsUpdateStatusSet, .epsDeleteIdentities, .enterEmmDeregistered] else []))

/-- Cases l) and la): CIoT user data that the AMF did not forward. The causes #22, #67, #69 and
#90 pass the 5GSM indication with the user data, the PDU session ID and (for #22, #67, #69) the
back-off timer value to the 5GSM sublayer; any other cause passes an indication of an unexpected
cause with the user data to the upper layer. There are no other effects: causes #28 and #78 do
not change the 5GMM state here. -/
def ciotNotFwdAct (m : DlNasTransport) (c : MmCause) : DlAct :=
  match c.value.toNat with
  | 22 | 67 | 69 | 90 =>
    let ind := indOf false c
    .to5gsmNotFwd ind m.psi (plainBytes m.payload) (if ind.usesBackoff then m.backoff else none)
  | _ => .ciotUnexpectedCause (plainBytes m.payload)

/-- Case g) and g1): a 5GSM message that the AMF did not forward. -/
def n1SmWithCause (f : DlFacts) (u : UeMm) (m : DlNasTransport) (c : MmCause) :
    UeMm × List DlAct :=
  let a := notFwdAct f m c
  match indOf f.satelliteFeatures c with
  | .restrictedServiceArea => let r := restrictedArea f u; (r.1, a :: r.2)
  | .plmnNotAllowedAtLocation => let r := notAllowedAtLocation f u; (r.1, a :: r.2)
  | _ => (u, [a])

/-- Case d): steering of roaming information. -/
@[req "REQ-24501-5.4.5.3.3-005" "REQ-24501-5.4.5.3.3-006" "REQ-24501-5.4.5.3.3-007"
  "REQ-24501-5.4.5.3.3-008" "REQ-24501-5.4.5.3.3-009" "REQ-24501-5.4.5.3.3-010"
  "REQ-24501-5.4.5.3.3-011" "REQ-24501-5.4.5.3.3-012" "REQ-24501-5.4.5.3.3-016"
  "REQ-24501-5.4.5.3.3-017"]
def sorActs (cfg : UeCfg) (s : SorFacts) : List DlAct :=
  if !s.checksPass then [.discard .sorCheckFailed, .sorAnnexC]
  else
    [.sorStoreCounter] ++
    (if !s.plmnList then [.sorSmsToUicc] else if s.listProvided then [.sorReplacePlmnList] else []) ++
    (if s.hasSnpnSi then [.sorReplaceSnpnSi] else []) ++
    (if s.storeCmci then [.sorStoreCmci] else []) ++
    (if s.hasSnpnSiLs then [.sorReplaceSnpnSiLs] else []) ++
    (if s.ackRequested && (s.plmnList || s.uiccOk) then [.sorAck cfg.sorEnv.sorSupport] else []) ++
    [.sorAnnexC]

/-- The re-registration plan of C1) to C3) of case i), for a REFRESH with "re-registration
requested": each access that the UE is registered over has its own procedure (C1 over 3GPP
access, C2 or C3 over non-3GPP access). When the UE is registered over both accesses to the same
PLMN or SNPN, the 5G-GUTI is deleted only after the de-registrations over both accesses
(`upuDeleteGutiAfterBoth`); otherwise right after the de-registration of the access. -/
def reRegPlanI (p : UpuFacts) : List DlAct :=
  let defer := p.registered3gpp && p.registeredNon3gpp && p.sameNet
  (if p.registered3gpp then [DlAct.upuReRegistration .via3gpp (!defer)] else []) ++
  (if p.registeredNon3gpp then
    [DlAct.upuReRegistration (if p.emergencyNon3gpp then .viaNon3gppAfterEmergency else .viaNon3gpp) (!defer)]
   else []) ++
  (if defer then [DlAct.upuDeleteGutiAfterBoth] else [])

/-- The re-registration plan of C1) to C3) of case iv). -/
def reRegPlanIv (p : UpuFacts) : Option DlAct :=
  if p.registered3gpp && p.registeredNon3gpp then
    (if p.sameNet then some (.upuReRegistration .viaBoth true) else none)
  else if p.registered3gpp then some (.upuReRegistration .via3gpp true)
  else if p.registeredNon3gpp then some (.upuReRegistration .viaNon3gpp true)
  else none

/-- Data set i): routing indicator update data. -/
def upuI (p : UpuFacts) : List DlAct :=
  if p.routingIndicatorData then
    [.upuSmsToUicc] ++ (if p.ackRequested && p.uiccOk then [.upuAck] else []) ++
    (if p.refresh && p.regRequested then reRegPlanI p else [])
  else []

/-- Data set ii): default configured NSSAI update data. -/
def upuIi (p : UpuFacts) : List DlAct :=
  if p.defaultNssaiData then
    (if p.ackRequested && !p.routingIndicatorData then [.upuAck] else []) ++
    [.upuReplaceDefaultNssai] ++
    (if (p.regRequested && !p.routingIndicatorData) || (!p.routingIndicatorData && p.oldDefaultNssaiUsed)
      then [.upuMobilityRegistrationWhenIdle] else [])
  else []

/-- Data set iii): disaster roaming information update data. -/
def upuIii (p : UpuFacts) : List DlAct :=
  if p.disasterData then
    (if p.ackRequested && !p.routingIndicatorData && !p.defaultNssaiData then [.upuAck] else []) ++
    [.upuStoreDisasterInfo] ++
    (if p.regRequested && !p.routingIndicatorData then [.upuMobilityRegistrationWhenIdle] else [])
  else []

/-- Data set iv): ME routing indicator update data. -/
def upuIv (p : UpuFacts) : List DlAct :=
  if p.meRoutingIndicatorData then
    (if p.ackRequested && !p.defaultNssaiData then [.upuAck] else []) ++
    [.upuSetRoutingIndicator] ++
    (if p.regRequested then (reRegPlanIv p).toList else [])
  else []

/-- Case i): UE parameters update. At most one acknowledgement is sent. -/
@[req "REQ-24501-5.4.5.3.3-028" "REQ-24501-5.4.5.3.3-029" "REQ-24501-5.4.5.3.3-030"
  "REQ-24501-5.4.5.3.3-031" "REQ-24501-5.4.5.3.3-035" "REQ-24501-5.4.5.3.3-036"
  "REQ-24501-5.4.5.3.3-037" "REQ-24501-5.4.5.3.3-038" "REQ-24501-5.4.5.3.3-039"
  "REQ-24501-5.4.5.3.3-040" "REQ-24501-5.4.5.3.3-041" "REQ-24501-5.4.5.3.3-042"
  "REQ-24501-5.4.5.3.3-043" "REQ-24501-5.4.5.3.3-044" "REQ-24501-5.4.5.3.3-045"
  "REQ-24501-5.4.5.3.3-046" "REQ-24501-5.4.5.3.3-050"]
def upuActs (p : UpuFacts) : List DlAct :=
  if !p.checksPass then [.discard .upuCheckFailed]
  else
    let all := upuI p ++ upuIi p ++ upuIii p ++ upuIv p
    let rest := all.filter (· != DlAct.upuAck)
    [.upuStoreCounter, if p.protectedHeader then .upuUseProtectedHeader else .upuUseContainerHeader] ++
      (if all.any (· == DlAct.upuAck) then DlAct.upuAck :: rest else rest)

/-- The steps of one re-registration after a UE parameters update. -/
inductive ReRegStep where
  /-- Wait until the emergency services over the access, if any, are completed. -/
  | waitEmergencyServices (a : Access)
  | releaseN1Locally (a : Access)
  /-- Enter 5GMM-IDLE mode (over 3GPP access, 5GMM-CONNECTED mode with RRC inactive
  indication is also accepted: `orRrcInactive`). -/
  | enterIdle (a : Access) (orRrcInactive : Bool)
  | deregister (a : Access)
  | deleteGuti
  /-- Delete the 5G-GUTI once the de-registration over the other access is completed. -/
  | deleteGutiAfterDeregistration (other : Access)
  | initialRegistration
  deriving Repr, DecidableEq

/-- The steps of the cases C1) to C3), in order. `deleteNow` is `false` when the 5G-GUTI
waits for the de-registration over the other access. -/
def reRegSteps : ReReg → Bool → List ReRegStep
  | .via3gpp, deleteNow =>
    [.waitEmergencyServices .threeGpp, .enterIdle .threeGpp true, .deregister .threeGpp,
      if deleteNow then .deleteGuti else .deleteGutiAfterDeregistration .nonThreeGpp,
      .initialRegistration]
  | .viaNon3gpp, deleteNow =>
    [.releaseN1Locally .nonThreeGpp, .enterIdle .nonThreeGpp false, .deregister .nonThreeGpp,
      if deleteNow then .deleteGuti else .deleteGutiAfterDeregistration .threeGpp,
      .initialRegistration]
  | .viaNon3gppAfterEmergency, deleteNow =>
    [.waitEmergencyServices .nonThreeGpp, .releaseN1Locally .nonThreeGpp,
      .enterIdle .nonThreeGpp false, .deregister .nonThreeGpp,
      if deleteNow then .deleteGuti else .deleteGutiAfterDeregistration .threeGpp,
      .initialRegistration]
  | .viaBoth, _ =>
    [.waitEmergencyServices .threeGpp, .enterIdle .threeGpp true, .deregister .threeGpp,
      .releaseN1Locally .nonThreeGpp, .enterIdle .nonThreeGpp false, .deregister .nonThreeGpp,
      .deleteGuti, .initialRegistration]

/-- The steps of the re-registrations that a list of actions asks for. -/
def stepsOfActs (l : List DlAct) : List (List ReRegStep) :=
  l.filterMap fun
    | .upuReRegistration plan deleteNow => some (reRegSteps plan deleteNow)
    | _ => none

/-- Case i), routing indicator update data: with a REFRESH from the UICC and
"re-registration requested", one procedure for each access the UE is registered over. -/
@[req "REQ-24501-5.4.5.3.3-032" "REQ-24501-5.4.5.3.3-033" "REQ-24501-5.4.5.3.3-034"]
def reRegistrationsI (p : UpuFacts) : List (List ReRegStep) :=
  if p.checksPass && p.routingIndicatorData && p.refresh && p.regRequested then
    stepsOfActs (reRegPlanI p)
  else []

/-- Case iv), ME routing indicator update data with "re-registration requested". -/
@[req "REQ-24501-5.4.5.3.3-047" "REQ-24501-5.4.5.3.3-048" "REQ-24501-5.4.5.3.3-049"]
def reRegistrationsIv (p : UpuFacts) : List (List ReRegStep) :=
  if p.checksPass && p.meRoutingIndicatorData && p.regRequested then
    stepsOfActs (reRegPlanIv p).toList
  else []

/-- The facts of the entries of "Multiple payloads": the DL NAS TRANSPORT that corresponds
to an entry, with the optional IEs decoded by their IEIs. -/
@[req "REQ-24501-5.4.5.3.3-062"]
def ofEntry (e : PayloadEntry) : DlNasTransport :=
  let es := e.knownOptionals
  let opt := fun (i : UInt8) => (es.find? (·.iei == i)).map (·.value)
  { payloadType := e.type, payload := plainContainer e.contents
    psi := (opt 0x12).bind PduSessionIdentity2.decode
    additionalInfo := opt 0x24
    cause := (opt 0x58).bind fun b => match b with | [v] => some (⟨v⟩ : MmCause) | _ => none
    backoff := (opt 0x37).bind GprsTimer3.decode }

/-- The event notification indicators of a payload container; unused types are ignored. -/
def eventsOf : PayloadContainer → List EventIndicator
  | .events xs => EventIndicator.effective xs
  | _ => []

/-- The handling of a message of a single payload type (cases a) to m3)): "SMS" to the SMS
stack, LPP, SLPP, location services and UPP-CMI containers to the location services
application with the routing information, a CIoT user data container and the PDU session ID
to the 5GSM sublayer, a service-level-AA container to the upper layers, the event
notification indicators to the upper layers (unused types are ignored), and the cases with a
5GMM cause (g, g1, m3). -/
@[req "REQ-24501-5.4.5.3.3-002" "REQ-24501-5.4.5.3.3-003" "REQ-24501-5.4.5.3.3-004"
  "REQ-24501-5.4.5.3.3-051" "REQ-24501-5.4.5.3.3-052" "REQ-24501-5.4.5.3.3-057"
  "REQ-24501-5.4.5.3.3-058" "REQ-24501-5.4.5.3.3-059"]
def single (cfg : UeCfg) (f : DlFacts) (u : UeMm) (m : DlNasTransport) : UeMm × List DlAct :=
  let b := plainBytes m.payload
  match m.payloadType, m.cause with
  | .n1SmInformation, none =>
    (u, (match f.provided with
         | some (d, s) => [.stopTimers (timersToStop d s)]
         | none => []) ++ [.to5gsm m.psi b])
  | .n1SmInformation, some c => n1SmWithCause f u m c
  | .sms, _ => (u, [.toSms b])
  | .lpp, _ => (u, [.toLcs .lpp b m.additionalInfo])
  | .slpp, _ => (u, [.toLcs .slpp b m.additionalInfo])
  | .sorTransparent, _ => (u, sorActs cfg f.sor)
  | .uePolicy, _ => (u, [.uePolicy b])
  | .ueParametersUpdate, _ => (u, upuActs f.upu)
  | .locationServices, none => (u, [.toLcs .locationServices b m.additionalInfo])
  | .locationServices, some _ => (u, [.discard .causeNotExpected])
  | .ciotUserData, none =>
    (u, (match f.provided with
         | some (d, s) => [.stopTimers (timersToStop d s)]
         | none => []) ++ [.to5gsm m.psi b])
  | .ciotUserData, some c => (u, [ciotNotFwdAct m c])
  | .serviceLevelAa, _ => (u, [.upperLayers .serviceLevelAa b])
  | .eventNotification, _ =>
    (u, [.eventNotification (eventsOf m.payload)])
  | .uppCmi, none => (u, [.toLcs .uppCmi b m.additionalInfo])
  | .uppCmi, some c =>
    if c.value == 94 then (u, [.lcsNotAuthorized]) else (u, [.discard .causeNotExpected])
  | .multiplePayloads, _ => (u, [.discard .nestedMultiple])

/-- Case n): each entry is handled as a single payload (an entry of the type "Multiple
payloads" and an empty list are discarded). -/
@[req "REQ-24501-5.4.5.3.3-063"]
def entries (cfg : UeCfg) (f : DlFacts) (u : UeMm) : List PayloadEntry → UeMm × List DlAct
  | [] => (u, [])
  | e :: es =>
    let r := single cfg f u (ofEntry e)
    let r2 := entries cfg f r.1 es
    (r2.1, r.2 ++ r2.2)

/-- A received DL NAS TRANSPORT: the UE stops T3346 if running and handles the payload
container(s) according to the payload container type. -/
@[req "REQ-24501-5.4.5.3.3-001" "REQ-24501-5.4.5.3.3-060"]
def handle (cfg : UeCfg) (f : DlFacts) (u : UeMm) (m : DlNasTransport) : UeMm × List DlAct :=
  let r :=
    match m.payloadType, m.payload with
    | .multiplePayloads, .multiple es =>
      if es.isEmpty then (u, [DlAct.discard .emptyMultiple]) else entries cfg f u es
    | .multiplePayloads, _ => (u, [DlAct.discard .emptyMultiple])
    | _, _ => single cfg f u m
  (r.1, DlAct.stopT3346 :: r.2)

end Ue

end FiveGLean.TS24501.MM.Transport
