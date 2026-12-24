/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Qos
import FiveGLean.TS29571.Subscription2

/-!
# TS 29.571 clause 5.9: common data types related to MBS

Empty lists stand for absent attributes. `MbsSession` rules that depend on the
direction of the message take it as a parameter.
-/

namespace FiveGLean.TS29571

open FiveGLean.Spec

/-! ## Enumerations -/

/-- Table 5.9.3.1-1: `MbsServiceType`. -/
inductive MbsServiceType where
  | multicast
  | broadcast
  deriving DecidableEq, Repr

/-- Wire string of `MbsServiceType`. -/
def MbsServiceType.toString : MbsServiceType → String
  | .multicast => "MULTICAST"
  | .broadcast => "BROADCAST"

/-- Parses the wire string of `MbsServiceType`. -/
@[req "REQ-29571-5.9.3.1-001"]
def MbsServiceType.ofString? : String → Option MbsServiceType
  | "MULTICAST" => some .multicast
  | "BROADCAST" => some .broadcast
  | _ => none

theorem MbsServiceType.ofString?_toString (e : MbsServiceType) : MbsServiceType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.9.3.2-1: `MbsSessionActivityStatus`. -/
inductive MbsSessionActivityStatus where
  | active
  | inactive
  deriving DecidableEq, Repr

/-- Wire string of `MbsSessionActivityStatus`. -/
def MbsSessionActivityStatus.toString : MbsSessionActivityStatus → String
  | .active => "ACTIVE"
  | .inactive => "INACTIVE"

/-- Parses the wire string of `MbsSessionActivityStatus`. -/
@[req "REQ-29571-5.9.3.2-001"]
def MbsSessionActivityStatus.ofString? : String → Option MbsSessionActivityStatus
  | "ACTIVE" => some .active
  | "INACTIVE" => some .inactive
  | _ => none

theorem MbsSessionActivityStatus.ofString?_toString (e : MbsSessionActivityStatus) : MbsSessionActivityStatus.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.9.3.3-1: `MbsSessionEventType`. -/
inductive MbsSessionEventType where
  | mbsRelTmgiExpiry
  | broadcastDeliveryStatus
  | ingressTunnelAddChange
  deriving DecidableEq, Repr

/-- Wire string of `MbsSessionEventType`. -/
def MbsSessionEventType.toString : MbsSessionEventType → String
  | .mbsRelTmgiExpiry => "MBS_REL_TMGI_EXPIRY"
  | .broadcastDeliveryStatus => "BROADCAST_DELIVERY_STATUS"
  | .ingressTunnelAddChange => "INGRESS_TUNNEL_ADD_CHANGE"

/-- Parses the wire string of `MbsSessionEventType`. -/
def MbsSessionEventType.ofString? : String → Option MbsSessionEventType
  | "MBS_REL_TMGI_EXPIRY" => some .mbsRelTmgiExpiry
  | "BROADCAST_DELIVERY_STATUS" => some .broadcastDeliveryStatus
  | "INGRESS_TUNNEL_ADD_CHANGE" => some .ingressTunnelAddChange
  | _ => none

theorem MbsSessionEventType.ofString?_toString (e : MbsSessionEventType) : MbsSessionEventType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.9.3.4-1: `BroadcastDeliveryStatus`. -/
inductive BroadcastDeliveryStatus where
  | started
  | terminated
  deriving DecidableEq, Repr

/-- Wire string of `BroadcastDeliveryStatus`. -/
def BroadcastDeliveryStatus.toString : BroadcastDeliveryStatus → String
  | .started => "STARTED"
  | .terminated => "TERMINATED"

/-- Parses the wire string of `BroadcastDeliveryStatus`. -/
def BroadcastDeliveryStatus.ofString? : String → Option BroadcastDeliveryStatus
  | "STARTED" => some .started
  | "TERMINATED" => some .terminated
  | _ => none

theorem BroadcastDeliveryStatus.ofString?_toString (e : BroadcastDeliveryStatus) : BroadcastDeliveryStatus.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.9.3.5-1: `NrRedCapUeInfo`. -/
inductive NrRedCapUeInfo where
  | nrRedcapUeOnly
  | bothNrRedcapUeAndNonRedcapUe
  | nonRedcapUeOnly
  deriving DecidableEq, Repr

/-- Wire string of `NrRedCapUeInfo`. -/
def NrRedCapUeInfo.toString : NrRedCapUeInfo → String
  | .nrRedcapUeOnly => "NR_REDCAP_UE_ONLY"
  | .bothNrRedcapUeAndNonRedcapUe => "BOTH_NR_REDCAP_UE_AND_NON_REDCAP_UE"
  | .nonRedcapUeOnly => "NON_REDCAP_UE_ONLY"

/-- Parses the wire string of `NrRedCapUeInfo`. -/
@[req "REQ-29571-5.9.3.5-001"]
def NrRedCapUeInfo.ofString? : String → Option NrRedCapUeInfo
  | "NR_REDCAP_UE_ONLY" => some .nrRedcapUeOnly
  | "BOTH_NR_REDCAP_UE_AND_NON_REDCAP_UE" => some .bothNrRedcapUeAndNonRedcapUe
  | "NON_REDCAP_UE_ONLY" => some .nonRedcapUeOnly
  | _ => none

theorem NrRedCapUeInfo.ofString?_toString (e : NrRedCapUeInfo) : NrRedCapUeInfo.ofString? e.toString = some e := by
  cases e <;> rfl

/-! ## Simple data types (clause 5.9.2) -/

abbrev AreaSessionId := Uint16
abbrev AreaSessionPolicyId := Uint16
abbrev IntendedServiceArea := Bytes

/-- `MbsFsaId`: 24 bits as six hexadecimal characters, most significant first. -/
abbrev MbsFsaId := String

@[req "REQ-29571-5.9.2-001" "REQ-29571-5.9.2-002"]
def isValidMbsFsaId (s : MbsFsaId) : Bool := isHexString 6 s.toList

/-! ## Session identification (Tables 5.9.4.1-1 to 5.9.4.3-1) -/

/-- Table 5.9.4.2-1: `Tmgi`. -/
structure Tmgi where
  mbsServiceId : String
  plmnId : PlmnId
  deriving DecidableEq, Repr

@[req "REQ-29571-5.9.4.2-001"]
def Tmgi.valid (t : Tmgi) : Bool := isHexString 6 t.mbsServiceId.toList && t.plmnId.valid

/-- Table 5.9.4.3-1: `Ssm`. -/
structure Ssm where
  sourceIpAddr : Part2.IpAddr
  destIpAddr : Part2.IpAddr
  deriving DecidableEq, Repr

/-- Table 5.9.4.1-1: `MbsSessionId`. -/
structure MbsSessionId where
  tmgi : Option Tmgi := none
  ssm : Option Ssm := none
  nid : Option Nid := none
  deriving DecidableEq, Repr

/-- At least one of TMGI and SSM is present. -/
def MbsSessionId.valid (i : MbsSessionId) : Bool :=
  (i.tmgi.isSome || i.ssm.isSome) && i.tmgi.all Tmgi.valid

/-! ## Service area (Tables 5.9.4.4-1, 5.9.4.5-1, 5.9.4.11-1) -/

/-- Table 5.9.4.5-1: `NcgiTai`. -/
structure NcgiTai where
  tai : Tai
  cellList : List Ncgi
  deriving DecidableEq, Repr

/-- Table 5.9.4.4-1: `MbsServiceArea`. -/
structure MbsServiceArea where
  ncgiList : List NcgiTai := []
  taiList : List Tai := []
  intendedServAreaList : List IntendedServiceArea := []
  deriving DecidableEq, Repr

def MbsServiceArea.valid (a : MbsServiceArea) : Bool := !a.ncgiList.isEmpty || !a.taiList.isEmpty

/-- NOTE 1: the area is the union of the listed tracking areas and cells. -/
def MbsServiceArea.covers (a : MbsServiceArea) (tai : Tai) (cell : Ncgi) : Bool :=
  a.taiList.contains tai || a.ncgiList.any (fun n => n.cellList.contains cell)

/-- Table 5.9.4.11-1: `ExternalMbsServiceArea`. -/
structure ExternalMbsServiceArea where
  geographicAreaList : List Part2.Sub2Deps.GeographicArea := []
  civicAddressList : List Part2.Sub2Deps.CivicAddress := []
  deriving DecidableEq, Repr

/-- Either geographical areas or civic addresses. -/
def ExternalMbsServiceArea.valid (a : ExternalMbsServiceArea) : Bool :=
  a.geographicAreaList.isEmpty != a.civicAddressList.isEmpty

/-- Table 5.9.4.15-1: `MbsServiceAreaInfo`. -/
structure MbsServiceAreaInfo where
  areaSessionId : AreaSessionId
  mbsServiceArea : MbsServiceArea
  deriving DecidableEq, Repr

/-! ## Events and subscriptions (Tables 5.9.4.7-1 to 5.9.4.10-1, 5.9.4.14-1) -/

/-- Table 5.9.4.9-1: `MbsSessionEvent`. -/
structure MbsSessionEvent where
  eventType : MbsSessionEventType
  deriving DecidableEq, Repr

/-- Table 5.9.4.14-1: `IngressTunAddrInfo`. -/
structure IngressTunAddrInfo where
  ingressTunAddr : List TunnelAddress
  deriving DecidableEq, Repr

/-- Table 5.9.4.10-1: `MbsSessionEventReport`. -/
structure MbsSessionEventReport where
  eventType : MbsSessionEventType
  timeStamp : Option DateTime := none
  ingressTunAddrInfo : Option IngressTunAddrInfo := none
  broadcastDelStatus : Option BroadcastDeliveryStatus := none
  deriving DecidableEq, Repr

/-- The time stamp should be present when it is available: a recommendation, not part of
`valid`. -/
@[req "REQ-29571-5.9.4.10-002"]
def MbsSessionEventReport.timeStampRecommended (timeAvailable : Bool)
    (r : MbsSessionEventReport) : Bool :=
  !timeAvailable || r.timeStamp.isSome

/-- Some event types carry their data. -/
@[req "REQ-29571-5.9.4.10-003" "REQ-29571-5.9.4.10-004"]
def MbsSessionEventReport.valid (r : MbsSessionEventReport) : Bool :=
  (r.eventType != .ingressTunnelAddChange || r.ingressTunAddrInfo.isSome) &&
  (r.eventType != .broadcastDeliveryStatus || r.broadcastDelStatus.isSome)

/-- Table 5.9.4.8-1: `MbsSessionEventReportList`. -/
structure MbsSessionEventReportList where
  eventReportList : List MbsSessionEventReport
  notifyCorrelationId : Option String := none
  deriving DecidableEq, Repr

/-- The correlation identifier of the subscription is echoed. -/
@[req "REQ-29571-5.9.4.8-001"]
def MbsSessionEventReportList.valid (subscriptionCorrId : Option String)
    (l : MbsSessionEventReportList) : Bool :=
  !l.eventReportList.isEmpty && (subscriptionCorrId.isNone || l.notifyCorrelationId.isSome)

/-- Table 5.9.4.7-1: `MbsSessionSubscription`. -/
structure MbsSessionSubscription where
  mbsSessionId : Option MbsSessionId := none
  areaSessionId : Option AreaSessionId := none
  eventList : List MbsSessionEvent
  notifyUri : Uri
  notifyCorrelationId : Option String := none
  expiryTime : Option DateTime := none
  nfcInstanceId : Option NfInstanceId := none
  mbsSessionSubscUri : Option Uri := none
  deriving DecidableEq, Repr

/-- The session (and area session) identifiers are omitted only inside a session creation. -/
@[req "REQ-29571-5.9.4.7-001" "REQ-29571-5.9.4.7-002"]
def MbsSessionSubscription.idsValid (inSessionCreation locationDependent : Bool)
    (s : MbsSessionSubscription) : Bool :=
  inSessionCreation ||
    (s.mbsSessionId.isSome && (!locationDependent || s.areaSessionId.isSome))

/-- Expiry: in a request the wished end of the subscription, in a response the time after
which it is invalid; no event is notified after it. Times compare by `before`. -/
@[req "REQ-29571-5.9.4.7-003" "REQ-29571-5.9.4.7-004"]
def MbsSessionSubscription.notifies (before : DateTime → DateTime → Bool) (now : DateTime)
    (s : MbsSessionSubscription) : Bool :=
  s.expiryTime.all (before now)

/-- A request names the consumer's NF instance when its identifier is available. The attribute
is write-only, so this concerns the request, not the response. -/
@[req "REQ-29571-5.9.4.7-005"]
def MbsSessionSubscription.requestValid (consumerKnown : Bool)
    (s : MbsSessionSubscription) : Bool :=
  !consumerKnown || s.nfcInstanceId.isSome

/-- On success, the response gives the subscription resource URI. -/
@[req "REQ-29571-5.9.4.7-006"]
def MbsSessionSubscription.responseValid (createdWithSession : Bool)
    (s : MbsSessionSubscription) : Bool :=
  (!createdWithSession || s.mbsSessionSubscUri.any isValidUri)

/-! ## Service information and QoS (Tables 5.9.4.16-1 to 5.9.4.20-1) -/

/-- Table 5.9.4.19-1: `MbsQoSReq`. -/
structure MbsQoSReq where
  fiveQi : FiveQi
  guarBitRate : Option BitRate := none
  maxBitRate : Option BitRate := none
  averWindow : Option AverWindow := none
  reqMbsArp : Option Arp := none
  deriving DecidableEq, Repr

/-- The averaging window only applies to GBR flows. -/
@[req "REQ-29571-5.9.4.19-001"]
def MbsQoSReq.valid (resourceType : QosResourceType) (r : MbsQoSReq) : Bool :=
  r.averWindow.isNone || resourceType != .nonGbr

/-- Table 5.9.4.20-1: `MbsMediaInfo` (`MediaType` and `CodecData` kept as strings). -/
structure MbsMediaInfo where
  mbsMedType : Option String := none
  maxReqMbsBwDl : Option BitRate := none
  minReqMbsBwDl : Option BitRate := none
  codecs : List String := []
  deriving DecidableEq, Repr

/-- Table 5.9.4.17-1: `MbsMediaComp`. -/
structure MbsMediaComp where
  mbsMedCompNum : Int
  mbsFlowDescs : List String := []
  mbsSdfResPrio : Option String := none
  mbsMediaInfo : Option MbsMediaInfo := none
  qosRef : Option String := none
  mbsQoSReq : Option MbsQoSReq := none
  deriving DecidableEq, Repr

/-- NOTE 1: only one of media information, QoS reference and QoS requirements. -/
def MbsMediaComp.valid (c : MbsMediaComp) : Bool :=
  c.mbsMediaInfo.isSome.toNat + c.qosRef.isSome.toNat + c.mbsQoSReq.isSome.toNat ≤ 1

/-- Clause 5.9.4.18: `MbsMediaCompRm` is the nullable variant. -/
abbrev MbsMediaCompRm := Option MbsMediaComp

/-- Table 5.9.4.16-1: `MbsServiceInfo`; map keys are the component numbers. -/
structure MbsServiceInfo where
  mbsMediaComps : List (Nat × MbsMediaCompRm)
  mbsSdfResPrio : Option String := none
  afAppId : Option String := none
  mbsSessionAmbr : Option BitRate := none
  deriving DecidableEq, Repr

/-- NOTE 2 of Table 5.9.4.17-1: a component priority overrides the service one. -/
def MbsServiceInfo.resPrio (i : MbsServiceInfo) (c : MbsMediaComp) : Option String :=
  c.mbsSdfResPrio.or i.mbsSdfResPrio

/-! ## MBS session (Table 5.9.4.6-1) -/

/-- Table 5.9.4.21.1-1: `AssociatedSessionId`. -/
inductive AssociatedSessionId where
  | ssm (s : Ssm)
  | str (s : String)
  deriving DecidableEq, Repr

/-- Table 5.9.4.6-1: `MbsSession`. -/
structure MbsSession where
  mbsSessionId : Option MbsSessionId := none
  tmgiAllocReq : Option Bool := none
  tmgi : Option Tmgi := none
  expirationTime : Option DateTime := none
  serviceType : MbsServiceType
  locationDependent : Option Bool := none
  areaSessionId : Option AreaSessionId := none
  ingressTunAddrReq : Option Bool := none
  ingressTunAddr : List TunnelAddress := []
  ssm : Option Ssm := none
  mbsServiceArea : Option MbsServiceArea := none
  extMbsServiceArea : Option ExternalMbsServiceArea := none
  redMbsServArea : Option MbsServiceArea := none
  extRedMbsServArea : Option ExternalMbsServiceArea := none
  dnn : Option Dnn := none
  snssai : Option Snssai := none
  activationTime : Option DateTime := none
  startTime : Option DateTime := none
  terminationTime : Option DateTime := none
  mbsServInfo : Option MbsServiceInfo := none
  mbsSessionSubsc : Option MbsSessionSubscription := none
  activityStatus : Option MbsSessionActivityStatus := none
  anyUeInd : Option Bool := none
  mbsFsaIdList : List MbsFsaId := []
  associatedSessionId : Option AssociatedSessionId := none
  nrRedCapUeInfo : Option NrRedCapUeInfo := none
  deriving DecidableEq, Repr

/-- A creation request without `mbsSessionId` carries `tmgiAllocReq`. -/
@[req "REQ-29571-5.9.4.6-001"]
def MbsSession.allocRequestValid (s : MbsSession) : Bool :=
  s.mbsSessionId.isSome || s.tmgiAllocReq.isSome

/-- `tmgiAllocReq` may also be present when `mbsSessionId` is present and has no TMGI. -/
@[req "REQ-29571-5.9.4.6-002"]
theorem MbsSession.tmgiAllocReq_permitted (s : MbsSession) (i : MbsSessionId) (b : Bool)
    (hId : s.mbsSessionId = some i) (_hNoTmgi : i.tmgi = none) :
    ({ s with tmgiAllocReq := some b }).allocRequestValid = true := by
  simp [MbsSession.allocRequestValid, hId]

/-- The response to a TMGI request carries the TMGI and its expiry. -/
@[req "REQ-29571-5.9.4.6-004" "REQ-29571-5.9.4.6-006"]
def MbsSession.tmgiResponseValid (req rsp : MbsSession) : Bool :=
  !(req.tmgiAllocReq.getD false) || (rsp.tmgi.isSome && rsp.expirationTime.isSome)

/-- A location dependent session says so. -/
@[req "REQ-29571-5.9.4.6-008" "REQ-29571-5.9.4.6-009"]
def MbsSession.locationFlagValid (isLocationDependent : Bool) (s : MbsSession) : Bool :=
  !isLocationDependent || s.locationDependent == some true

/-- The response for a location dependent session assigns an Area Session ID. -/
@[req "REQ-29571-5.9.4.6-011"]
def MbsSession.areaSessionResponseValid (req rsp : MbsSession) : Bool :=
  !(req.locationDependent.getD false) || rsp.areaSessionId.isSome

/-- The response to an ingress address request carries the tunnel addresses. -/
@[req "REQ-29571-5.9.4.6-013" "REQ-29571-5.9.4.6-014"]
def MbsSession.ingressResponseValid (req rsp : MbsSession) : Bool :=
  !(req.ingressTunAddrReq.getD false) || !rsp.ingressTunAddr.isEmpty

/-- The SSM of multicast transport over N6mb when it does not identify the session. -/
@[req "REQ-29571-5.9.4.6-016"]
def MbsSession.ssmValid (multicastTransport : Bool) (s : MbsSession) : Bool :=
  !multicastTransport || (s.mbsSessionId.any (·.ssm.isSome)) || s.ssm.isSome

/-- Service areas only for location dependent or local sessions. -/
@[req "REQ-29571-5.9.4.6-017" "REQ-29571-5.9.4.6-018"]
def MbsSession.areaAllowed (localSession : Bool) (s : MbsSession) : Bool :=
  (s.mbsServiceArea.isNone && s.extMbsServiceArea.isNone) ||
    s.locationDependent.getD false || localSession

/-- External area formats are used over N33 only. -/
@[req "REQ-29571-5.9.4.6-019" "REQ-29571-5.9.4.6-020" "REQ-29571-5.9.4.6-024"]
def MbsSession.externalAreaValid (overN33 : Bool) (s : MbsSession) : Bool :=
  (overN33 || (s.extMbsServiceArea.isNone && s.extRedMbsServArea.isNone)) &&
  s.extMbsServiceArea.all ExternalMbsServiceArea.valid

/-- A request exceeding one MB-SMF's area gets the reduced area, internal or external
according to the interface (NOTE 3: the two are mutually exclusive). -/
@[req "REQ-29571-5.9.4.6-021" "REQ-29571-5.9.4.6-023"]
def MbsSession.reducedAreaValid (overN33 reduced : Bool) (rsp : MbsSession) : Bool :=
  !(rsp.redMbsServArea.isSome && rsp.extRedMbsServArea.isSome) &&
  (!reduced || (if overN33 then rsp.extRedMbsServArea.isSome else rsp.redMbsServArea.isSome))

/-- `activityStatus` may be provided for a multicast MBS session. `none` means that the table
says nothing for the service type. -/
@[req "REQ-29571-5.9.4.6-026"]
def MbsSession.activityStatusMayBeProvided : MbsServiceType → Option Bool
  | .multicast => some true
  | .broadcast => none

/-- `anyUeInd` may be provided for a multicast MBS session (`none`: nothing is said for the
service type). -/
@[req "REQ-29571-5.9.4.6-028"]
def MbsSession.anyUeIndMayBeProvided : MbsServiceType → Option Bool
  | .multicast => some true
  | .broadcast => none

/-- Whether a UE may join: `anyUeInd` defaults to `false`. -/
@[req "REQ-29571-5.9.4.6-030"]
def MbsSession.mayJoin (authorised : Bool) (s : MbsSession) : Bool :=
  s.anyUeInd.getD false || authorised

/-- `mbsFsaIdList` may be present for a broadcast MBS session (`none`: nothing is said for the
service type). -/
@[req "REQ-29571-5.9.4.6-031"]
def MbsSession.fsaIdListMayBePresent : MbsServiceType → Option Bool
  | .broadcast => some true
  | .multicast => none

/-- Format of the MBS Frequency Selection Area Identifiers. -/
def MbsSession.fsaIdsValid (s : MbsSession) : Bool :=
  s.mbsFsaIdList.all isValidMbsFsaId

/-! ## Security (Tables 5.9.4.12-1 and 5.9.4.13-1) -/

/-- Table 5.9.4.13-1: `MbsKeyInfo` (base64 strings). -/
structure MbsKeyInfo where
  keyDomainId : Bytes
  mskID : Bytes
  msk : Option Bytes := none
  mskLifetime : Option DateTime := none
  mtkID : Option Bytes := none
  mtk : Option Bytes := none
  deriving DecidableEq, Repr

/-- Base64 string of exactly `n` decoded octets. -/
def isBase64OfLength (n : Nat) (s : Bytes) : Bool :=
  isValidBytes s &&
    s.toList.length / 4 * 3 - (s.toList.reverse.takeWhile (· == '=')).length == n

#guard isBase64OfLength 3 "Zm9v" && isBase64OfLength 4 "Zm9vYg==" && isBase64OfLength 2 "Zm8="

/-- Key Domain ID (3 octets) and MSK ID (4 octets). -/
@[req "REQ-29571-5.9.4.13-001" "REQ-29571-5.9.4.13-002"]
def MbsKeyInfo.idsValid (k : MbsKeyInfo) : Bool :=
  isBase64OfLength 3 k.keyDomainId && isBase64OfLength 4 k.mskID

/-- The MSK (16 octets) is omitted only when the MBSTF asks for an updated one. -/
@[req "REQ-29571-5.9.4.13-003" "REQ-29571-5.9.4.13-004"]
def MbsKeyInfo.mskValid (updateRequest : Bool) (k : MbsKeyInfo) : Bool :=
  k.msk.isSome != updateRequest && k.msk.all (isBase64OfLength 16)

/-- MTK ID (2 octets) and MTK (16 octets). -/
@[req "REQ-29571-5.9.4.13-005" "REQ-29571-5.9.4.13-006"]
def MbsKeyInfo.mtkValid (k : MbsKeyInfo) : Bool :=
  k.mtkID.all (isBase64OfLength 2) && k.mtk.all (isBase64OfLength 16)

/-- Table 5.9.4.12-1: `MbsSecurityContext`. -/
structure MbsSecurityContext where
  keyList : List (String × MbsKeyInfo)
  deriving DecidableEq, Repr

/-- Non-empty map with unique keys of at most 32 characters. -/
@[req "REQ-29571-5.9.4.12-001"]
def MbsSecurityContext.valid (c : MbsSecurityContext) : Bool :=
  !c.keyList.isEmpty && c.keyList.all (fun e => e.1.toList.length ≤ 32) &&
  decide (c.keyList.map Prod.fst).Nodup

end FiveGLean.TS29571
