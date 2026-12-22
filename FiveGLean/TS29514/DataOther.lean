/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.DataCommon

/-!
# TS 29.514: conditions of the remaining structured data types of clause 5.6.2
-/

namespace FiveGLean.TS29514.DataModel.Other

open FiveGLean.Spec FiveGLean.TS29514 FiveGLean.TS29514.DataModel

namespace AfEventSubscription

@[req "REQ-29514-5.6.2.10-001"]
def qosMonParamType : R := shall "qosMonParamType"
  (All [F "feature:EnQoSMon", N (F "parameter:PACKET_DELAY")])
@[req "REQ-29514-5.6.2.10-002"]
def capTypes : R := shall "capTypes" (F "event:QOS_MON_CAP_REPO")

/-- All rules of this block. -/
def rules : List R :=
  [qosMonParamType, capTypes]
end AfEventSubscription

namespace AfEventNotification

@[req "REQ-29514-5.6.2.11-001"]
def retryAfter : R := permitted "retryAfter" (F "event:UE_TEMPORARILY_UNAVAILABLE")
/-- `retryAfter` is a number of seconds. -/
@[req "REQ-29514-5.6.2.11-002"]
def retryDeadline (nowSeconds retryAfter : Nat) : Nat := nowSeconds + retryAfter

/-- All rules of this block. -/
def rules : List R :=
  [retryAfter]
end AfEventNotification

namespace Routing

@[req "REQ-29514-5.6.2.13-001"]
def connectionFailure : R := shallNot "simConnFailSub" (N (F "simConnInd:true"))
@[req "REQ-29514-5.6.2.13-002" "REQ-29514-5.6.2.13-003"]
def addressPreservation : R := permitted "addrPreserInd" T ["true", "false"]
/-- `simConnInd` asks to keep the simultaneous connectivity temporarily. -/
@[req "REQ-29514-5.6.2.13-004"]
def keepConnectivity (simConnInd : Option Bool) : Bool := simConnInd == some true
@[req "REQ-29514-5.6.2.13-005"]
def connectivityTerm : R := permitted "simConnTerm" (F "simConnInd:true")
/-- The redirection indication is consumed once applied, unless provided again. -/
@[req "REQ-29514-5.6.2.13-006"]
def easIndication (stored provided : Option Bool) (applied : Bool) : Option Bool :=
  provided.orElse fun _ => if applied then none else stored

theorem indication_consumed (s : Option Bool) : easIndication s none true = none := rfl

/-- All rules of this block. -/
def rules : List R :=
  [connectionFailure, addressPreservation, connectivityTerm]
end Routing

namespace ResourcesAllocation

@[req "REQ-29514-5.6.2.14-001"]
def flows : R := shall "flows" (F "feature:MediaComponentVersioning")

/-- All rules of this block. -/
def rules : List R :=
  [flows]
end ResourcesAllocation

namespace QosNotificationControl

@[req "REQ-29514-5.6.2.15-001"]
def direction : R := permitted "notifType" (All [F "feature:ExtQoSR19", F "sdfQosNotGuaranteed"])
  ["GUARANTEED", "NOT_GUARANTEED", "NOT_GUARANTEED_DL", "NOT_GUARANTEED_UL"]
@[req "REQ-29514-5.6.2.15-002"]
def versionedFlows : R := shall "flows" (F "feature:MediaComponentVersioning")
/-- When "alternative service requirements not supported" may be set. -/
@[req "REQ-29514-5.6.2.15-003"]
def mayReportNotSupported (extQosR19 : Bool) (notifType : String) : Bool :=
  notifType == "NOT_GUARANTEED" ||
    (extQosR19 && (notifType == "NOT_GUARANTEED_DL" || notifType == "NOT_GUARANTEED_UL"))
/-- The default of `altSerReqNotSuppInd`. -/
@[req "REQ-29514-5.6.2.15-004"]
def notSupportedDefault (value : Option Bool) : Bool := value.getD false
@[req "REQ-29514-5.6.2.15-005"]
def notSupported : R := permitted "altSerReqNotSuppInd"
  (Any [F "feature:AuthorizationWithRequiredQoS", F "feature:AltSerReqsWithIndQoS"])

/-- All rules of this block. -/
def rules : List R :=
  [direction, versionedFlows, notSupported]
end QosNotificationControl

namespace SpatialValidity

/-- `presenceState` is not supplied in the presence information. -/
@[req "REQ-29514-5.6.2.16-001"]
def presenceInfoOk (present : List String) : Bool := !present.contains "presenceState"
/-- Every entry of the presence map is keyed by its own `praId`. -/
@[req "REQ-29514-5.6.2.16-002"]
def keyedByPraId (entries : List (String × String)) : Bool := entries.all fun e => e.1 == e.2

end SpatialValidity

namespace EthFlow

/-- `ethType`: two octets as four upper case hexadecimal digits. -/
@[req "REQ-29514-5.6.2.17-001"]
def isEthType (s : String) : Bool := isHexString 4 s
/-- The value of an `ethType` string, most significant character first. -/
@[req "REQ-29514-5.6.2.17-002"]
def hexValue (s : String) : Nat :=
  s.toList.foldl (fun n c =>
    16 * n + if c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'A'.toNat + 10) 0
@[req "REQ-29514-5.6.2.17-003"]
def ipFilter : R := shall "fDesc" (F "ethertypeIsIp")
/-- A VLAN tag: the PCP/DEI character followed by the three characters of the VID. -/
@[req "REQ-29514-5.6.2.17-004"]
def isVlanTag (s : String) : Bool := isHexString 4 s
/-- PCP/DEI field and VID field of a tag. -/
@[req "REQ-29514-5.6.2.17-005"]
def vlanFields (s : String) : Nat × Nat := (hexValue s / 4096, hexValue s % 4096)
/-- With only a service VLAN tag, the customer VLAN tag is the empty string. -/
@[req "REQ-29514-5.6.2.17-006"]
def vlanTags (customer service : Option String) : List String :=
  match customer, service with
  | some c, some s => [c, s]
  | some c, none => [c]
  | none, some s => ["", s]
  | none, none => []

theorem ipv4_ethType : isEthType "0800" = true ∧ hexValue "0800" = 0x800 := by decide
theorem service_tag_only (s : String) : vlanTags none (some s) = ["", s] := rfl

/-- All rules of this block. -/
def rules : List R :=
  [ipFilter]
end EthFlow

namespace Flows

@[req "REQ-29514-5.6.2.21-001"]
def contentVersions : R := shall "contVers"
  (All [F "feature:MediaComponentVersioning", F "versionSuppliedWithComponent"])

/-- All rules of this block. -/
def rules : List R :=
  [contentVersions]
end Flows

namespace RoutingRm

@[req "REQ-29514-5.6.2.24-001"]
def connectionFailure : R := shallNot "simConnFailSub" (N (F "temporaryConnectivityRequired"))
@[req "REQ-29514-5.6.2.24-002"]
def addressPreservation : R := permitted "addrPreserInd" T ["true", "false"]
/-- `simConnInd` asks to keep the simultaneous connectivity temporarily. -/
@[req "REQ-29514-5.6.2.24-003"]
def keepConnectivityRm (simConnInd : Option Bool) : Bool := simConnInd == some true
/-- The redirection indication is consumed once applied, unless provided again. -/
@[req "REQ-29514-5.6.2.24-004"]
def easIndicationRm (stored provided : Option Bool) (applied : Bool) : Option Bool :=
  provided.orElse fun _ => if applied then none else stored

/-- All rules of this block. -/
def rules : List R :=
  [connectionFailure, addressPreservation]
end RoutingRm

namespace AcceptableService

/-- The bandwidth authorised for a media component is bounded by the acceptable one. -/
@[req "REQ-29514-5.6.2.30-001"]
def capBandwidth (authorised : Nat) (maximum : Option Nat) : Nat :=
  maximum.elim authorised (min authorised)
/-- Attributes allowed in an acceptable media component. -/
@[req "REQ-29514-5.6.2.30-002"]
def acceptableContent (acceptableQosDetails : Bool) (present : List String) : Bool :=
  present.contains "medCompN" &&
    onlyThese (["medCompN", "marBwDl", "marBwUl", "tsnQos"] ++
      if acceptableQosDetails then ["mirBwDl", "mirBwUl"] else []) present

theorem capBandwidth_le (a m : Nat) : capBandwidth a (some m) ≤ m := Nat.min_le_right a m

end AcceptableService

namespace QosReport

@[req "REQ-29514-5.6.2.37-001"]
def reportFlows : R := shall "flows" (F "feature:MediaComponentVersioning")

/-- All rules of this block. -/
def rules : List R :=
  [reportFlows]
end QosReport

namespace SubscPut

@[req "REQ-29514-5.6.2.42-001"]
def subscriptionData : R := shall "EventsSubscReqData" (F "putResponse")
@[req "REQ-29514-5.6.2.42-002"]
def notificationData : R := shall "EventsNotification" (F "eventsAlreadyMet")

/-- All rules of this block. -/
def rules : List R :=
  [subscriptionData, notificationData]
end SubscPut

namespace PduSessionEvent

@[req "REQ-29514-5.6.2.45-001"]
def supi : R := shall "supi" (F "event:PDU_SESSION_STATUS")
@[req "REQ-29514-5.6.2.45-002"]
def status : R := shall "status" (F "event:PDU_SESSION_STATUS")
@[req "REQ-29514-5.6.2.45-003"]
def pcfInfo : R := permitted "pcfInfo" (F "event:PDU_SESSION_STATUS")
@[req "REQ-29514-5.6.2.45-004"]
def pcfOnEstablishment : R := shall "pcfInfo" (F "status:ESTABLISHED")
@[req "REQ-29514-5.6.2.45-005"]
def dnn : R := shall "dnn" (All [F "event:PDU_SESSION_STATUS", F "status:ESTABLISHED"])
@[req "REQ-29514-5.6.2.45-006"]
def snssai : R := shall "snssai" (All [F "event:PDU_SESSION_STATUS", F "status:ESTABLISHED"])
@[req "REQ-29514-5.6.2.45-007"]
def gpsi : R := shall "gpsi"
  (All [F "event:PDU_SESSION_STATUS", F "status:ESTABLISHED", F "gpsiAvailable"])

/-- All rules of this block. -/
def rules : List R :=
  [supi, status, pcfInfo, pcfOnEstablishment, dnn, snssai, gpsi]
end PduSessionEvent

namespace PcfAddressing

@[req "REQ-29514-5.6.2.46-001"]
def pcfFqdn : R := shall "pcfFqdn" (F "fqdnAvailable")
@[req "REQ-29514-5.6.2.46-002"]
def pcfEndPoints : R := shall "pcfIpEndPoints" (F "endPointsAvailable")
@[req "REQ-29514-5.6.2.46-003"]
def bindingInfo : R := shall "bindingInfo" (F "bindingAvailable")
/-- The binding levels that `bindingInfo` may carry. -/
@[req "REQ-29514-5.6.2.46-004"]
def bindingLevelOk (level : String) : Bool := level == "nf-instance" || level == "nf-set"

/-- All rules of this block. -/
def rules : List R :=
  [pcfFqdn, pcfEndPoints, bindingInfo]
end PcfAddressing

namespace AlternativeService

/-- `altQosParamSetRef` values are only referenced from QoS notification control. -/
@[req "REQ-29514-5.6.2.47-001"]
def referenceUse (usedBy : String) : Bool := usedBy == "altSerReq"

end AlternativeService

namespace AddFlowDescription

/-- The security parameter index: 4 octets as 8 upper case hexadecimal digits. -/
@[req "REQ-29514-5.6.2.55-001"]
def isSpi (s : String) : Bool := isHexString 8 s
/-- The IPv6 flow label: 3 octets as 6 upper case hexadecimal digits. -/
@[req "REQ-29514-5.6.2.55-002"]
def isFlowLabel (s : String) : Bool := isHexString 6 s

end AddFlowDescription

namespace MpxMedia

@[req "REQ-29514-5.6.2.61-001"]
def rtpOnlyPayload : R := permitted "payloadType" (F "rtpTraffic")
@[req "REQ-29514-5.6.2.61-002"]
def sdesExtension : R := shallNot "rtpSdesHdrExtId" (N (H "identification-tag"))
@[req "REQ-29514-5.6.2.61-003"]
def rtcpOnly : R := permitted "rtcpPacketType" (F "rtcpTraffic")

/-- All rules of this block. -/
def rules : List R :=
  [rtpOnlyPayload, sdesExtension, rtcpOnly]
end MpxMedia

namespace HeaderControl

/-- The `hInfo` values of the header handling actions of one direction are distinct. -/
@[req "REQ-29514-5.6.2.62-001" "REQ-29514-5.6.2.62-002"]
def distinctHeaderInfo (infos : List (Option String)) : Bool := decide (infos.filterMap id).Nodup

end HeaderControl

namespace HeaderAction

@[req "REQ-29514-5.6.2.63-001"]
def controlReference : R := permitted "hHndlgCtrlRef" (F "operatorPolicy")
/-- The order in which several header handling actions are listed. -/
@[req "REQ-29514-5.6.2.63-002"]
def actionRank : String → Nat
  | "DETECT" => 0
  | "REMOVE" => 1
  | "REPLACE" => 2
  | _ => 3
/-- Whether a list of actions follows the order DETECT, REMOVE, REPLACE, INSERT. -/
@[req "REQ-29514-5.6.2.63-002"]
def actionsOrdered (actions : List String) : Bool :=
  decide ((actions.map actionRank).Pairwise (· ≤ ·))
@[req "REQ-29514-5.6.2.63-003"]
def replacementValue : R := shall "hVal" (F "hHndlgAction:REPLACE")

theorem canonical_order : actionsOrdered ["DETECT", "REMOVE", "REPLACE", "INSERT"] = true := by
  decide

/-- All rules of this block. -/
def rules : List R :=
  [controlReference, replacementValue]
end HeaderAction

namespace OnPathSig

@[req "REQ-29514-5.6.2.64-001"]
def proxyAddress : R := shall "asProxyAddr" (F "onPathN6Method:CONNECT_UDP")

/-- All rules of this block. -/
def rules : List R :=
  [proxyAddress]
end OnPathSig

namespace HeaderReport

@[req "REQ-29514-5.6.2.65-001"]
def oneTime : R := permitted "oneTimeInd" (F "notifFlag:true")

/-- All rules of this block. -/
def rules : List R :=
  [oneTime]
end HeaderReport

end FiveGLean.TS29514.DataModel.Other

