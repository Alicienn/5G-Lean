/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.Types

/-!
# TS 29.512 clause 5.6: presence conditions and value rules of the data types
-/

namespace FiveGLean.TS29512

/-- An attribute required under a condition is present. -/
def requiredWhen (cond present : Bool) : Bool := !cond || present

/-- An attribute excluded under a condition is absent. -/
def absentWhen (cond present : Bool) : Bool := !cond || !present

/-- The value an attribute has: the new one, else the supplied one, else the
default. -/
def withDefault {α : Type} (new held : Option α) (dflt : α) : α := new.getD (held.getD dflt)

theorem withDefault_absent {α : Type} (d : α) : withDefault none none d = d := rfl

/-! ## General (5.6.1) -/

/-- The unit of a bit rate string. -/
inductive BitRateUnit where
  | bps | kbps | mbps | gbps | tbps
  deriving DecidableEq, Repr

def BitRateUnit.text : BitRateUnit → String
  | .bps => "bps"
  | .kbps => "Kbps"
  | .mbps => "Mbps"
  | .gbps => "Gbps"
  | .tbps => "Tbps"

/-- A bit rate as number and unit (the "BitRate" string format). -/
@[req "REQ-29512-5.6.1-001"]
def formatBitRate (value : Nat) (unit : BitRateUnit) : String :=
  toString value ++ " " ++ unit.text

/-- With "ExtQoSR19", the direction of unmet QoS targets may be given. -/
@[req "REQ-29512-5.6.1-002"]
def direction (f : Features) (dir : Option String) : Option String :=
  if f.has "ExtQoSR19" then dir else none

/-! ## "SmPolicyContextData" (5.6.2.3) -/

/-- The GPSI: an external identifier or an MSISDN. -/
@[req "REQ-29512-5.6.2.3-001"]
inductive Gpsi where
  | externalId (id : String)
  | msisdn (digits : String)
  deriving DecidableEq, Repr

@[req "REQ-29512-5.6.2.3-002" "REQ-29512-5.6.2.3-003"]
def peiInContext (supiAvailable supiAuthenticated : Bool) (pei : Option String) : Bool :=
  requiredWhen (!supiAvailable || !supiAuthenticated) pei.isSome

/-- Attributes of the context that depend on features or on the URSP enforcement
report. -/
@[req "REQ-29512-5.6.2.3-004" "REQ-29512-5.6.2.3-005" "REQ-29512-5.6.2.3-006"]
def contextFeatureAttributes (f : Features) (negotiating : Bool) (dynamicSatCategory : Bool)
    (urspInfo sscMode : Bool) : Bool × Bool × Bool :=
  (negotiating, f.has "EnSatBackhaulCatChg" && dynamicSatCategory, requiredWhen urspInfo sscMode)

/-- The UE requested DNN and PDU session type accompany URSP information when
they differ from the selected ones. -/
@[req "REQ-29512-5.6.2.3-007" "REQ-29512-5.6.2.3-008"]
def requestedPresent (urspInfo : Bool) (selected requested reported : Option String) : Bool :=
  requiredWhen (urspInfo && requested.isSome && requested != selected) reported.isSome

/-! ## "SmPolicyDecision" (5.6.2.4) -/

/-- Offline and online charging and revalidation. -/
@[req "REQ-29512-5.6.2.4-001" "REQ-29512-5.6.2.4-002"]
def chargingAllowed (onlineNever : Bool) (online : Bool) (revalidationTime now : Option Nat) :
    Bool × Bool :=
  (!(onlineNever && online), revalidationTime.all fun t => now.all (· ≤ t))

/-- The presence area map is keyed by "praId" and gives no presence state. -/
@[req "REQ-29512-5.6.2.4-003" "REQ-29512-5.6.2.4-004"]
def validPraMap (entries : List (String × String × Option String)) : Bool :=
  entries.all fun e => e.1 == e.2.1 && e.2.2 == none

@[req "REQ-29512-5.6.2.4-005" "REQ-29512-5.6.2.4-006" "REQ-29512-5.6.2.4-007"]
def decisionPresence (capRepoSubscribed capRepoAttr negotiating suppFeat tscUri corrId : Bool) :
    Bool :=
  requiredWhen capRepoSubscribed capRepoAttr && absentWhen (!negotiating) suppFeat &&
    requiredWhen tscUri corrId

@[req "REQ-29512-5.6.2.4-008"]
def restRequestValue : String := "REST_REQUEST"

/-! ## "PccRule" (5.6.2.6) -/

/-- The attributes of a PCC rule relevant to its presence conditions. -/
structure PccRuleShape where
  appId : Bool := false
  flowInfos : Bool := false
  appDescriptor : Bool := false
  contVer : Bool := false
  maPduSession : Bool := false
  preserveUeIp : Option Bool := none
  ddNotifCtrl : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-29512-5.6.2.6-001" "REQ-29512-5.6.2.6-002"]
def PccRuleShape.valid (initial : Bool) (r : PccRuleShape) : Bool :=
  requiredWhen (r.maPduSession && r.appId) r.appDescriptor &&
    requiredWhen (initial && r.flowInfos) r.contVer

/-- "NO_INFORMATION" by default. -/
@[req "REQ-29512-5.6.2.6-003"]
def sigProtocol (new held : Option String) : String := withDefault new held "NO_INFORMATION"

/-- An indication applies once. -/
@[req "REQ-29512-5.6.2.6-004"]
def onceIndication (provided : Option Bool) : Bool := provided == some true

@[req "REQ-29512-5.6.2.6-005" "REQ-29512-5.6.2.6-006" "REQ-29512-5.6.2.6-007"
  "REQ-29512-5.6.2.6-008"]
def preserveUeAddress (new held : Option Bool) : Bool := withDefault new held false

@[req "REQ-29512-5.6.2.6-009" "REQ-29512-5.6.2.6-010"]
def ddNotifCtrl (f : Features) (new held : Option Bool) : Option Bool :=
  if f.has "DDNEventPolicyControl2" then none else some (withDefault new held false)

theorem ddNotifCtrl_en2 (f n h) (hf : f.has "DDNEventPolicyControl2" = true) :
    ddNotifCtrl f n h = none := by simp [ddNotifCtrl, hf]

/-- The notification URIs of a rule are keyed by the NF service name. -/
@[req "REQ-29512-5.6.2.6-011"]
def notifUriByService (entries : List (String × String)) (service : String) : Option String :=
  entries.lookup service

/-! ## "QosData" (5.6.2.8) and "ConditionData" (5.6.2.9) -/

/-- "5qi" and "arp" are given at initial provisioning unless the data only
indicate the default flow. -/
@[req "REQ-29512-5.6.2.8-001" "REQ-29512-5.6.2.8-002"]
def initialQosData (initial defFlowIndication : Bool) (fiveQi arp : Option Nat) : Bool :=
  requiredWhen (initial && !defFlowIndication) (fiveQi.isSome && arp.isSome)

@[req "REQ-29512-5.6.2.8-003" "REQ-29512-5.6.2.8-004"]
def mayShare (a b : Option String) : Bool := a.isSome && a == b

@[req "REQ-29512-5.6.2.8-005" "REQ-29512-5.6.2.8-006"]
def rateWindow (window dflt : Option Nat) (toDefaultFlow : Bool) : Option Nat × Bool :=
  (window.or dflt, toDefaultFlow)

/-- A packet error rate of mantissa times ten to a negative exponent. -/
@[req "REQ-29512-5.6.2.8-007" "REQ-29512-5.6.2.8-008" "REQ-29512-5.6.2.16-001"
  "REQ-29512-5.6.2.16-002"]
def formatPer (mantissa exponent : Nat) : String :=
  toString mantissa ++ "E-" ++ toString exponent

/-- Activation and deactivation times and access and RAT conditions. -/
@[req "REQ-29512-5.6.2.9-001" "REQ-29512-5.6.2.9-002" "REQ-29512-5.6.2.9-003"
  "REQ-29512-5.6.2.9-004"]
def conditionHolds (now : Nat) (access rat : String) (activation deactivation : Option Nat)
    (accessCond ratCond : Option String) : Bool :=
  activation.all (· ≤ now) && deactivation.all (now < ·) && accessCond.all (· == access) &&
    ratCond.all (· == rat)

/-! ## "TrafficControlData" (5.6.2.10) -/

@[req "REQ-29512-5.6.2.10-001"]
def flowStatusValue (new held : Option String) : String := withDefault new held "ENABLED"

/-- Redirection and muting flags default to false. -/
@[req "REQ-29512-5.6.2.10-002" "REQ-29512-5.6.2.10-003" "REQ-29512-5.6.2.10-004"
  "REQ-29512-5.6.2.10-005"]
def defaultFalse (new held : Option Bool) : Bool := withDefault new held false

/-- Routing locations and the user plane latency bound for edge relocation. -/
@[req "REQ-29512-5.6.2.10-006" "REQ-29512-5.6.2.10-007"]
def latencyExceeded (maxLatency currentLatency : Option Nat) : Bool :=
  match maxLatency, currentLatency with
  | some m, some c => decide (m < c)
  | _, _ => false

@[req "REQ-29512-5.6.2.10-008" "REQ-29512-5.6.2.10-009" "REQ-29512-5.6.2.10-010"
  "REQ-29512-5.6.2.10-011"]
def simultaneousConnectivity (simConn : Option Bool) (termination : Option Nat)
    (correlation : Option Bool) : Bool × Option Nat × Bool :=
  (simConn == some true,
   if simConn == some true then termination else none,
   correlation == some true)

/-- The transport mode accompanies the MPQUIC functionalities only, the IP and
Ethernet variants needing "EnATSSS_v3". -/
@[req "REQ-29512-5.6.2.10-012" "REQ-29512-5.6.2.10-013"]
def validTransportMode (f : Features) (steerFun : String) (transportMode : Option String) :
    Bool :=
  let needs := steerFun == "MPQUIC-UDP" ||
    (f.has "EnATSSS_v3" && (steerFun == "MPQUIC-IP" || steerFun == "MPQUIC-E"))
  if needs then transportMode.isSome else transportMode.isNone

/-! ## "ChargingData", "UsageMonitoringData", "RedirectInformation" -/

@[req "REQ-29512-5.6.2.11-001" "REQ-29512-5.6.2.11-002" "REQ-29512-5.6.2.11-003"]
def chargingDefaults (initial : Bool) (ratingGroup : Option Nat) (sdfHandling held : Option Bool) :
    Bool × Bool :=
  (requiredWhen initial ratingGroup.isSome, withDefault sdfHandling held false)

@[req "REQ-29512-5.6.2.12-001" "REQ-29512-5.6.2.12-002"]
def measured (inactivity : Option Nat) (idle : Nat) (excluded : List String) (rule : String) :
    Bool :=
  inactivity.all (idle ≤ ·) && !excluded.contains rule

@[req "REQ-29512-5.6.2.13-001" "REQ-29512-5.6.2.13-002" "REQ-29512-5.6.2.13-003"]
def redirectEnabled (initial : Bool) (new : Option Bool) (held : Bool) : Option Bool :=
  if initial then (if new == some true then some true else none)
  else some (new.getD held)

/-! ## "FlowInformation" (5.6.2.14) and packet filters (5.6.2.30) -/

/-- The direction given with an Ethernet flow description is downlink, and an
address without a direction is read downlink. -/
@[req "REQ-29512-5.6.2.14-001" "REQ-29512-5.6.2.14-002"]
def validEthDirection (fDir : Option String) : Bool := fDir.all (· == "DOWNLINK")

/-- Whether the packet filters are signalled to the UE. -/
@[req "REQ-29512-5.6.2.14-003" "REQ-29512-5.6.2.14-004" "REQ-29512-5.6.2.14-005"]
def signalledToUe (packetFilterUsage : Option Bool) : Bool := packetFilterUsage == some true

/-- A string of hexadecimal digits "0" to "9" and "A" to "F", each four bits. -/
@[req "REQ-29512-5.6.2.14-006" "REQ-29512-5.6.2.14-007" "REQ-29512-5.6.2.14-008"
  "REQ-29512-5.6.2.30-001"]
def validHexString (s : String) : Bool :=
  s.toList.all fun c => c.isDigit || ('A' ≤ c && c ≤ 'F')

@[req "REQ-29512-5.6.2.30-002" "REQ-29512-5.6.2.30-003"]
def hexBits (s : String) : Nat := 4 * s.length

#guard validHexString "0A9F"
#guard !validHexString "0a"

/-! ## "QosCharacteristics" (5.6.2.16) and "ChargingInformation" (5.6.2.17) -/

@[req "REQ-29512-5.6.2.16-003"]
def gbrOnlyAttribute (gbrFlow : Bool) (present : Bool) : Bool := absentWhen (!gbrFlow) present

/-- Which CHF identifiers accompany the addresses without "CHFsetSupport". -/
structure ChfInfo where
  primaryAddress : Option String := none
  secondaryAddress : Option String := none
  primaryInstanceId : Option String := none
  primarySetId : Option String := none
  secondaryInstanceId : Option String := none
  secondarySetId : Option String := none
  deriving DecidableEq, Repr

/-- Addresses may be left out with "CHFsetSupport", otherwise the primary one is
present, with identifiers when available. -/
@[req "REQ-29512-5.6.2.17-001" "REQ-29512-5.6.2.17-002" "REQ-29512-5.6.2.17-003"
  "REQ-29512-5.6.2.17-004"]
def ChfInfo.primaryOk (f : Features) (setId instanceId : Option String) (c : ChfInfo) : Bool :=
  requiredWhen (!f.has "CHFsetSupport") c.primaryAddress.isSome &&
    requiredWhen setId.isSome c.primarySetId.isSome &&
    requiredWhen instanceId.isSome c.primaryInstanceId.isSome

@[req "REQ-29512-5.6.2.17-005" "REQ-29512-5.6.2.17-006" "REQ-29512-5.6.2.17-007"
  "REQ-29512-5.6.2.17-008"]
def ChfInfo.secondaryOk (f : Features) (setId instanceId : Option String) (c : ChfInfo) : Bool :=
  f.has "CHFsetSupport" ||
    (requiredWhen setId.isSome c.secondarySetId.isSome &&
      requiredWhen instanceId.isSome c.secondaryInstanceId.isSome)

end FiveGLean.TS29512
