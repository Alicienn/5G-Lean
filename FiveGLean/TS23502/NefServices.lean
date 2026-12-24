/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: NEF services (clauses 5.1.1 and 5.2.6)

The rules that the service operations impose, as executable functions. Optional inputs
are given by the items that are present.
-/

namespace FiveGLean.TS23502.NefServices

open FiveGLean.Spec

/-- A capability that an NF exposes as a service on its service based interface may be
re-used by other NFs. -/
@[req "REQ-23502-5.1.1-001"]
def serviceReusable (provider consumer capability : Nat) (exposed : List Nat) : Bool :=
  exposed.contains capability && consumer != provider

/-- UE addressing information is an IP address or a MAC address. -/
inductive UeAddress where
  | ip (address : Nat)
  | mac (address : Nat)
  deriving DecidableEq, Repr

/-- In all operations the addressing information may be an IP address or a MAC address of
the UE: the UE that holds it. -/
@[req "REQ-23502-5.2.6.4.1-001"]
def findUe (ipOf macOf : Nat → Option Nat) (ues : List Nat) : UeAddress → Option Nat
  | .ip a => ues.find? fun u => ipOf u == some a
  | .mac a => ues.find? fun u => macOf u == some a

/-- With a NAT at the PSA UPF, the UE IP address may come with its port number. -/
@[req "REQ-23502-5.2.6.7.2-001"]
def ueAddressInput (ip port : Nat) (natAtPsa providePort : Bool) : Nat × Option Nat :=
  (ip, if natAtPsa && providePort then some port else none)

/-- Events of a traffic influence notification. -/
inductive InfluenceEvent where
  | upPathManagement
  | other (code : Nat)
  deriving DecidableEq, Repr

/-- The notification to the AF may report the UP path management event:
(operation, AF Transaction Id, event). -/
@[req "REQ-23502-5.2.6.7.5-001"]
def trafficInfluenceNotify (transaction : Nat) (upPathReport : Bool) (otherEvent : Nat) :
    String × Nat × InfluenceEvent :=
  ("Nnef_TrafficInfluence_Notify", transaction,
    if upPathReport then .upPathManagement else .other otherEvent)

/-- Optional inputs of the application relocation information. -/
inductive RelocationInput where
  | n6TrafficRouting | startUplinkBuffering | easIpReplacement
  deriving DecidableEq, Repr

/-- The optional inputs are routing information, the indication to start buffering uplink
traffic and EAS IP replacement information. -/
@[req "REQ-23502-5.2.6.7.6-001"]
def relocationInputs (present : RelocationInput → Bool) : List RelocationInput :=
  [.n6TrafficRouting, .startUplinkBuffering, .easIpReplacement].filter present

/-- The notification destination of the AF is derived from the configured mapping of SME addresses. -/
@[req "REQ-23502-5.2.6.10.2-001"]
def notificationUrl (mapping : List (Nat × String)) (sme : Nat) : Option String :=
  (mapping.find? (·.1 == sme)).map (·.2)

/-- The UEs that service parameters apply to. -/
inductive ParameterScope where
  | targets (ues : List Nat) (group : Option Nat) (roamerPlmns : List Nat)
  | anyUeOfPlmn (nefPlmn serviceDescriptor : Nat)
  deriving DecidableEq, Repr

/-- Without target UEs, group and inbound roamer PLMN IDs, the parameters apply to any UE
of the PLMN of the NEF that uses the described service. -/
@[req "REQ-23502-5.2.6.11.2-001"]
def parameterScope (ues : List Nat) (group : Option Nat) (roamerPlmns : List Nat)
    (nefPlmn serviceDescriptor : Nat) : ParameterScope :=
  if ues.isEmpty && group.isNone && roamerPlmns.isEmpty then
    .anyUeOfPlmn nefPlmn serviceDescriptor
  else .targets ues group roamerPlmns

/-- With non-3GPP device identifiers no other service parameter is present. -/
@[req "REQ-23502-5.2.6.11.2-002"]
def validServiceParameters (nonThreeGpp : Bool) (others : List String) : Bool :=
  !nonThreeGpp || others.isEmpty

/-- Optional inputs of the service parameter notification. -/
inductive NotifyInput where
  | dnn | snssai | roamerPlmnIds | externalGroupId | eventInformation
  | authorizationUpdate
  deriving DecidableEq, Repr

/-- The optional inputs of the notification; the event information of a UE Policies
delivery outcome may hold the result and, when unsuccessful, the reason:
(inputs, (success, reason)). -/
@[req "REQ-23502-5.2.6.11.6-001"]
def notifyInputs (present : NotifyInput → Bool) (outcome : Option (Bool × Nat)) :
    List NotifyInput × Option (Bool × Option Nat) :=
  ([.dnn, .snssai, .roamerPlmnIds, .externalGroupId, .eventInformation,
      NotifyInput.authorizationUpdate].filter present,
    outcome.map fun o => (o.1, if o.1 then none else some o.2))

/-- Events of the service parameter notification. -/
inductive ParameterEvent where
  | uePolicyDeliveryOutcome
  | other (code : Nat)
  deriving DecidableEq, Repr

/-- The Event ID may be the outcome of UE Policies delivery. -/
@[req "REQ-23502-5.2.6.11.6-002"]
def parameterEventId (deliveryReport : Bool) (otherEvent : Nat) : ParameterEvent :=
  if deliveryReport then .uePolicyDeliveryOutcome else .other otherEvent

/-- A common SCEF+NEF service is unavailable when the serving node no longer supports it. -/
@[req "REQ-23502-5.2.6.12.1-001"]
def serviceAvailable (supported : List String) (service : String) : Bool := supported.contains service

/-- UE radio capability IDs are removed by ID value or by IMEI/TAC. -/
@[req "REQ-23502-5.2.6.17.3-001"]
def removeCapabilityIds (ids : List (Nat × Nat)) (byId byTac : List Nat) : List (Nat × Nat) :=
  ids.filter fun e => !byId.contains e.1 && !byTac.contains e.2

/-- A media specification exists only for data channel media. -/
@[req "REQ-23502-5.2.6.40.5-002"]
def mediaSpecification (mediaType : String) (spec : String) : Option String :=
  if mediaType == "DC" then some spec else none

end FiveGLean.TS23502.NefServices
