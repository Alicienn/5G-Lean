/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: NEF services (clauses 5.1.1 and 5.2.6)

The optional information of the service operations as catalogues, and the rules
those operations impose as executable functions.
-/

namespace FiveGLean.TS23502.NefServices

open FiveGLean.Spec

/-- A NF may expose a capability as a service on its service based interface, reusable by other NFs. -/
@[req "REQ-23502-5.1.1-001"]
def expose (services : List String) (name : String) : List String :=
  if services.contains name then services else services ++ [name]

/-- UE addressing information is an IP address or a MAC address. -/
@[req "REQ-23502-5.2.6.4.1-001"]
inductive UeAddress where
  | ip (address : Nat)
  | mac (address : Nat)
  deriving DecidableEq, Repr

/-- With a NAT at the PSA UPF a port number comes with the UE IP address. -/
@[req "REQ-23502-5.2.6.7.2-001"]
def ueEndpoint (ip : Nat) (natPort : Option Nat) : Nat × Option Nat := (ip, natPort)

/-- The subscribed event may be the UP path management event. -/
@[req "REQ-23502-5.2.6.7.5-001"]
def isUpPathEvent (event : String) : Bool := event == "UP_PATH_CHANGE"

/-- Optional inputs of the traffic influence notification: routing, uplink buffering and EAS replacement. -/
@[req "REQ-23502-5.2.6.7.6-001" "REQ-23502-5.2.6.7.6-002"]
def upPathInputs : List String :=
  ["n6TrafficRouting", "startUplinkBuffering", "easIpReplacement"]

/-- The notification destination of the AF is derived from the configured mapping of SME addresses. -/
@[req "REQ-23502-5.2.6.10.2-001"]
def notificationUrl (mapping : List (Nat × String)) (sme : Nat) : Option String :=
  (mapping.find? (·.1 == sme)).map (·.2)

/-- Without target UEs or PLMNs the parameters apply to any UE of the NEF PLMN; with non-3GPP device identifiers no other parameter is present. -/
@[req "REQ-23502-5.2.6.11.2-001" "REQ-23502-5.2.6.11.2-002"]
def validServiceParameters (nonThreeGpp : Bool) (others : List String) : Bool :=
  !nonThreeGpp || others.isEmpty

/-- Notification of service parameter delivery outcome. -/
@[req "REQ-23502-5.2.6.11.6-001" "REQ-23502-5.2.6.11.6-002"]
def serviceParameterNotification : List String :=
  ["dnn", "snssai", "roamerPlmnIds", "externalGroupId", "eventInformation", "deliveryOutcome",
   "authorizationUpdate"]

/-- A common SCEF+NEF service is unavailable when the serving node no longer supports it. -/
@[req "REQ-23502-5.2.6.12.1-001"]
def serviceAvailable (supported : List String) (service : String) : Bool := supported.contains service

/-- UE radio capability IDs are removed by ID value or by IMEI/TAC. -/
@[req "REQ-23502-5.2.6.17.3-001"]
def removeCapabilityIds (ids : List (Nat × Nat)) (byId byTac : List Nat) : List (Nat × Nat) :=
  ids.filter fun e => !byId.contains e.1 && !byTac.contains e.2

/-- The session identifier is missing when establishment failed; a media specification exists only for data channel media. -/
@[req "REQ-23502-5.2.6.40.5-001" "REQ-23502-5.2.6.40.5-002"]
def mediaSpecification (mediaType : String) (spec : String) : Option String :=
  if mediaType == "DC" then some spec else none

end FiveGLean.TS23502.NefServices
