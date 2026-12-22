/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: SMF services (clause 5.2.8)

The optional information of the service operations as catalogues, and the rules
those operations impose as executable functions.
-/

namespace FiveGLean.TS23502.SmfServices

open FiveGLean.Spec

/-- The PDU Session update services are used at AMF change (maintenance or failure, CM-CONNECTED or CM-IDLE mobility), for MO small data from AMF to SMF, and between SMFs for session handling and small data. -/
@[req "REQ-23502-5.2.8.2.1-001" "REQ-23502-5.2.8.2.1-002" "REQ-23502-5.2.8.2.1-003"
  "REQ-23502-5.2.8.2.1-004"]
def amfSmfUses : List String :=
  ["amfMaintenance", "amfFailure", "connectedAmfMobility", "idleAmfMobility"]

/-- Uses between AMF and SMF and between SMFs. -/
@[req "REQ-23502-5.2.8.2.1-005" "REQ-23502-5.2.8.2.1-006" "REQ-23502-5.2.8.2.1-007"
  "REQ-23502-5.2.8.2.1-008"]
def smfSmfUses : List String :=
  ["moSmallDataAmfToSmf", "vhSessionHandling", "moSmallDataToSmf", "mtSmallDataToVsmf"]

/-- Optional inputs of Nsmf_PDUSession_Update. -/
@[req "REQ-23502-5.2.8.2.3-001"]
def smContextUpdateInputs : List String :=
  ["uli", "ueTimeZone", "anType", "pduSessionRelease", "servingNetwork", "smContextId",
   "qosRules", "epsBearerContexts", "n9TunnelInfo", "requestedQos", "non3gppDeviceInfo",
   "smCapability", "smMessageInfo", "pduReleaseIndication", "chargingPause",
   "dnRequestContainer", "doNotNotifyUe", "ebiAllocation", "secondaryRatUsage",
   "accessTypeChangeable", "extendedNasSmTimer", "dnaiList", "multiHoming", "ulclInsertion",
   "ulclRemoval", "localPsaPrefix", "localPsaDnai", "ulclTunnel", "n4Information",
   "handoverComplete", "relocationCancel"]

/-- For emergency services of an unauthenticated UE with USIM, the AMF gives SUPI and PEI and marks the SUPI as not authenticated. -/
@[req "REQ-23502-5.2.8.2.5-001"]
def emergencyIdentity (supi pei : Nat) : Nat × Nat × Bool := (supi, pei, false)

/-- The SMF may update the SMF derived RAN parameter tuning and report a downlink data notification failure with the NEF correlation ID. -/
@[req "REQ-23502-5.2.8.2.8-001" "REQ-23502-5.2.8.2.8-002"]
def amfUpdate (ddnFailure : Bool) (correlationId : Nat) : Option Nat :=
  if ddnFailure then some correlationId else none

/-- A consumer may request the SM context for interworking, handover, context transfer, I-SMF or V-SMF change, or OAM, possibly only part of it. -/
@[req "REQ-23502-5.2.8.2.10-001" "REQ-23502-5.2.8.2.10-002" "REQ-23502-5.2.8.2.10-003"]
def requestContext (context : List String) (part : Option String) : List String :=
  match part with
  | some p => context.filter (· == p)
  | none => context

/-- Trace records carry the OMC identity, and the bit rates have an averaging window. -/
@[req "REQ-23502-5.2.8.2.10-004" "REQ-23502-5.2.8.2.10-005"]
def traceAndRate (omc window : Nat) : Nat × Nat := (omc, window)

/-- A stored SM context may be transferred to another SMF instance, possibly triggered by OAM. -/
@[req "REQ-23502-5.2.8.2.11-001" "REQ-23502-5.2.8.2.11-002"]
def transferContext (stored : List (Nat × Nat)) (session target : Nat) : List (Nat × Nat) :=
  stored.map fun e => if e.1 == session then (e.1, target) else e

/-! ## SMF exposure events (5.2.8.3) -/

/-- UE address allocation or change: content of the notification. -/
@[req "REQ-23502-5.2.8.3.1-001" "REQ-23502-5.2.8.3.1-002" "REQ-23502-5.2.8.3.1-003"
  "REQ-23502-5.2.8.3.1-004"]
def addressEvent : List String :=
  ["ueAddressAllocated", "ueAddressReleased", "pduSessionType", "dnn"]

/-- Further fields of the address event and the UP path change event. -/
@[req "REQ-23502-5.2.8.3.1-005" "REQ-23502-5.2.8.3.1-006" "REQ-23502-5.2.8.3.1-007"
  "REQ-23502-5.2.8.3.1-008"]
def addressEventFields : List String :=
  ["ueAddress", "ratType", "upPathChange"]

/-- UP path change: type, DNAI, address and N6 routing. -/
@[req "REQ-23502-5.2.8.3.1-009" "REQ-23502-5.2.8.3.1-010" "REQ-23502-5.2.8.3.1-011"
  "REQ-23502-5.2.8.3.1-012"]
def upPathFields : List String :=
  ["earlyOrLate", "dnai", "ueAddress", "n6TrafficRouting"]

/-- Candidate DNAIs, common EAS change, simultaneous connectivity failure and QoS monitoring. -/
@[req "REQ-23502-5.2.8.3.1-013" "REQ-23502-5.2.8.3.1-014" "REQ-23502-5.2.8.3.1-015"
  "REQ-23502-5.2.8.3.1-016"]
def edgeFields : List String :=
  ["candidateDnais", "commonEasChange", "simultaneousConnectivityFailure",
   "qosMonitoringReport"]

/-- A PCC rule set for NEF or AF may implicitly subscribe the SMF to the event, and a MA PDU Session may report two access types. -/
@[req "REQ-23502-5.2.8.3.1-017" "REQ-23502-5.2.8.3.1-018"]
def reportedAccessTypes (ma : Bool) (types : List Nat) : List Nat :=
  if ma then types.take 2 else types.take 1

/-- PLMN change and satellite backhaul events. -/
@[req "REQ-23502-5.2.8.3.1-019" "REQ-23502-5.2.8.3.1-020" "REQ-23502-5.2.8.3.1-021"
  "REQ-23502-5.2.8.3.1-022"]
def plmnChangeFields : List String :=
  ["newPlmn", "localOffloadPossible", "hplmnDnnSnssai", "satelliteBackhaulCategory"]

/-- Downlink data delivery status reports. -/
@[req "REQ-23502-5.2.8.3.1-023" "REQ-23502-5.2.8.3.1-024" "REQ-23502-5.2.8.3.1-025"
  "REQ-23502-5.2.8.3.1-026"]
def downlinkDeliveryStatus : List String :=
  ["status", "buffered", "discarded", "transmittedAfterBuffering"]

/-- QoS flow allocation: QoS characteristics, rates, loss rate and identities. -/
@[req "REQ-23502-5.2.8.3.1-027" "REQ-23502-5.2.8.3.1-028" "REQ-23502-5.2.8.3.1-029"
  "REQ-23502-5.2.8.3.1-030"]
def qosFlowAllocationFields : List String :=
  ["fiveQiOrQosCharacteristics", "maxPacketLossRate", "gfbr", "mfbr", "dnn", "snssai",
   "pduSessionId", "supi"]

/-- QoS Flow change and deallocation are reported whenever traffic is bound to a flow with new parameters or a flow is released; the target may be a SUPI, a group or any UE. -/
@[req "REQ-23502-5.2.8.3.1-031" "REQ-23502-5.2.8.3.1-032" "REQ-23502-5.2.8.3.1-033"
  "REQ-23502-5.2.8.3.1-034"]
def qosEventDue (boundFlowModified released : Bool) : Bool := boundFlowModified || released

/-- The same targets apply to the deallocation event, and UPF events may be subscribed indirectly through the SMF, giving the UPF event. -/
@[req "REQ-23502-5.2.8.3.1-035" "REQ-23502-5.2.8.3.1-036" "REQ-23502-5.2.8.3.1-037"
  "REQ-23502-5.2.8.3.1-038"]
def indirectUpfSubscription (events : List String) : List String :=
  events.filter fun e => e == "QoSMonitoring" || e == "UserDataUsageMeasures" ||
    e == "UserDataUsageTrends"

/-- The target of SMF reporting is a PDU Session, a UE, a group, any UE or any session, and an acknowledgement may carry N6 routing for the target DNAI. -/
@[req "REQ-23502-5.2.8.3.1-039" "REQ-23502-5.2.8.3.1-040" "REQ-23502-5.2.8.3.1-041"]
inductive SmfTarget where
  | pduSession (id : Nat)
  | ue (supi : Nat)
  | group (internalGroupId : Nat)
  | anyUe (dnn : Option String)
  | anySession
  deriving DecidableEq, Repr

/-- A failed event notification towards the AMF sets a cause value. -/
@[req "REQ-23502-5.2.8.3.2-001"]
def eventResult (ok : Bool) (cause : Nat) : Option Nat := if ok then none else some cause

/-- Optional inputs to influence uplink buffering and EAS replacement. -/
@[req "REQ-23502-5.2.8.3.2A-001" "REQ-23502-5.2.8.3.2A-002"]
def bufferingInputs : List String :=
  ["eventParameters", "startUplinkBuffering", "easIpReplacement", "flowDescription"]

end FiveGLean.TS23502.SmfServices
