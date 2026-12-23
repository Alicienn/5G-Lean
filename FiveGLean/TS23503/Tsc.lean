/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.503 clauses 6.1.3.23 to 6.1.3.31: time sensitive networking and related policy

The sessions a TSN AF or TSCTSF opens with the PCF, the port management information, QoS for
UEs that are not identified by an address, network slice replacement and the devices behind
a UE that do not support 3GPP.
-/

namespace FiveGLean.TS23503.Tsc

open FiveGLean.Spec

/-! ## Time sensitive networking and communication (6.1.3.23) -/

/-- Who asks the PCF for time sensitive communication. -/
inductive Requester where
  | tsnAf | tsctsf
  deriving DecidableEq, Repr

/-- A port or user plane node management information container. -/
structure Container where
  portNumber : Option Nat := none
  payload : List Nat
  deriving DecidableEq, Repr

/-- The parameters of the AF for the PCF: containers and, optionally, a notification target
and correlation identifier for the events of these containers from the UPF. -/
@[req "REQ-23503-6.1.3.23-004" "REQ-23503-6.1.3.23-005" "REQ-23503-6.1.3.23-006"
  "REQ-23503-6.1.3.23-007"]
structure Parameters where
  portContainers : List Container := []
  nodeContainer : Option Container := none
  notification : Option (String × Nat) := none
  deriving DecidableEq, Repr

/-- The parameters of the TSCTSF are the same. -/
@[req "REQ-23503-6.1.3.23-010" "REQ-23503-6.1.3.23-011" "REQ-23503-6.1.3.23-012"
  "REQ-23503-6.1.3.23-013"]
def Parameters.empty (p : Parameters) : Bool :=
  p.portContainers.isEmpty && p.nodeContainer.isNone && p.notification.isNone

/-- With parameters to send and no AF session with the PCF, the TSCTSF creates one. -/
@[req "REQ-23503-6.1.3.23-008" "REQ-23503-6.1.3.23-019"]
def ensureSession (sessions : List Nat) (pdu : Nat) (p : Parameters) : List Nat :=
  if p.empty || sessions.contains pdu then sessions else pdu :: sessions

theorem ensureSession_present (s : List Nat) (n : Nat) (p : Parameters)
    (h : p.empty = false) : n ∈ ensureSession s n p := by
  unfold ensureSession
  split
  · rename_i hc
    simpa [h] using hc
  · exact List.mem_cons_self

/-- The port state of NW-TT and DS-TT in the containers determines the port pairs for
(g)PTP delivery. -/
@[req "REQ-23503-6.1.3.23-002" "REQ-23503-6.1.3.23-014"]
inductive PortState where
  | leader | follower | passive | disabled
  deriving DecidableEq, Repr

/-- Pairs of a leader port with a follower port of another node. -/
def portPairs (ports : List (Nat × PortState)) : List (Nat × Nat) :=
  (ports.filter (·.2 == .leader)).flatMap fun l =>
    (ports.filter (·.2 == .follower)).map fun f => (l.1, f.1)

theorem portPairs_states (ps : List (Nat × PortState)) :
    ∀ p ∈ portPairs ps, (p.1, PortState.leader) ∈ ps ∧ (p.2, PortState.follower) ∈ ps := by
  intro p hp
  obtain ⟨l, hl, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hp
  have hl' := List.mem_filter.1 hl
  have hf' := List.mem_filter.1 hf
  simp only [beq_iff_eq] at hl' hf'
  refine ⟨?_, ?_⟩
  · have : l = (l.1, .leader) := by
      rw [← hl'.2]
    rw [← this]; exact hl'.1
  · have : f = (f.1, .follower) := by
      rw [← hf'.2]
    rw [← this]; exact hf'.1

/-- The AF asks for QoS treatment of the (g)PTP flows on that basis, and builds IEEE 802.1
managed objects to interwork with TSN networks. -/
@[req "REQ-23503-6.1.3.23-001" "REQ-23503-6.1.3.23-003" "REQ-23503-6.1.3.23-015"]
def ptpRequests (pairs : List (Nat × Nat)) (qos : String) : List (Nat × Nat × String) :=
  pairs.map fun p => (p.1, p.2, qos)

/-- A time sensitive communication request with the specific QoS and traffic
characteristics. -/
@[req "REQ-23503-6.1.3.23-009"]
structure TscRequest where
  ue : Nat
  qos : String
  periodicity : Option Nat := none
  burstArrival : Option Nat := none
  batAdaptation : Bool := false
  batWindow : Option (Nat × Nat) := none
  periodicityRange : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- With a BAT adaptation capability, a BAT window or a periodicity range the TSCTSF
subscribes to the BAT offset notification. -/
@[req "REQ-23503-6.1.3.23-016"]
def subscribesBatOffset (r : TscRequest) : Bool :=
  r.batAdaptation || r.batWindow.isSome || r.periodicityRange.isSome

/-- The AF may subscribe to the status of the time synchronization service of UEs from the
TSCTSF, which judges the clock quality acceptance criteria of the AF. -/
@[req "REQ-23503-6.1.3.23-017" "REQ-23503-6.1.3.23-018"]
def clockAcceptable (maximumErrorNs measuredErrorNs : Nat) : Bool :=
  measuredErrorNs ≤ maximumErrorNs

/-- The TSCTSF subscribes to extra UE addresses of the session, from framed routes or IPv6
prefix delegation. -/
@[req "REQ-23503-6.1.3.23-020" "REQ-23503-6.1.3.23-021"]
def notifiedAddresses (subscribed : Bool) (addresses : List String) : List String :=
  if subscribed then addresses else []

/-- When first told of a DetNet router the TSCTSF may subscribe to the changes of its node
management information, and after receiving the NW-TT port numbers to those of each port. -/
@[req "REQ-23503-6.1.3.23-022" "REQ-23503-6.1.3.23-023"]
def portSubscriptions (ports : List Nat) : List Nat := ports.eraseDups

/-- The information of a DetNet network side port, and the YANG configuration of the DetNet
controller with traffic characteristics and, with 3GPP extensions supported on both sides,
the 5GS specific latency and loss. -/
@[req "REQ-23503-6.1.3.23-024" "REQ-23503-6.1.3.23-025" "REQ-23503-6.1.3.23-026"]
structure DetNetConfig where
  traffic : String
  maxLatencyNs : Option Nat := none
  maxLoss : Option Nat := none
  deriving DecidableEq, Repr

/-- The 5GS specific values count only if both sides support the extension. -/
def effective (tsctsfSupports controllerSupports : Bool) (c : DetNetConfig) : DetNetConfig :=
  if tsctsfSupports && controllerSupports then c
  else { c with maxLatencyNs := none, maxLoss := none }

theorem effective_without_support (c : DetNetConfig) (b : Bool) :
    (effective false b c).maxLatencyNs = none := rfl

/-- The TSCTSF subscribes to the resource allocation outcome and flow deactivation, so
that the DetNet controller learns of unmet requirements. -/
@[req "REQ-23503-6.1.3.23-027" "REQ-23503-6.1.3.23-028"]
def notifyController (allocationFailed deactivated : Bool) : Bool :=
  allocationFailed || deactivated

/-! ## QoS for UEs not identified by an address (6.1.3.28) -/

/-- The request of an AF for a UE, by GPSI, or a group, by external group identifier, for a
DNN and S-NSSAI, with monitoring and traffic characteristics. -/
@[req "REQ-23503-6.1.3.28-001" "REQ-23503-6.1.3.28-002" "REQ-23503-6.1.3.28-003"]
inductive Target where
  | ue (gpsi : String) | group (externalGroupId : String)
  deriving DecidableEq, Repr

/-- The content of the request. -/
@[req "REQ-23503-6.1.3.28-004" "REQ-23503-6.1.3.28-005" "REQ-23503-6.1.3.28-006"]
structure GroupQosRequest where
  dnn : String
  snssai : Nat
  target : Target
  flows : List String
  qos : String
  monitoring : List String := []
  traffic : Option Nat := none
  /-- Temporal invalidity condition (start time, end time): no user payload is
  expected then. -/
  invalidity : Option (Nat × Nat) := none
  /-- Events the AF subscribes to (clause 6.1.3.18). -/
  events : List String := []
  deriving DecidableEq, Repr

/-- Besides DNN, S-NSSAI, target and flows the request may carry traffic
characteristics, QoS parameters, QoS parameters to monitor, a temporal invalidity
condition and event subscriptions. -/
@[req "REQ-23503-6.1.3.28-007" "REQ-23503-6.1.3.28-008" "REQ-23503-6.1.3.28-009"
  "REQ-23503-6.1.3.28-011"]
def GroupQosRequest.full (dnn : String) (snssai : Nat) (target : Target) (flows : List String)
    (qos : String) (monitoring : List String) (traffic : Option Nat)
    (events : List String) : GroupQosRequest :=
  { dnn, snssai, target, flows, qos, monitoring, traffic, events }

/-- Whether no user payload is expected at time `t`, from the invalidity condition
(start included, end excluded). -/
@[req "REQ-23503-6.1.3.28-010"]
def GroupQosRequest.noPayloadAt (r : GroupQosRequest) (t : Nat) : Bool :=
  r.invalidity.any fun (s, e) => decide (s ≤ t) && decide (t < e)

/-- The members a request applies to. -/
def members (groups : String → List String) (r : GroupQosRequest) : List String :=
  match r.target with
  | .ue g => [g]
  | .group g => groups g

theorem members_single (gr : String → List String) (r : GroupQosRequest) (g : String)
    (h : r.target = .ue g) : members gr r = [g] := by
  simp [members, h]

/-! ## Network slice replacement (6.1.3.29) -/

/-- The subscription data of one S-NSSAI, by item name. -/
abbrev Subscription := List (String × String)

/-- The PCF sets the replacement trigger, may get the subscription data of the replaced and
of the alternative S-NSSAI from the UDR, and combines them: where both have an item, that of
the replaced S-NSSAI is taken. -/
@[req "REQ-23503-6.1.3.29-001" "REQ-23503-6.1.3.29-002" "REQ-23503-6.1.3.29-003"
  "REQ-23503-6.1.3.29-004"]
def combine (replaced alternative : Subscription) : Subscription :=
  replaced ++ alternative.filter fun a => !(replaced.map (·.1)).contains a.1

theorem combine_prefers_replaced (r a : Subscription) (k v : String)
    (h : r.lookup k = some v) : (combine r a).lookup k = some v := by
  unfold combine
  rw [List.lookup_append, h]
  rfl

/-- The decision is otherwise based on the replaced S-NSSAI, and its usage monitoring may go
on. -/
@[req "REQ-23503-6.1.3.29-005" "REQ-23503-6.1.3.29-006" "REQ-23503-6.1.3.29-007"]
def policyBasis (replaced : Subscription) : Subscription := replaced

/-! ## Devices without 3GPP support behind a UE (6.1.3.31) -/

/-- A device identifier with its user plane address, both received from the UE in a PDU
session modification. -/
@[req "REQ-23503-6.1.3.31-001" "REQ-23503-6.1.3.31-003"]
structure Device where
  id : String
  address : Option String := none
  deriving DecidableEq, Repr

/-- The outcome of the modification. -/
inductive Outcome where
  | accepted | rejectedDeviceMissing
  deriving DecidableEq, Repr

/-- A device identifier without address makes the PCF reject the policy modification, and
the SMF reject the PDU session modification with the cause that a device identifier is not
present. -/
@[req "REQ-23503-6.1.3.31-004"]
def admit (devices : List Device) : Outcome :=
  if devices.all (·.address.isSome) then .accepted else .rejectedDeviceMissing

theorem admit_rejects (ds : List Device) (d : Device) (h : d ∈ ds) (ha : d.address = none) :
    admit ds = .rejectedDeviceMissing := by
  unfold admit
  have : ds.all (·.address.isSome) = false := by
    rw [List.all_eq_false]
    exact ⟨d, h, by simp [ha]⟩
  simp [this]

/-- A rule with the device identifier it applies to. -/
structure DeviceRule where
  id : Nat
  device : Option String := none
  deriving DecidableEq, Repr

/-- When interworking to EPS, by operator policy, the rules are made independent of device
identifiers; removed or updated devices make the PCF remove or update the rules and start a
modification, after which the SMF removes or updates QoS and N4 rules. -/
@[req "REQ-23503-6.1.3.31-002" "REQ-23503-6.1.3.31-005"]
def removeDevices (removed : List String) (rules : List DeviceRule) : List DeviceRule :=
  rules.filter fun r => !r.device.any removed.contains

theorem removeDevices_clears (ds : List String) (rules : List DeviceRule) :
    ∀ r ∈ removeDevices ds rules, ∀ d, r.device = some d → d ∉ ds := by
  intro r hr d hd
  have := (List.mem_filter.1 hr).2
  simpa [hd] using this

end FiveGLean.TS23503.Tsc
