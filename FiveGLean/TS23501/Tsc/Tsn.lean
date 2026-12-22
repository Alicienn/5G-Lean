/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Tsc.Assistance

/-!
# TS 23.501: 5GS as a TSN or DetNet node (clauses 5.28)

Ports and management containers, the QoS mapping of TSN streams, exposure to a
DetNet controller and the TN layer containers.
-/

namespace FiveGLean.TS23501.Tsc

open FiveGLean.Spec

/-! ## Clause 5.28.1: the bridge -/

/-- A 5GS TSN bridge: one NW-TT in the UPF with possibly several ports. -/
@[req "REQ-23501-5.28.1-001" "REQ-23501-5.28.3.1-003"]
structure Bridge where
  upf : Nat
  nwTtPorts : List Nat
  deriving DecidableEq, Repr

/-- What the SMF indicates to the UPF for a PDU Session: network instance, DNN
and S-NSSAI. -/
@[req "REQ-23501-5.28.1-002" "REQ-23501-5.28.1-003"]
structure N6Indication where
  networkInstance : Option Nat
  dnnSnssai : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-! ## Clauses 5.28.2 and 5.28.3: QoS information and management containers -/

/-- TSN QoS information derived from priority, bridge delay and optional
schedule. -/
structure TsnQos where
  priority : Nat
  delay : Nat
  schedule : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23501-5.28.2-001"]
def deriveQos (priority bridgeDelayValue : Nat) (schedule : Option Nat) : TsnQos :=
  ⟨priority, bridgeDelayValue, schedule⟩

/-- The port number of a PDU Session is reported by the UPF and stored in the
SMF. -/
@[req "REQ-23501-5.28.3.1-001"]
def storePort (ports : List (Nat × Nat)) (session port : Nat) : List (Nat × Nat) :=
  (session, port) :: ports.filter (·.1 != session)

theorem storePort_lookup (p s n) : (storePort p s n).lookup s = some n := by simp [storePort]

/-- Port and user plane node management information travel transparently in
containers between TSN AF or TSCTSF and DS-TT or NW-TT. -/
@[req "REQ-23501-5.28.3.1-002" "REQ-23501-5.28.3.1-004"]
inductive Container where
  /-- PMIC, per port. -/
  | port (data : List UInt8)
  /-- UMIC, per user plane node. -/
  | node (data : List UInt8)
  deriving DecidableEq, Repr

def relay (c : Container) : Container := c

/-- The UPF reports to the SMF over N4, or directly to the TSN AF or TSCTSF when
both support it and the AF asked. -/
@[req "REQ-23501-5.28.3.1-005" "REQ-23501-5.28.3.2-001" "REQ-23501-5.28.3.2-002"]
def reportTargets (afAsked smfSupports upfSupports : Bool) : List String :=
  if afAsked && smfSupports && upfSupports then ["AF"] else ["SMF"]

/-! ## Clause 5.28.4: QoS mapping -/

/-- A row of the mapping table of the PCF. -/
@[req "REQ-23501-5.28.4-001"]
structure MappingRow where
  trafficClass : Nat
  delay : Nat
  burst : Nat
  priority : Nat
  fiveQi : Nat
  fiveQiPriority : Nat
  deriving DecidableEq, Repr

/-- The mapping matches delay, aggregated burst size and priority. -/
@[req "REQ-23501-5.28.4-002" "REQ-23501-5.28.4-004"]
def mapStream (table : List MappingRow) (cls delay burst : Nat) : Option MappingRow :=
  table.find? fun r => r.trafficClass == cls && r.delay ≤ delay && burst ≤ r.burst

/-- A table preserves priorities when a higher TSN priority maps to a higher
(numerically smaller) 5GS priority level. -/
def preservesPriorities (table : List MappingRow) : Bool :=
  table.all fun a => table.all fun b => !(b.priority < a.priority) || a.fiveQiPriority ≤ b.fiveQiPriority

theorem mapStream_sound (t c d b r) (h : mapStream t c d b = some r) :
    r.delay ≤ d ∧ b ≤ r.burst := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨this.1.2, this.2⟩

/-- On the AF trigger the PCF sets up a new QoS Flow or uses a preconfigured
5QI. -/
@[req "REQ-23501-5.28.4-003"]
def provision (preconfigured : Option Nat) (newFlow : Nat) : Nat := preconfigured.getD newFlow

/-! ## Clause 5.28.5: DetNet -/

/-- Port information exposed to the DetNet controller, following RFC 8343 and
8344; a missing MTU takes the preconfigured default. -/
@[req "REQ-23501-5.28.5.2-001" "REQ-23501-5.28.5.2-002" "REQ-23501-5.28.5.2-003"
  "REQ-23501-5.28.5.2-004"]
structure Interface where
  port : Nat
  networkSide : Bool
  mtu : Option Nat
  ifType : Option Nat := none
  linkAddress : Option Nat := none
  reachable : List Nat := []
  deriving DecidableEq, Repr

def mtuFor (i : Interface) (default : Nat) : Nat := i.mtu.getD default

/-- Network side ports report type and link layer neighbours, device side ports
reachable prefixes; identifiers are unique in the node. -/
@[req "REQ-23501-5.28.5.2-005" "REQ-23501-5.28.5.2-006" "REQ-23501-5.28.5.2-007"
  "REQ-23501-5.28.5.2-008"]
def interfaceId (nodeId : Nat) (i : Interface) : Nat × Nat := (nodeId, i.port)

@[req "REQ-23501-5.28.5.2-009"]
theorem interfaceId_unique (n i j) (h : interfaceId n i = interfaceId n j) : i.port = j.port := by
  simpa [interfaceId] using h

/-- Finding the UE of a DetNet flow without an incoming interface: from the
source address in the configuration or local configuration. -/
@[req "REQ-23501-5.28.5.3-001" "REQ-23501-5.28.5.3-002"]
def ueAddressOf (incoming : Option Nat) (source : Nat) (localMap : List (Nat × Nat)) : Option Nat :=
  match incoming with
  | some a => some a
  | none => (localMap.lookup source).orElse fun _ => some source

/-- The result of a configuration may carry 5GS status codes when both ends
support the extensions. -/
@[req "REQ-23501-5.28.5.3-003"]
def statusExtension (tsctsfSupports controllerSupports : Bool) : Bool :=
  tsctsfSupports && controllerSupports

/-- The TSCTSF may check the explicit route against the addresses of the PDU
Session of the port, including framed routes and delegated prefixes exposed by
the SMF, and may use other operator criteria. -/
@[req "REQ-23501-5.28.5.3-004" "REQ-23501-5.28.5.3-005" "REQ-23501-5.28.5.3-006"
  "REQ-23501-5.28.5.3-007"]
def acceptDetNet (sessionAddresses : List Nat) (flowAddress : Nat) (operatorAccepts : Bool) : Bool :=
  sessionAddresses.contains flowAddress && operatorAccepts

theorem acceptDetNet_address (s a o) (h : acceptDetNet s a o = true) : a ∈ s := by
  simp only [acceptDetNet, Bool.and_eq_true, List.contains_iff_mem] at h
  exact h.1

/-- With TSN in the transport network the dynamic CN PDB is used and NG-RAN
returns the 5G-AN PDB when the uplink TSCAI has a BAT. -/
@[req "REQ-23501-5.28.5.3-008" "REQ-23501-5.28.5.3-009"]
def anPdbInResponse (ulBat dynamicCnPdb : Bool) (anPdb : Nat) : Option Nat :=
  if ulBat && dynamicCnPdb then some anPdb else none

/-- Operations on the TL-Container. -/
@[req "REQ-23501-5.28.5.3-010" "REQ-23501-5.28.5.3-011" "REQ-23501-5.28.5.3-018"
  "REQ-23501-5.28.5.3-024"]
inductive TlOp where
  | getRequest
  | setRequest (e : List (Nat × Nat))
  | setResponse (results : List (Nat × Bool))
  | getResponse (info : List (Nat × Nat))
  deriving DecidableEq, Repr

/-- The information a set-request carries to a talker or listener of the TN. -/
@[req "REQ-23501-5.28.5.3-012" "REQ-23501-5.28.5.3-013" "REQ-23501-5.28.5.3-014"
  "REQ-23501-5.28.5.3-015"]
structure InterfaceConfiguration where
  qfi : Nat
  interfaceIdGroup : List Nat
  streamIdData : Option Nat
  streamIdMask : Option Nat
  timeAwareOffset : Option Nat := none
  interval : Option Nat := none
  maxFrameSize : Option Nat := none
  deriving DecidableEq, Repr

/-- Interval and maximum frame size only come with the time aware offset. -/
@[req "REQ-23501-5.28.5.3-016" "REQ-23501-5.28.5.3-017"]
def InterfaceConfiguration.valid (c : InterfaceConfiguration) : Bool :=
  c.timeAwareOffset.isSome || (c.interval.isNone && c.maxFrameSize.isNone)

/-- What a get-request returns: interfaces, capabilities and buffer capability
of at least one maximum size Ethernet packet. -/
@[req "REQ-23501-5.28.5.3-019" "REQ-23501-5.28.5.3-020" "REQ-23501-5.28.5.3-021"
  "REQ-23501-5.28.5.3-023"]
structure TlInfo where
  interfaces : List Nat
  capabilities : List Nat
  bufferDuration : Nat
  deriving DecidableEq, Repr

/-- The set-response reports the result of each element; the SMF/CUC also
deletes TN stream configurations. -/
@[req "REQ-23501-5.28.5.3-022" "REQ-23501-5.28.5.3-025"]
def answerSet (ok : Nat → Bool) (e : List (Nat × Nat)) : TlOp :=
  .setResponse (e.map fun (k, _) => (k, ok k))

theorem answerSet_covers (ok e) : ∃ r, answerSet ok e = .setResponse r ∧ r.length = e.length :=
  ⟨_, rfl, by simp⟩

/-- NG-RAN and UPF may run LLDP at the user plane without the control plane,
possibly as a station only. -/
@[req "REQ-23501-5.28.5.3-026" "REQ-23501-5.28.5.3-027" "REQ-23501-5.28.5.3-028"]
def lldpInUserPlane (supported : Bool) : Bool := supported

end FiveGLean.TS23501.Tsc
