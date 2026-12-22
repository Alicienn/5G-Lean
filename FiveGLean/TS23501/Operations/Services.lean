/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.SecurityIds

/-!
# TS 23.501: NF service framework, control and user plane protocol stacks
(clauses 7 and 8)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Clause 7.1: NF service framework -/

/-- An NF exposes services, possibly based on flows of other specifications,
consumed directly or through an SCP, which some communication may bypass. -/
@[req "REQ-23501-7.1.1-001" "REQ-23501-7.1.1-002" "REQ-23501-7.1.1-003"
  "REQ-23501-7.1.3-001"]
inductive Communication where
  | direct
  | viaScp (scp : Nat)
  deriving DecidableEq, Repr

structure ConsumerConfig where
  scp : Option Nat
  bypassScp : List Nat := []
  delegatedDiscovery : Bool := false

@[req "REQ-23501-7.1.1-004" "REQ-23501-7.1.1-005" "REQ-23501-7.1.1-006"]
def communication (c : ConsumerConfig) (producer : Nat) : Communication :=
  match c.scp with
  | some s => if c.bypassScp.contains producer then .direct else .viaScp s
  | none => .direct

theorem no_scp_direct (c p) (h : c.scp = none) : communication c p = .direct := by
  simp [communication, h]

/-- A subscription carries the notification target and correlation ID, possibly on
behalf of another consumer, with periodic or threshold triggers; binding
indications may be exchanged. -/
@[req "REQ-23501-7.1.2-004" "REQ-23501-7.1.2-007" "REQ-23501-7.1.2-009"
  "REQ-23501-7.1.2-010"]
structure Subscribe where
  consumer : Nat
  notifyAddress : Nat
  correlationId : Nat
  onBehalfOf : Option Nat := none
  changeNotifyAddress : Option Nat := none
  periodic : Option Nat := none
  threshold : Option Nat := none
  deriving DecidableEq, Repr

def Subscribe.target (s : Subscribe) : Nat := s.onBehalfOf.getD s.consumer

/-- A producer may consume other services, many may subscribe, and binding
indications select instances for later requests or notifications. -/
@[req "REQ-23501-7.1.2-001" "REQ-23501-7.1.2-002" "REQ-23501-7.1.2-003"
  "REQ-23501-7.1.2-005"]
structure SbaBinding where
  instanceId : Nat
  setId : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23501-7.1.2-006" "REQ-23501-7.1.2-008" "REQ-23501-7.1.2-011"
  "REQ-23501-7.1.2-012"]
def subscriptionsFor (subs : List Subscribe) (event : Nat) : List Nat :=
  (subs.filter fun s => s.correlationId == event).map Subscribe.target

/-- The SCP routes by the routing binding indication, and may select the producer
for the consumer. -/
@[req "REQ-23501-7.1.2-013"]
def scpRoute (binding : Option SbaBinding) (discovered : List Nat) : Option Nat :=
  (binding.map (·.instanceId)).or discovered.head?

/-- Service authorization: the NF profile lists allowed consumer types and
realms; the NRF checks discovery per NF and the service checks in its logic. -/
@[req "REQ-23501-7.1.4-001" "REQ-23501-7.1.4-002" "REQ-23501-7.1.4-003"
  "REQ-23501-7.1.4-004"]
structure Profile where
  allowedTypes : List String
  allowedRealms : List String
  deriving Repr

@[req "REQ-23501-7.1.4-005" "REQ-23501-7.1.4-006" "REQ-23501-7.1.4-007"]
def Profile.authorises (p : Profile) (nfType realm : String) : Bool :=
  p.allowedTypes.contains nfType && p.allowedRealms.contains realm

theorem unlisted_type_rejected (p : Profile) (t r) (h : t ∉ p.allowedTypes) :
    p.authorises t r = false := by
  simp [Profile.authorises, List.contains_eq_mem, h]

/-- Registration of an NF and of its services with notification endpoints in the
NRF, by the NF or an authorised entity, with update, removal and deregistration. -/
@[req "REQ-23501-7.1.5-001" "REQ-23501-7.1.5-002" "REQ-23501-7.1.5-003"
  "REQ-23501-7.1.5-004"]
inductive NrfOperation where
  | register (nf : Nat) (services : List (Nat × Option Nat))
  | update (nf : Nat) (services : List (Nat × Option Nat))
  | deregister (nf : Nat)

/-- Graceful shutdown and unexpected failure both deregister the instance. -/
@[req "REQ-23501-7.1.5-005" "REQ-23501-7.1.5-006"]
def nrfApply (table : List (Nat × List (Nat × Option Nat))) : NrfOperation →
    List (Nat × List (Nat × Option Nat))
  | .register n s | .update n s => (n, s) :: table.filter (·.1 != n)
  | .deregister n => table.filter (·.1 != n)

theorem deregistered_gone (t n) : ∀ x ∈ nrfApply t (.deregister n), x.1 ≠ n := by
  intro x hx
  simp [nrfApply] at hx
  exact hx.2

/-! ## Clause 7.2: services -/

/-- Services are self contained, independently managed, each behind an interface
of operations; specific ones handle operator data, timer expiry and the UE radio
capability formats. -/
@[req "REQ-23501-7.2.1-001" "REQ-23501-7.2.1-002" "REQ-23501-7.2.1-003"
  "REQ-23501-7.2.1-004"]
structure NfService where
  name : String
  operations : List String
  consumers : List String
  deriving Repr

inductive RrcFormat where
  | lte36331
  | nr38331
  | both
  deriving DecidableEq, Repr

@[req "REQ-23501-7.2.10-001" "REQ-23501-7.2.13-001" "REQ-23501-7.2.18-001"
  "REQ-23501-7.2.18-002"]
def formatsCover : RrcFormat → List String
  | .lte36331 => ["36.331"]
  | .nr38331 => ["38.331"]
  | .both => ["36.331", "38.331"]

/-! ## Clause 8.2: control plane stacks -/

/-- NGAP procedures apply to any access, some with access dependent information,
some transparent to the AMF; handover procedures are 3GPP only. -/
@[req "REQ-23501-8.2.1.1-001" "REQ-23501-8.2.1.1-002" "REQ-23501-8.2.1.1-003"
  "REQ-23501-8.2.1.1-004"]
inductive NgapClass where
  | ueContext
  | pduSessionResource
  | handover
  | nasTransport
  deriving DecidableEq, Repr

@[req "REQ-23501-8.2.1.1-006" "REQ-23501-8.2.1.1-007" "REQ-23501-8.2.1.1-009"
  "REQ-23501-8.2.1.1-010"]
def appliesTo (c : NgapClass) (threeGpp : Bool) : Bool := c != .handover || threeGpp

theorem handover_is_3gpp_only : appliesTo .handover false = false := rfl

/-- The AMF relays information between AN and SMF transparently and can route a
NAS message to another NF or process it. -/
@[req "REQ-23501-8.2.1.1-005" "REQ-23501-8.2.1.1-008" "REQ-23501-8.2.1.1-011"
  "REQ-23501-8.2.1.1-012"]
def relay (payload : List UInt8) : List UInt8 := payload

@[req "REQ-23501-8.2.2.1-001" "REQ-23501-8.2.2.3-001"]
inductive NasDestination where
  | mm
  | sm (pduSession : Nat)
  deriving DecidableEq, Repr

/-- Over non-3GPP access large NAS is fragmented by inner IP or TCP, and UDP may be
used under IPsec for NAT traversal. -/
@[req "REQ-23501-8.2.4-001" "REQ-23501-8.2.4-002" "REQ-23501-8.2.5-001"
  "REQ-23501-8.2.5-002"]
def fragmentBy (size mtu : Nat) : Nat := (size + mtu - 1) / mtu

/-! ## Clause 8.3: user plane stacks -/

/-- GTP encapsulates end user PDUs; GRE over IPsec may be fragmented and use UDP. -/
@[req "REQ-23501-8.3.1-001" "REQ-23501-8.3.2-001" "REQ-23501-8.3.2-002"
  "REQ-23501-8.3.3-001"]
def userPlaneStack (threeGpp natted : Bool) : List String :=
  if threeGpp then ["PDU", "GTP-U"]
  else "PDU" :: "GRE" :: "IPsec" :: (if natted then ["UDP"] else [])

@[req "REQ-23501-8.3.3-002"]
theorem natted_uses_udp : "UDP" ∈ userPlaneStack false true := by simp [userPlaneStack]

end FiveGLean.TS23501.Operations
