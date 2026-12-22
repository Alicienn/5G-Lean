/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clause 5.26: time sensitive and deterministic communication
-/

namespace FiveGLean.TS29244.TimeSensitive

/-- The integration cases of the 5G system. -/
@[req "REQ-29244-5.26.1-001" "REQ-29244-5.26.1-002" "REQ-29244-5.26.1-003"
  "REQ-29244-5.26.1-004"]
inductive Integration where
  | tsnBridge
  | tscts
  | detnetRouter
  deriving DecidableEq, Repr

/-- UPF feature flags. -/
structure Features where
  tsn : Bool := false
  tscts : Bool := false
  detnet : Bool := false
  drtsc : Bool := false
  deriving DecidableEq, Repr

/-- The procedures of a case are optional and may apply when the UPF indicated the
matching feature. -/
@[req "REQ-29244-5.26.1-005" "REQ-29244-5.26.1-006" "REQ-29244-5.26.1-007"]
def applicable (f : Features) : Integration → Bool
  | .tsnBridge => f.tsn
  | .tscts => f.tscts
  | .detnetRouter => f.detnet

/-- UE to UE communication may be switched locally, by Ethernet or 5G VN
forwarding. -/
@[req "REQ-29244-5.26.1-008"]
def localSwitching (sameUpf : Bool) : Bool := sameUpf

/-- The identity of the 5GS user plane node: a bridge or an optional router. -/
@[req "REQ-29244-5.26.2-001" "REQ-29244-5.26.2-003"]
inductive NodeId where
  | bridge (id : Nat)
  | router (id : Option Nat)
  deriving DecidableEq, Repr

/-- What the SMF sends when establishing the TSC session. -/
structure Establishment where
  networkInstance : Nat
  dnn : Option Nat
  snssai : Option Nat
  bridgeInfoIndication : Bool
  routerInfoIndication : Bool
  deriving DecidableEq, Repr

/-- The session request: network instance, optional DNN and S-NSSAI, and the
indication asking for a port number and node identity. -/
@[req "REQ-29244-5.26.2-002" "REQ-29244-5.26.2-004" "REQ-29244-5.26.2-005"]
def establishment (k : Integration) (ni : Nat) (dnn snssai : Option Nat) : Establishment :=
  { networkInstance := ni, dnn := dnn, snssai := snssai
    bridgeInfoIndication := k != .detnetRouter
    routerInfoIndication := k == .detnetRouter }

/-- The Created Bridge/Router Info. -/
structure Created where
  port : Nat
  node : NodeId
  deriving DecidableEq, Repr

/-- The UPF answers with a port number and the node identity configured for the
network instance. -/
@[req "REQ-29244-5.26.2-006"]
def created (configured : Nat → Option NodeId) (e : Establishment) (port : Nat) :
    Option Created :=
  if e.bridgeInfoIndication || e.routerInfoIndication then
    (configured e.networkInstance).map (⟨port, ·⟩)
  else none

/-! ## Management information (5.26.3) -/

/-- Management containers: port (PMIC, one per port) and user plane node (UMIC). -/
@[req "REQ-29244-5.26.3.1-001" "REQ-29244-5.26.3.1-002" "REQ-29244-5.26.3.1-003"]
inductive Container where
  | pmic (port : Nat) (bytes : List UInt8)
  | umic (bytes : List UInt8)
  deriving DecidableEq, Repr

/-- One container per port. -/
def perPort (l : List (Nat × List UInt8)) : List Container :=
  l.map fun x => .pmic x.1 x.2

theorem perPort_length (l : List (Nat × List UInt8)) : (perPort l).length = l.length := by
  simp [perPort]

/-- Messages that carry the TSC Management Information IE. -/
@[req "REQ-29244-5.26.3.1-004" "REQ-29244-5.26.3.1-005" "REQ-29244-5.26.3.1-006"]
inductive Carrier where
  | modificationRequest
  | modificationResponse
  | reportRequest
  deriving DecidableEq, Repr

/-- The direct reporting target. -/
structure DirectReporting where
  notificationUri : String
  correlationId : Option Nat
  deriving DecidableEq, Repr

/-- The UPF feature flag, and the instruction an SMF gives to such a UPF. -/
@[req "REQ-29244-5.26.3.2-001" "REQ-29244-5.26.3.2-002" "REQ-29244-5.26.3.2-003"
  "REQ-29244-5.26.3.2-004"]
def instruct (f : Features) (uri : String) (corr : Option Nat) : Option DirectReporting :=
  if f.drtsc then some ⟨uri, corr⟩ else none

/-- Where the UPF sends management information. -/
inductive Sink where
  | eventExposure (uri : String)
  | pfcp
  deriving DecidableEq, Repr

/-- Directly through the event exposure service when instructed, else to the SMF
over PFCP, never both. -/
@[req "REQ-29244-5.26.3.2-005" "REQ-29244-5.26.3.2-006" "REQ-29244-5.26.3.2-007"]
def sink : Option DirectReporting → Sink
  | some d => .eventExposure d.notificationUri
  | none => .pfcp

/-! ## Clock drift (5.26.4) -/

/-- The Clock Drift Control Information. -/
@[req "REQ-29244-5.26.4-002" "REQ-29244-5.26.4-005" "REQ-29244-5.26.4-007"]
structure ClockControl where
  domains : List Nat
  configured : Bool
  timeOffsetThreshold : Option Nat
  rateRatioThreshold : Option Nat
  deriving DecidableEq, Repr

/-- The domains to report: the listed ones, the configured one, or all when
neither is present. -/
@[req "REQ-29244-5.26.4-001" "REQ-29244-5.26.4-003" "REQ-29244-5.26.4-004"
  "REQ-29244-5.26.4-006"]
def reportedDomains (c : ClockControl) (all configuredDomains : List Nat) : List Nat :=
  if c.domains.isEmpty && !c.configured then all
  else c.domains ++ (if c.configured then configuredDomains else [])

theorem reportedDomains_all (c : ClockControl) (all cfg : List Nat) (h1 : c.domains = [])
    (h2 : c.configured = false) : reportedDomains c all cfg = all := by
  simp [reportedDomains, h1, h2]

/-- A clock drift report to send: a requested threshold is exceeded. -/
@[req "REQ-29244-5.26.4-008" "REQ-29244-5.26.4-009" "REQ-29244-5.26.4-010"]
def exceeded (c : ClockControl) (offset rateRatio : Nat) : Bool :=
  c.timeOffsetThreshold.any (· < offset) || c.rateRatioThreshold.any (· < rateRatio)

end FiveGLean.TS29244.TimeSensitive
