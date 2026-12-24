/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clause 5.26: time sensitive and deterministic communication
-/

namespace FiveGLean.TS29244.TimeSensitive

/-- The integration cases of the 5G system. -/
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
def localSwitching (sameUpf : Bool) : Bool := sameUpf

/-- The identity of the 5GS user plane node: a bridge or an optional router. -/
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
@[req "REQ-29244-5.26.2-002" "REQ-29244-5.26.2-005"]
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
@[req "REQ-29244-5.26.3.2-001" "REQ-29244-5.26.3.2-004"]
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
structure ClockControl where
  domains : List Nat
  configured : Bool
  timeOffsetThreshold : Option Nat
  rateRatioThreshold : Option Nat
  deriving DecidableEq, Repr

/-- The domains to report: the listed ones, the configured one, or all when
neither is present. -/
@[req "REQ-29244-5.26.4-004" "REQ-29244-5.26.4-002" "REQ-29244-5.26.4-005"]
def reportedDomains (c : ClockControl) (all configuredDomains : List Nat) : List Nat :=
  if c.domains.isEmpty && !c.configured then all
  else c.domains ++ (if c.configured then configuredDomains else [])

theorem reportedDomains_all (c : ClockControl) (all cfg : List Nat) (h1 : c.domains = [])
    (h2 : c.configured = false) : reportedDomains c all cfg = all := by
  simp [reportedDomains, h1, h2]

/-- A clock drift report to send: a requested threshold is exceeded. -/
def exceeded (c : ClockControl) (offset rateRatio : Nat) : Bool :=
  c.timeOffsetThreshold.any (· < offset) || c.rateRatioThreshold.any (· < rateRatio)

/-- The Clock Drift Control Information that the SMF provisions: a threshold is present for each
report that is requested. -/
@[req "REQ-29244-5.26.4-008" "REQ-29244-5.26.4-009"]
def clockControl (domains : List Nat) (configured offsetRequested rateRatioRequested : Bool)
    (offsetThreshold rateRatioThreshold : Nat) : ClockControl :=
  { domains := domains, configured := configured
    timeOffsetThreshold := if offsetRequested then some offsetThreshold else none
    rateRatioThreshold := if rateRatioRequested then some rateRatioThreshold else none }

/-- The UPF reports when a requested threshold, on the time offset and/or on the cumulative
rateRatio, is exceeded. -/
@[req "REQ-29244-5.26.4-007"]
theorem exceeded_clockControl (d : List Nat) (c a b : Bool) (ot rt offset rateRatio : Nat) :
    exceeded (clockControl d c a b ot rt) offset rateRatio =
      (a && decide (ot < offset) || b && decide (rt < rateRatio)) := by
  cases a <;> cases b <;> simp [exceeded, clockControl]

end FiveGLean.TS29244.TimeSensitive
