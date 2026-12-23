/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29561.Types

/-!
# TS 29.561 clause 13: interworking with the IMS

The P-CSCF addresses given to the UE, the packet filters that keep the signalling QoS flow to
signalling, DNS and DHCP servers (`filter_only_signalling`), the O-flag of the Router
Advertisements on IMS DNNs, and the untouched DSCP of downlink packets.
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec

/-! ## Mechanisms (clause 13.1) -/

/-- What the SMF uses for the IMS; the same mechanisms may serve other services. -/
inductive ImsMechanism where
  | pcscfDiscovery
  | n7PolicyControl
  | pcscfRestoration
  deriving DecidableEq, Repr

@[req "REQ-29561-13.1-001" "REQ-29561-13.1-002" "REQ-29561-13.1-003"
  "REQ-29561-13.1-004"]
def imsMechanisms : List ImsMechanism := [.pcscfDiscovery, .n7PolicyControl, .pcscfRestoration]

/-- A DNN may use them without being for the IMS. -/
structure Dnn where
  ims : Bool
  /-- Services of the N7 interface are enabled for the DNN. -/
  n7 : Bool
  pcscf : List Nat
  dns : List Nat
  dhcp : List Nat
  deriving DecidableEq, Repr

@[req "REQ-29561-13.1-005" "REQ-29561-13.2.2-007"]
def mechanismsFor (d : Dnn) : List ImsMechanism :=
  if d.n7 then imsMechanisms else imsMechanisms.filter (· != .n7PolicyControl)

theorem n7_disabled (d : Dnn) (h : d.n7 = false) :
    ImsMechanism.n7PolicyControl ∉ mechanismsFor d := by
  simp [mechanismsFor, h]

/-- An IP packet, with its traffic class (ToS in IPv4, Traffic Class in IPv6). -/
structure Packet where
  src : Nat
  dst : Nat
  trafficClass : Nat
  downlink : Bool
  deriving DecidableEq, Repr

/-- The SMF and UPF do not change the traffic class of downlink packets of an IMS DNN. -/
@[req "REQ-29561-13.1-006"]
def mark (d : Dnn) (remark : Nat → Nat) (p : Packet) : Packet :=
  if d.ims && p.downlink then p else { p with trafficClass := remark p.trafficClass }

theorem ims_downlink_unchanged (d : Dnn) (r : Nat → Nat) (p : Packet) (h : d.ims = true)
    (hp : p.downlink = true) : mark d r p = p := by simp [mark, h, hp]

/-! ## P-CSCF addresses (clauses 13.2.2 and 13.2.3) -/

/-- The preconfigured list of the signalling servers (the P-CSCFs) of the DNN, which the UE
gets at the establishment of the session. -/
@[req "REQ-29561-13.2.2-001" "REQ-29561-13.2.2-002" "REQ-29561-13.2.2-003"
  "REQ-29561-13.2.3.1-001"]
def pcscfAtEstablishment (d : Dnn) (imsSession : Bool) : List Nat :=
  if imsSession then d.pcscf else []

/-- A packet filter of the signalling QoS flow, applied in both directions. -/
structure Filter where
  allowed : List Nat
  deriving DecidableEq, Repr

/-- The filter built for a DNN: signalling servers, DNS and DHCP servers only. It may come from
local configuration, or from the PCC rules. -/
@[req "REQ-29561-13.2.2-004" "REQ-29561-13.2.2-006"]
def signallingFilter (d : Dnn) (pccRules : List Nat) : Filter :=
  ⟨d.pcscf ++ d.dns ++ d.dhcp ++ pccRules⟩

/-- Uplink packets are matched on their destination, downlink packets on their source. -/
@[req "REQ-29561-13.2.2-005"]
def Filter.pass (f : Filter) (p : Packet) : Bool :=
  f.allowed.contains (if p.downlink then p.src else p.dst)

/-- **Only signalling, DNS and DHCP traffic** passes a filter built without PCC rules. -/
theorem filter_only_signalling (d : Dnn) (p : Packet) (h : (signallingFilter d []).pass p = true) :
    let peer := if p.downlink then p.src else p.dst
    peer ∈ d.pcscf ∨ peer ∈ d.dns ∨ peer ∈ d.dhcp := by
  simpa [signallingFilter, Filter.pass, or_assoc] using h

/-- IPv4 and IPv6 are both supported for IMS signalling and IMS QoS flows. -/
@[req "REQ-29561-13.2.2-008"]
def imsIpVersions : List Nat := [4, 6]

/-- How the UE can find the P-CSCF, which may depend on the access technology. -/
inductive Discovery where
  | dhcpRelay
  | dnsAddressThenFqdn
  | fiveGcMechanism
  | localUeConfig
  deriving DecidableEq, Repr

@[req "REQ-29561-13.2.2-009" "REQ-29561-13.2.2-010" "REQ-29561-13.2.2-011"
  "REQ-29561-13.2.2-012"]
def smfSupports (ueMethods : List Discovery) : List Discovery :=
  ueMethods.filter (· != .localUeConfig)

theorem smf_supports_ue_methods (l : List Discovery) (m : Discovery) (h : m ∈ l)
    (hm : m ≠ .localUeConfig) : m ∈ smfSupports l := by
  simp [smfSupports, h, hm]

/-- The DHCP roles for DNS and P-CSCF addresses from external servers: the SMF is a DHCP server
towards the UE and a client towards the external server. -/
@[req "REQ-29561-13.2.2-013"]
def externalDhcp (configured : Bool) : List String :=
  if configured then ["DHCP server towards the UE", "DHCP client towards the external server"]
  else []

/-- DNS and P-CSCF addresses are delivered when the UE asks for them, by 5G signalling or by
DHCP. -/
@[req "REQ-29561-13.2.2-014"]
def deliver (d : Dnn) (wantsDns wantsPcscf : Bool) : List Nat × List Nat :=
  (if wantsDns then d.dns else [], if wantsPcscf then d.pcscf else [])

/-- Router Advertisement flags of an IPv6 DNN: the same everywhere, except that an IMS DNN
sets the O-flag. -/
structure RaFlags where
  managed : Bool
  other : Bool
  deriving DecidableEq, Repr

@[req "REQ-29561-13.2.2-015" "REQ-29561-13.2.2-016"]
def raFlags (d : Dnn) (base : RaFlags) : RaFlags :=
  if d.ims then { base with other := true } else base

theorem ims_sets_o_flag (d : Dnn) (b : RaFlags) (h : d.ims = true) :
    (raFlags d b).other = true ∧ (raFlags d b).managed = b.managed := by
  simp [raFlags, h]

/-- A UE without DHCP ignores the O-flag and discovers the P-CSCF otherwise. -/
@[req "REQ-29561-13.2.2-017"]
def ueDiscovery (dhcpCapable oFlag : Bool) : List Discovery :=
  if dhcpCapable && oFlag then [.dhcpRelay]
  else [.localUeConfig, .fiveGcMechanism]

/-- The policy rules that control the signalling QoS flows are configurable. -/
@[req "REQ-29561-13.2.2-018"]
def signallingPolicy (configured : Nat → Bool) (rule : Nat) : Bool := configured rule

/-- The P-CSCF addresses pass transparently through the AMF, and in home routed case through the
SMF of the visited PLMN. -/
@[req "REQ-29561-13.2.3.1-002"]
def relayPcscf (_nodes : List String) (addresses : List Nat) : List Nat := addresses

theorem relay_transparent (n : List String) (a : List Nat) : relayPcscf n a = a := rfl

/-- On a P-CSCF restoration the SMF acts as clause 5.8 of TS 23.380 says. -/
@[req "REQ-29561-13.2.3.2-001"]
def restorationReference : String := "TS 23.380 clause 5.8"

end FiveGLean.TS29561
