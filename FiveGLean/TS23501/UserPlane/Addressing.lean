/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.UserPlane.Forwarding

/-!
# TS 23.501: UE IP address management (clause 5.8.2.2)

The requested PDU Session Type, address allocation methods, IPv6 stateless
autoconfiguration and prefix delegation.
-/

namespace FiveGLean.TS23501.UserPlane

open FiveGLean.Spec
open FiveGLean.TS23501 (PduType)

/-! ## Clause 5.8.2.2.1: PDU Session Type selection -/

/-- The IP capability of the UE. -/
inductive IpStack where
  | dual
  | v4Only
  | v6Only
  | unknown
  deriving DecidableEq, Repr

/-- Whether the stack supports a type. -/
def IpStack.supports : IpStack → PduType → Bool
  | .v4Only, .ipv4 => true
  | .v6Only, .ipv6 => true
  | .dual, .ipv4 | .dual, .ipv6 | .dual, .ipv4v6 => true
  | .unknown, .ipv4 | .unknown, .ipv6 | .unknown, .ipv4v6 => true
  | _, .ethernet | _, .unstructured => true
  | _, _ => false

/-- The type from the IP stack capability alone. -/
@[req "REQ-23501-5.8.2.2.1-005" "REQ-23501-5.8.2.2.1-006" "REQ-23501-5.8.2.2.1-007"
  "REQ-23501-5.8.2.2.1-008"]
def typeFromStack : IpStack → PduType
  | .dual => .ipv4v6
  | .v4Only => .ipv4
  | .v6Only => .ipv6
  | .unknown => .ipv4v6

@[req "REQ-23501-5.8.2.2.1-009"]
theorem typeFromStack_unknown : typeFromStack .unknown = .ipv4v6 := rfl

/-- The requested type: from a specific URSP rule or local configuration, else
from the match-all URSP rule if the stack supports it, else from the stack. -/
@[req "REQ-23501-5.8.2.2.1-001" "REQ-23501-5.8.2.2.1-002" "REQ-23501-5.8.2.2.1-003"
  "REQ-23501-5.8.2.2.1-004"]
def requestedType (specific matchAll : Option PduType) (stack : IpStack) :
    PduType :=
  match specific with
  | some t => t
  | none =>
    match matchAll.filter stack.supports with
    | some t => t
    | none => typeFromStack stack

theorem requestedType_specific (t m s) : requestedType (some t) m s = t := rfl

/-- The network may list types not allowed for a (DNN, S-NSSAI); the UE does not
request them again, but may open a second session for the other IP version. -/
@[req "REQ-23501-5.8.2.2.1-010" "REQ-23501-5.8.2.2.1-011" "REQ-23501-5.8.2.2.1-012"]
def mayRequestType (notAllowed : List PduType) (t : PduType) : Bool :=
  !notAllowed.contains t

/-! ## Allocation -/

/-- How an address is obtained. -/
inductive Allocation where
  /-- From the SMF pool of the PDU Session Anchor. -/
  | smfPool
  /-- From the UPF, over N4. -/
  | upf
  /-- From a DHCP or DN-AAA server of the data network. -/
  | externalDn
  /-- Static, from the subscription or the DHCP/DN-AAA configuration. -/
  | static
  deriving DecidableEq, Repr

/-- A static address configuration per subscriber, DNN and S-NSSAI: from the UDM
subscription (which NEF Parameter Provision may fill) or from a DHCP/DN-AAA
server. -/
@[req "REQ-23501-5.8.2.2.1-027" "REQ-23501-5.8.2.2.1-028" "REQ-23501-5.8.2.2.1-029"]
def staticAddress (udm dnAaa : Option Nat) : Option Nat := udm.or dnAaa

/-- The selection of the allocation method: the static address first, then the
method the Subscriber's IP Index points to, preferring the PCF one, else the
configured order. -/
@[req "REQ-23501-5.8.2.2.1-031" "REQ-23501-5.8.2.2.1-032" "REQ-23501-5.8.2.2.1-033"
  "REQ-23501-5.8.2.2.1-034"]
def chooseAllocation (static : Option Nat) (udmIndex pcfIndex : Option Nat)
    (byIndex : Nat → Allocation) (dflt : Allocation) : Allocation :=
  if static.isSome then .static
  else match pcfIndex.or udmIndex with
    | some i => byIndex i
    | none => dflt

/-- In home routed roaming the H-SMF may get the index from the H-PCF. -/
@[req "REQ-23501-5.8.2.2.1-035"]
def hSmfIndex (hPcf : Option Nat) : Option Nat := hPcf

/-- Without a static address any allocation mechanism may be used. -/
@[req "REQ-23501-5.8.2.2.1-036" "REQ-23501-5.8.2.2.1-037" "REQ-23501-5.8.2.2.1-038"]
def dynamicMechanisms : List Allocation := [.smfPool, .upf, .externalDn]

/-- UPF allocation: the SMF asks over N4 with what the UPF needs (for example the
network instance), selects a supporting UPF, and may allocate itself when none
supports it. -/
@[req "REQ-23501-5.8.2.2.1-039" "REQ-23501-5.8.2.2.1-040" "REQ-23501-5.8.2.2.1-045"
  "REQ-23501-5.8.2.2.1-046"]
def upfAllocator (upfs : List (Nat × Bool)) : Option Nat ⊕ Unit :=
  match upfs.find? (·.2) with
  | some u => .inl (some u.1)
  | none => .inr ()

/-- A UPF may return DNS server information for the network instance. -/
@[req "REQ-23501-5.8.2.2.1-047"]
def upfDnsInfo (policyAllows : Bool) (dns : List Nat) : List Nat :=
  if policyAllows then dns else []

/-- With external allocation the SMF keeps the state of allocation, renewal and
release with the DHCP or DN-AAA server, possibly naming a pool. -/
@[req "REQ-23501-5.8.2.2.1-041" "REQ-23501-5.8.2.2.1-042"]
structure ExternalAllocationRequest where
  poolId : Option Nat
  action : String
  deriving DecidableEq, Repr

/-- Pool identifiers are provisioned per UPF, DNN, S-NSSAI and IP version, by OAM
or at N4 association setup. -/
@[req "REQ-23501-5.8.2.2.1-043" "REQ-23501-5.8.2.2.1-044"]
abbrev PoolMap := List ((Nat × String × Nat × PduType) × Nat)

/-- The address may be hidden behind a NAT in the UPF. -/
@[req "REQ-23501-5.8.2.2.1-048"]
def visibleOnN6 (nat : Bool) (private_ publicAddr : Nat) : Nat :=
  if nat then publicAddr else private_

/-- The IP address management follows the selected PDU Session Type, and the SMF
keeps the state and answers the UE. -/
@[req "REQ-23501-5.8.2.2.1-013" "REQ-23501-5.8.2.2.1-014"]
def needsAddress : PduType → Bool
  | .ipv4 | .ipv6 | .ipv4v6 => true
  | .ethernet | .unstructured => false

/-- IPv6 methods: a /64 prefix by stateless autoconfiguration, optionally
stateless DHCPv6 and prefix delegation. -/
@[req "REQ-23501-5.8.2.2.1-015" "REQ-23501-5.8.2.2.1-016" "REQ-23501-5.8.2.2.1-017"]
inductive Ipv6Method where
  | slaac (prefixLength : Nat)
  | statelessDhcpv6
  | prefixDelegation
  deriving DecidableEq, Repr

/-- How the UE obtains an IPv4 address. -/
inductive Ipv4Request where
  | atEstablishment
  | byDhcpv4Later
  deriving DecidableEq, Repr

/-- The UE asks in the PCO or in the establishment; the network may answer
0.0.0.0 for later DHCPv4, the SMF then acting as DHCP server; if an address is
given at establishment the UE should take it. -/
@[req "REQ-23501-5.8.2.2.1-018" "REQ-23501-5.8.2.2.1-019" "REQ-23501-5.8.2.2.1-020"
  "REQ-23501-5.8.2.2.1-021"]
def ipv4InAccept (r : Ipv4Request) (allocated : Nat) : Nat :=
  match r with
  | .atEstablishment => allocated
  | .byDhcpv4Later => 0

@[req "REQ-23501-5.8.2.2.1-022" "REQ-23501-5.8.2.2.1-025" "REQ-23501-5.8.2.2.1-026"]
def ueAddressFromAccept (accept : Nat) (dhcp : Option Nat) : Option Nat :=
  if accept = 0 then dhcp else some accept

/-- The SMF tells the PCF about allocations and releases it did not know. -/
@[req "REQ-23501-5.8.2.2.1-023" "REQ-23501-5.8.2.2.1-024"]
def informPcf (pcfKnows allocated released : Bool) : Bool :=
  released || (allocated && !pcfKnows)

/-- A change of the subscribed static address may lead the SMF to release the
session, with a cause asking to establish a new one. -/
@[req "REQ-23501-5.8.2.2.1-030"]
def onStaticChange (old new : Option Nat) (releaseChosen : Bool) : Option String :=
  if old != new && releaseChosen then some "PDU session re-establishment requested" else none

/-! ## Clause 5.8.2.2.3: IPv6 stateless autoconfiguration -/

/-- The IPv6 state of a session at the SMF. -/
structure Ipv6Session where
  supi : Nat
  prefix64 : Nat
  interfaceId : Option Nat
  deriving DecidableEq, Repr

/-- Router Advertisements carry the prefix; the SMF records it for the SUPI and
gives an interface identifier so link local addresses do not collide; no
identifier is given for a new anchor's prefix in multi-homing. -/
@[req "REQ-23501-5.8.2.2.3-001" "REQ-23501-5.8.2.2.3-002" "REQ-23501-5.8.2.2.3-006"]
def routerAdvertisement (s : Ipv6Session) (solicited : Bool) : Option Nat :=
  if solicited then some s.prefix64 else none

@[req "REQ-23501-5.8.2.2.3-003" "REQ-23501-5.8.2.2.3-009"]
def interfaceIdFor (smfChosen : Nat) (multiHomedExtraPrefix : Bool) : Option Nat :=
  if multiHomedExtraPrefix then none else some smfChosen

/-- The UE does not derive the identifier from TS 23.003 identifiers, and may
change it for privacy. -/
@[req "REQ-23501-5.8.2.2.3-004" "REQ-23501-5.8.2.2.3-005"]
def ueInterfaceId (fromSmf : Nat) (privacyRandom : Option Nat) : Nat := privacyRandom.getD fromSmf

/-- The SMF answers Neighbour Solicitations. -/
@[req "REQ-23501-5.8.2.2.3-007" "REQ-23501-5.8.2.2.3-008"]
def onNeighbourSolicitation (_ : Unit) : Bool := true

/-! ## Clause 5.8.2.2.4: IPv6 prefix delegation -/

/-- A prefix: its value and length. -/
structure Prefix6 where
  length : Nat
  value : Nat
  deriving DecidableEq, Repr

/-- A single prefix shorter than /64 may be assigned, from a local pool, the
PSA UPF or the DN. -/
@[req "REQ-23501-5.8.2.2.4-001" "REQ-23501-5.8.2.2.4-002"]
def shorterThanDefault (p : Prefix6) : Bool := decide (p.length < 64)

/-- The session prefix and its delegation pool aggregate into one prefix. -/
@[req "REQ-23501-5.8.2.2.4-003"]
def aggregates (aggregate part : Prefix6) : Bool :=
  decide (aggregate.length ≤ part.length) &&
    decide (part.value / 2 ^ (128 - aggregate.length) =
      aggregate.value / 2 ^ (128 - aggregate.length))

/-- When the delegated prefix contains the session /64 and the UE supports it,
the SMF excludes that /64 (RFC 6603); the UE signals support with
OPTION_PD_EXCLUDE. -/
@[req "REQ-23501-5.8.2.2.4-004" "REQ-23501-5.8.2.2.4-005" "REQ-23501-5.8.2.2.4-006"]
def excludedPrefix (delegated session64 : Prefix6) (ueSupportsExclude : Bool) : Option Prefix6 :=
  if ueSupportsExclude && aggregates delegated session64 then some session64 else none

end FiveGLean.TS23501.UserPlane
