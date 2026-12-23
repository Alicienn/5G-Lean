/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.FlowDescription
import FiveGLean.TS29212.Enums

/-!
# TS 29.212 clause 5.3: building packet filters

How a TFT packet filter (GPRS) or a packet filter sent by the UE (EPS) is turned into a
Flow-Description, how filter AVPs are composed, and how routing filters and routing rule
identifiers are encoded.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- The parameters of a TFT packet filter, or of a packet filter provided by the UE. -/
structure UeFilter where
  protocol : Option Nat := none
  remoteAddress : Option String := none
  remotePort : Option PortSpec := none
  localAddress : Option String := none
  localPort : Option PortSpec := none
  deriving DecidableEq, Repr

/-- Protocol: the value of the filter, `ip` when none is given. -/
@[req "REQ-29212-5.3.13-004" "REQ-29212-5.3.13-005" "REQ-29212-5.3.54-004" "REQ-29212-5.3.54-005"]
def protocolOf : Option Nat → Protocol
  | none => .any
  | some n => .number n

def addressOf : Option String → Address
  | none => .unused
  | some a => .literal a

/-- The information sent in the TFT-Filter or Packet-Filter-Content AVP. The remote end is the
source (`any` if absent), the local end the destination (`assigned` if absent); ports that
are not given are omitted. -/
@[req "REQ-29212-5.3.13-007" "REQ-29212-5.3.13-008" "REQ-29212-5.3.13-010" "REQ-29212-5.3.13-011"]
def filterContent (f : UeFilter) : FlowDescription :=
  { protocol := protocolOf f.protocol
    source := addressOf f.remoteAddress
    sourcePort := f.remotePort
    destination := addressOf f.localAddress
    destinationPort := f.localPort }

/-- The same construction for a packet filter provided by the UE. -/
@[req "REQ-29212-5.3.13-013" "REQ-29212-5.3.13-014" "REQ-29212-5.3.54-007" "REQ-29212-5.3.54-008"]
theorem filterContent_addresses (f : UeFilter) :
    (filterContent f).source = addressOf f.remoteAddress ∧
    (filterContent f).destination = addressOf f.localAddress := ⟨rfl, rfl⟩

@[req "REQ-29212-5.3.54-010" "REQ-29212-5.3.54-011" "REQ-29212-5.3.54-013" "REQ-29212-5.3.54-014"]
theorem filterContent_ports (f : UeFilter) :
    (filterContent f).sourcePort = f.remotePort ∧
    (filterContent f).destinationPort = f.localPort := ⟨rfl, rfl⟩

@[req "REQ-29212-5.3.54-015"]
theorem filterContent_unassigned (f : UeFilter) (h : f.localAddress = none) :
    (filterContent f).destination.print "assigned" = "assigned" := by
  simp [filterContent, addressOf, Address.print, h]

/-- Action `permit`, direction `out`, for every filter built. -/
@[req "REQ-29212-5.3.13-002" "REQ-29212-5.3.13-003" "REQ-29212-5.3.54-002" "REQ-29212-5.3.54-003"]
theorem filterContent_action (f : UeFilter) :
    (filterContent f).words.take 2 = ["permit", "out"] := FlowDescription.words_start _

/-- The word form carries the source, the ports and the destination. -/
@[req "REQ-29212-5.3.13-001" "REQ-29212-5.3.13-006" "REQ-29212-5.3.13-009" "REQ-29212-5.3.13-012"]
def filterWords (f : UeFilter) : List String := (filterContent f).words

@[req "REQ-29212-5.3.54-001" "REQ-29212-5.3.54-006" "REQ-29212-5.3.54-009" "REQ-29212-5.3.54-012"]
def filterText (f : UeFilter) : String := (filterContent f).print

/-- No options and no inverted address: what the builder accepts. -/
@[req "REQ-29212-5.3.13-015" "REQ-29212-5.3.13-016" "REQ-29212-5.3.13-017"]
def buildTftFilter (f : UeFilter) : Option FlowDescription :=
  if (filterContent f).admissible then some (filterContent f) else none

theorem buildTftFilter_admissible (f : UeFilter) (d : FlowDescription)
    (h : buildTftFilter f = some d) : d.admissible = true := by
  unfold buildTftFilter at h
  split at h
  · rename_i hc
    cases h
    exact hc
  · cases h

@[req "REQ-29212-5.3.54-016" "REQ-29212-5.3.54-017" "REQ-29212-5.3.54-018"]
def buildUeFilter (f : UeFilter) : Option FlowDescription := buildTftFilter f

/-- With the ExtendedFilter feature the destination address given by the UE may be carried. -/
@[req "REQ-29212-5.3.13-018" "REQ-29212-5.3.54-019"]
def withUeDestination (extendedFilter : Bool) (ueAddress : Option String)
    (f : FlowDescription) : FlowDescription :=
  match extendedFilter, ueAddress with
  | true, some a => { f with destination := .literal a }
  | _, _ => f

/-- One TFT-Packet-Filter-Information AVP per packet filter of the PDP context, in each rule
request for that context. -/
@[req "REQ-29212-5.3.14-001"]
def tftPacketFilterAvps (filters : List UeFilter) : List FlowDescription :=
  filters.map filterContent

theorem tftPacketFilterAvps_length (fs : List UeFilter) :
    (tftPacketFilterAvps fs).length = fs.length := by
  simp [tftPacketFilterAvps]

/-- The Tunnel-Header-Filter information. Unlike the other filters the direction is given. -/
structure TunnelHeader where
  directionIn : Bool
  protocol : Nat
  sourceAddress : String
  sourcePort : Option Nat
  destinationAddress : String
  destinationPort : Option Nat
  deriving DecidableEq, Repr

/-- The words of the rule: permit, direction, protocol, source (port), destination (port). -/
@[req "REQ-29212-5.3.34-001" "REQ-29212-5.3.34-002" "REQ-29212-5.3.34-003" "REQ-29212-5.3.34-004"]
def TunnelHeader.words (t : TunnelHeader) : List String :=
  ["permit", if t.directionIn then "in" else "out", toString t.protocol, "from",
    t.sourceAddress] ++ (t.sourcePort.map toString).toList ++
    ["to", t.destinationAddress] ++ (t.destinationPort.map toString).toList

/-- UDP tunnelling uses a single source and destination port. -/
@[req "REQ-29212-5.3.34-005" "REQ-29212-5.3.34-006" "REQ-29212-5.3.34-007" "REQ-29212-5.3.34-008"]
def TunnelHeader.valid (t : TunnelHeader) : Bool :=
  t.protocol != 17 || (t.sourcePort.isSome && t.destinationPort.isSome)

/-- No options and no inverted address. -/
@[req "REQ-29212-5.3.34-009" "REQ-29212-5.3.34-010" "REQ-29212-5.3.34-011"]
def TunnelHeader.admissible (t : TunnelHeader) : Bool := !(t.words.any forbiddenToken)

structure TunnelInformation where
  headerLength : Option Nat
  headerFilter : Option TunnelHeader
  deriving Repr

/-- Either part or both. -/
@[req "REQ-29212-5.3.36-001"]
def TunnelInformation.valid (t : TunnelInformation) : Bool :=
  t.headerLength.isSome || t.headerFilter.isSome

/-- Care-of-address information. -/
structure CoaInformation where
  coaAddress : Option String
  tunnel : Option TunnelInformation
  deriving Repr

@[req "REQ-29212-5.3.37-001" "REQ-29212-5.3.37-002" "REQ-29212-5.3.33-001"]
def CoaInformation.valid (c : CoaInformation) : Bool :=
  c.coaAddress.isSome && (c.tunnel.map TunnelInformation.valid).getD false

/-- The Flow-Information AVP. -/
structure FlowInformation where
  description : Option FlowDescription := none
  packetFilterId : Option String := none
  otherMatching : Bool := false
  direction : Option FlowDirection := none
  routingRuleId : Option String := none
  deriving Repr

def FlowInformation.hasFilterPart (f : FlowInformation) : Bool :=
  f.description.isSome || f.otherMatching

/-- Flow-Direction is there unless the only other content is the packet filter identifier. -/
@[req "REQ-29212-5.3.53-001" "REQ-29212-5.3.53-002" "REQ-29212-5.3.53-005"]
def FlowInformation.valid (f : FlowInformation) : Bool :=
  !f.hasFilterPart || f.direction.isSome

/-- The PCRF assigns packet filter identifiers only for rules created by UE-initiated resource
allocation, and repeats them for filters modified by UE-initiated modification. -/
@[req "REQ-29212-5.3.53-003" "REQ-29212-5.3.53-004"]
def assignedFilterId (ueInitiated : Bool) (existing fresh : Option String) : Option String :=
  if ueInitiated then existing.orElse (fun _ => fresh) else none

theorem assignedFilterId_network (e f : Option String) : assignedFilterId false e f = none := rfl

theorem assignedFilterId_keeps (i : String) (f : Option String) :
    assignedFilterId true (some i) f = some i := rfl

/-- NBIFOM routing rules initiated by the PCRF carry the routing rule identifier. -/
@[req "REQ-29212-5.3.53-006"]
def FlowInformation.validNbifom (pcrfInitiated : Bool) (f : FlowInformation) : Bool :=
  !pcrfInitiated || f.routingRuleId.isSome

/-- Operation requested by the UE on a packet filter. -/
inductive PacketFilterOp where
  | addition | deletion | modification
  deriving DecidableEq, Repr

/-- Content of a Packet-Filter-Information AVP of a CCR. -/
structure PacketFilterInfo where
  identifier : Option String := none
  precedence : Option Nat := none
  content : Option FlowDescription := none
  direction : Option FlowDirection := none
  deriving Repr

def PacketFilterInfo.identifierOnly (p : PacketFilterInfo) : Bool :=
  p.precedence.isNone && p.content.isNone && p.direction.isNone

/-- What each operation allows: a deletion, or the addition of an already existing filter,
carries the identifier only; other content needs a direction. -/
@[req "REQ-29212-5.3.56-001" "REQ-29212-5.3.56-002" "REQ-29212-5.3.56-003" "REQ-29212-5.3.56-004"]
def PacketFilterInfo.valid (op : PacketFilterOp) (existingFilter : Bool)
    (p : PacketFilterInfo) : Bool :=
  if op == .deletion || (op == .addition && existingFilter) then
    p.identifier.isSome && p.identifierOnly
  else
    p.identifierOnly || p.direction.isSome

/-- The filter applies to the uplink as if it were bidirectional when it is used for service data
flow detection. -/
@[req "REQ-29212-5.3.65-001"]
def detectionDirection : FlowDirection → FlowDirection
  | .uplink => .bidirectional
  | d => d

/-- `UNSPECIFIED` is used only in UE-initiated procedures echoing what the PCEF sent. -/
@[req "REQ-29212-5.3.65-002" "REQ-29212-5.3.65-003"]
def allowedDirection (ueInitiated : Bool) (received : Option FlowDirection)
    (d : FlowDirection) : Bool :=
  d != .unspecified || (ueInitiated && received == some .unspecified)

theorem allowedDirection_network (r : Option FlowDirection) :
    allowedDirection false r .unspecified = false := rfl

/-- The node that assigned an NBIFOM routing rule identifier. -/
inductive Assigner where
  | pcef | pcrf
  deriving DecidableEq, Repr

def Assigner.text : Assigner → String
  | .pcef => "PCEF"
  | .pcrf => "PCRF"

/-- UTF-8 string: assigning node, ";", any sequence. -/
@[req "REQ-29212-5.3.71-001"]
def routingRuleIdentifier (a : Assigner) (rest : String) : List Char :=
  a.text.toList ++ ';' :: rest.toList

/-- The node that assigned an identifier, read back from it. -/
def routingRuleAssigner (id : List Char) : Option Assigner :=
  if id.take 5 = "PCEF;".toList then some .pcef
  else if id.take 5 = "PCRF;".toList then some .pcrf
  else none

theorem routingRuleAssigner_identifier (a : Assigner) (r : String) :
    routingRuleAssigner (routingRuleIdentifier a r) = some a := by
  cases a <;> simp [routingRuleAssigner, routingRuleIdentifier, Assigner.text]

/-- The Routing-Filter AVP. -/
@[req "REQ-29212-5.3.72-004"]
structure RoutingFilter where
  direction : FlowDirection
  description : Option FlowDescription
  tosTrafficClass : Option Nat := none
  spi : Option Nat := none
  flowLabel : Option Nat := none
  deriving Repr

/-- Direction is BIDIRECTIONAL (the description direction is `out` by construction). -/
@[req "REQ-29212-5.3.72-001" "REQ-29212-5.3.72-002"]
def RoutingFilter.valid (f : RoutingFilter) : Bool := f.direction == .bidirectional

/-- The wild card: `permit out ip from any to any`, bidirectional, nothing else. -/
@[req "REQ-29212-5.3.72-003"]
def RoutingFilter.wildcard : RoutingFilter :=
  { direction := .bidirectional
    description := some { protocol := .any, source := .unused, destination := .literal "any" } }

theorem RoutingFilter.wildcard_words :
    RoutingFilter.wildcard.description.map FlowDescription.words =
      some ["permit", "out", "ip", "from", "any", "to", "any"] := by
  rfl

end FiveGLean.TS29212
