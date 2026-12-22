/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24526.Validity

/-!
# TS 24.526 clauses 4.2.2 and 4.2.3: matching a traffic descriptor

The information the upper layers give about an application (or a PIN, AUN3 device or
connectivity group), and when a URSP rule applies to it. Regular expression matching of a
domain name is a parameter (POSIX extended regular expressions are defined elsewhere).

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS24526

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-- What is known about the traffic to be sent. Absent information is `none` or `[]`. -/
structure AppInfo where
  /-- (OS Id, OS App Id) pairs. -/
  osApps : List (Bytes × Bytes) := []
  /-- OS App Ids without an OS Id. -/
  appIds : List Bytes := []
  ipv4Dst : Option Bytes := none
  ipv6Dst : Option Bytes := none
  protocol : Option UInt8 := none
  dstPort : Option Nat := none
  spi : Option Bytes := none
  tos : Option UInt8 := none
  flowLabel : Option Nat := none
  macDst : Option Bytes := none
  cVid : Option Nat := none
  sVid : Option Nat := none
  cPcpDei : Option PcpDei := none
  sPcpDei : Option PcpDei := none
  etherType : Option Nat := none
  dnn : Option Bytes := none
  connCaps : List UInt8 := []
  fqdns : List Bytes := []
  pinId : Option Bytes := none
  groupId : Option Bytes := none
  deriving Repr, DecidableEq

/-- IPv4 address match under a mask. -/
def v4Match (addr mask x : Bytes) : Bool :=
  x.length == 4 && (x.zip mask).map (fun p => p.1 &&& p.2) == (addr.zip mask).map (fun p => p.1 &&& p.2)

/-- IPv6 prefix match on the first `n` bits. -/
def v6Match (addr : Bytes) (n : Nat) (x : Bytes) : Bool :=
  x.length == 16 && n ≤ 128 &&
    beDecode x / 2 ^ (128 - n) == beDecode addr / 2 ^ (128 - n)

/-- A MAC address within a range, both ends included. -/
def macIn (low high x : Bytes) : Bool :=
  x.length == 6 && beDecode low ≤ beDecode x && beDecode x ≤ beDecode high

/-- Equality with a piece of information that may be missing. -/
def is? {α : Type} [BEq α] (info : Option α) (v : α) : Bool :=
  match info with
  | some x => x == v
  | none => false

/-- An extended PCP/DEI component compares only the fields it carries. -/
def extMatch (c : ExtPcpDei) : Option PcpDei → Bool
  | none => false
  | some x => (c.pcp.all (· == x.pcp)) && (c.dei.all (· == x.dei))

/-- The IP 3 tuple: every field present must match. -/
def IpTuple.matches (t : IpTuple) (a : AppInfo) : Bool :=
  t.v4.all (fun p => a.ipv4Dst.any (v4Match p.1 p.2)) &&
  t.v6.all (fun p => a.ipv6Dst.any (v6Match p.1 p.2.toNat)) &&
  t.proto.all (is? a.protocol) &&
  t.port.all (is? a.dstPort) &&
  t.range.all (fun p => a.dstPort.any fun q => p.1 ≤ q && q ≤ p.2)

/-- Whether one component matches. `re` matches a regular expression against a domain name.
Unknown and operator specific values are compared octet by octet, so they match when the
upper layers provide the same value. -/
@[req "REQ-24526-4.2.3-004" "REQ-24526-4.2.3-005"]
def TdComp.matches (re : Bytes → Bytes → Bool) (a : AppInfo) : TdComp → Bool
  | .matchAll => true
  | .osIdApp o i => a.osApps.contains (o, i)
  | .ipv4 x m => a.ipv4Dst.any (v4Match x m)
  | .ipv6 x n => a.ipv6Dst.any (v6Match x n.toNat)
  | .protocol p => is? a.protocol p
  | .port p => is? a.dstPort p
  | .portRange l h => a.dstPort.any fun q => l ≤ q && q ≤ h
  | .ipTuple t => t.matches a
  | .spi v => is? a.spi v
  | .tos v m => a.tos.any fun x => x &&& m == v &&& m
  | .flowLabel v => is? a.flowLabel v
  | .mac x => is? a.macDst x
  | .cVid v => is? a.cVid v
  | .sVid v => is? a.sVid v
  | .cPcp v => is? a.cPcpDei v
  | .sPcp v => is? a.sPcpDei v
  | .etherType v => is? a.etherType v
  | .dnn d => is? a.dnn d
  | .extCPcp v => extMatch v a.cPcpDei
  | .extSPcp v => extMatch v a.sPcpDei
  | .connCaps l => l.any a.connCaps.contains
  | .fqdn n => a.fqdns.contains n
  | .regex r => a.fqdns.any (re r)
  | .osApp i => a.appIds.contains i || a.osApps.any (·.2 == i)
  | .macRange l h => a.macDst.any (macIn l h)
  | .pinId i => is? a.pinId i
  | .groupId i => is? a.groupId i

/-- A traffic descriptor matches when every component type present is matched by at least one
component of that type. Application identifiers and connection capabilities are different
types, so the capabilities are then requested by the identified applications. -/
@[req "REQ-24526-4.2.1-003" "REQ-24526-4.2.2.2-007" "REQ-24526-4.2.2.3-003"
  "REQ-24526-4.2.2.3-004"]
def tdMatches (re : Bytes → Bytes → Bool) (a : AppInfo) (td : List TdComp) : Bool :=
  !td.isEmpty && td.all fun c => td.any fun d => d.typ == c.typ && d.matches re a

/-- Whether a receiver can use a rule at all: a traffic descriptor with an unrecognised
component is skipped, as is a rule that breaks the constraints of table 5.2.1. -/
@[req "REQ-24526-4.2.3-001" "REQ-24526-4.2.3-002"]
def Rule.usable (r : Rule) : Bool := r.tdUnknown.isNone && !r.badTuple && !r.conflicting

/-- A route selection descriptor with an unrecognised component is skipped and the rule is
handled with the remaining ones. -/
@[req "REQ-24526-4.2.3-003"]
def Rule.usableRsds (r : Rule) : List Rsd :=
  r.rsds.filter fun d => d.unknown.isNone && !d.ignored

/-- The rule applies to the traffic. -/
@[req "REQ-24526-4.2.2.2-005" "REQ-24526-4.2.2.2-006"]
def Rule.applies (re : Bytes → Bytes → Bool) (a : AppInfo) (r : Rule) : Bool :=
  r.usable && tdMatches re a r.effectiveTd

end FiveGLean.TS24526
