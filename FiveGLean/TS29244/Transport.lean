/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clause 4: UDP/IP transport of PFCP
-/

namespace FiveGLean.TS29244.Transport

/-- Transport protocol under PFCP. -/
inductive Protocol where
  | udp | tcp | sctp
  deriving DecidableEq, Repr

/-- PFCP runs over UDP (RFC 768). -/
@[req "REQ-29244-4.2.1-001"]
def pfcpProtocol : Protocol := .udp

/-- UDP port of PFCP requests. -/
@[req "REQ-29244-4.2.2-001"]
def pfcpPort : Nat := 8805

/-- IP versions. -/
inductive IpVersion where
  | v4 | v6
  deriving DecidableEq, Repr

/-- A PFCP entity supports both IP versions. -/
@[req "REQ-29244-4.1-003" "REQ-29244-4.3.1-001"]
def supportedIp : IpVersion → Bool
  | .v4 => true
  | .v6 => true

/-- Addressing of a PFCP datagram. -/
structure Datagram where
  srcIp : List UInt8
  dstIp : List UInt8
  srcPort : Nat
  dstPort : Nat
  deriving DecidableEq, Repr

/-- A request goes from an address of the sender to an address of the peer on port 8805. -/
@[req "REQ-29244-4.3.2-001" "REQ-29244-4.3.2-003"]
def request (self peer : List UInt8) (srcPort : Nat) : Datagram :=
  { srcIp := self, dstIp := peer, srcPort := srcPort, dstPort := pfcpPort }

/-- A response swaps the addresses and ports of the request. -/
@[req "REQ-29244-4.2.3-001" "REQ-29244-4.2.3-002" "REQ-29244-4.3.3-001" "REQ-29244-4.3.3-002"]
def response (r : Datagram) : Datagram :=
  { srcIp := r.dstIp, dstIp := r.srcIp, srcPort := r.dstPort, dstPort := r.srcPort }

/-- The response reaches the port the request came from, at the address it came from. -/
theorem response_request (self peer : List UInt8) (p : Nat) :
    response (request self peer p) =
      { srcIp := peer, dstIp := self, srcPort := pfcpPort, dstPort := p } := rfl

/-- The peer address of a session may be changed by a Session Modification. -/
@[req "REQ-29244-4.3.2-002"]
def peerAddress (current : List UInt8) (modified : Option (List UInt8)) : List UInt8 :=
  modified.getD current

end FiveGLean.TS29244.Transport
