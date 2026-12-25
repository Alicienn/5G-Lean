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
def pfcpProtocol : Protocol := .udp

/-- UDP port of PFCP requests. -/
def pfcpPort : Nat := 8805

/-- IP versions. -/
inductive IpVersion where
  | v4 | v6
  deriving DecidableEq, Repr

/-- A PFCP entity supports both IP versions. -/
def supportedIp : IpVersion → Bool
  | .v4 => true
  | .v6 => true

/-- Addressing of a PFCP datagram. -/
structure Datagram where
  protocol : Protocol
  srcIp : List UInt8
  dstIp : List UInt8
  srcPort : Nat
  dstPort : Nat
  deriving DecidableEq, Repr

/-- A request goes to port 8805, from one of the IP addresses of the sending entity to one of
the IP addresses of the peer entity; `i` and `j` choose them. -/
@[req "REQ-29244-4.3.2-001" "REQ-29244-4.3.2-003" "REQ-29244-4.2.2-001"]
def request (senderAddresses peerAddresses : List (List UInt8)) (i j srcPort : Nat) :
    Option Datagram :=
  senderAddresses[i]?.bind fun src => peerAddresses[j]?.map fun dst =>
    { protocol := .udp, srcIp := src, dstIp := dst, srcPort := srcPort, dstPort := pfcpPort }

/-- The addresses of a request are addresses of the two entities. -/
theorem request_addresses (senderAddresses peerAddresses : List (List UInt8))
    (i j srcPort : Nat) (d : Datagram)
    (h : request senderAddresses peerAddresses i j srcPort = some d) :
    d.srcIp ∈ senderAddresses ∧ d.dstIp ∈ peerAddresses := by
  simp only [request, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨src, hs, dst, hd, rfl⟩ := h
  exact ⟨List.mem_of_getElem? hs, List.mem_of_getElem? hd⟩

/-- A response swaps the addresses and ports of the request. -/
@[req "REQ-29244-4.2.3-001" "REQ-29244-4.2.3-002" "REQ-29244-4.3.3-001" "REQ-29244-4.3.3-002"]
def response (r : Datagram) : Datagram :=
  { protocol := r.protocol, srcIp := r.dstIp, dstIp := r.srcIp, srcPort := r.dstPort,
    dstPort := r.srcPort }

/-- The response reaches the port the request came from, at the address it came from. -/
theorem response_request (senderAddresses peerAddresses : List (List UInt8))
    (i j srcPort : Nat) (d : Datagram)
    (h : request senderAddresses peerAddresses i j srcPort = some d) :
    response d =
      { protocol := .udp, srcIp := d.dstIp, dstIp := d.srcIp, srcPort := pfcpPort,
        dstPort := srcPort } := by
  simp only [request, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨src, _, dst, _, rfl⟩ := h
  rfl

/-- PFCP runs over UDP: a request and the response to it are both UDP datagrams. -/
@[req "REQ-29244-4.2.1-001"]
theorem pfcp_uses_udp (senderAddresses peerAddresses : List (List UInt8))
    (i j srcPort : Nat) (d : Datagram)
    (h : request senderAddresses peerAddresses i j srcPort = some d) :
    d.protocol = .udp ∧ (response d).protocol = .udp := by
  simp only [request, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨src, _, dst, _, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- The peer address of a session may be changed by a Session Modification. -/
def peerAddress (current : List UInt8) (modified : Option (List UInt8)) : List UInt8 :=
  modified.getD current

end FiveGLean.TS29244.Transport
