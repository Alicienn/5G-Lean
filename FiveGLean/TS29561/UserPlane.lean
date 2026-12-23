/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29561.Types

/-!
# TS 29.561 clauses 4, 5, 8.3, 9, 14 and 15: the user plane at N6

Transport marking, point-to-point tunnelling of unstructured data, Ethernet frames and
multicast routing. Two theorems: the UPF restores the Ethernet frame the UE stripped
(`ethernet_restore`), and downlink unstructured data reaches the session whose address it was
sent to.
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec

/-! ## Network characteristics (clauses 4.2 and 5.2) and marking (clause 8.3) -/

/-- The topologies the networks of N6 may use. -/
inductive Topology where
  | lan
  | pointToPoint
  | pstn
  | isdn
  | x25
  | switchedWan
  deriving DecidableEq, Repr

@[req "REQ-29561-4.2-001"]
def topologies : List Topology := [.lan, .pointToPoint, .pstn, .isdn, .x25, .switchedWan]

/-- The PLMN interconnects like a normal Data Network of the required type, IP for
instance. -/
inductive DnType where
  | ip
  | ethernet
  | unstructured
  deriving DecidableEq, Repr

@[req "REQ-29561-5.2-001"]
def interconnectType (required : DnType) : DnType := required

/-- Uplink transport marking (the DiffServ code point) may depend on the 5QI, the priority level
if signalled, and the ARP priority level of the QoS flow. -/
structure QosContext where
  fiveQi : Nat
  priorityLevel : Option Nat
  arpPriority : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-29561-8.3-001"]
def dscp (policy : Nat → Option Nat → Option Nat → Nat) (q : QosContext) : Nat :=
  policy q.fiveQi q.priorityLevel q.arpPriority % 64

theorem dscp_is_six_bits (p : Nat → Option Nat → Option Nat → Nat) (q : QosContext) :
    dscp p q < 64 := Nat.mod_lt _ (by decide)

/-! ## Unstructured PDU type data (clause 9) -/

/-- The point-to-point tunnelling techniques of N6 for unstructured data. -/
inductive PtpTechnique where
  | udpIpv6
  | pmipv6Gre
  | l2tp
  | other
  deriving DecidableEq, Repr

/-- UDP over IPv6 encapsulation follows clause 9.2; the other techniques clause 9.3. -/
@[req "REQ-29561-9.1-001" "REQ-29561-9.1-002" "REQ-29561-9.1-003" "REQ-29561-9.3-001"]
def ptpClause : PtpTechnique → String
  | .udpIpv6 => "9.2"
  | .pmipv6Gre => "9.3"
  | .l2tp => "9.3"
  | .other => "9.3"

/-- The tunnel may be set up at the establishment of the session or at the first mobile
originated datagram, depending on the protocol. -/
inductive SetupTime where
  | atEstablishment
  | atFirstDatagram
  deriving DecidableEq, Repr

@[req "REQ-29561-9.3-002"]
def setupTime (protocolNeedsFirstPacket : Bool) : SetupTime :=
  if protocolNeedsFirstPacket then .atFirstDatagram else .atEstablishment

/-- One N6 tunnel over UDP/IPv6, tied to the GTP-U tunnel of a session: the AS address and UDP
port, and the IPv6 address (prefix and suffix) of the session. -/
structure PtpTunnel where
  gtpTeid : Nat
  asAddress : Nat
  port : Nat
  ueAddress : Nat
  deriving DecidableEq, Repr

structure Datagram where
  dst : Nat
  port : Nat
  payload : List UInt8
  deriving DecidableEq, Repr

/-- Uplink data from the GTP-U tunnel is sent on the N6 tunnel of that session, to the AS
address and the configured port. -/
@[req "REQ-29561-9.2-001" "REQ-29561-9.2-002"]
def uplinkForward (tunnels : List PtpTunnel) (teid : Nat) (payload : List UInt8) :
    Option Datagram :=
  (tunnels.find? (·.gtpTeid == teid)).map (fun t => ⟨t.asAddress, t.port, payload⟩)

theorem uplink_to_the_as (l : List PtpTunnel) (teid : Nat) (p : List UInt8) (d : Datagram)
    (h : uplinkForward l teid p = some d) : ∃ t ∈ l, t.gtpTeid = teid ∧ d.dst = t.asAddress
      ∧ d.payload = p := by
  simp only [uplinkForward, Option.map_eq_some_iff] at h
  obtain ⟨t, hf, rfl⟩ := h
  refine ⟨t, List.mem_of_find?_eq_some hf, ?_, rfl, rfl⟩
  simpa using List.find?_some hf

/-- Downlink data is sent with UDP/IP to the session's IPv6 address and the configured port,
and goes into the GTP-U tunnel of that session. -/
@[req "REQ-29561-9.2-003"]
def downlinkForward (tunnels : List PtpTunnel) (d : Datagram) : Option Nat :=
  (tunnels.find? (fun t => t.ueAddress == d.dst && t.port == d.port)).map (·.gtpTeid)

theorem downlink_to_owner (l : List PtpTunnel) (d : Datagram) (teid : Nat)
    (h : downlinkForward l d = some teid) : ∃ t ∈ l, t.gtpTeid = teid ∧ t.ueAddress = d.dst := by
  simp only [downlinkForward, Option.map_eq_some_iff] at h
  obtain ⟨t, hf, rfl⟩ := h
  have := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨t, List.mem_of_find?_eq_some hf, rfl, this.1⟩

/-! ## Ethernet PDU Session (clause 14) -/

/-- An Ethernet frame as it is on the wire: preamble and start of frame delimiter, then the
MAC frame, then the frame check sequence. -/
structure WireFrame where
  preamble : List UInt8
  body : List UInt8
  fcs : List UInt8
  deriving DecidableEq, Repr

/-- The UE strips Preamble, SFD and FCS on uplink. -/
def strip (f : WireFrame) : List UInt8 := f.body

/-- The UPF, as PDU Session Anchor, adds them back towards the DN, computing the FCS of the
body; on downlink it strips them. -/
@[req "REQ-29561-14-003" "REQ-29561-14-004"]
def anchorRestore (preamble : List UInt8) (fcsOf : List UInt8 → List UInt8)
    (body : List UInt8) : WireFrame := ⟨preamble, body, fcsOf body⟩

/-- What the UE stripped, the UPF restores; and stripping the restored frame gives the body
back. -/
theorem ethernet_restore (p : List UInt8) (fcs : List UInt8 → List UInt8) (f : WireFrame)
    (hp : f.preamble = p) (hf : f.fcs = fcs f.body) :
    anchorRestore p fcs (strip f) = f ∧ strip (anchorRestore p fcs f.body) = f.body := by
  obtain ⟨a, b, c⟩ := f
  simp only at hp hf
  subst hp hf
  exact ⟨rfl, rfl⟩

/-- ARP and IPv6 Neighbour Solicitation proxying, at the SMF or UPF, may be supported; by
operator configuration the SMF asks the UPF to do it, or to forward the traffic to the SMF. -/
inductive ProxyMode where
  | none_
  | atUpf
  | forwardToSmf
  deriving DecidableEq, Repr

@[req "REQ-29561-14-001" "REQ-29561-14-002"]
def arpProxyMode (enabled atUpf : Bool) : ProxyMode :=
  if !enabled then .none_ else if atUpf then .atUpf else .forwardToSmf

/-- The UPF stores the MAC addresses of a UE with the session they belong to. -/
structure MacTable where
  entries : List (Nat × Nat)
  deriving DecidableEq, Repr

@[req "REQ-29561-14-005"]
def MacTable.learn (t : MacTable) (mac session : Nat) : MacTable :=
  ⟨(mac, session) :: t.entries.filter (·.1 != mac)⟩

def MacTable.sessionOf (t : MacTable) (mac : Nat) : Option Nat :=
  (t.entries.find? (·.1 == mac)).map (·.2)

theorem learn_sessionOf (t : MacTable) (m s : Nat) : (t.learn m s).sessionOf m = some s := by
  simp [MacTable.learn, MacTable.sessionOf]

/-- The DN-AAA may give the SMF a list of at most 16 allowed MAC addresses for the
session. -/
@[req "REQ-29561-14-006"]
def acceptMacList (l : List Nat) : Option (List Nat) := if l.length ≤ 16 then some l else none

theorem acceptMacList_bound (l m : List Nat) (h : acceptMacList l = some m) :
    m.length ≤ 16 := by
  unfold acceptMacList at h
  split at h
  · cases h; assumption
  · cases h

/-! ## Multicast (clause 15) -/

/-- The multicast routing protocols at N6. -/
inductive Multicast where
  | pimSm
  | pimDm
  | other
  deriving DecidableEq, Repr

/-- Different techniques may be used; PIM-SM and PIM-DM are common for wide area groups. -/
@[req "REQ-29561-15.1-001" "REQ-29561-15.2-001"]
def multicastOptions : List Multicast := [.pimSm, .pimDm, .other]

/-- With PIM, the UPF acts as a PIM router and talks PIM with the routers of the IP
network. -/
@[req "REQ-29561-15.2-002" "REQ-29561-15.2-003"]
def upfPimPeers (pim : Bool) (ipRouters : List Nat) : List Nat := if pim then ipRouters else []

theorem upf_is_pim_router (r : List Nat) : upfPimPeers true r = r := rfl

end FiveGLean.TS29561
