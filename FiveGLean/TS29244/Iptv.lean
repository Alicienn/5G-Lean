/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clause 5.25: IPTV service
-/

namespace FiveGLean.TS29244.Iptv

/-- An uplink packet as far as multicast signalling is concerned. -/
structure Packet where
  v6 : Bool
  protocol : Nat
  icmpType : Nat
  group : Nat
  deriving DecidableEq, Repr

/-- How an uplink PDR detects multicast signalling: an SDF filter on the IP protocol number, or
a pre-defined PDR matching a protocol and, for MLD, ICMPv6 types. -/
inductive Detection where
  | flowDescription (protocol : Nat)
  | predefined (v6 : Bool) (protocol : Nat) (icmpTypes : List Nat)
  deriving DecidableEq, Repr

/-- Whether a packet is detected. -/
def Detection.covers (p : Packet) : Detection → Bool
  | .flowDescription protocol => !p.v6 && p.protocol == protocol
  | .predefined v6 protocol types =>
    p.v6 == v6 && p.protocol == protocol && (types.isEmpty || types.contains p.icmpType)

/-- The uplink signalling PDRs that the SMF provisions: for IGMP an SDF filter on IP protocol 2,
or a pre-defined PDR matching the same; for MLD a pre-defined PDR matching IPv6 next header 58
with ICMPv6 type 131 or 143. -/
@[req "REQ-29244-5.25-004" "REQ-29244-5.25-005"]
def signallingPdrs (igmpPredefined : Bool) : List Detection :=
  [if igmpPredefined then .predefined false 2 [] else .flowDescription 2,
   .predefined true 58 [131, 143]]

/-- Whether a packet is multicast signalling. -/
def isSignalling (p : Packet) : Bool := (signallingPdrs false).any (·.covers p)

/-- Which multicast groups a PDR matches: any when no addressing info. -/
@[req "REQ-29244-5.25-006" "REQ-29244-5.25-008"]
def matchesGroup (infos : List (Nat × Nat)) (any : Bool) (g : Nat) : Bool :=
  any || infos.isEmpty || infos.any fun r => decide (r.1 ≤ g) && decide (g ≤ r.2)

theorem matchesGroup_any (i : List (Nat × Nat)) (g : Nat) : matchesGroup i true g = true := by
  simp [matchesGroup]

/-- The join decision flags. -/
inductive Decision where
  | accept
  | deny
  deriving DecidableEq, Repr

/-- The downlink rules of a session. -/
structure DownlinkRules where
  groups : List (Nat × Nat)
  any : Bool
  forward : Bool
  qer : Option Nat
  deriving DecidableEq, Repr

/-- The rules the SMF provisions for an IPTV session on a UPF supporting IPTV:
an uplink signalling PDR with an IPMA or IPMD FAR, a downlink PDR with a forward
or buffer FAR with Outer Header Creation, and an optional QER. -/
structure Rules where
  signallingDecision : Decision
  downlink : DownlinkRules
  deriving DecidableEq, Repr

/-- The QER for replicated multicast traffic is optional. -/
def withQer (r : Rules) (qer : Option Nat) : Rules :=
  { r with downlink := { r.downlink with qer := qer } }

/-- The replication tree: the joined sessions per group. -/
abbrev Tree := List (Nat × Nat)

/-- Join (when accepted) and leave change the tree; a URR may report them. -/
def join (d : Decision) (t : Tree) (group session : Nat) : Tree :=
  if d = .accept then (group, session) :: t else t

/-- Leaving removes the session from the group's tree. -/
def leave (t : Tree) (group session : Nat) : Tree := t.filter (· != (group, session))

/-- Downlink multicast is replicated to the joined sessions with a forwarding
downlink PDR. -/
@[req "REQ-29244-5.25-012"]
def replicate (t : Tree) (forwarding : Nat → Bool) (group : Nat) : List Nat :=
  ((t.filter (·.1 == group)).map (·.2)).filter forwarding

theorem deny_not_joined (t : Tree) (g s : Nat) : join .deny t g s = t := by simp [join]

theorem leave_not_replicated (t : Tree) (f : Nat → Bool) (g s : Nat) :
    s ∉ replicate (leave t g s) f g := by
  simp [replicate, leave]

/-- A join or leave report carries the multicast address and, if available, the
source addresses. -/
structure JoinReport where
  multicast : Nat
  sources : List Nat
  joined : Bool
  deriving DecidableEq, Repr

end FiveGLean.TS29244.Iptv
