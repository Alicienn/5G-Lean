/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.Forwarding

/-!
# TS 29.244 clause 5.23: 5G VN group communication
-/

namespace FiveGLean.TS29244.VnGroup

/-- Ways of forwarding group traffic. -/
inductive Forwarding where
  | localSwitch
  | n19
  | n6
  deriving DecidableEq, Repr

/-- Group forwarding is only instructed when the UPF advertised GCOM; a PIN with
several PEGCs may use it. -/
def usable (gcom : Bool) : Bool := gcom

/-- With N19 forwarding the SMF correlates all sessions of the group members into
the group level N4 session. -/
def groupSession (members : List (Nat × Nat)) (group : Nat) : List Nat :=
  (members.filter (·.1 == group)).map (·.2)

/-- Downlink PDRs for Ethernet unicast: explicit MAC addresses, or MAC learning
with the Ethernet PDU Session Information indication. -/
inductive DlPdr where
  | macs (addresses : List Nat)
  | learning
  deriving DecidableEq, Repr

/-- Broadcast uses rules of the group level session and of each member. -/
def broadcastRules (group : List Nat) (perMember : List (List Nat)) : List Nat :=
  group ++ perMember.flatten

/-- Destinations of a member's uplink packet. -/
inductive Destination where
  | vnInternal
  | dn
  deriving DecidableEq, Repr

/-- Group traffic may include the DN or only the UEs of the group. -/
structure Scope where
  includesDn : Bool
  deriving DecidableEq, Repr

/-- The packet filter of an uplink PDR of a member: an SDF filter on a list of addresses, or a
match all filter. -/
inductive UlFilter where
  | addresses (list : List Nat)
  | matchAll
  deriving DecidableEq, Repr

/-- An uplink PDR of a member and the destination of its FAR. -/
structure UlRule where
  filter : UlFilter
  precedence : Nat
  destination : Destination
  deriving DecidableEq, Repr

/-- The uplink rules the SMF provides for a member: the traffic to the addresses of the members
of the group, and to its multicast and broadcast addresses, goes only to "5G VN Internal"; the
rest goes to the DN through a match all filter of the lowest precedence. -/
@[req "REQ-29244-5.23.2-004"]
def uplinkRules (memberAddresses multicastAddresses : List Nat) (groupPrecedence : Nat) :
    List UlRule :=
  [⟨.addresses (memberAddresses ++ multicastAddresses), groupPrecedence, .vnInternal⟩,
   ⟨.matchAll, Forwarding.lowestPrecedence, .dn⟩]

/-- Downlink to the UE: group traffic from "5G VN Internal", other traffic from
the DN directly. -/
def downlinkSource (fromGroup : Bool) : Destination := if fromGroup then .vnInternal else .dn

/-- With N19 forwarding the group level session does not forward group traffic to
N6. -/
@[req "REQ-29244-5.23.2-006"]
def groupLevelDestinations (n19 includesDn : Bool) : List Destination :=
  .vnInternal :: (if !n19 && includesDn then [.dn] else [])

theorem groupLevel_n19 (d : Bool) : Destination.dn ∉ groupLevelDestinations true d := by
  simp [groupLevelDestinations]

end FiveGLean.TS29244.VnGroup
