/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clause 5.23: 5G VN group communication
-/

namespace FiveGLean.TS29244.VnGroup

/-- Ways of forwarding group traffic. -/
@[req "REQ-29244-5.23.1-006" "REQ-29244-5.23.1-007"]
inductive Forwarding where
  | localSwitch
  | n19
  | n6
  deriving DecidableEq, Repr

/-- Group forwarding is only instructed when the UPF advertised GCOM; a PIN with
several PEGCs may use it. -/
@[req "REQ-29244-5.23.1-001" "REQ-29244-5.23.1-005"]
def usable (gcom : Bool) : Bool := gcom

/-- With N19 forwarding the SMF correlates all sessions of the group members into
the group level N4 session. -/
@[req "REQ-29244-5.23.1-002"]
def groupSession (members : List (Nat × Nat)) (group : Nat) : List Nat :=
  (members.filter (·.1 == group)).map (·.2)

/-- Downlink PDRs for Ethernet unicast: explicit MAC addresses, or MAC learning
with the Ethernet PDU Session Information indication. -/
@[req "REQ-29244-5.23.1-003"]
inductive DlPdr where
  | macs (addresses : List Nat)
  | learning
  deriving DecidableEq, Repr

/-- Broadcast uses rules of the group level session and of each member. -/
@[req "REQ-29244-5.23.1-004"]
def broadcastRules (group : List Nat) (perMember : List (List Nat)) : List Nat :=
  group ++ perMember.flatten

/-- Destinations of a member's uplink packet. -/
inductive Destination where
  | vnInternal
  | dn
  deriving DecidableEq, Repr

/-- Group traffic may include the DN or only the UEs of the group. -/
@[req "REQ-29244-5.23.2-001" "REQ-29244-5.23.2-002"]
structure Scope where
  includesDn : Bool
  deriving DecidableEq, Repr

/-- The UL rules of a member: group traffic matched by the addresses goes to
"5G VN Internal", the rest to the DN by a match all filter. -/
@[req "REQ-29244-5.23.2-003" "REQ-29244-5.23.2-004"]
def uplink (groupAddresses : List Nat) (dst : Nat) : Destination :=
  if groupAddresses.contains dst then .vnInternal else .dn

theorem uplink_group (l : List Nat) (d : Nat) (h : d ∈ l) : uplink l d = .vnInternal := by
  simp [uplink, h]

/-- Downlink to the UE: group traffic from "5G VN Internal", other traffic from
the DN directly. -/
@[req "REQ-29244-5.23.2-005"]
def downlinkSource (fromGroup : Bool) : Destination := if fromGroup then .vnInternal else .dn

/-- With N19 forwarding the group level session does not forward group traffic to
N6. -/
@[req "REQ-29244-5.23.2-006"]
def groupLevelDestinations (n19 includesDn : Bool) : List Destination :=
  .vnInternal :: (if !n19 && includesDn then [.dn] else [])

theorem groupLevel_n19 (d : Bool) : Destination.dn ∉ groupLevelDestinations true d := by
  simp [groupLevelDestinations]

end FiveGLean.TS29244.VnGroup
