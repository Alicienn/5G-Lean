/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Session

/-!
# TS 23.501: user plane forwarding (clauses 5.8.1, 5.8.2.3 to 5.8.2.5,
5.8.2.9 to 5.8.2.13)

Tunnels, traffic detection, Ethernet forwarding and MAC learning, 5G VN group
traffic, broadcast replication and end markers at handover.
-/

namespace FiveGLean.TS23501.UserPlane

open FiveGLean.Spec

/-! ## Clause 5.8.1: general -/

/-- The UPF features the SMF controls with traffic detection. -/
@[req "REQ-23501-5.8.1-003" "REQ-23501-5.8.1-004" "REQ-23501-5.8.1-005"
  "REQ-23501-5.8.1-006"]
inductive UpfFeature where
  | detection (pduType : String)
  | reporting
  | qosEnforcement
  | routing
  deriving DecidableEq, Repr

/-- Traffic routing, for example at an UL CL or with IPv6 multi-homing, needs
more than one UPF. -/
@[req "REQ-23501-5.8.1-007" "REQ-23501-5.8.1-002"]
def singleUpfAllowed (homeRouted needsBranching : Bool) : Bool := !homeRouted && !needsBranching

/-- A UPF asked to proxy ARP or Neighbour Solicitation for an Ethernet DNN
answers itself. -/
@[req "REQ-23501-5.8.1-001"]
def arpResponder (proxyRequested ethernetDnn : Bool) : Bool := proxyRequested && ethernetDnn

/-! ## Clause 5.8.2.3: CN tunnel information -/

/-- The UPF manages the CN Tunnel Info space. -/
structure TunnelSpace where
  next : Nat := 0
  inUse : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- Allocate a CN Tunnel Info for a PDU session on N3 or N9, on SMF request. -/
@[req "REQ-23501-5.8.2.3.1-001" "REQ-23501-5.8.2.3.3-001" "REQ-23501-5.8.2.3.3-002"]
def TunnelSpace.allocate (t : TunnelSpace) (session : Nat) : TunnelSpace × Nat :=
  ({ next := t.next + 1, inUse := (session, t.next) :: t.inUse }, t.next)

/-- Release the tunnels of a session, at release or UPF removal. -/
@[req "REQ-23501-5.8.2.3.3-003"]
def TunnelSpace.release (t : TunnelSpace) (session : Nat) : TunnelSpace :=
  { t with inUse := t.inUse.filter (·.1 != session) }

/-- Every identifier in use was allocated before `next`. -/
def TunnelSpace.Fresh (t : TunnelSpace) : Prop := ∀ p ∈ t.inUse, p.2 < t.next

/-- A new allocation never reuses an identifier in use. -/
theorem allocate_fresh (t : TunnelSpace) (s : Nat) (h : t.Fresh) :
    (t.allocate s).1.Fresh ∧ ∀ p ∈ t.inUse, p.2 ≠ (t.allocate s).2 := by
  refine ⟨fun p hp => ?_, fun p hp => Nat.ne_of_lt (h p hp)⟩
  simp only [TunnelSpace.allocate, List.mem_cons] at hp ⊢
  rcases hp with rfl | hp
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (h p hp)

/-- One tunnel per PDU session on N3 and N9. -/
@[req "REQ-23501-5.8.2.10-001"]
structure SessionTunnels where
  n3 : Option Nat
  n9 : List Nat := []
  deriving DecidableEq, Repr

/-- On deactivation the SMF may release the N3 terminating UPF, or keep the
intermediate UPF even when the UE left its service area. -/
@[req "REQ-23501-5.8.2.10-002" "REQ-23501-5.8.2.10-003"]
def onDeactivation (t : SessionTunnels) (releaseN3Upf keepIupf leftArea : Bool) : SessionTunnels :=
  { n3 := if releaseN3Upf then none else t.n3
    n9 := if leftArea && !keepIupf then [] else t.n9 }

/-! ## Clause 5.8.2.4: traffic detection -/

/-- A Packet Detection Rule: detection information and how to treat matches.
Traffic detection may refer to a Network Instance over N6, and encrypted media
may be identified with on-path N6 signalling. -/
@[req "REQ-23501-5.8.2.4.1-001" "REQ-23501-5.8.2.4.2-001" "REQ-23501-5.8.2.4.2-002"]
structure Detection where
  networkInstance : Option String := none
  filters : List Nat := []
  onPathMediaInfo : Bool := false
  precedence : Nat := 0
  farId : Nat
  deriving DecidableEq, Repr

/-! ## Clause 5.8.2.5: Ethernet forwarding with MAC learning -/

/-- A MAC address. -/
abbrev Mac := Nat

/-- Where a frame comes from or goes to on one Network Instance. -/
inductive Port where
  | n6
  | session (id : Nat)
  deriving DecidableEq, Repr

/-- MAC table learnt by a PSA UPF for one Network Instance. -/
abbrev MacTable := List (Mac × Port)

/-- The sessions of a Network Instance and the learnt addresses. -/
structure Bridge where
  sessions : List Nat
  table : MacTable := []
  deriving DecidableEq, Repr

/-- Forwarding of a frame: a learnt unicast destination gets it, an unknown or
broadcast one is flooded to every other port; a destination on the incoming
port is dropped. -/
@[req "REQ-23501-5.8.2.5.3-001" "REQ-23501-5.8.2.5.3-002" "REQ-23501-5.8.2.5.3-003"
  "REQ-23501-5.8.2.5.3-004"]
def Bridge.forward (b : Bridge) (source : Port) (dst : Option Mac) : List Port :=
  match dst.bind (fun d => b.table.lookup d) with
  | some p => if p = source then [] else [p]
  | none => (Port.n6 :: b.sessions.map Port.session).filter (· != source)

/-- A frame is never sent back to where it came from. -/
@[req "REQ-23501-5.8.2.5.3-005"]
theorem forward_not_source (b : Bridge) (s : Port) (d : Option Mac) : s ∉ b.forward s d := by
  unfold Bridge.forward
  split
  · split
    · exact List.not_mem_nil
    · rename_i h; simpa using Ne.symm h
  · intro h
    simp [List.mem_filter] at h

/-- Learn the source address of a frame. -/
def Bridge.learn (b : Bridge) (src : Mac) (p : Port) : Bridge :=
  { b with table := (src, p) :: b.table }

/-- The SMF may be told the source MAC addresses used, and either sets the
Ethernet PDU Session Information in a DL PDR or gives dedicated rules per MAC
address. -/
@[req "REQ-23501-5.8.2.5.3-006" "REQ-23501-5.8.2.5.3-007" "REQ-23501-5.8.2.5.3-008"
  "REQ-23501-5.8.2.12-001"]
inductive EthernetControl where
  | reportSourceMacs
  | ethernetSessionInformation
  | dedicatedRules (macs : List (Mac × Port))
  deriving DecidableEq, Repr

/-! ## Clause 5.8.2.13: 5G VN group communication -/

/-- How a UPF moves traffic of a 5G VN group. -/
inductive VnRoute where
  | localSwitch
  | n19
  | n6
  | drop
  deriving DecidableEq, Repr

/-- The SMF configures the route per destination: local, over N19 to another PSA
UPF, or over N6 (also possible between PSAs through a DN); an SMF Set may
configure only some UPFs with N6 or N19. -/
@[req "REQ-23501-5.8.2.13.0-001" "REQ-23501-5.8.2.13.0-002" "REQ-23501-5.8.2.13.0-003"
  "REQ-23501-5.8.2.13.0-004"]
def vnRoute (isLocal : Mac → Bool) (remoteViaN19 : Mac → Bool) (n6Configured : Bool)
    (dst : Mac) : VnRoute :=
  if isLocal dst then .localSwitch
  else if remoteViaN19 dst then .n19
  else if n6Configured then .n6 else .drop

/-- Rules on the UPF internal interface "5G VN internal", needed when the PLMN
has several 5G VN groups: they carry the Network Instance of the group. -/
structure VnInternalRule where
  isDetection : Bool
  networkInstance : Option Nat
  ethernetInfo : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-23501-5.8.2.13.0-006" "REQ-23501-5.8.2.13.0-007" "REQ-23501-5.8.2.13.0-008"]
def vnInternalRules (severalGroups : Bool) (group : Nat) : List VnInternalRule :=
  let ni := if severalGroups then some group else none
  [⟨true, ni, false⟩, ⟨false, ni, false⟩]

/-- Traffic sent back to classification in the UPF may match the group-level
N4 Session, by destination address or a match-all rule. -/
@[req "REQ-23501-5.8.2.13.0-005"]
def matchGroupSession (table : MacTable) (dst : Mac) (defaultRule : Bool) : Option (Option Port) :=
  match table.lookup dst with
  | some p => some (some p)
  | none => if defaultRule then some none else none

/-- Unicast Ethernet forwarding to the session of the destination MAC: explicit
DL PDRs with the MAC addresses reported by the UPF, or MAC learning. Local
switching without the SMF is not possible across several PSAs joined by N19. -/
@[req "REQ-23501-5.8.2.13.0-009" "REQ-23501-5.8.2.13.0-010" "REQ-23501-5.8.2.13.0-011"
  "REQ-23501-5.8.2.13.0-012"]
inductive VnUnicastMethod where
  | explicitMacRules
  | macLearning
  deriving DecidableEq, Repr

@[req "REQ-23501-5.8.2.13.0-013" "REQ-23501-5.8.2.13.0-014"]
def learningWithoutSmfAllowed (psas : Nat) (joinedByN19 : Bool) : Bool :=
  decide (psas ≤ 1) || !joinedByN19

/-- The group-level session is updated when a UE's PSA UPF changes with the same
address, and may hold a lowest precedence rule for unknown destinations going
to N6, or dropping them. -/
structure GroupRules where
  macs : MacTable
  unknownToN6 : Option Bool := none
  deriving DecidableEq, Repr

@[req "REQ-23501-5.8.2.13.1-001"]
def GroupRules.relocate (g : GroupRules) (mac : Mac) (newPort : Port) : GroupRules :=
  { g with macs := (mac, newPort) :: g.macs.filter (·.1 != mac) }

@[req "REQ-23501-5.8.2.13.1-002" "REQ-23501-5.8.2.13.1-003" "REQ-23501-5.8.2.13.1-004"]
def GroupRules.resolve (g : GroupRules) (dst : Mac) : VnRoute :=
  match g.macs.lookup dst with
  | some _ => .localSwitch
  | none =>
    match g.unknownToN6 with
    | some true => .n6
    | _ => .drop

theorem relocate_resolves (g : GroupRules) (m p) : (g.relocate m p).macs.lookup m = some p := by
  simp [GroupRules.relocate]

/-! ## Clause 5.8.2.13.3: multicast and broadcast in a 5G VN group -/

/-- Multicast of a group: replication for Ethernet, IP multicast handling for IP
sessions; every member may receive the group's multicast traffic. -/
@[req "REQ-23501-5.8.2.13.3.1-001" "REQ-23501-5.8.2.13.3.1-002" "REQ-23501-5.8.2.13.3.1-003"]
def multicastReceivers (members : List Nat) (_group : Nat) : List Nat := members

/-- PIM signalling goes over N6, or towards the source session for Source
Specific Multicast seen by IGMP or MLD; never towards a session otherwise. -/
@[req "REQ-23501-5.8.2.13.3.1-004" "REQ-23501-5.8.2.13.3.1-005"
  "REQ-23501-5.8.2.13.3.1-006"]
def pimDirection (sourceSpecific : Bool) (sourceSession : Option Nat) : Port :=
  match sourceSpecific, sourceSession with
  | true, some s => .session s
  | _, _ => .n6

/-- Where the packet entered the UPF. -/
inductive Ingress where
  | n19
  | n6
  | ue (session : Nat)
  deriving DecidableEq, Repr

/-- The copies a broadcast packet of a group produces. -/
structure Replication where
  localMembers : List Nat
  toOtherUpfs : Bool
  toDn : Bool
  deriving DecidableEq, Repr

/-- A broadcast from N19 or N6 goes to all local members; from a UE to the other
local members, to the other UPFs and to the devices on the DN. Each copy is
processed by the matching rule, subject to the replication skip information. -/
@[req "REQ-23501-5.8.2.13.3.2-001" "REQ-23501-5.8.2.13.3.2-002"
  "REQ-23501-5.8.2.13.3.2-003" "REQ-23501-5.8.2.13.3.2-004"]
def replicate (localMembers : List Nat) : Ingress → Replication
  | .n19 => ⟨localMembers, false, false⟩
  | .n6 => ⟨localMembers, false, false⟩
  | .ue s => ⟨localMembers.filter (· != s), true, true⟩

@[req "REQ-23501-5.8.2.13.3.2-005" "REQ-23501-5.8.2.13.3.2-006"]
theorem replicate_from_ue (l : List Nat) (s : Nat) :
    s ∉ (replicate l (.ue s)).localMembers ∧ (replicate l (.ue s)).toDn = true := by
  simp [replicate, List.mem_filter]

/-! ## Clause 5.8.2.9: end marker -/

/-- An N3 or N9 path with its tunnel info. -/
structure Path where
  tunnel : Nat
  sent : List (Option Nat) := []
  deriving DecidableEq, Repr

/-- Send a data PDU. -/
def Path.send (p : Path) (pdu : Nat) : Path := { p with sent := p.sent ++ [some pdu] }

/-- Switch the path: after the last PDU on the old path an end marker is sent on
it, then the tunnel information is replaced. -/
@[req "REQ-23501-5.8.2.9.1-001" "REQ-23501-5.8.2.9.1-002" "REQ-23501-5.8.2.9.2-001"
  "REQ-23501-5.8.2.9.2-002"]
def switchPath (old : Path) (newTunnel : Nat) : Path × Path :=
  ({ old with sent := old.sent ++ [none] }, { tunnel := newTunnel })

theorem endMarker_last (o n) : (switchPath o n).1.sent.getLast? = some none := by
  simp [switchPath]

/-- With a change of the N3 terminating UPF the PSA switches the N9 path the
same way, and the source UPF relays the end markers to the source NG-RAN. -/
@[req "REQ-23501-5.8.2.9.1-003" "REQ-23501-5.8.2.9.1-004" "REQ-23501-5.8.2.9.1-005"]
def relayEndMarker (n9 n3 : Path) : Path :=
  if n9.sent.getLast? = some none then { n3 with sent := n3.sent ++ [none] } else n3

@[req "REQ-23501-5.8.2.9.2-003" "REQ-23501-5.8.2.9.2-004"]
def switchAnchorPath (oldN9 : Path) (newCnTunnel : Nat) : Path × Path :=
  switchPath oldN9 newCnTunnel

end FiveGLean.TS23501.UserPlane
