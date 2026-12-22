/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clause 5.13: Ethernet PDU sessions
-/

namespace FiveGLean.TS29244.Ethernet

/-- Support of Ethernet PDU sessions is optional for SMF, UPF and their EPC combinations. -/
@[req "REQ-29244-5.13.1-001" "REQ-29244-5.13.1-002" "REQ-29244-5.13.1-003"]
structure Support where
  smf : Bool
  upf : Bool
  deriving DecidableEq, Repr

/-- A VLAN tag: VID and PCP/DEI, each possibly left unspecified in a filter. -/
structure VlanTag where
  vid : Nat
  pcp : Nat
  dei : Nat
  deriving DecidableEq, Repr

/-- The fields of a tag a packet filter specifies. -/
structure TagFilter where
  vid : Option Nat := none
  pcp : Option Nat := none
  dei : Option Nat := none
  deriving DecidableEq, Repr

/-- Only the specified tag fields are compared. -/
@[req "REQ-29244-5.13.1-021" "REQ-29244-5.13.1-022"]
def TagFilter.matches (f : TagFilter) (t : VlanTag) : Bool :=
  f.vid.all (· == t.vid) && f.pcp.all (· == t.pcp) && f.dei.all (· == t.dei)

/-- A filter with only the PCP field ignores VID and DEI. -/
theorem TagFilter.pcp_only (p vid dei : Nat) :
    ({ pcp := some p } : TagFilter).matches ⟨vid, p, dei⟩ = true := by
  simp [TagFilter.matches]

/-- The header fields of an Ethernet frame. -/
structure Frame where
  src : Nat
  dst : Nat
  etherType : Nat
  cTag : Option VlanTag := none
  sTag : Option VlanTag := none
  deriving DecidableEq, Repr

/-- An Ethernet packet filter of a PDR. -/
@[req "REQ-29244-5.13.1-006" "REQ-29244-5.13.1-007" "REQ-29244-5.13.1-008"
  "REQ-29244-5.13.1-009"]
structure Filter where
  src : Option Nat := none
  dst : Option Nat := none
  etherType : Option Nat := none
  cTag : Option TagFilter := none
  sTag : Option TagFilter := none
  deriving DecidableEq, Repr

/-- Whether a frame matches a filter. -/
@[req "REQ-29244-5.13.1-018" "REQ-29244-5.13.1-010"]
def Filter.matches (f : Filter) (p : Frame) : Bool :=
  f.src.all (· == p.src) && f.dst.all (· == p.dst) && f.etherType.all (· == p.etherType) &&
    f.cTag.all (fun t => p.cTag.any t.matches) && f.sTag.all (fun t => p.sTag.any t.matches)

/-- The unconstrained filter matches every frame. -/
theorem Filter.any_matches (p : Frame) : ({} : Filter).matches p = true := rfl

/-- Frames matching no PDR are dropped. -/
@[req "REQ-29244-5.13.7-004"]
def forwarded (pdrs : List Filter) (p : Frame) : Bool := pdrs.any (·.matches p)

theorem forwarded_nil (p : Frame) : forwarded [] p = false := rfl

/-- What the SMF provisions for an Ethernet PDU session. -/
@[req "REQ-29244-5.13.1-004" "REQ-29244-5.13.1-005" "REQ-29244-5.13.1-011"
  "REQ-29244-5.13.1-012"]
structure SessionSetup where
  pdnTypeEthernet : Bool := true
  /-- Downlink matching by the UE MAC addresses and tags, unless the N6
  interface is dedicated to the session. -/
  dlByUeAddresses : Bool
  deriving DecidableEq, Repr

/-- The SMF matches downlink traffic by UE addresses exactly when several
sessions share one N6 interface. -/
def setupFor (sharedN6 : Bool) : SessionSetup := { dlByUeAddresses := sharedN6 }

/-- Optional requests of the SMF to the PSA UPF. -/
@[req "REQ-29244-5.13.1-013" "REQ-29244-5.13.1-014" "REQ-29244-5.13.1-015"
  "REQ-29244-5.13.1-016"]
inductive SmfRequest where
  | redirectArpNd | respondFromCache | reportMacAddresses | updateMacList
  deriving DecidableEq, Repr

/-! ## ARP and Neighbour Solicitation (5.13.2, 5.13.3) -/

/-- EtherType of ARP. -/
def etherTypeArp : Nat := 0x0806

/-- EtherType of IPv6. -/
def etherTypeIpv6 : Nat := 0x86DD

/-- An IPv6 Neighbour Solicitation: next header 58, ICMPv6 type 135. -/
def isNeighbourSolicitation (p : Frame) (nextHeader icmpType : Nat) : Bool :=
  p.etherType == etherTypeIpv6 && nextHeader == 58 && icmpType == 135

/-- Who answers an ARP request or Neighbour Solicitation. -/
inductive Responder where
  | smf | upf
  deriving DecidableEq, Repr

/-- UPF handling: forward to the SMF in GTP-U, or answer from the local cache
when the ARP or INS bit of the Proxying IE is set. -/
@[req "REQ-29244-5.13.1-017" "REQ-29244-5.13.1-019" "REQ-29244-5.13.1-020"
  "REQ-29244-5.13.2-004"]
def responder (proxyBit : Bool) : Responder := if proxyBit then .upf else .smf

/-- Provisioning for redirection to the SMF: an ARP filter and/or a Neighbour
Solicitation application ID, each with a forwarding FAR. -/
@[req "REQ-29244-5.13.2-001" "REQ-29244-5.13.2-002" "REQ-29244-5.13.2-003"
  "REQ-29244-5.13.2-005"]
def redirectedToSmf (arpPdr ndPdr : Bool) (p : Frame) (nextHeader icmpType : Nat) : Bool :=
  (arpPdr && p.etherType == etherTypeArp) || (ndPdr && isNeighbourSolicitation p nextHeader icmpType)

/-- Provisioning for local answering: the same PDRs with the ARP or INS bit. -/
@[req "REQ-29244-5.13.3-001" "REQ-29244-5.13.3-002" "REQ-29244-5.13.3-003"
  "REQ-29244-5.13.3-004"]
def answeredByUpf (arpBit insBit : Bool) (p : Frame) (nextHeader icmpType : Nat) : Bool :=
  (arpBit && p.etherType == etherTypeArp) || (insBit && isNeighbourSolicitation p nextHeader icmpType)

/-! ## Filter direction (5.13.3A, 5.13.4) -/

/-- Filter applied by the UP function: MAC addresses are swapped for uplink (Access). -/
@[req "REQ-29244-5.13.3A-001" "REQ-29244-5.13.3A-002" "REQ-29244-5.13.3A-003"
  "REQ-29244-5.13.4-004"]
def Filter.applied (access : Bool) (f : Filter) : Filter :=
  if access then { f with src := f.dst, dst := f.src } else f

theorem Filter.applied_involutive (f : Filter) : (f.applied true).applied true = f := rfl

/-- Bidirectional Ethernet Filters of a session by Ethernet Filter ID. -/
abbrev Store := List (Nat × Filter)

/-- The first provisioning carries the BIDE flag, the definition and a new identifier. -/
@[req "REQ-29244-5.13.4-001" "REQ-29244-5.13.4-002" "REQ-29244-5.13.4-007"]
def Store.define (s : Store) (bide : Bool) (id : Nat) (f : Filter) : Option Store :=
  if bide && !(s.map (·.1)).contains id then some ((id, f) :: s) else none

/-- A later PDR of the other direction names the filter only. -/
@[req "REQ-29244-5.13.4-003"]
def Store.lookup (s : Store) (id : Nat) : Option Filter := (s.find? (·.1 == id)).map (·.2)

/-- A modification reaches all PDRs using the filter. -/
@[req "REQ-29244-5.13.4-005"]
def Store.modify (s : Store) (id : Nat) (f : Filter) : Store :=
  s.map fun x => if x.1 == id then (id, f) else x

/-- Deleting one PDR keeps the filter for the others. -/
@[req "REQ-29244-5.13.4-006"]
def Store.deletePdr (s : Store) (pdrs : List (Nat × Nat)) (pdr : Nat) : Store × List (Nat × Nat) :=
  (s, pdrs.filter (·.1 != pdr))

/-! ## MAC address reporting and relocation (5.13.5, 5.13.6) -/

/-- The URR that reports UE MAC addresses, linked to the uplink PDR. -/
@[req "REQ-29244-5.13.5-001" "REQ-29244-5.13.5-002" "REQ-29244-5.13.5-003"
  "REQ-29244-5.13.5-004"]
structure MacReporting where
  urr : Nat
  uplinkPdr : Nat
  inactivityTimer : Option Nat := none
  deriving DecidableEq, Repr

/-- MAC addresses known to the UPF for a session. -/
abbrev Macs := List Nat

/-- Events the UPF reports. -/
inductive MacEvent where
  | detected (addresses : Macs)
  | removed (addresses : Macs)
  deriving DecidableEq, Repr

/-- On start the UPF reports the addresses it already knows. -/
@[req "REQ-29244-5.13.5-005" "REQ-29244-5.13.5-006"]
def startReport (known : Macs) : MacEvent := .detected known

/-- A newly seen source address is reported and remembered. -/
@[req "REQ-29244-5.13.5-007"]
def observe (known : Macs) (src : Nat) : Macs × Option MacEvent :=
  if known.contains src then (known, none) else (src :: known, some (.detected [src]))

/-- An address silent for the inactivity timer is removed and reported. -/
@[req "REQ-29244-5.13.5-008"]
def expire (known : Macs) (src : Nat) : Macs × Option MacEvent :=
  if known.contains src then (known.filter (· != src), some (.removed [src])) else (known, none)

/-- A second frame from the same source reports nothing. -/
theorem observe_once (known : Macs) (src : Nat) : (observe (observe known src).1 src).2 = none := by
  unfold observe
  split
  · simp_all
  · simp

/-- Relocation: a UPF supporting it sets ETHAR and takes over the addresses sent
in the Ethernet context information. -/
@[req "REQ-29244-5.13.6-001" "REQ-29244-5.13.6-002" "REQ-29244-5.13.6-003"
  "REQ-29244-5.13.6-004"]
def relocate (ethar : Bool) (known context : Macs) : Macs :=
  if ethar then known ++ context.filter (!known.contains ·) else known

/-! ## VLAN handling (5.13.7) -/

/-- At most 16 allowed VLAN tags are provisioned. -/
@[req "REQ-29244-5.13.7-001"]
def allowedListValid (allowed : List Nat) : Bool := decide (allowed.length ≤ 16)

/-- With an allowed list, only frames whose outer tag is listed pass. -/
@[req "REQ-29244-5.13.7-002"]
def admitted (allowed : Option (List Nat)) (outerVid : Option Nat) : Bool :=
  match allowed with
  | none => true
  | some l => outerVid.any l.contains

/-- VLAN handling: the uplink FAR inserts the tags, the downlink PDR matches
them and removes them. -/
@[req "REQ-29244-5.13.7-003" "REQ-29244-5.13.7-005" "REQ-29244-5.13.7-006"
  "REQ-29244-5.13.7-007"]
structure VlanHandling where
  cTag : Option Nat := none
  sTag : Option Nat := none
  deriving DecidableEq, Repr

/-- Uplink insertion. -/
def VlanHandling.insert (h : VlanHandling) (p : Frame) : Frame :=
  { p with cTag := h.cTag.map (⟨·, 0, 0⟩), sTag := h.sTag.map (⟨·, 0, 0⟩) }

/-- Downlink removal. -/
def VlanHandling.remove (p : Frame) : Frame := { p with cTag := none, sTag := none }

/-- An untagged UE frame comes back untagged after insertion and removal. -/
theorem VlanHandling.roundTrip (h : VlanHandling) (p : Frame) (hc : p.cTag = none)
    (hs : p.sTag = none) : VlanHandling.remove (h.insert p) = p := by
  cases p; simp_all [VlanHandling.remove, VlanHandling.insert]

/-- With both an allowed list and VLAN handling the downlink PDR matches the
S-TAG of the handling and the allowed C-TAG. -/
@[req "REQ-29244-5.13.7-008"]
def combinedDownlinkFilter (sTag allowedCTag : Nat) : Filter :=
  { sTag := some { vid := some sTag }, cTag := some { vid := some allowedCTag } }

end FiveGLean.TS29244.Ethernet
