/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.MultiHopU2UDiscovery

/-!
# TS 24.554 clauses 8c.2.2 to 8c.2.8: routing, DNS, QoS split and MAC addresses

The mobile ad-hoc network (MANET) of multi-hop UE-to-UE relays, the DNS entries it floods,
the QoS split at each hop and the Ethernet addresses carried in link messages. Numbered
`8.2.15.3` by the extractor. The MANET protocols (RFC 6130, RFC 7181) are not modelled.
-/

namespace FiveGLean.TS24554.MultiHop.Routing

inductive DataUnit where
  | ip | ethernet | unstructured
  deriving Repr, DecidableEq

/-- Each data unit type has its own relay service code. -/
@[req "REQ-24554-8.2.15.3-943"]
def codesDistinct (code : DataUnit → Nat) : Prop := Function.Injective code

@[req "REQ-24554-8.2.15.3-944" "REQ-24554-8.2.15.3-945"]
def manetInterfaces (self rsc : Nat) (peers : List (Nat × Nat)) : List Nat :=
  (peers.filter (fun p => p.2 == rsc && p.1 != self)).map (·.1)

theorem manet_excludes_self (self rsc : Nat) (ps : List (Nat × Nat)) :
    self ∉ manetInterfaces self rsc ps := by
  simp [manetInterfaces]

/-! ## DNS and discovery entries (8c.2.2) -/

inductive Propagation where
  | routingSignalling | proseManetMessage
  deriving Repr, DecidableEq

inductive Status where
  | addition | update | removal
  deriving Repr, DecidableEq

structure Entry where
  userInfo : Nat
  address : Nat
  status : Status
  hopLimit : Nat
  hopCount : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-946" "REQ-24554-8.2.15.3-947" "REQ-24554-8.2.15.3-948"
  "REQ-24554-8.2.15.3-949"]
def resolve (table : List (Nat × Nat)) (user : Nat) : Option Nat :=
  (table.find? (·.1 == user)).map (·.2)

/-- A new entry: the end UE's hop limit if it gave one, else the configured maximum, and a
hop count of one. -/
@[req "REQ-24554-8.2.15.3-950" "REQ-24554-8.2.15.3-951" "REQ-24554-8.2.15.3-952"
  "REQ-24554-8.2.15.3-953"]
def newEntry (user address : Nat) (status : Status) (offered : Option Nat) (maxHops : Nat) :
    Entry :=
  { userInfo := user, address, status, hopLimit := offered.getD maxHops, hopCount := 1 }

@[req "REQ-24554-8.2.15.3-954" "REQ-24554-8.2.15.3-955" "REQ-24554-8.2.15.3-956"
  "REQ-24554-8.2.15.3-957"]
theorem newEntry_one_hop (u a : Nat) (s : Status) (g : Option Nat) (m : Nat) :
    (newEntry u a s g m).hopCount = 1 ∧ (newEntry u a s g m).status = s := ⟨rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-958" "REQ-24554-8.2.15.3-959"]
theorem newEntry_identity (u a : Nat) (s : Status) (g : Option Nat) (m : Nat) :
    (newEntry u a s g m).userInfo = u ∧ (newEntry u a s g m).address = a := ⟨rfl, rfl⟩

/-- A relay passes an entry on only while the hop limit allows it. -/
@[req "REQ-24554-8.2.15.3-960" "REQ-24554-8.2.15.3-961" "REQ-24554-8.2.15.3-962"]
def relayEntry (e : Entry) : Option Entry :=
  if e.hopCount < e.hopLimit then some { e with hopCount := e.hopCount + 1 } else none

theorem relayEntry_stops_at_limit (e : Entry) (h : e.hopCount = e.hopLimit) :
    relayEntry e = none := by simp [relayEntry, h]

/-- Relaying can only go on for as many hops as the limit: the count stays within it. -/
theorem relayEntry_bounded (e f : Entry) (h : relayEntry e = some f) :
    f.hopCount ≤ f.hopLimit ∧ f.hopCount = e.hopCount + 1 := by
  unfold relayEntry at h
  split at h
  · rename_i hl
    cases h
    exact ⟨Nat.succ_le_of_lt hl, rfl⟩
  · cases h

/-- A changed hop limit removes the old entry and adds the new one. -/
@[req "REQ-24554-8.2.15.3-963" "REQ-24554-8.2.15.3-964" "REQ-24554-8.2.15.3-965"]
def onHopLimitChange (old : Entry) (limit : Nat) : List Entry :=
  [{ old with status := .removal }, { old with status := .addition, hopLimit := limit }]

/-- MPR flooding, or else every neighbour except the one the message came from. -/
@[req "REQ-24554-8.2.15.3-966" "REQ-24554-8.2.15.3-967"]
def floodTo (mpr : Option (List Nat)) (neighbours : List Nat) (from_ : Nat) : List Nat :=
  mpr.getD (neighbours.filter (· != from_))

theorem flood_not_back (n : List Nat) (f : Nat) : f ∉ floodTo none n f := by
  simp [floodTo]

@[req "REQ-24554-8.2.15.3-968"]
def mayLinkAgain (rsc other : Nat) : Bool := rsc == other

@[req "REQ-24554-8.2.15.3-969" "REQ-24554-8.2.15.3-970" "REQ-24554-8.2.15.3-971"]
def dnsInsert (table : List (Nat × Nat)) (user address : Nat) : List (Nat × Nat) :=
  (user, address) :: table.filter (·.1 != user)

theorem dns_resolves_inserted (t : List (Nat × Nat)) (u a : Nat) :
    resolve (dnsInsert t u a) u = some a := by
  simp [resolve, dnsInsert]

/-- A received discovery entry updates the table according to its status. -/
def dnsApply (table : List (Nat × Nat)) (e : Entry) : List (Nat × Nat) :=
  if e.status = .removal then table.filter (·.1 != e.userInfo)
  else dnsInsert table e.userInfo e.address

theorem removed_not_resolved (t : List (Nat × Nat)) (e : Entry) (h : e.status = .removal) :
    resolve (dnsApply t e) e.userInfo = none := by
  have : (t.filter (·.1 != e.userInfo)).find? (·.1 == e.userInfo) = none := by
    simp [List.find?_eq_none]
  simp [resolve, dnsApply, h, this]

@[req "REQ-24554-8.2.15.3-972"]
def sourceAddresses (ipv4 ipv6 : Option Nat) : List Nat := ipv4.toList ++ ipv6.toList

@[req "REQ-24554-8.2.15.3-973" "REQ-24554-8.2.15.3-974"]
def pc3aProtected : Bool × Bool := (true, true)

/-! ## QoS split (8c.2.7) -/

structure QosContext where
  maxPdb : Nat
  gfbr : Option Nat := none
  filters : List Nat := []
  deriving Repr, DecidableEq

structure Split where
  previous : QosContext
  rest : QosContext
  deriving Repr, DecidableEq

/-- The end-to-end budget is shared between the previous hop and the rest of the path; the
bit rate applies to both. -/
@[req "REQ-24554-8.2.15.3-975" "REQ-24554-8.2.15.3-976" "REQ-24554-8.2.15.3-977"
  "REQ-24554-8.2.15.3-978"]
def split (c : QosContext) (share : Nat) : Split :=
  { previous := { c with maxPdb := min share c.maxPdb },
    rest := { c with maxPdb := c.maxPdb - min share c.maxPdb } }

@[req "REQ-24554-8.2.15.3-979" "REQ-24554-8.2.15.3-980"]
theorem split_adds_up (c : QosContext) (s : Nat) :
    (split c s).previous.maxPdb + (split c s).rest.maxPdb = c.maxPdb := by
  simp [split]; omega

inductive LinkProcedure where
  | establish | modify
  deriving Repr, DecidableEq

structure NextHopRequest where
  procedure : LinkProcedure
  qos : QosContext
  rules : List Nat
  deriving Repr, DecidableEq

/-- A new or changed flow towards the next hop uses link establishment or modification,
with the rest-of-path parameters and, when derived, the packet filters. -/
@[req "REQ-24554-8.2.15.3-981" "REQ-24554-8.2.15.3-982" "REQ-24554-8.2.15.3-983"
  "REQ-24554-8.2.15.3-984"]
def nextHopRequest (hasLink : Bool) (changed : Bool) (rest : QosContext) :
    Option NextHopRequest :=
  if changed then
    some ⟨if hasLink then .modify else .establish, rest, rest.filters⟩
  else none

@[req "REQ-24554-8.2.15.3-985" "REQ-24554-8.2.15.3-986"]
def replyToPrevious (s : Split) (ids : List Nat) : QosContext × List Nat := (s.previous, ids)

/-! ## Ethernet MAC addresses (8c.2.8) -/

inductive LinkMessage where
  | securityModeComplete | establishAccept | modificationRequest | modificationAccept
  deriving Repr, DecidableEq

inductive Leg where
  | sourceLink | relayLink | targetLink
  deriving Repr, DecidableEq

structure Change where
  establishing : Bool
  sourceChanged : Bool := false
  targetChanged : Bool := false
  deriving Repr, DecidableEq

/-- Which link message carries the source UE's MAC address. Establishment is the same on
all three legs (items a, c and e of clause 8c.2.8). -/
@[req "REQ-24554-8.2.15.3-987" "REQ-24554-8.2.15.3-989" "REQ-24554-8.2.15.3-992"]
def sourceMacIn (c : Change) : Option LinkMessage :=
  if c.establishing then some .securityModeComplete
  else if c.sourceChanged then some .modificationRequest else none

@[req "REQ-24554-8.2.15.3-988" "REQ-24554-8.2.15.3-993"]
def targetMacIn (c : Change) : Option LinkMessage :=
  if c.establishing then some .establishAccept
  else if c.targetChanged then some .modificationAccept else none

/-- Whether a modification message of this leg also carries the MAC address of the relay
that initiates it: only between two relays. -/
@[req "REQ-24554-8.2.15.3-990" "REQ-24554-8.2.15.3-991"]
def initiatorMacIn (l : Leg) (m : LinkMessage) : Bool :=
  l == .relayLink && (m == .modificationRequest || m == .modificationAccept)

theorem unchanged_mac_silent :
    sourceMacIn ⟨false, false, false⟩ = none ∧ targetMacIn ⟨false, false, false⟩ = none :=
  ⟨rfl, rfl⟩

structure MacTable where
  entries : List (Nat × Nat) := []
  deriving Repr, DecidableEq

/-- A relay keeps link-to-MAC associations and refuses an address another end UE holds. -/
@[req "REQ-24554-8.2.15.3-994"]
def MacTable.add (t : MacTable) (link mac : Nat) : Option MacTable :=
  if t.entries.any (fun e => e.2 == mac && e.1 != link) then none
  else some ⟨(link, mac) :: t.entries.filter (·.1 != link)⟩

theorem mac_unique (t u : MacTable) (l m : Nat) (h : t.add l m = some u) :
    ∀ e ∈ u.entries, e.2 = m → e.1 = l := by
  unfold MacTable.add at h
  split at h
  · cases h
  · rename_i hn
    cases h
    intro e he hm
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · simp at hn
      exact hn e.1 e.2 (List.mem_filter.mp he).1 hm

/-- An end UE sends to a peer at the MAC address that peer provided on the link. -/
@[req "REQ-24554-8.2.15.3-995"]
def destinationMac (t : MacTable) (link : Nat) : Option Nat :=
  (t.entries.find? (·.1 == link)).map (·.2)

end FiveGLean.TS24554.MultiHop.Routing
