/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38340.Pdu

/-!
# TS 38.340 clause 5.2.1: routing, BH RLC channel mapping and header rewriting

Executable functions over an explicit configuration (what F1AP and RRC give to
the BAP entity, clause 4.5).

## Modelling choices

* A BH link is a `LinkId` (a number; in the TS the link is identified by the BAP address of
  the neighbour, "next hop BAP address", or by the prior hop).
* Several clauses say "select an entry" or "select any egress BH RLC channel" and leave the
  choice to the implementation (NOTE 1 of clause 5.2.1.2.1, NOTE 1 of 5.2.1.4.2, "any").
  Those choices are made by an abstract `Choice`, which can only return an element of the
  list it is given. Every theorem holds for every `Choice`.
* The configuration is a plain structure; F1AP and RRC will fill it later. The names of the
  fields follow the names of the TS: Uplink Traffic to Routing ID Mapping Configuration
  (`ulRid`), Downlink Traffic to Routing ID Mapping Configuration (`dlRid`), BH Routing
  Configuration (`routes`), BH RLC Channel Mapping Configuration (`chanMap`), Uplink and
  Downlink Traffic to BH RLC Channel Mapping Configuration (`ulCh`, `dlCh`), Header
  Rewriting Configuration (`rewrites`), `defaultUL-BAP-RoutingID`, `defaultUL-BH-RLC-Channel`.
* Traffic type specifiers and IP header contents are abstract numbers. A downlink entry
  may hold an IPv6 address prefix (`DlMatch.pfxLen`), matched on its leftmost bits.
-/

namespace FiveGLean.TS38340

open FiveGLean.Core

/-- A BH link. -/
abbrev LinkId := Nat

/-- An implementation choice among the elements of a list. It returns an element of the list
(`mem`), and some element when the list is not empty (`some_of_ne`). -/
structure Choice where
  /-- Pick an element. -/
  pick : {α : Type} → List α → Option α
  /-- The element is in the list. -/
  mem : ∀ {α : Type} (l : List α) (x : α), pick l = some x → x ∈ l
  /-- A non-empty list gives an element. -/
  some_of_ne : ∀ {α : Type} (l : List α), l ≠ [] → ∃ x, pick l = some x

/-- The first element, for tests and as one admissible implementation. -/
def Choice.first : Choice where
  pick l := l.head?
  mem l x h := by cases l <;> simp_all
  some_of_ne l h := by cases l <;> simp_all

theorem Choice.pick_none {c : Choice} {α : Type} {l : List α} (h : c.pick l = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons x xs =>
    obtain ⟨y, hy⟩ := c.some_of_ne (x :: xs) (by simp)
    rw [h] at hy; cases hy

/-! ## Configuration -/

/-- Uplink traffic type specifier: F1-U packets by destination IP address and TEID, other
packets by traffic type (clause 5.2.1.2.1). -/
inductive UlTraffic where
  | f1u (dstIp teid : Nat)
  | nonF1 (kind : Nat)
  deriving DecidableEq, Repr

/-- The IP header fields a BAP SDU is matched on in the downlink (clause 5.2.1.2.2). -/
structure IpInfo where
  /-- The SDU encapsulates an IPv6 packet (else IPv4). -/
  v6 : Bool
  /-- Destination IP address. -/
  dstIp : Nat
  /-- IPv6 flow label (ignored for IPv4). -/
  flowLabel : Nat
  /-- DSCP. -/
  dscp : Nat
  deriving DecidableEq, Repr

/-- What the BAP entity knows about a BAP SDU from the upper layers. -/
inductive SduKind where
  /-- Upstream SDU at an IAB-node. -/
  | ul (t : UlTraffic)
  /-- Downstream SDU at an IAB-donor-DU. -/
  | dl (ip : IpInfo)
  deriving DecidableEq, Repr

/-- The match part of a downlink mapping entry: a destination IP address, an IPv6 flow
label and a DSCP if configured. -/
structure DlMatch where
  /-- The configured destination IP address, or the IPv6 address prefix (its leftmost bits)
  when `pfxLen` is given. -/
  dstIp : Nat
  flowLabel : Option Nat
  dscp : Option Nat
  /-- The entry holds an IPv6 address prefix of this many leftmost bits (of 128) instead of a
  full address; ignored for IPv4 packets. -/
  pfxLen : Option Nat := none
  deriving DecidableEq, Repr

/-- The destination IP address of a packet matches the one of the entry: for an IPv6 packet
and a prefix entry, the leftmost `pfxLen` bits agree (clauses 5.2.1.2.2 and 5.2.1.4.3:
"including an IPv4 address or IPv6 address or an IPv6 address prefix"); else equality. -/
def DlMatch.dstMatches (m : DlMatch) (ip : IpInfo) : Bool :=
  match m.pfxLen with
  | some n => if ip.v6 then m.dstIp / 2 ^ (128 - n) == ip.dstIp / 2 ^ (128 - n)
              else m.dstIp == ip.dstIp
  | none => m.dstIp == ip.dstIp

/-- Clauses 5.2.1.2.2 and 5.2.1.4.3: an IPv6 SDU matches on destination, flow label if
configured and DSCP if configured; an IPv4 SDU on destination and DSCP if configured. -/
@[req "REQ-38340-5.2.1.2.2-002" "REQ-38340-5.2.1.2.2-003" "REQ-38340-5.2.1.2.2-004"
  "REQ-38340-5.2.1.2.2-005" "REQ-38340-5.2.1.2.2-006"
  "REQ-38340-5.2.1.4.3-002" "REQ-38340-5.2.1.4.3-003" "REQ-38340-5.2.1.4.3-006"]
def DlMatch.matches (m : DlMatch) (ip : IpInfo) : Bool :=
  m.dstMatches ip && (if ip.v6 then m.flowLabel.all (· == ip.flowLabel) else true) &&
    m.dscp.all (· == ip.dscp)

/-- Uplink Traffic to Routing ID Mapping Configuration entry. -/
structure UlRidEntry where
  traffic : UlTraffic
  rid : RoutingId
  /-- Non-F1-terminating IAB-donor Topology Indicator IE present. -/
  nonF1 : Bool

/-- Downlink Traffic to Routing ID Mapping Configuration entry. -/
structure DlRidEntry where
  m : DlMatch
  rid : RoutingId

/-- BH Routing Configuration entry. -/
structure RouteEntry where
  rid : RoutingId
  /-- The next hop BAP address, i.e. the egress link. -/
  nextHop : LinkId
  /-- Non-F1-terminating IAB-donor Topology Indicator IE present. -/
  nonF1 : Bool
  deriving DecidableEq, Repr

/-- BH RLC Channel Mapping Configuration entry. -/
structure ChanMapEntry where
  ingressLink : LinkId
  ingressCh : ChanId
  egressLink : LinkId
  egressCh : ChanId
  deriving DecidableEq, Repr

/-- Uplink Traffic to BH RLC Channel Mapping Configuration entry. -/
structure UlChEntry where
  traffic : UlTraffic
  egressLink : LinkId
  egressCh : ChanId

/-- Downlink Traffic to BH RLC Channel Mapping Configuration entry. -/
structure DlChEntry where
  m : DlMatch
  egressLink : LinkId
  egressCh : ChanId

/-- Header Rewriting Configuration entry. -/
structure RewriteEntry where
  ingress : RoutingId
  egress : RoutingId
  /-- The Egress Routing ID belongs to the non-F1-terminating donor topology. -/
  nonF1 : Bool
  deriving DecidableEq, Repr

/-- The configuration of one BAP entity (clause 4.5). -/
structure Config where
  /-- The entity is at an IAB-MT (else at an IAB-DU or IAB-donor-DU). -/
  isMt : Bool
  /-- The node is a boundary IAB-node. -/
  boundary : Bool
  /-- The BAP address(es) configured for this node by the donor providing the ingress BH
  RLC channel configuration: is `a` an own address for ingress link `l`? -/
  own : LinkId → BapAddr → Bool
  routes : List RouteEntry
  /-- The BH Routing Configuration has been (re)configured by F1AP after the last
  (re)configuration of `defaultUL-BH-RLC-Channel` by RRC. -/
  routesReconfigured : Bool
  /-- `defaultUL-BH-RLC-Channel`: egress link and BH RLC channel. -/
  defaultUlCh : Option (LinkId × ChanId)
  /-- `defaultUL-BAP-RoutingID`. -/
  defaultUlRid : Option RoutingId
  ulRid : List UlRidEntry
  /-- The Uplink Traffic to Routing ID Mapping Configuration has been (re)configured by F1AP
  after the last (re)configuration of `defaultUL-BAP-RoutingID`. -/
  ulRidReconfigured : Bool
  ulCh : List UlChEntry
  ulChReconfigured : Bool
  dlRid : List DlRidEntry
  dlCh : List DlChEntry
  chanMap : List ChanMapEntry
  /-- The configured egress BH RLC channels of each egress link. -/
  channels : List (LinkId × ChanId)
  rewrites : List RewriteEntry
  /-- The link belongs to the non-F1-terminating donor topology. -/
  linkNonF1 : LinkId → Bool
  /-- Re-routing Enable Indicator IE. -/
  reroutingEnable : Bool
  /-- Flow control feedback per BH RLC channel configured by RRC. -/
  fcPerChannel : Bool
  /-- Flow control feedback per BAP routing ID configured by RRC. -/
  fcPerRoutingId : Bool
  /-- The egress BH RLC channel for BAP control PDUs, if configured. -/
  ctrlCh : LinkId → Option ChanId
  /-- The egress links associated with the IAB-DU. -/
  duLinks : List LinkId
  /-- Buffer Size Threshold IE. -/
  bufThreshold : Nat
  /-- The IAB-DU or IAB-donor-DU acts on flow control feedback (a "may", clause 5.3.1.2). -/
  actOnFeedback : Bool
  /-- The IAB-DU constructs a BH RLF indication on BH RLF recovery failure at the IAB-MT
  (a "may", clause 5.4.1). -/
  sendRlfIndication : Bool
  /-- The IAB-DU constructs a BH RLF detection indication when BH RLFs occur on all F1 links
  (a "may", clause 5.4.1). The recovery indication ("shall") follows only on links where a
  detection indication was sent. -/
  sendRlfDetection : Bool

/-- Link status of the entity. -/
structure Links where
  /-- Links in BH RLF (NOTE 1 of clause 5.2.1.3). -/
  rlf : List LinkId := []
  /-- Links reported unavailable by a BH RLF detection indication (clause 5.4.2). -/
  peerDown : List LinkId := []
  /-- Congested (link, routing ID) pairs from flow control feedback (NOTE 3). -/
  congested : List (LinkId × RoutingId) := []
  /-- Links on which a BH RLF detection indication was sent (clause 5.4.1). -/
  detSent : List LinkId := []

/-- The egress link is available: not in BH RLF and not reported down by the peer. -/
def Links.up (lk : Links) (l : LinkId) : Bool := !lk.rlf.contains l && !lk.peerDown.contains l

/-- The egress link is available for entries with routing ID `r`: up and not congested. -/
def Links.avail (lk : Links) (l : LinkId) (r : RoutingId) : Bool :=
  lk.up l && !lk.congested.contains (l, r)

/-! ## Routing ID selection (clause 5.2.1.2) -/

/-- Clause 5.2.1.2.1, upstream at an IAB-node: when the F1AP mapping has not been configured
since the last `defaultUL-BAP-RoutingID`, the default routing ID; else an entry whose
traffic type specifier corresponds to the SDU. The flag tells whether the BAP Data PDU is
considered as data to be routed to the non-F1-terminating donor topology. -/
-- see AMB-9413
@[req "REQ-38340-5.2.1.2.1-001" "REQ-38340-5.2.1.2.1-002" "REQ-38340-5.2.1.2.1-003"
  "REQ-38340-5.2.1.2.1-004" "REQ-38340-5.2.1.2.1-005" "REQ-38340-5.2.1.2.1-006"]
def ridUl (ch : Choice) (cfg : Config) (k : UlTraffic) : Option (RoutingId × Bool) :=
  if cfg.ulRidReconfigured = false then cfg.defaultUlRid.map fun r => (r, false)
  else (ch.pick (cfg.ulRid.filter (·.traffic == k))).map fun e => (e.rid, e.nonF1)

/-- Clause 5.2.1.2.2, downstream at the IAB-donor-DU: an entry that fulfils the conditions. -/
@[req "REQ-38340-5.2.1.2.2-001" "REQ-38340-5.2.1.2.2-007"]
def ridDl (ch : Choice) (cfg : Config) (ip : IpInfo) : Option (RoutingId × Bool) :=
  (ch.pick (cfg.dlRid.filter (·.m.matches ip))).map fun e => (e.rid, false)

/-- The routing ID of a BAP SDU. -/
def sduRid (ch : Choice) (cfg : Config) : SduKind → Option (RoutingId × Bool)
  | .ul k => ridUl ch cfg k
  | .dl ip => ridDl ch cfg ip

/-- Clause 5.2.1.2: the selected routing ID is the default one, or comes from an entry of the
configured mapping. -/
theorem ridUl_mem (ch : Choice) (cfg : Config) (k : UlTraffic) (r : RoutingId) (b : Bool)
    (h : ridUl ch cfg k = some (r, b)) :
    (cfg.ulRidReconfigured = false ∧ cfg.defaultUlRid = some r) ∨
    (cfg.ulRidReconfigured = true ∧ ∃ e ∈ cfg.ulRid, e.traffic = k ∧ e.rid = r ∧ e.nonF1 = b) := by
  unfold ridUl at h
  cases hb : cfg.ulRidReconfigured with
  | false =>
    simp only [hb, ite_true, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨x, hx, he, _⟩ := h
    exact Or.inl ⟨rfl, by rw [hx, he]⟩
  | true =>
    simp only [hb, Bool.true_eq_false, ite_false, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e, he, hp1, hp2⟩ := h
    have hm := List.mem_filter.mp (ch.mem _ _ he)
    exact Or.inr ⟨rfl, e, hm.1, by simpa using hm.2, hp1, hp2⟩

/-- Clause 5.2.1.2.2: the selected routing ID comes from a matching entry. -/
theorem ridDl_mem (ch : Choice) (cfg : Config) (ip : IpInfo) (r : RoutingId) (b : Bool)
    (h : ridDl ch cfg ip = some (r, b)) : ∃ e ∈ cfg.dlRid, e.m.matches ip = true ∧ e.rid = r := by
  unfold ridDl at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e, he, hp, _⟩ := h
  have hm := List.mem_filter.mp (ch.mem _ _ he)
  exact ⟨e, hm.1, hm.2, hp⟩

/-! ## Routing (clause 5.2.1.3) -/

/-- The result of routing: the egress link, and the routing ID the BAP header is rewritten
to when re-routing. -/
structure RouteDecision where
  link : LinkId
  newRid : Option RoutingId
  deriving DecidableEq, Repr

/-- Re-routing, last bullet of clause 5.2.1.3: the entry's next hop belongs to the
non-F1-terminating topology at a boundary node exactly when the entry carries the
topology indicator. -/
-- see AMB-9416
def topoOk (cfg : Config) (e : RouteEntry) : Bool :=
  if cfg.boundary && cfg.linkNonF1 e.nextHop then e.nonF1 else !e.nonF1

/-- The default-UL case of the first bullet of clause 5.2.1.3. -/
-- see AMB-9413
def useDefaultLink (cfg : Config) (fromUpper : Bool) : Bool :=
  fromUpper && !cfg.routesReconfigured && cfg.defaultUlCh.isSome

/-- Bullet 2 of clause 5.2.1.3: an entry for the DESTINATION and PATH whose egress link is
available (NOTE 2: at most one entry per routing ID and topology indicator). -/
def routeExact (tbl : List RouteEntry) (lk : Links) (hdr : DataHeader) : Option RouteDecision :=
  (tbl.find? (fun e => e.rid == hdr.rid && lk.avail e.nextHop e.rid)).map fun e => ⟨e.nextHop, none⟩

/-- Bullet 3: an entry for the DESTINATION whose egress link is available. -/
def routeDest (ch : Choice) (tbl : List RouteEntry) (lk : Links) (hdr : DataHeader) :
    Option RouteDecision :=
  (ch.pick (tbl.filter (fun e => e.rid.addr == hdr.dest && lk.avail e.nextHop e.rid))).map
    fun e => ⟨e.nextHop, none⟩

/-- Bullet 4: re-routing over an available link with a suitable entry. -/
-- see AMB-9416
def routeReroute (ch : Choice) (cfg : Config) (lk : Links) : Option RouteDecision :=
  (ch.pick (cfg.routes.filter (fun e => lk.up e.nextHop && topoOk cfg e))).map
    fun e => ⟨e.nextHop, some e.rid⟩

/-- Clause 5.2.1.3: determine the egress link of a BAP Data PDU to be transmitted.
`fromUpper`: it corresponds to a BAP SDU from the upper layer. `toNonF1`: it is considered
as data to be routed to the non-F1-terminating donor topology.
1. SDU from upper layer and routing not reconfigured since `defaultUL-BH-RLC-Channel`:
   the link of the default channel;
2. an entry for the DESTINATION and PATH whose egress link is available;
3. else an entry (chosen) for the DESTINATION whose egress link is available;
4. else, at an IAB-MT with re-routing enabled, an available link with a suitable entry:
   the link of that entry, and the header is rewritten to the routing ID of the entry.
`none` means that no egress link is selected. Clause 5.5 discards the PDU only when its BAP
address is in no applied entry (`addrKnown`); when an entry exists but no link is available,
the TS specifies no action (see `Output.noEgressLink`). -/
-- see AMB-9416
@[req "REQ-38340-5.2.1.3-001" "REQ-38340-5.2.1.3-002" "REQ-38340-5.2.1.3-003"]
def route (ch : Choice) (cfg : Config) (lk : Links) (fromUpper toNonF1 : Bool)
    (hdr : DataHeader) : Option RouteDecision :=
  if useDefaultLink cfg fromUpper then
    cfg.defaultUlCh.map fun p => ⟨p.1, none⟩
  else
    let tbl := cfg.routes.filter (·.nonF1 == toNonF1)
    match routeExact tbl lk hdr with
    | some d => some d
    | none =>
      match routeDest ch tbl lk hdr with
      | some d => some d
      | none => if cfg.isMt && cfg.reroutingEnable then routeReroute ch cfg lk else none

/-- The BAP address is in an applied entry of the BH Routing Configuration (clause 5.5). -/
def addrKnown (cfg : Config) (a : BapAddr) : Bool := cfg.routes.any (·.rid.addr == a)

/-- The four cases of `route`. -/
theorem route_cases (ch : Choice) (cfg : Config) (lk : Links) (fromUpper toNonF1 : Bool)
    (hdr : DataHeader) (d : RouteDecision) (h : route ch cfg lk fromUpper toNonF1 hdr = some d) :
    (useDefaultLink cfg fromUpper = true ∧ ∃ p, cfg.defaultUlCh = some p ∧ p.1 = d.link ∧ d.newRid = none) ∨
    (useDefaultLink cfg fromUpper = false ∧
      routeExact (cfg.routes.filter (·.nonF1 == toNonF1)) lk hdr = some d) ∨
    (useDefaultLink cfg fromUpper = false ∧
      routeDest ch (cfg.routes.filter (·.nonF1 == toNonF1)) lk hdr = some d) ∨
    (useDefaultLink cfg fromUpper = false ∧ cfg.isMt = true ∧ cfg.reroutingEnable = true ∧
      routeReroute ch cfg lk = some d) := by
  unfold route at h
  cases hu : useDefaultLink cfg fromUpper with
  | true =>
    simp only [hu, ite_true, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, he⟩ := h
    exact Or.inl ⟨rfl, p, hp, by rw [← he], by rw [← he]⟩
  | false =>
    simp only [hu, Bool.false_eq_true, ite_false] at h
    right
    cases hx : routeExact (cfg.routes.filter (·.nonF1 == toNonF1)) lk hdr with
    | some d' => rw [hx] at h; simp only [Option.some.injEq] at h; subst h; exact Or.inl ⟨rfl, rfl⟩
    | none =>
      rw [hx] at h
      cases hy : routeDest ch (cfg.routes.filter (·.nonF1 == toNonF1)) lk hdr with
      | some d' => rw [hy] at h; simp only [Option.some.injEq] at h; subst h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | none =>
        rw [hy] at h
        cases hc : (cfg.isMt && cfg.reroutingEnable) with
        | false => simp [hc] at h
        | true =>
          simp only [hc, ite_true] at h
          simp only [Bool.and_eq_true] at hc
          exact Or.inr (Or.inr ⟨rfl, hc.1, hc.2, h⟩)

theorem routeExact_mem {tbl : List RouteEntry} {lk : Links} {hdr : DataHeader} {d : RouteDecision}
    (h : routeExact tbl lk hdr = some d) :
    ∃ e ∈ tbl, e.rid = hdr.rid ∧ e.nextHop = d.link ∧ lk.up d.link = true ∧ d.newRid = none := by
  unfold routeExact at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨e, he, hd⟩ := h
  have hp := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq, Links.avail] at hp
  subst hd
  exact ⟨e, List.mem_of_find?_eq_some he, hp.1, rfl, by simpa using hp.2.1, rfl⟩

theorem routeDest_mem {ch : Choice} {tbl : List RouteEntry} {lk : Links} {hdr : DataHeader}
    {d : RouteDecision} (h : routeDest ch tbl lk hdr = some d) :
    ∃ e ∈ tbl, e.rid.addr = hdr.dest ∧ e.nextHop = d.link ∧ lk.up d.link = true ∧ d.newRid = none := by
  unfold routeDest at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨e, he, hd⟩ := h
  have hm := List.mem_filter.mp (ch.mem _ _ he)
  have hp := hm.2
  simp only [Bool.and_eq_true, beq_iff_eq, Links.avail] at hp
  subst hd
  exact ⟨e, hm.1, hp.1, rfl, by simpa using hp.2.1, rfl⟩

theorem routeReroute_mem {ch : Choice} {cfg : Config} {lk : Links} {d : RouteDecision}
    {r : RoutingId} (h : routeReroute ch cfg lk = some d) (hr : d.newRid = some r) :
    lk.up d.link = true ∧ ∃ e ∈ cfg.routes, e.rid = r ∧ e.nextHop = d.link := by
  unfold routeReroute at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨e, he, hd⟩ := h
  have hm := List.mem_filter.mp (ch.mem _ _ he)
  have hp := hm.2
  simp only [Bool.and_eq_true] at hp
  subst hd
  simp only [Option.some.injEq] at hr
  exact ⟨hp.1, e, hm.1, hr, rfl⟩

/-- Routing picks an entry of the configured table: without re-routing, the egress link is
the next hop of a configured entry for the DESTINATION of the PDU (unless the default
channel is used) and the link is available. -/
theorem route_entry (ch : Choice) (cfg : Config) (lk : Links) (fromUpper toNonF1 : Bool)
    (hdr : DataHeader) (d : RouteDecision) (h : route ch cfg lk fromUpper toNonF1 hdr = some d)
    (hn : d.newRid = none) :
    (useDefaultLink cfg fromUpper = true ∧ ∃ p, cfg.defaultUlCh = some p ∧ p.1 = d.link) ∨
    (∃ e ∈ cfg.routes, e.rid.addr = hdr.dest ∧ e.nextHop = d.link ∧ lk.up d.link = true) := by
  rcases route_cases ch cfg lk fromUpper toNonF1 hdr d h with
    ⟨hu, p, hp, hl, _⟩ | ⟨_, hx⟩ | ⟨_, hx⟩ | ⟨_, _, _, hx⟩
  · exact Or.inl ⟨hu, p, hp, hl⟩
  · obtain ⟨e, he, h1, h2, h3, _⟩ := routeExact_mem hx
    exact Or.inr ⟨e, (List.mem_filter.mp he).1, by rw [h1]; rfl, h2, h3⟩
  · obtain ⟨e, he, h1, h2, h3, _⟩ := routeDest_mem hx
    exact Or.inr ⟨e, (List.mem_filter.mp he).1, h1, h2, h3⟩
  · unfold routeReroute at hx
    simp only [Option.map_eq_some_iff] at hx
    obtain ⟨e, _, hd⟩ := hx
    subst hd; simp at hn

/-- Re-routing (clause 5.2.1.3, last bullet) only happens at an IAB-MT with the Re-routing
Enable Indicator, picks an available link, and the new routing ID is the one of a
configured entry whose next hop is that link. -/
theorem route_reroute (ch : Choice) (cfg : Config) (lk : Links) (fromUpper toNonF1 : Bool)
    (hdr : DataHeader) (d : RouteDecision) (h : route ch cfg lk fromUpper toNonF1 hdr = some d)
    (r : RoutingId) (hr : d.newRid = some r) :
    cfg.isMt = true ∧ cfg.reroutingEnable = true ∧ lk.up d.link = true ∧
    ∃ e ∈ cfg.routes, e.rid = r ∧ e.nextHop = d.link := by
  rcases route_cases ch cfg lk fromUpper toNonF1 hdr d h with
    ⟨_, p, _, _, hn⟩ | ⟨_, hx⟩ | ⟨_, hx⟩ | ⟨_, h1, h2, hx⟩
  · rw [hn] at hr; cases hr
  · obtain ⟨_, _, _, _, _, hn⟩ := routeExact_mem hx; rw [hn] at hr; cases hr
  · obtain ⟨_, _, _, _, _, hn⟩ := routeDest_mem hx; rw [hn] at hr; cases hr
  · exact ⟨h1, h2, routeReroute_mem hx hr⟩

/-- Clause 5.5: when no entry of the applied BH Routing Configuration contains the
DESTINATION of the PDU (and the default channel does not apply, and there is no re-routing),
there is no route, and the PDU is discarded. -/
@[req "REQ-38340-5.5-002"]
theorem route_none_of_no_entry (ch : Choice) (cfg : Config) (lk : Links) (fromUpper toNonF1 : Bool)
    (hdr : DataHeader) (hu : useDefaultLink cfg fromUpper = false)
    (hno : ∀ e ∈ cfg.routes, e.rid.addr ≠ hdr.dest) (hre : (cfg.isMt && cfg.reroutingEnable) = false) :
    route ch cfg lk fromUpper toNonF1 hdr = none := by
  cases hr : route ch cfg lk fromUpper toNonF1 hdr with
  | none => rfl
  | some d =>
    exfalso
    rcases route_cases ch cfg lk fromUpper toNonF1 hdr d hr with
      ⟨h, _⟩ | ⟨_, hx⟩ | ⟨_, hx⟩ | ⟨_, h1, h2, _⟩
    · rw [hu] at h; cases h
    · obtain ⟨e, he, h1, _⟩ := routeExact_mem hx
      exact hno e (List.mem_filter.mp he).1 (by rw [h1]; rfl)
    · obtain ⟨e, he, h1, _⟩ := routeDest_mem hx
      exact hno e (List.mem_filter.mp he).1 h1
    · rw [h1, h2] at hre; cases hre

/-! ## Header rewriting (clause 5.2.1.5) -/

/-- Clause 5.2.1.5, for a BAP Data PDU received from the collocated BAP entity: at the
IAB-MT of a boundary IAB-node, an entry with the topology indicator whose Ingress Routing ID
is the PDU's (DESTINATION, PATH) rewrites the header and the PDU is considered as routed to
the non-F1-terminating topology; at the IAB-DU of a boundary IAB-node, when the ingress link
belongs to the non-F1-terminating topology, an entry without the indicator does. Returns the
header and the "routed to non-F1-terminating topology" flag. -/
@[req "REQ-38340-5.2.1.5-001" "REQ-38340-5.2.1.5-002" "REQ-38340-5.2.1.5-003"
  "REQ-38340-5.2.1.5-004" "REQ-38340-4.2.2-004"]
def rewriteHeader (cfg : Config) (ingressLink : LinkId) (hdr : DataHeader) : DataHeader × Bool :=
  if cfg.boundary then
    if cfg.isMt then
      match cfg.rewrites.find? (fun e => e.nonF1 && e.ingress == hdr.rid) with
      | some e => (DataHeader.ofRid e.egress, true)
      | none => (hdr, false)
    else if cfg.linkNonF1 ingressLink then
      match cfg.rewrites.find? (fun e => !e.nonF1 && e.ingress == hdr.rid) with
      | some e => (DataHeader.ofRid e.egress, false)
      | none => (hdr, false)
    else (hdr, false)
  else (hdr, false)

/-- The DESTINATION is the leftmost 10 bits and the PATH the rightmost 10 bits of the egress
routing ID. -/
theorem ofRid_toNat (r : RoutingId) :
    (DataHeader.ofRid r).dest.val = r.toNat / 1024 ∧ (DataHeader.ofRid r).path.val = r.toNat % 1024 := by
  obtain ⟨⟨a, ha⟩, ⟨p, hp⟩⟩ := r
  simp only [DataHeader.ofRid, RoutingId.toNat]
  omega

/-- A header is only rewritten into the egress routing ID of a configured entry. -/
theorem rewriteHeader_mem (cfg : Config) (l : LinkId) (hdr : DataHeader)
    (h : (rewriteHeader cfg l hdr).1 ≠ hdr) :
    ∃ e ∈ cfg.rewrites, DataHeader.ofRid e.egress = (rewriteHeader cfg l hdr).1 ∧
      e.ingress = hdr.rid := by
  unfold rewriteHeader at h ⊢
  split at h <;> rename_i hb
  · split at h <;> rename_i hm
    · split at h
      · rename_i e he
        have hp := List.find?_some he
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        simp only [hb, hm, ite_true, he]
        exact ⟨e, List.mem_of_find?_eq_some he, rfl, hp.2⟩
      · exact absurd rfl h
    · split at h <;> rename_i hn
      · split at h
        · rename_i e he
          have hp := List.find?_some he
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          simp only [hb, hm, hn, ite_true, ite_false, he]
          exact ⟨e, List.mem_of_find?_eq_some he, rfl, hp.2⟩
        · exact absurd rfl h
      · exact absurd rfl h
  · exact absurd rfl h

/-- Without boundary node, no header is rewritten. -/
theorem rewriteHeader_nonBoundary (cfg : Config) (l : LinkId) (hdr : DataHeader)
    (h : cfg.boundary = false) : rewriteHeader cfg l hdr = (hdr, false) := by
  simp [rewriteHeader, h]

/-! ## Egress BH RLC channel (clause 5.2.1.4) -/

/-- "Any egress BH RLC channel on the selected egress link". -/
def anyChannel (ch : Choice) (cfg : Config) (link : LinkId) : Option ChanId :=
  ch.pick ((cfg.channels.filter (·.1 == link)).map (·.2))

theorem anyChannel_mem (ch : Choice) (cfg : Config) (link : LinkId) (c : ChanId)
    (h : anyChannel ch cfg link = some c) : (link, c) ∈ cfg.channels := by
  have := ch.mem _ _ h
  simp only [List.mem_map, List.mem_filter, beq_iff_eq] at this
  obtain ⟨⟨l, c'⟩, ⟨hm, hl⟩, he⟩ := this
  simp only at hl he
  rw [hl] at hm; rw [← he]; exact hm

/-- Clause 5.2.1.4.1, for a BAP Data PDU received from the collocated BAP entity: the egress
channel of an entry that matches the ingress channel, the ingress link and the selected
egress link; else any channel of the egress link. -/
def chanFromCollocated (ch : Choice) (cfg : Config) (ingLink : LinkId) (ingCh : ChanId)
    (egLink : LinkId) : Option ChanId :=
  match ch.pick (cfg.chanMap.filter fun e =>
      e.ingressCh == ingCh && e.ingressLink == ingLink && e.egressLink == egLink) with
  | some e => some e.egressCh
  | none => anyChannel ch cfg egLink

/-- The channel is the egress channel of a matching mapping entry or a channel of the egress
link. -/
theorem chanFromCollocated_mem (ch : Choice) (cfg : Config) (i : LinkId) (ic : ChanId)
    (el : LinkId) (c : ChanId) (h : chanFromCollocated ch cfg i ic el = some c) :
    (∃ e ∈ cfg.chanMap, e.ingressLink = i ∧ e.ingressCh = ic ∧ e.egressLink = el ∧ e.egressCh = c) ∨
    (el, c) ∈ cfg.channels := by
  unfold chanFromCollocated at h
  split at h
  · rename_i e he
    cases h
    have hm := List.mem_filter.mp (ch.mem _ _ he)
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    exact Or.inl ⟨e, hm.1, hm.2.1.2, hm.2.1.1, hm.2.2, rfl⟩
  · exact Or.inr (anyChannel_mem ch cfg el c h)

/-- Clause 5.2.1.4.2, upstream SDU at an IAB-node: the default channel when the F1AP mapping
has not been configured since `defaultUL-BH-RLC-Channel`; else the channel of an entry for the
traffic type and the selected egress link; else any channel of the egress link. -/
-- see AMB-9413
@[req "REQ-38340-5.2.1.4.2-001" "REQ-38340-5.2.1.4.2-002" "REQ-38340-5.2.1.4.2-003"
  "REQ-38340-5.2.1.4.2-004" "REQ-38340-5.2.1.4.2-005" "REQ-38340-5.2.1.4.2-006"]
def chanUl (ch : Choice) (cfg : Config) (k : UlTraffic) (egLink : LinkId) : Option ChanId :=
  if cfg.ulChReconfigured = false then cfg.defaultUlCh.map (·.2)
  else
    match ch.pick (cfg.ulCh.filter fun e => e.traffic == k && e.egressLink == egLink) with
    | some e => some e.egressCh
    | none => anyChannel ch cfg egLink

/-- Clauses 5.2.1.4.3: downstream SDU at the IAB-donor-DU. -/
@[req "REQ-38340-5.2.1.4.3-001" "REQ-38340-5.2.1.4.3-004" "REQ-38340-5.2.1.4.3-005"
  "REQ-38340-5.2.1.4.3-007" "REQ-38340-5.2.1.4.3-008"]
def chanDl (ch : Choice) (cfg : Config) (ip : IpInfo) (egLink : LinkId) : Option ChanId :=
  match ch.pick (cfg.dlCh.filter fun e => e.m.matches ip && e.egressLink == egLink) with
  | some e => some e.egressCh
  | none => anyChannel ch cfg egLink

/-- The channel of an SDU. -/
def sduChan (ch : Choice) (cfg : Config) (k : SduKind) (egLink : LinkId) : Option ChanId :=
  match k with
  | .ul t => chanUl ch cfg t egLink
  | .dl ip => chanDl ch cfg ip egLink

end FiveGLean.TS38340
