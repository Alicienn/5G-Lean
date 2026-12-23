/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Common

/-!
# TS 24.302 clause 4.8: QoS differentiation in trusted WLAN with WLCP bearers

In multi-connection mode the TWAG sets up one WLCP bearer per S2a bearer of a PDN connection
and keeps the mapping between them. The UE picks the WLCP bearer of an uplink packet with the
uplink packet filters of the TFTs.
-/

namespace FiveGLean.TS24302.Qos

open FiveGLean.Spec

/-- QoS differentiation needs multi-connection mode and WLCP multiple bearer support on both
sides. -/
@[req "REQ-24302-4.8.1-001" "REQ-24302-4.8.2.1-001" "REQ-24302-4.8.2.2-001"]
def differentiates (mcm ueSupports twanSupports : Bool) : Bool :=
  mcm && ueSupports && twanSupports

/-- Bearer level QoS of a WLCP bearer. -/
structure BearerQos where
  qci : Nat
  arp : Nat
  gbr : Option Nat
  mbr : Option Nat
  deriving DecidableEq, Repr

/-- A WLCP bearer with the S2a bearer it stands for; `filters` are the identifiers of the
uplink packet filters of its TFT. -/
structure WlcpBearer where
  s2a : Nat
  userPlaneId : Nat
  qos : BearerQos
  filters : List Nat
  deriving DecidableEq, Repr

/-- The bearers of one PDN connection: the default one and the dedicated ones. This is the
TWAG's mapping table. -/
structure Connection where
  default : WlcpBearer
  dedicated : List WlcpBearer
  deriving DecidableEq, Repr

def Connection.bearers (c : Connection) : List WlcpBearer := c.default :: c.dedicated

/-- Establishing the PDN connection creates the default WLCP bearer. -/
@[req "REQ-24302-4.8.2.2-002"]
def establish (b : WlcpBearer) : Connection := ⟨b, []⟩

/-- Only dedicated bearers come and go. -/
inductive Change where
  | addDedicated (b : WlcpBearer)
  | removeDedicated (s2a : Nat)
  deriving DecidableEq, Repr

/-- A new WLCP bearer only for an S2a bearer that has none yet. -/
@[req "REQ-24302-4.8.2.2-004"]
def apply (c : Connection) : Change → Connection
  | .addDedicated b =>
    if c.bearers.any (·.s2a == b.s2a) then c else { c with dedicated := c.dedicated ++ [b] }
  | .removeDedicated n => { c with dedicated := c.dedicated.filter (·.s2a != n) }

/-- The default bearer stays for the whole life of the connection. -/
@[req "REQ-24302-4.8.2.2-003"]
theorem default_stays (b : WlcpBearer) (l : List Change) :
    (l.foldl apply (establish b)).default = b := by
  have : ∀ c : Connection, (l.foldl apply c).default = c.default := by
    induction l with
    | nil => intro c; rfl
    | cons x t ih =>
      intro c
      rw [List.foldl_cons, ih]
      cases x <;> simp only [apply]
      split <;> rfl
  exact this _

/-- One WLCP bearer per S2a bearer: the mapping is one to one. -/
def OneToOne (c : Connection) : Prop := (c.bearers.map (·.s2a)).Nodup

@[req "REQ-24302-4.8.2.2-005" "REQ-24302-4.8.2.2-006"]
theorem oneToOne_preserved (c : Connection) (h : OneToOne c) (x : Change) :
    OneToOne (apply c x) := by
  unfold OneToOne Connection.bearers at *
  cases x with
  | addDedicated b =>
    simp only [apply]
    split
    · exact h
    next hn =>
      have hn' : b.s2a ∉ (c.default :: c.dedicated).map (·.s2a) := by
        intro hm
        obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
        exact hn (List.any_eq_true.2 ⟨y, hy, by simpa using he⟩)
      have e : (c.default :: (c.dedicated ++ [b])).map (·.s2a) =
          (c.default :: c.dedicated).map (·.s2a) ++ [b.s2a] := by simp
      rw [e, List.nodup_append]
      refine ⟨h, List.pairwise_singleton _ _, fun a ha d hd had => ?_⟩
      rw [List.mem_singleton.1 hd] at had
      exact hn' (had ▸ ha)
  | removeDedicated n =>
    exact h.sublist ((List.filter_sublist.cons_cons _).map _)

/-! ## Uplink -/

def matchesUplink (fits : Nat → Bool) (b : WlcpBearer) : Bool := b.filters.any fits

/-- A bearer whose uplink filters match, else one without uplink filters, else none. -/
@[req "REQ-24302-4.8.2.3-001" "REQ-24302-4.8.2.3-002" "REQ-24302-4.8.2.3-003"]
def select (c : Connection) (fits : Nat → Bool) : Option WlcpBearer :=
  (c.bearers.find? (matchesUplink fits)).or (c.bearers.find? (·.filters.isEmpty))

theorem select_mem (c : Connection) (fits : Nat → Bool) (b : WlcpBearer)
    (h : select c fits = some b) : b ∈ c.bearers := by
  unfold select at h
  cases h1 : c.bearers.find? (matchesUplink fits) with
  | some d =>
    rw [h1] at h
    cases h
    exact List.mem_of_find?_eq_some h1
  | none =>
    rw [h1, Option.none_or] at h
    exact List.mem_of_find?_eq_some h

/-- A packet is discarded only when nothing matches and every bearer has uplink filters. -/
theorem select_none (c : Connection) (fits : Nat → Bool) :
    select c fits = none ↔
      (∀ b ∈ c.bearers, matchesUplink fits b = false) ∧ ∀ b ∈ c.bearers, b.filters ≠ [] := by
  simp [select, List.find?_eq_none]

/-- With a default bearer without uplink filters nothing is ever discarded. -/
theorem never_discards (c : Connection) (fits : Nat → Bool) (h : c.default.filters = []) :
    select c fits ≠ none := by
  intro hn
  exact ((select_none c fits).1 hn).2 c.default (List.mem_cons_self ..) h

/-- The S2a bearer the TWAG forwards to, from the WLCP bearer it received on. -/
@[req "REQ-24302-4.8.2.3-006"]
def route (c : Connection) (userPlaneId : Nat) : Option Nat :=
  (c.bearers.find? (·.userPlaneId == userPlaneId)).map (·.s2a)

/-- The UE passes the user plane connection identifier of the bearer to the lower layers,
used as the TWAG's MAC address. -/
@[req "REQ-24302-4.8.2.3-005" "REQ-24302-4.8.2.3-008"]
def uplinkAddress (c : Connection) (fits : Nat → Bool) : Option Nat :=
  (select c fits).map (·.userPlaneId)

/-- With distinct user plane identifiers, the TWAG routes what the UE sends to the S2a bearer
the WLCP bearer stands for. -/
theorem uplink_end_to_end (c : Connection) (fits : Nat → Bool) (b : WlcpBearer)
    (hs : select c fits = some b) (hd : (c.bearers.map (·.userPlaneId)).Nodup) :
    (uplinkAddress c fits).bind (route c) = some b.s2a := by
  have hm := select_mem _ _ _ hs
  simp only [uplinkAddress, hs, Option.map_some, Option.bind_some, route]
  have : c.bearers.find? (·.userPlaneId == b.userPlaneId) = some b := by
    clear hs
    generalize c.bearers = l at hm hd ⊢
    induction l with
    | nil => cases hm
    | cons x t ih =>
      rw [List.map_cons, List.nodup_cons] at hd
      rw [List.find?_cons]
      rcases List.mem_cons.1 hm with rfl | ht
      · simp
      · have : (x.userPlaneId == b.userPlaneId) = false := by
          rw [beq_eq_false_iff_ne]
          exact fun e => hd.1 (e ▸ List.mem_map_of_mem ht)
        rw [this]
        exact ih ht hd.2
  rw [this, Option.map_some]

/-- DSCP of an uplink packet: the last value received on the bearer, or the QCI's mapping. -/
@[req "REQ-24302-4.8.2.3-004"]
def uplinkDscpAllowed (received : Option Nat) (mapped : Nat → Nat) (b : WlcpBearer)
    (d : Nat) : Prop :=
  received = some d ∨ d = mapped b.qos.qci

/-- DSCP of a downlink packet: by operator policy from QCI and ARP. -/
@[req "REQ-24302-4.8.2.3-007"]
def downlinkDscp (policy : Nat → Nat → Nat) (b : WlcpBearer) : Nat :=
  policy b.qos.qci b.qos.arp

/-- Two bearers with the same QCI and ARP get the same downlink DSCP. -/
theorem downlinkDscp_qos (policy : Nat → Nat → Nat) (a b : WlcpBearer) (hq : a.qos = b.qos) :
    downlinkDscp policy a = downlinkDscp policy b := by
  simp [downlinkDscp, hq]

end FiveGLean.TS24302.Qos
