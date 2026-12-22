/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38300.Sidelink

/-!
# TS 38.300 clause 16.12: sidelink relay
-/

namespace FiveGLean.TS38300

open FiveGLean.Spec

/-! ## Relaying conditions and discovery (16.12.1, 16.12.3) -/

/-- A U2N relay must be CONNECTED to relay unicast data; with L2 relaying both UEs must be. -/
@[req "REQ-38300-16.12.1-001" "REQ-38300-16.12.1-002"]
def canRelayUnicast (l2 : Bool) (relay remote : UeRrc) : Bool :=
  relay == .connected && (!l2 || remote == .connected)

theorem l2_needs_both_connected (r m : UeRrc) (h : canRelayUnicast true r m = true) :
    r = .connected ∧ m = .connected := by
  revert h; cases r <;> cases m <;> decide

/-- Uu RLC channels of the remote UE traffic and of the relay's own traffic are distinct. -/
@[req "REQ-38300-16.12.1-003"]
def uuChannelsSeparated (remote own : List Nat) : Bool := remote.all (!own.contains ·)

/-- Discovery messages may be sent and monitored in every RRC state. -/
@[req "REQ-38300-16.12.3-001" "REQ-38300-16.12.3-003" "REQ-38300-16.12.3-005"]
def discoveryStates : List UeRrc := [.idle, .inactive, .connected]

theorem discovery_in_any_state (s : UeRrc) : s ∈ discoveryStates := by
  cases s <;> decide

/-- Uu RSRP thresholds for discovery: a minimum for the remote UE, a minimum and/or maximum for
the relay UE. -/
structure RsrpBounds where
  minimum : Option Int := none
  maximum : Option Int := none
  deriving DecidableEq, Repr

@[req "REQ-38300-16.12.3-002" "REQ-38300-16.12.3-004"]
def mayDiscover (b : RsrpBounds) (uuRsrp : Int) : Bool :=
  b.minimum.all (· ≤ uuRsrp) && b.maximum.all (uuRsrp ≤ ·)

theorem no_bounds_always (r : Int) : mayDiscover {} r = true := rfl

/-- Discovery configuration comes from broadcast, dedicated signalling or pre-configuration. -/
@[req "REQ-38300-16.12.3-006" "REQ-38300-16.12.3-007"]
def discoveryConfig (broadcast dedicated preconfigured : Option Nat) : Option Nat :=
  (dedicated.or broadcast).or preconfigured

/-- Dedicated discovery resource pools, when configured, are the only ones used. -/
@[req "REQ-38300-16.12.3-008" "REQ-38300-16.12.3-009"]
def discoveryPools (dedicated communication : List Nat) : List Nat :=
  if dedicated.isEmpty then communication else dedicated

theorem dedicated_pools_only (d c : List Nat) (h : d ≠ []) : discoveryPools d c = d := by
  cases d with
  | nil => exact absurd rfl h
  | cons x xs => rfl

/-! ## Relay (re)selection (16.12.4) -/

/-- Causes of relay reselection or selection. -/
inductive ReselectionCause where
  | weakPc5 (rsrp threshold : Int)
  | relayIndication (event : String)
  | upperLayer
  deriving DecidableEq, Repr

/-- The remote UE may reselect when the PC5 signal is weak, when the relay indicates an event, or
when the upper layer says so. -/
@[req "REQ-38300-16.12.4-001" "REQ-38300-16.12.4-002" "REQ-38300-16.12.4-003"
  "REQ-38300-16.12.4-004"]
def reselectionTriggered : ReselectionCause → Bool
  | .weakPc5 r t => r < t
  | .relayIndication _ => true
  | .upperLayer => true

/-- L3 remote UE cell and relay selection may happen together; an intermediate relay may stay
silent when the serving cell does not change; a released link triggers release and reselection. -/
@[req "REQ-38300-16.12.4-005" "REQ-38300-16.12.4-006" "REQ-38300-16.12.4-007"]
def intermediateNotify (servingCellChanged : Bool) : Bool := servingCellChanged

/-- Model A: an intermediate relay announces after connecting to its parent; model B: it may
answer directly, else forwards a solicitation only for a child with good PC5 RSRP. -/
@[req "REQ-38300-16.12.4-008" "REQ-38300-16.12.4-009" "REQ-38300-16.12.4-010"]
def onSolicitation (parentConnected : Bool) (childRsrp threshold : Int) : Option String :=
  if parentConnected then some "response"
  else if threshold < childRsrp then some "forward to parent" else none

/-- U2U relay selection and reselection by the remote UE. -/
@[req "REQ-38300-16.12.4-011" "REQ-38300-16.12.4-012"]
def u2uReselect (noRelay weak linkFailed : Bool) : Bool := noRelay || weak || linkFailed

/-- A U2U relay announces only neighbours above the threshold. -/
@[req "REQ-38300-16.12.4-013"]
def announcedNeighbours (threshold : Int) (neighbours : List (Nat × Int)) : List Nat :=
  (neighbours.filter (threshold < ·.2)).map (·.1)

/-- A peer remote UE considers the relays above the threshold that meet upper-layer criteria, and
picks one of them. -/
@[req "REQ-38300-16.12.4-014"]
def selectRelay (threshold : Int) (criteria : Nat → Bool) (relays : List (Nat × Int)) :
    Option Nat :=
  ((relays.filter fun r => threshold < r.2 && criteria r.1).map (·.1)).head?

theorem selected_relay_qualifies (t : Int) (c : Nat → Bool) (rs : List (Nat × Int)) (n : Nat)
    (h : selectRelay t c rs = some n) : ∃ r, (n, r) ∈ rs ∧ t < r ∧ c n = true := by
  unfold selectRelay at h
  have hm := List.mem_of_head? h
  simp at hm
  obtain ⟨r, hr, ht, hc⟩ := hm
  exact ⟨r, hr, ht, hc⟩

/-! ## Connection management and procedures (16.12.5) -/

/-- Additional Uu and PC5 relay RLC channels, for one or several hops. -/
@[req "REQ-38300-16.12.5.1-001" "REQ-38300-16.12.5.1-002"]
def relayChannels (hops : Nat) : List String :=
  "Uu Relay RLC" :: List.replicate hops "PC5 Relay RLC"

/-- Events at an L2 remote UE that may trigger re-establishment: an indication from its parent, or
PC5 failure or release. -/
@[req "REQ-38300-16.12.5.2-001" "REQ-38300-16.12.5.2-002" "REQ-38300-16.12.5.3-001"]
def mayReestablish (indication pc5Failure : Bool) : Bool := indication || pc5Failure

/-- A relay may forward cell access information through discovery before the PC5-RRC
connection. -/
@[req "REQ-38300-16.12.5.5-001"]
def discoveryInfo (cellAccess : List Nat) (connected : Bool) : List Nat :=
  if connected then [] else cellAccess

/-- A relay monitoring paging for a remote UE should monitor all of the remote UE's POs; the
dedicated message delivering paging may name several remote UEs. -/
@[req "REQ-38300-16.12.5.6-001" "REQ-38300-16.12.5.6-002"]
def relayPos (remotePos : List (List Nat)) : List Nat := remotePos.flatten

theorem all_remote_pos_monitored (p : List (List Nat)) (l : List Nat) (x : Nat) (hl : l ∈ p)
    (hx : x ∈ l) : x ∈ relayPos p := by
  simp only [relayPos, List.mem_flatten]
  exact ⟨l, hl, hx⟩

/-! ## Path switching (16.12.6) -/

/-- The relay measurement report: at least the relay source L2 ID, the serving cell identity and
the sidelink quantity. -/
structure RelayReport where
  relayL2Id : Nat
  ncgi : Nat
  slResult : Int
  deriving DecidableEq, Repr

@[req "REQ-38300-16.12.6.1-001" "REQ-38300-16.12.6.1-002"]
def relayReport (l2 ncgi : Nat) (result : Int) : RelayReport := ⟨l2, ncgi, result⟩

/-- Only candidates meeting the higher-layer criteria are reported. -/
@[req "REQ-38300-16.12.6.2-001" "REQ-38300-16.12.6.2-002" "REQ-38300-16.12.6.3-001"
  "REQ-38300-16.12.6.3-002"]
def reportCandidates (criteria : Nat → Bool) (candidates : List Nat) : List Nat :=
  candidates.filter criteria

theorem reported_meet_criteria (c : Nat → Bool) (l : List Nat) (x : Nat)
    (h : x ∈ reportCandidates c l) : c x = true := (List.mem_filter.mp h).2

@[req "REQ-38300-16.12.6.1-003" "REQ-38300-16.12.6.2-003" "REQ-38300-16.12.6.3-003"]
def targetAdmits (load capacity : Nat) : Bool := load < capacity

end FiveGLean.TS38300
