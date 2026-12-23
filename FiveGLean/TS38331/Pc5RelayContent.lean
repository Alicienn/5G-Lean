/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.8.9.1.2: relay fields of `RRCReconfigurationSidelink`

PC5 Relay RLC channels, the SFN-DFN offset and the local identities of a
UE-to-UE relay.
-/

namespace FiveGLean.TS38331.Pc5Relay

open FiveGLean.Spec

structure Channel where
  id : Nat
  logicalChannel : Nat
  config : Nat
  deriving Repr, DecidableEq

/-- Smallest identity not in use. -/
def fresh (used : List Nat) : Nat :=
  ((List.range (used.length + 1)).find? fun i => !used.contains i).getD (used.length + 1)

/-- A connected UE scheduled by the network has no freedom: the PC5 DRX
configuration of the destination is the stored one. Otherwise it is left to
the implementation. -/
@[req "REQ-38331-5.8.9.1.2-020"]
def drxConfig (connectedScheduled : Bool) (stored implementation : Option Nat) : Option Nat :=
  if connectedScheduled then stored else implementation

theorem scheduled_drx_is_stored (stored a b : Option Nat) :
    drxConfig true stored a = drxConfig true stored b := by
  simp [drxConfig]

/-- A channel taken from a received configuration keeps the received identity.
A new logical channel is assigned only when the channel is established. -/
@[req "REQ-38331-5.8.9.1.2-022" "REQ-38331-5.8.9.1.2-023"]
def fromReceived (usedLogical : List Nat) (existing : Option Channel) (id config : Nat) :
    Channel :=
  match existing with
  | some c => { c with id, config }
  | none => { id, logicalChannel := fresh usedLogical, config }

/-- A channel built from the per-hop QoS gets a new RLC channel identity and a
new logical channel when it is established; its configuration comes from SIB12
in coverage and from the preconfiguration outside. -/
@[req "REQ-38331-5.8.9.1.2-028" "REQ-38331-5.8.9.1.2-029" "REQ-38331-5.8.9.1.2-030"
  "REQ-38331-5.8.9.1.2-031"]
def fromQos (used usedLogical : List Nat) (existing : Option Channel)
    (fromSib12 fromPreconfiguration : Nat) (inCoverage : Bool) : Channel :=
  let config := if inCoverage then fromSib12 else fromPreconfiguration
  match existing with
  | some c => { c with config }
  | none => { id := fresh used, logicalChannel := fresh usedLogical, config }

theorem modified_channel_keeps_identities (u l : List Nat) (c : Channel) (a b : Nat) (v : Bool) :
    (fromQos u l (some c) a b v).id = c.id ∧
      (fromQos u l (some c) a b v).logicalChannel = c.logicalChannel :=
  ⟨rfl, rfl⟩

structure Release where
  /-- `sl-RLC-ChannelToReleaseListPC5`. -/
  releaseList : List Nat
  remaining : List Channel
  deriving Repr, DecidableEq

/-- Every configured channel due for release is named in the release list. -/
@[req "REQ-38331-5.8.9.1.2-021" "REQ-38331-5.8.9.1.2-027"]
def releaseChannels (configured : List Channel) (due : List Nat) : Release :=
  { releaseList := (configured.filter fun c => due.contains c.id).map (·.id),
    remaining := configured.filter fun c => !due.contains c.id }

theorem released_not_remaining (configured : List Channel) (due : List Nat) (i : Nat)
    (h : i ∈ (releaseChannels configured due).releaseList) :
    ∀ c ∈ (releaseChannels configured due).remaining, c.id ≠ i := by
  simp only [releaseChannels, List.mem_map, List.mem_filter] at h ⊢
  obtain ⟨a, ⟨_, ha⟩, rfl⟩ := h
  intro c ⟨_, hc⟩ e
  rw [e, ha] at hc
  cases hc

/-- Sent when the Remote UE asked and the offset changed or was not sent since
the request. -/
@[req "REQ-38331-5.8.9.1.2-024"]
def sfnDfnOffset (requested : Bool) (current : Nat) (sent : Option Nat) : Option Nat :=
  if requested && sent != some current then some current else none

theorem unchanged_offset_not_resent (r : Bool) (n : Nat) : sfnDfnOffset r n (some n) = none := by
  simp [sfnDfnOffset]

structure RemoteIdentity where
  l2 : Nat
  localId : Nat
  deriving Repr, DecidableEq

structure SrapConfig where
  remote : RemoteIdentity
  peer : RemoteIdentity
  deriving Repr, DecidableEq

/-- The two Remote UEs of a UE-to-UE relay get distinct local identities. -/
@[req "REQ-38331-5.8.9.1.2-025" "REQ-38331-5.8.9.1.2-026"]
def srap (usedLocal : List Nat) (remoteL2 peerL2 : Nat) : SrapConfig :=
  let a := fresh usedLocal
  { remote := ⟨remoteL2, a⟩, peer := ⟨peerL2, fresh (a :: usedLocal)⟩ }

/-! ## Examples -/

#guard fresh [0, 1, 3] = 2
#guard (srap [] 7 9).remote.localId ≠ (srap [] 7 9).peer.localId
#guard sfnDfnOffset true 5 (some 4) = some 5
#guard (releaseChannels [⟨1, 4, 0⟩, ⟨2, 5, 0⟩] [2, 3]).releaseList = [2]

end FiveGLean.TS38331.Pc5Relay
