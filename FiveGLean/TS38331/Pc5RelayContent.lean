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

/-- The DRX configuration of a unicast destination is the stored one. -/
@[req "REQ-38331-5.8.9.1.2-020"]
def drxConfig (stored : Option Nat) : Option Nat := stored

/-- A channel taken from a received configuration keeps its identity and gets a
new logical channel. -/
@[req "REQ-38331-5.8.9.1.2-022" "REQ-38331-5.8.9.1.2-023"]
def fromReceived (usedLogical : List Nat) (id config : Nat) : Channel :=
  { id, logicalChannel := fresh usedLogical, config }

/-- A channel built from the per-hop QoS gets a new RLC channel identity and a
new logical channel. -/
@[req "REQ-38331-5.8.9.1.2-028" "REQ-38331-5.8.9.1.2-029" "REQ-38331-5.8.9.1.2-030"
  "REQ-38331-5.8.9.1.2-031"]
def fromQos (used usedLogical : List Nat) (fromSib12 fromPreconfiguration : Nat)
    (inCoverage : Bool) : Channel :=
  { id := fresh used, logicalChannel := fresh usedLogical,
    config := if inCoverage then fromSib12 else fromPreconfiguration }

@[req "REQ-38331-5.8.9.1.2-021" "REQ-38331-5.8.9.1.2-027"]
def releaseList (released : List Channel) : List Nat := released.map (·.id)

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

end FiveGLean.TS38331.Pc5Relay
