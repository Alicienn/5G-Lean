/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.3.5.15 and 5.3.5.16: L2 relay and remote UE configuration

The configuration that the network gives to an L2 U2N or U2U Relay UE and to a
Remote UE: per peer, SRAP parameters, and the channel that carries SRB1, either
a configured PC5 Relay RLC channel or the default SL-RLC1.
-/

namespace FiveGLean.TS38331.RelayConfig

open FiveGLean.Spec

/-- Instructions of the relay configuration procedures. -/
inductive Action where
  | releaseRemote (id : Nat)
  | addModRemote (id : Nat)
  | releaseRelayOperation
  | indicatePc5Release (id : Nat)
  | releaseRemoteConfig (id : Nat)
  | establishSrap
  | configureSrap (id : Nat)
  | modifySrap (id : Nat)
  | releaseChild (id : Nat)
  | releaseSlRlc1
  | associateSrb1WithRelayChannel
  | applyDefaultSlRlc1
  | useRemoteCrnti (crnti : Nat)
  | releaseRelayPeer (id : Nat)
  | addModRelayPeer (id : Nat)
  | releaseU2uRemote (id : Nat)
  | addModU2uRemote (id : Nat)
  deriving Repr, DecidableEq

/-- `setup` or `release` with the lists of released and added peers. -/
inductive Setting where
  | setup (release addMod : List Nat)
  | release
  deriving Repr, DecidableEq

/-- The L2 U2N or U2U Relay UE applies `sl-L2RelayUE-Config`: releases first,
then additions and modifications. -/
@[req "REQ-38331-5.3.5.15.1-002" "REQ-38331-5.3.5.15.1-003" "REQ-38331-5.3.5.15.1-004"]
def u2nRelayConfig : Setting → List Action
  | .setup rel add => rel.map .releaseRemote ++ add.map .addModRemote
  | .release => [.releaseRelayOperation]

/-- The U2U variant of the relay configuration. -/
@[req "REQ-38331-5.3.5.15.1-006" "REQ-38331-5.3.5.15.1-007" "REQ-38331-5.3.5.15.1-008"]
def u2uRelayConfig : Setting → List Action
  | .setup rel add => rel.map .releaseU2uRemote ++ add.map .addModU2uRemote
  | .release => [.releaseRelayOperation]

/-- Release of a U2N Remote UE: only with an existing PC5-RRC connection,
indicate the PC5 release and release its configuration and that of the child
UEs connected through it. -/
@[req "REQ-38331-5.3.5.15.2-002" "REQ-38331-5.3.5.15.2-003"]
def releaseU2nRemote (connected : List Nat) (children : Nat → List Nat) (id : Nat) :
    List Action :=
  if id ∈ connected then
    .indicatePc5Release id :: .releaseRemoteConfig id :: (children id).map .releaseChild
  else []

/-- Release of a U2U Remote UE: only its configuration. -/
@[req "REQ-38331-5.3.5.15.2-005"]
def releaseU2uRemote (connected : List Nat) (id : Nat) : List Action :=
  if id ∈ connected then [.releaseRemoteConfig id] else []

/-- Release requests for a peer without a PC5-RRC connection do nothing. -/
theorem release_unconnected (c : List Nat) (children : Nat → List Nat) (id : Nat) (h : id ∉ c) :
    releaseU2nRemote c children id = [] ∧ releaseU2uRemote c id = [] := by
  simp [releaseU2nRemote, releaseU2uRemote, h]

/-- The channel that carries SRB1 after a configuration: a configured PC5 Relay
RLC channel (when SRB1 is in the mapping list with an egress channel), otherwise
the default SL-RLC1. -/
@[req "REQ-38331-5.3.5.15.3-005" "REQ-38331-5.3.5.15.3-006" "REQ-38331-5.3.5.15.3-007"]
def srb1Channel (mappedToRelayChannel slRlc1Established : Bool) : List Action :=
  if mappedToRelayChannel then
    (if slRlc1Established then [.releaseSlRlc1] else []) ++ [.associateSrb1WithRelayChannel]
  else if slRlc1Established then [] else [.applyDefaultSlRlc1]

/-- SRB1 never uses both channels: associating it with a relay channel releases
SL-RLC1 and never applies the default configuration. -/
theorem srb1_relay_no_default (e : Bool) :
    Action.applyDefaultSlRlc1 ∉ srb1Channel true e := by
  cases e <;> simp [srb1Channel]

/-- A U2N relay UE adds a new Remote UE. -/
@[req "REQ-38331-5.3.5.15.3-002" "REQ-38331-5.3.5.15.3-003" "REQ-38331-5.3.5.15.3-004"]
def addU2nRemote (srap : Bool) (id : Nat) (children : List Nat) : List Action :=
  (if srap then [] else [.establishSrap]) ++ [.configureSrap id] ++ children.map .configureSrap

/-- Modification of a known Remote UE and its child UEs. -/
@[req "REQ-38331-5.3.5.15.3-008" "REQ-38331-5.3.5.15.3-009" "REQ-38331-5.3.5.15.3-010"
  "REQ-38331-5.3.5.15.3-011"]
def modifyU2nRemote (id : Nat) (childRelease childModify childAdd : List Nat) : List Action :=
  [.modifySrap id] ++ childRelease.map .releaseChild ++ childModify.map .modifySrap ++
    childAdd.map .configureSrap

/-- A U2U relay UE adds a target Remote UE with its source Remote UEs. -/
@[req "REQ-38331-5.3.5.15.3-013" "REQ-38331-5.3.5.15.3-014"]
def addU2uTarget (srap : Bool) (sources : List Nat) : List Action :=
  (if srap then [] else [.establishSrap]) ++ sources.map .configureSrap

/-- Modification of a U2U target: source releases, additions and
modifications. -/
@[req "REQ-38331-5.3.5.15.3-015" "REQ-38331-5.3.5.15.3-016" "REQ-38331-5.3.5.15.3-017"]
def modifyU2uTarget (release add modify : List Nat) : List Action :=
  release.map .releaseRemoteConfig ++ add.map .configureSrap ++ modify.map .modifySrap

/-! ## Remote UE (5.3.5.16) -/

/-- `sl-L2RemoteUE-Config` of the L2 U2N Remote UE (also in `RRCSetup`). -/
structure RemoteConfig where
  srapConfig : Bool := false
  srb1Mapped : Bool := false
  crnti : Option Nat := none
  deriving Repr, DecidableEq

/-- The SRAP entity and configuration of a remote UE with `sl-SRAP-ConfigRemote`,
including the channel of SRB1. -/
@[req "REQ-38331-5.3.5.16-002" "REQ-38331-5.3.5.16-003"]
def remoteSrap (srapEstablished : Bool) (c : RemoteConfig) (slRlc1 : Bool) : List Action :=
  if c.srapConfig then
    (if srapEstablished then [] else [.establishSrap]) ++ [.configureSrap 0] ++
      srb1Channel c.srb1Mapped slRlc1
  else []

/-- The C-RNTI of the PCell is the value of `sl-UEIdentityRemote`, if the
configuration contains it. -/
@[req "REQ-38331-5.3.5.16-007"]
def remoteCrnti (c : RemoteConfig) : List Action := (c.crnti.map .useRemoteCrnti).toList

/-- The L2 U2N Remote UE applies `sl-L2RemoteUE-Config`: SRAP and the channel of
SRB1, then the C-RNTI. Without a configuration (`release`), the relay operation
related configurations are released. -/
@[req "REQ-38331-5.3.5.16-004" "REQ-38331-5.3.5.16-005" "REQ-38331-5.3.5.16-006"
  "REQ-38331-5.3.5.16-008"]
def remoteConfig (srapEstablished slRlc1 : Bool) : Option RemoteConfig → List Action
  | some c => remoteSrap srapEstablished c slRlc1 ++ remoteCrnti c
  | none => [.releaseRelayOperation]

/-- The U2U Remote UE applies `sl-L2RemoteUE-Config`. -/
@[req "REQ-38331-5.3.5.16-010" "REQ-38331-5.3.5.16-011" "REQ-38331-5.3.5.16-012"]
def u2uRemoteConfig : Setting → List Action
  | .setup rel add => rel.map .releaseRelayPeer ++ add.map .addModRelayPeer
  | .release => [.releaseRelayOperation]

/-- Release of the U2U Relay UEs listed by the network. -/
@[req "REQ-38331-5.3.5.16.1-002"]
def releaseU2uRelays (ids : List Nat) : List Action := ids.map .releaseRelayPeer

/-- Addition of a U2U Relay UE with a target Remote UE per entry. -/
@[req "REQ-38331-5.3.5.16.2-002" "REQ-38331-5.3.5.16.2-003"]
def addU2uRelay (srap : Bool) (targets : List Nat) : List Action :=
  (if srap then [] else [.establishSrap]) ++ targets.map .configureSrap

/-- Modification of a known U2U Relay UE: target releases, additions and
modifications. -/
@[req "REQ-38331-5.3.5.16.2-004" "REQ-38331-5.3.5.16.2-005" "REQ-38331-5.3.5.16.2-006"]
def modifyU2uRelay (release add modify : List Nat) : List Action :=
  release.map .releaseRemoteConfig ++ add.map .configureSrap ++ modify.map .modifySrap

#guard remoteConfig false true (some { srapConfig := true, srb1Mapped := true }) =
  [.establishSrap, .configureSrap 0, .releaseSlRlc1, .associateSrb1WithRelayChannel]

end FiveGLean.TS38331.RelayConfig
