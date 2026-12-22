/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.17: indirect paths of multi-path operation

The indirect path through an L2 U2N Relay UE on sidelink (with T421) or through
a non-3GPP connection (N3C), from the side of the remote UE and of the relay
UE, including the failure handling and the N3C bearer mapping.
-/

namespace FiveGLean.TS38331.IndirectPath

open FiveGLean.Spec

/-- Instructions of the indirect path procedures. -/
inductive Action where
  | keepSourceRelayAsIndirect
  | selectTargetRelay (id : Nat)
  | establishPc5 (id : Nat)
  | startT421 (ms : Nat)
  | releasePc5 (id : Nat)
  | releaseIndirectConfig
  | indirectPathFailureInfo
  | reestablish
  | useN3cRelay (id : Nat)
  | dropN3cRelay (id : Nat)
  | releaseAllN3cRelays
  | releaseN3cMapping (rb : Nat)
  | associateRbToRlc (rb rlc : Nat)
  | updateRbRlc (rb rlc : Nat)
  | releaseRelaySide
  deriving Repr, DecidableEq

/-! ## Sidelink indirect path (5.3.5.17.2) -/

/-- `sl-IndirectPathAddChange` of the Remote UE. -/
structure Change where
  relay : Nat
  t421 : Nat
  maintain : Bool := false
  withSync : Bool := false
  deriving Repr, DecidableEq

/-- Addition or change of the indirect path: with `sl-IndirectPathMaintain` the
source relay stays; otherwise a new relay is contacted, T421 starts and, without
a reconfiguration with sync, the old PC5 link is released. -/
@[req "REQ-38331-5.3.5.17.2.2-001" "REQ-38331-5.3.5.17.2.2-002" "REQ-38331-5.3.5.17.2.2-003"
  "REQ-38331-5.3.5.17.2.2-004"]
def setupIndirect (source : Option Nat) (c : Change) : List Action :=
  if c.maintain then [.keepSourceRelayAsIndirect]
  else
    [.selectTargetRelay c.relay, .establishPc5 c.relay, .startT421 c.t421] ++
    (match source with
     | some s => if !c.withSync && s ≠ c.relay then [.releasePc5 s] else []
     | none => [])

/-- Release of the sidelink indirect path. -/
@[req "REQ-38331-5.3.5.17.2.2-005" "REQ-38331-5.3.5.17.2.2-006" "REQ-38331-5.3.5.17.2.2-007"]
def releaseIndirect (relay : Nat) : List Action := [.releaseIndirectConfig, .releasePc5 relay]

/-- T421 expiry, or the target relay moving to another cell: report the failure
when the MCG transmits, otherwise re-establish. -/
@[req "REQ-38331-5.3.5.17.2.3-001" "REQ-38331-5.3.5.17.2.3-002" "REQ-38331-5.3.5.17.2.3-003"]
def indirectFailure (mcgSuspended : Bool) : Action :=
  if mcgSuspended then .reestablish else .indirectPathFailureInfo

theorem failure_reestablishes_iff_suspended (b : Bool) :
    indirectFailure b = .reestablish ↔ b = true := by
  cases b <;> simp [indirectFailure]

/-! ## N3C indirect path (5.3.5.17.3) -/

/-- The remote UE uses the relay of `n3c-RelayIdentification`; a change drops
the source connection. -/
@[req "REQ-38331-5.3.5.17.3.2-001" "REQ-38331-5.3.5.17.3.2-002" "REQ-38331-5.3.5.17.3.2-003"]
def n3cSetup (source : Option Nat) (relay : Nat) : List Action :=
  [.useN3cRelay relay] ++
  (match source with
   | some s => if s ≠ relay then [.dropN3cRelay s] else []
   | none => [])

/-- `n3c-ExtIndirectPathAddChange` replaces the configured relays, or releases
the indirect path. -/
@[req "REQ-38331-5.3.5.17.3.2-004" "REQ-38331-5.3.5.17.3.2-005" "REQ-38331-5.3.5.17.3.2-006"]
def n3cExtended : Option (List Nat) → List Action
  | some relays => .releaseAllN3cRelays :: relays.map .useN3cRelay
  | none => [.releaseIndirectConfig]

/-- N3C indirect path addition or change failure. -/
@[req "REQ-38331-5.3.5.17.3.2-007" "REQ-38331-5.3.5.17.3.2-008" "REQ-38331-5.3.5.17.3.2-009"]
def n3cFailure (mcgSuspended : Bool) : Action := indirectFailure mcgSuspended

/-- A relayed radio bearer mapped to a Uu Relay RLC channel. -/
abbrev Mapping := List (Nat × Nat)

/-- Release the mappings of the listed bearers, or all of them. -/
@[req "REQ-38331-5.3.5.17.3.4.1-001" "REQ-38331-5.3.5.17.3.4.1-002"
  "REQ-38331-5.3.5.17.3.4.1-003"]
def releaseMappings (which : Option (List Nat)) (m : Mapping) : Mapping × List Action :=
  match which with
  | none => ([], m.map (fun e => .releaseN3cMapping e.1))
  | some ids =>
    (m.filter (fun e => e.1 ∉ ids), (m.filter (fun e => e.1 ∈ ids)).map
      (fun e => .releaseN3cMapping e.1))

/-- Associate a new bearer with its Uu Relay RLC channel, or update it. -/
@[req "REQ-38331-5.3.5.17.3.4.2-001" "REQ-38331-5.3.5.17.3.4.2-002"
  "REQ-38331-5.3.5.17.3.4.2-003"]
def addModMapping (m : Mapping) (rb rlc : Nat) : Mapping × Action :=
  if m.any (fun e => e.1 = rb) then
    (m.map (fun e => if e.1 = rb then (rb, rlc) else e), .updateRbRlc rb rlc)
  else (m ++ [(rb, rlc)], .associateRbToRlc rb rlc)

/-- The bearer is mapped to the channel after the addition or modification. -/
theorem addModMapping_mem (m : Mapping) (rb rlc : Nat) : (rb, rlc) ∈ (addModMapping m rb rlc).1 := by
  unfold addModMapping
  split
  · rename_i h
    obtain ⟨e, he, hi⟩ := List.any_eq_true.mp h
    exact List.mem_map.mpr ⟨e, he, by simp [of_decide_eq_true hi]⟩
  · simp

/-- The relay UE applies `n3c-IndirectPathConfigRelay`: releases, then additions,
or releases the whole path. -/
@[req "REQ-38331-5.3.5.17.3.3-001" "REQ-38331-5.3.5.17.3.3-002" "REQ-38331-5.3.5.17.3.3-003"
  "REQ-38331-5.3.5.17.3.3-004"]
def relaySide : Option (List Nat × List (Nat × Nat)) → Mapping → Mapping × List Action
  | some (rel, add), m =>
    let r := releaseMappings (some rel) m
    add.foldl (fun st a => let x := addModMapping st.1 a.1 a.2; (x.1, st.2 ++ [x.2])) r
  | none, m => let r := releaseMappings none m; (r.1, r.2 ++ [.releaseRelaySide])

#guard (relaySide (some ([1], [(2, 7), (3, 8)])) [(1, 5), (2, 6)]).1 = [(2, 7), (3, 8)]

end FiveGLean.TS38331.IndirectPath
