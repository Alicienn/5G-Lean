/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.14: stored sidelink DRX configuration and PC5 relay
channels
-/

namespace FiveGLean.TS38331.SidelinkDrxStore

open FiveGLean.Spec

structure Entry where
  destination : Nat
  config : Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.5.14-021"]
def release (stored : List Entry) (ids : List Nat) : List Entry :=
  stored.filter fun e => !ids.contains e.destination

@[req "REQ-38331-5.3.5.14-022" "REQ-38331-5.3.5.14-023"]
def addMod (stored : List Entry) (e : Entry) : List Entry :=
  if stored.any (·.destination == e.destination) then
    stored.map fun x => if x.destination == e.destination then e else x
  else stored ++ [e]

theorem released_destination_gone (s : List Entry) (ids : List Nat) :
    ∀ e ∈ release s ids, e.destination ∉ ids := by
  intro e h
  simpa [release] using (List.mem_filter.mp h).2

theorem addMod_stores (s : List Entry) (e : Entry) : e ∈ addMod s e := by
  unfold addMod
  split
  · next h =>
    obtain ⟨x, hx, k⟩ := List.any_eq_true.mp h
    exact List.mem_map.mpr ⟨x, hx, by simp [k]⟩
  · simp

inductive LowerLayer where
  | configureGroupDrx (config : Nat)
  deriving Repr, DecidableEq

/-- A groupcast and broadcast DRX configuration, when included, is stored and
lower layers are configured with it. -/
@[req "REQ-38331-5.3.5.14-020"]
def groupcastDrx (stored received : Option Nat) : Option Nat × List LowerLayer :=
  match received with
  | some c => (some c, [.configureGroupDrx c])
  | none => (stored, [])

inductive RelayStep where
  | release
  | addMod
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.5.14-024" "REQ-38331-5.3.5.14-025"]
def relaySteps (hasRelease hasAddMod : Bool) : List RelayStep :=
  (if hasRelease then [.release] else []) ++ (if hasAddMod then [.addMod] else [])

/-! ## Examples -/

#guard release [⟨1, 5⟩, ⟨2, 6⟩] [1] = [⟨2, 6⟩]
#guard addMod [⟨1, 5⟩] ⟨1, 9⟩ = [⟨1, 9⟩]

end FiveGLean.TS38331.SidelinkDrxStore
