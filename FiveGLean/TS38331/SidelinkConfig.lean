/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.14: sidelink dedicated configuration

`sl-ConfigDedicatedNR` in an `RRCReconfiguration`: the frequency resource pools
and what they are used for, the releases and additions of sidelink bearers and
relay channels, and the measurement and DRX tables keyed by destination.
-/

namespace FiveGLean.TS38331.SidelinkConfig

open FiveGLean.Spec

/-- A sidelink function for which pools of a frequency are used. -/
inductive Use where
  | communicationRx
  | communicationTx
  | discoveryRx
  | discoveryTx
  | prsRx
  | prsTx
  deriving Repr, DecidableEq

/-- Instructions of the procedure. -/
inductive Action where
  | releaseFrequencyConfig (freq : Nat)
  | usePool (freq : Nat) (use : Use)
  | measureCbr (freq : Nat)
  | useSynchronisation (freq : Nat)
  | releaseDrbs
  | releaseExtraRlcBearers
  | addModDrbs
  | addModExtraRlcBearers
  | configureMacScheduled
  | configureUeSelected
  deriving Repr, DecidableEq

/-- What the UE is configured to do on sidelink. -/
structure Ability where
  receive : Bool := false
  transmit : Bool := false
  discoveryReceive : Bool := false
  discoveryTransmit : Bool := false
  prsMeasure : Bool := false
  prsTransmit : Bool := false
  deriving Repr, DecidableEq

/-- Release the stored configuration of the listed frequencies. -/
@[req "REQ-38331-5.3.5.14-002"]
def releaseFrequencies (stored release : List Nat) : List Nat × List Action :=
  (stored.filter (· ∉ release), (stored.filter (· ∈ release)).map .releaseFrequencyConfig)

/-- The communication and discovery pools a configured UE uses. -/
@[req "REQ-38331-5.3.5.14-003" "REQ-38331-5.3.5.14-004" "REQ-38331-5.3.5.14-005"
  "REQ-38331-5.3.5.14-006"]
def communicationPools (a : Ability) (f : Nat) : List Action :=
  (if a.receive then [.usePool f .communicationRx] else []) ++
  (if a.transmit then [.usePool f .communicationTx] else []) ++
  (if a.discoveryReceive then [.usePool f .discoveryRx] else []) ++
  (if a.discoveryTransmit then [.usePool f .discoveryTx] else [])

/-- The positioning pools, the CBR measurement and the synchronisation. -/
@[req "REQ-38331-5.3.5.14-007" "REQ-38331-5.3.5.14-008" "REQ-38331-5.3.5.14-009"
  "REQ-38331-5.3.5.14-010"]
def positioningAndCommon (a : Ability) (f : Nat) : List Action :=
  (if a.prsMeasure then [.usePool f .prsRx] else []) ++
  (if a.prsTransmit then [.usePool f .prsTx] else []) ++
  [.measureCbr f, .useSynchronisation f]

/-- Which of the sidelink bearer lists `sl-ConfigDedicatedNR` includes. -/
structure BearerLists where
  radioBearerRelease : Bool := false
  rlcBearerRelease : Bool := false
  rlcBearerReleaseExt : Bool := false
  radioBearerAddMod : Bool := false
  rlcBearerAddMod : Bool := false
  rlcBearerAddModExt : Bool := false
  deriving Repr, DecidableEq

/-- Sidelink DRB and RLC bearer releases, then additions. -/
@[req "REQ-38331-5.3.5.14-011" "REQ-38331-5.3.5.14-012" "REQ-38331-5.3.5.14-013"
  "REQ-38331-5.3.5.14-014"]
def bearerActions (i : BearerLists) : List Action :=
  (if i.radioBearerRelease || i.rlcBearerRelease then [.releaseDrbs] else []) ++
  (if i.rlcBearerReleaseExt then [.releaseExtraRlcBearers] else []) ++
  (if i.radioBearerAddMod || i.rlcBearerAddMod then [.addModDrbs] else []) ++
  (if i.rlcBearerAddModExt then [.addModExtraRlcBearers] else [])

/-- The MAC parameters of network scheduled or UE selected operation. -/
@[req "REQ-38331-5.3.5.14-015" "REQ-38331-5.3.5.14-016"]
def macActions (scheduled ueSelected : Bool) : List Action :=
  (if scheduled then [.configureMacScheduled] else []) ++
  (if ueSelected then [.configureUeSelected] else [])

/-! ## Tables keyed by destination -/

/-- A table of `(destination index, value)`. -/
abbrev Table := List (Nat × Nat)

/-- Remove the released destinations, then add or reconfigure the others. -/
@[req "REQ-38331-5.3.5.14-017" "REQ-38331-5.3.5.14-018" "REQ-38331-5.3.5.14-019"]
def updateTable (release : List Nat) (addMod : Table) (t : Table) : Table :=
  let kept := t.filter (fun e => e.1 ∉ release)
  (kept.map (fun e => match addMod.find? (fun a => a.1 = e.1) with
    | some a => a
    | none => e)) ++
    addMod.filter (fun a => !kept.any (fun e => e.1 = a.1))

/-- A released destination that is not added again has no entry. -/
theorem updateTable_released (rel : List Nat) (am t : Table) (d : Nat) (hr : d ∈ rel)
    (ha : d ∉ am.map (·.1)) : d ∉ (updateTable rel am t).map (·.1) := by
  intro h
  simp only [updateTable, List.map_append, List.mem_append, List.mem_map] at h
  rcases h with ⟨x, ⟨y, hy, rfl⟩, rfl⟩ | ⟨x, hx, rfl⟩
  · simp only [List.mem_filter, decide_eq_true_eq] at hy
    revert ha hr
    cases hf : am.find? (fun a => a.1 = y.1) with
    | none => intro hr _; exact hy.2 hr
    | some a =>
      intro _ ha
      exact ha (List.mem_map.mpr ⟨a, List.mem_of_find?_eq_some hf, rfl⟩)
  · exact ha (List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, rfl⟩)

#guard updateTable [1] [(2, 5), (3, 6)] [(1, 0), (2, 0)] = [(2, 5), (3, 6)]
#guard (releaseFrequencies [10, 11] [11]).1 = [10]
#guard bearerActions { rlcBearerRelease := true, radioBearerAddMod := true } =
  [.releaseDrbs, .addModDrbs]

end FiveGLean.TS38331.SidelinkConfig
