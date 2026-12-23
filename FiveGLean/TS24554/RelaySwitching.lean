/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.RelayProcedures

/-!
# TS 24.554 clauses 8.2.13 and 8.2.14: path switching and public warning relay

Choosing the target relay and the procedure to move to it, and the relaying of public
warning notifications over PC5.
-/

namespace FiveGLean.TS24554.Relay

/-! ## Path switching (8.2.13) -/

inductive RelayType where
  | layer3 | layer3N3iwf | layer2
  deriving Repr, DecidableEq

structure TargetSearch where
  sourceRsc : Nat
  /-- Relays discovered by the monitoring or discoverer procedure. -/
  found : List (Nat × RelayType)
  deriving Repr, DecidableEq

/-- The target offers the same relay service code; without one the URSP may be
re-evaluated and the search repeated. -/
@[req "REQ-24554-8.2.13.1-001" "REQ-24554-8.2.13.1-002" "REQ-24554-8.2.13.2-001"]
def targetRelay (s : TargetSearch) : Option RelayType :=
  (s.found.find? (·.1 == s.sourceRsc)).map (·.2)

@[req "REQ-24554-8.2.13.2-002" "REQ-24554-8.2.13.2-003"]
theorem no_target_without_same_rsc (s : TargetSearch) (h : ∀ x ∈ s.found, x.1 ≠ s.sourceRsc) :
    targetRelay s = none := by
  unfold targetRelay
  rw [List.find?_eq_none.2 (fun x hx => by simpa using h x hx)]
  rfl

inductive SwitchStep where
  | communicateViaLayer3
  | accessN3iwf (sameN3iwf mobike : Bool)
  | handoverToUntrustedAccess
  | communicateViaLayer2
  | handoverToThreeGpp
  deriving Repr, DecidableEq

/-- The procedures to run after choosing the target, from the types of the source and
target relays. Between two N3IWF relays the same N3IWF is kept, with MOBIKE if the remote UE
supports it. -/
@[req "REQ-24554-8.2.13.3-001" "REQ-24554-8.2.13.4-001" "REQ-24554-8.2.13.4-002"
  "REQ-24554-8.2.13.4-003"]
def switchSteps (source target : RelayType) (supportsMobike : Bool) : List SwitchStep :=
  match target with
  | .layer3 => [.communicateViaLayer3]
  | .layer3N3iwf =>
    .accessN3iwf (decide (source = .layer3N3iwf))
        (decide (source = .layer3N3iwf) && supportsMobike) ::
      (if source = .layer2 then [.handoverToUntrustedAccess] else [])
  | .layer2 =>
    .communicateViaLayer2 ::
      (if source = .layer3N3iwf then [.handoverToThreeGpp] else [])

theorem mobike_only_same_n3iwf (s t : RelayType) (u same mobike : Bool)
    (h : .accessN3iwf same mobike ∈ switchSteps s t u) (m : mobike = true) :
    same = true ∧ u = true := by
  cases s <;> cases t <;> simp [switchSteps] at h <;> simp_all

@[req "REQ-24554-8.2.13.5-001" "REQ-24554-8.2.13.5-002"]
theorem n3iwf_to_layer2_hands_over (u : Bool) :
    switchSteps .layer3N3iwf .layer2 u = [.communicateViaLayer2, .handoverToThreeGpp] := rfl

inductive SwitchOutcome where
  | switch (steps : List SwitchStep)
  /-- No target offers the service: the URSP may be re-evaluated and discovery repeated. -/
  | noTarget (mayReevaluateUrsp maySearchAgain : Bool)
  deriving Repr, DecidableEq

/-- Path switching after discovery: to the selected target if one offers the same service,
otherwise the fallbacks stay open. -/
@[req "REQ-24554-8.2.13.2-004" "REQ-24554-8.2.13.2-005" "REQ-24554-8.2.13.2-006"
  "REQ-24554-8.2.13.2-007"]
def pathSwitch (source : RelayType) (supportsMobike : Bool) (s : TargetSearch) :
    SwitchOutcome :=
  match targetRelay s with
  | some t => .switch (switchSteps source t supportsMobike)
  | none => .noTarget true true

/-- Once a later discovery finds a target, the switch is performed. -/
@[req "REQ-24554-8.2.13.2-008"]
theorem switch_when_found (src t : RelayType) (u : Bool) (s : TargetSearch)
    (h : targetRelay s = some t) : pathSwitch src u s = .switch (switchSteps src t u) := by
  simp [pathSwitch, h]

@[req "REQ-24554-8.2.13.1-003"]
theorem no_same_service_no_switch (src : RelayType) (u : Bool) (s : TargetSearch)
    (h : ∀ x ∈ s.found, x.1 ≠ s.sourceRsc) : pathSwitch src u s = .noTarget true true := by
  simp [pathSwitch, no_target_without_same_rsc s h]

/-! ## Public warning notification relay (8.2.14) -/

structure WarningRelay where
  served : Bool
  authorised : Bool
  plmnAllowed : Bool
  /-- Destination layer-2 ID and QoS configured for warnings. -/
  configured : Bool
  sourceL2 : Nat
  destinationL2 : Nat
  pqfi : Nat
  txProfile : Nat
  deriving Repr, DecidableEq

structure WarningPdu where
  warning : List UInt8
  unstructured : Bool
  sourceL2 : Nat
  destinationL2 : Nat
  pqfi : Nat
  txProfile : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.14.2-001" "REQ-24554-8.2.14.2-002" "REQ-24554-8.2.14.2-003"
  "REQ-24554-8.2.14.2-004"]
def mayBroadcastWarning (r : WarningRelay) : Bool :=
  r.served && r.authorised && r.plmnAllowed && r.configured

/-- The data unit broadcast over PC5: the network's warning, unstructured, with the
configured identifiers. -/
@[req "REQ-24554-8.2.14.2-005" "REQ-24554-8.2.14.2-006" "REQ-24554-8.2.14.2-007"
  "REQ-24554-8.2.14.2-008"]
def broadcastWarning (r : WarningRelay) (warning : List UInt8) : Option WarningPdu :=
  if mayBroadcastWarning r then
    some ⟨warning, true, r.sourceL2, r.destinationL2, r.pqfi, r.txProfile⟩
  else none

@[req "REQ-24554-8.2.14.2-009" "REQ-24554-8.2.14.2-010" "REQ-24554-8.2.14.2-011"
  "REQ-24554-8.2.14.2-012"]
theorem broadcast_fields (r : WarningRelay) (w : List UInt8) (p : WarningPdu)
    (h : broadcastWarning r w = some p) :
    p.warning = w ∧ p.unstructured = true ∧ p.destinationL2 = r.destinationL2 ∧
    p.pqfi = r.pqfi := by
  unfold broadcastWarning at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

/-- Radio resources are requested; a connected UE that must, tells the network. -/
@[req "REQ-24554-8.2.14.2-013" "REQ-24554-8.2.14.2-014"]
def resourceRequest (servingSupportsPc5 broadcastsResources : Bool) : Bool :=
  servingSupportsPc5 && !broadcastsResources

structure WarningReception where
  destinations : List Nat
  pqi : Nat
  txProfile : Nat
  deriving Repr, DecidableEq

/-- What the receiving UE gives to the lower layers, from its configuration. -/
@[req "REQ-24554-8.2.14.3-001"]
def toLowerLayers (c : WarningReception) : Nat × Nat × List Nat :=
  (c.pqi, c.txProfile, c.destinations)

/-- The receiving UE passes up only unstructured data units for a configured destination
layer-2 ID. -/
@[req "REQ-24554-8.2.14.3-002" "REQ-24554-8.2.14.3-003"]
def receiveWarning (configured : List Nat) (p : WarningPdu) : Option (List UInt8) :=
  if configured.contains p.destinationL2 && p.unstructured then some p.warning else none

theorem warning_reaches (r : WarningRelay) (w : List UInt8) (p : WarningPdu)
    (h : broadcastWarning r w = some p) : receiveWarning [r.destinationL2] p = some w := by
  have f := broadcast_fields r w p h
  simp [receiveWarning, f.1, f.2.1, f.2.2.1]

/-! ## Multi-path communication via a PDU session and a relay (8.2.15.2) -/

inductive RelayLinkStep where
  | discoverAndSelect | establish | modifyExisting
  deriving Repr, DecidableEq

/-- The indirect path: discover and select a relay, then set up a link or update the one
the UE already has. -/
@[req "REQ-24554-8.2.15.2-001" "REQ-24554-8.2.15.2-002" "REQ-24554-8.2.15.2-003"
  "REQ-24554-8.2.15.2-004"]
def multiPathSteps (hasLink : Bool) : List RelayLinkStep :=
  [.discoverAndSelect, if hasLink then .modifyExisting else .establish]

end FiveGLean.TS24554.Relay
