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
@[req "REQ-24554-8.2.13.1-001" "REQ-24554-8.2.13.1-002" "REQ-24554-8.2.13.1-003"
  "REQ-24554-8.2.13.2-001"]
def targetRelay (s : TargetSearch) : Option RelayType :=
  (s.found.find? (·.1 == s.sourceRsc)).map (·.2)

@[req "REQ-24554-8.2.13.2-002" "REQ-24554-8.2.13.2-003" "REQ-24554-8.2.13.2-004"
  "REQ-24554-8.2.13.2-005"]
theorem no_target_without_same_rsc (s : TargetSearch) (h : ∀ x ∈ s.found, x.1 ≠ s.sourceRsc) :
    targetRelay s = none := by
  unfold targetRelay
  rw [List.find?_eq_none.2 (fun x hx => by simpa using h x hx)]
  rfl

inductive SwitchStep where
  | communicateViaLayer3
  | accessN3iwf (sameN3iwf : Bool)
  | handoverToUntrustedAccess
  | communicateViaLayer2
  | handoverToThreeGpp
  deriving Repr, DecidableEq

/-- The procedures to run after choosing the target, from the types of the source and
target relays. -/
@[req "REQ-24554-8.2.13.2-006" "REQ-24554-8.2.13.2-007" "REQ-24554-8.2.13.2-008"
  "REQ-24554-8.2.13.3-001"]
def switchSteps (source target : RelayType) : List SwitchStep :=
  match target with
  | .layer3 => [.communicateViaLayer3]
  | .layer3N3iwf =>
    .accessN3iwf (decide (source = .layer3N3iwf)) ::
      (if source = .layer2 then [.handoverToUntrustedAccess] else [])
  | .layer2 =>
    .communicateViaLayer2 ::
      (if source = .layer3N3iwf then [.handoverToThreeGpp] else [])

@[req "REQ-24554-8.2.13.4-001" "REQ-24554-8.2.13.4-002" "REQ-24554-8.2.13.4-003"]
theorem n3iwf_target (s : RelayType) :
    switchSteps s .layer3N3iwf =
      .accessN3iwf (decide (s = .layer3N3iwf)) ::
        (if s = .layer2 then [.handoverToUntrustedAccess] else []) := rfl

@[req "REQ-24554-8.2.13.5-001" "REQ-24554-8.2.13.5-002"]
theorem n3iwf_to_layer2_hands_over :
    switchSteps .layer3N3iwf .layer2 = [.communicateViaLayer2, .handoverToThreeGpp] := rfl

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

/-- The receiving UE passes up only unstructured data units for a configured destination
layer-2 ID. -/
@[req "REQ-24554-8.2.14.3-001" "REQ-24554-8.2.14.3-002" "REQ-24554-8.2.14.3-003"]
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
