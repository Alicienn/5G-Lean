/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.7.16.2: contents and transport of `MeasurementReportAppLayer`

The fields copied from upper layers, and what happens to an encoded message
that does not fit in one PDCP SDU.
-/

namespace FiveGLean.TS38331.AppLayerReport

open FiveGLean.Spec

structure PduSession where
  id : Nat
  qosFlows : List Nat := []
  deriving Repr, DecidableEq

structure FromUpperLayers where
  configId : Nat
  container : Option String := none
  session : Option Bool := none
  /-- Buffer levels, newest first. -/
  bufferLevels : List Nat := []
  playoutDelay : Option Nat := none
  sessions : List PduSession := []
  deriving Repr, DecidableEq

structure Message where
  configId : Nat
  container : Option String
  sessionStatus : Option Bool
  bufferLevels : List Nat
  playoutDelay : Option Nat
  sessions : List PduSession
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.16.2-008" "REQ-38331-5.7.16.2-009" "REQ-38331-5.7.16.2-010"
  "REQ-38331-5.7.16.2-011"]
def message (maxEntries : Option Nat) (u : FromUpperLayers) : Message :=
  { configId := u.configId, container := u.container, sessionStatus := u.session,
    bufferLevels := maxEntries.elim u.bufferLevels u.bufferLevels.take,
    playoutDelay := u.playoutDelay, sessions := u.sessions }

/-- The newest buffer level comes first and the configured number bounds the
list. -/
theorem buffer_levels_bounded (n : Nat) (u : FromUpperLayers) :
    (message (some n) u).bufferLevels.length ≤ n := by
  simp only [message, Option.elim_some, List.length_take]
  omega

@[req "REQ-38331-5.7.16.2-012" "REQ-38331-5.7.16.2-013" "REQ-38331-5.7.16.2-014"]
theorem upper_layer_values_copied (m : Option Nat) (u : FromUpperLayers) :
    (message m u).playoutDelay = u.playoutDelay ∧ (message m u).sessions = u.sessions :=
  ⟨rfl, rfl⟩

/-- With different reporting SRBs for the two kinds of report, two messages are
built. -/
@[req "REQ-38331-5.7.16.2-015"]
def split (differentSrbs : Bool) (m : Message) : List Message :=
  if differentSrbs then
    [{ m with bufferLevels := [], playoutDelay := none, sessions := [] },
      { m with container := none, sessionStatus := none }]
  else [m]

inductive Srb where
  | srb4
  | srb5
  deriving Repr, DecidableEq

inductive Handling where
  | segment (srb : Srb)
  | discard
  | submit (srb : Srb)
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.16.2-016" "REQ-38331-5.7.16.2-017" "REQ-38331-5.7.16.2-018"]
def transport (srb : Srb) (size maxSdu : Nat) (segmentationAllowed : Bool) : Handling :=
  if size ≤ maxSdu then .submit srb
  else if segmentationAllowed then .segment srb else .discard

@[req "REQ-38331-5.7.16.2-019" "REQ-38331-5.7.16.2-020" "REQ-38331-5.7.16.2-021"]
theorem transport_outcomes (srb : Srb) (size maxSdu : Nat) (a : Bool) :
    (size ≤ maxSdu → transport srb size maxSdu a = .submit srb) ∧
    (maxSdu < size → a = true → transport srb size maxSdu a = .segment srb) ∧
    (maxSdu < size → a = false → transport srb size maxSdu a = .discard) := by
  refine ⟨fun h => ?_, fun h k => ?_, fun h k => ?_⟩
  · simp [transport, h]
  · simp [transport, Nat.not_le.mpr h, k]
  · simp [transport, Nat.not_le.mpr h, k]

/-! ## Examples -/

#guard transport .srb5 10 5 false = .discard
#guard (message (some 2) { configId := 1, bufferLevels := [9, 8, 7] }).bufferLevels = [9, 8]

end FiveGLean.TS38331.AppLayerReport
