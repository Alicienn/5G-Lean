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

/-- A container not yet sent, unless its reporting is suspended, with the
configuration identity and session status. -/
@[req "REQ-38331-5.7.16.2-008" "REQ-38331-5.7.16.2-009" "REQ-38331-5.7.16.2-010"]
def appPart (suspended : Bool) (u : FromUpperLayers) : Message :=
  { configId := u.configId, container := if suspended then none else u.container,
    sessionStatus := u.session, bufferLevels := [], playoutDelay := none, sessions := [] }

/-- The RAN visible measurements: the buffer levels, newest first, up to the
configured number, the playout delay and the PDU sessions with their QoS
flows. -/
@[req "REQ-38331-5.7.16.2-011" "REQ-38331-5.7.16.2-012" "REQ-38331-5.7.16.2-013"
  "REQ-38331-5.7.16.2-014"]
def message (maxEntries : Option Nat) (suspended : Bool) (u : FromUpperLayers) : Message :=
  { appPart suspended u with
    bufferLevels := maxEntries.elim u.bufferLevels u.bufferLevels.take,
    playoutDelay := u.playoutDelay, sessions := u.sessions }

/-- The configured number bounds the buffer level list. -/
theorem buffer_levels_bounded (n : Nat) (s : Bool) (u : FromUpperLayers) :
    (message (some n) s u).bufferLevels.length ≤ n := by
  simp [message]
  omega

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

private def handle (srb : Srb) (size maxSdu : Nat) (segmentationAllowed : Bool) : Handling :=
  if size ≤ maxSdu then .submit srb
  else if segmentationAllowed then .segment srb else .discard

/-- A message for SRB4 larger than a PDCP SDU is segmented if
`rrc-SegAllowedSRB4` was received, else discarded. -/
@[req "REQ-38331-5.7.16.2-016" "REQ-38331-5.7.16.2-017" "REQ-38331-5.7.16.2-018"]
def transportSrb4 (size maxSdu : Nat) (segAllowedSrb4 : Bool) : Handling :=
  handle .srb4 size maxSdu segAllowedSrb4

/-- The same for SRB5 and `rrc-SegAllowedSRB5`. -/
@[req "REQ-38331-5.7.16.2-019" "REQ-38331-5.7.16.2-020" "REQ-38331-5.7.16.2-021"]
def transportSrb5 (size maxSdu : Nat) (segAllowedSrb5 : Bool) : Handling :=
  handle .srb5 size maxSdu segAllowedSrb5

theorem fits_is_submitted (size maxSdu : Nat) (a : Bool) (h : size ≤ maxSdu) :
    transportSrb4 size maxSdu a = .submit .srb4 := by
  simp [transportSrb4, handle, h]

/-! ## Examples -/

#guard transportSrb5 10 5 false = .discard
#guard (message (some 2) false { configId := 1, bufferLevels := [9, 8, 7] }).bufferLevels = [9, 8]

end FiveGLean.TS38331.AppLayerReport
