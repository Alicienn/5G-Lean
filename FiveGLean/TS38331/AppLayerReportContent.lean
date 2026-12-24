/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.SmallProcedures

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

inductive Srb where
  | srb4
  | srb5
  deriving Repr, DecidableEq

/-- With `reportingSRB` and `ran-VisibleReportingSRB`, each SRB4 when absent,
naming different SRBs, the two kinds of report go in two messages. -/
@[req "REQ-38331-5.7.16.2-015"]
def split (reporting ranVisible : Option Srb) (m : Message) : List Message :=
  if reporting.getD .srb4 ≠ ranVisible.getD .srb4 then
    [{ m with bufferLevels := [], playoutDelay := none, sessions := [] },
      { m with container := none, sessionStatus := none }]
  else [m]

inductive Handling (α : Type) where
  /-- The uplink segment transfer of clause 5.7.7. -/
  | segment (srb : Srb) (segments : Option (List (SmallProc.Segment (List α))))
  | discard
  | submit (srb : Srb)
  deriving Repr, DecidableEq

private def handle {α : Type} (srb : Srb) (maxSdu : Nat) (h : 0 < maxSdu)
    (segmentationAllowed : Bool) (message : List α) : Handling α :=
  if message.length ≤ maxSdu then .submit srb
  else if segmentationAllowed then
    .segment srb (SmallProc.transferUl maxSdu h none message)
  else .discard

/-- A message for SRB4 larger than a PDCP SDU is segmented if
`rrc-SegAllowedSRB4` was received, else discarded. -/
@[req "REQ-38331-5.7.16.2-016" "REQ-38331-5.7.16.2-017" "REQ-38331-5.7.16.2-018"]
def transportSrb4 {α : Type} (maxSdu : Nat) (h : 0 < maxSdu) (segAllowedSrb4 : Bool)
    (message : List α) : Handling α :=
  handle .srb4 maxSdu h segAllowedSrb4 message

/-- The same for SRB5 and `rrc-SegAllowedSRB5`. -/
@[req "REQ-38331-5.7.16.2-019" "REQ-38331-5.7.16.2-020" "REQ-38331-5.7.16.2-021"]
def transportSrb5 {α : Type} (maxSdu : Nat) (h : 0 < maxSdu) (segAllowedSrb5 : Bool)
    (message : List α) : Handling α :=
  handle .srb5 maxSdu h segAllowedSrb5 message

theorem fits_is_submitted {α : Type} (maxSdu : Nat) (h : 0 < maxSdu) (a : Bool)
    (message : List α) (k : message.length ≤ maxSdu) :
    transportSrb4 maxSdu h a message = .submit .srb4 := by
  simp [transportSrb4, handle, k]

/-! ## Examples -/

#guard transportSrb5 1 (by decide) false [1, 2] = .discard
#guard (message (some 2) false { configId := 1, bufferLevels := [9, 8, 7] }).bufferLevels = [9, 8]

end FiveGLean.TS38331.AppLayerReport
