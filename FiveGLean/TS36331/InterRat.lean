/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.4.4 to 5.4.6: CDMA2000 tunnelling and cell change order

The stateless parts of inter-RAT mobility. Handover to and mobility from
E-UTRA (clauses 5.4.2 and 5.4.3) are part of the UE state machine
(`FiveGLean.TS36331.UE`).
-/

namespace FiveGLean.TS36331

open FiveGLean.Spec

/-- `cdma2000-Type`. -/
inductive Cdma2000Type where
  | oneXRtt
  | hrpd
  deriving Repr, DecidableEq

/-- The fields of `HandoverFromEUTRAPreparationRequest` read by the model. -/
structure PreparationRequest where
  type : Cdma2000Type
  dualRxTxRedirect : Bool := false
  concurrentHrpd : Option Bool := none
  deriving Repr, DecidableEq

/-- What the UE forwards to the CDMA2000 upper layers. -/
inductive CdmaForward where
  | redirect
  | prepare (type : Cdma2000Type) (randAndMobilityParameters concurrentHrpd : Bool)
  deriving Repr, DecidableEq

/-- Handling of the preparation request (clause 5.4.4.3). -/
@[req "REQ-36331-5.4.4.3-002" "REQ-36331-5.4.4.3-004" "REQ-36331-5.4.4.3-005"
  "REQ-36331-5.4.4.3-007"]
def onPreparationRequest (m : PreparationRequest) : CdmaForward :=
  if m.dualRxTxRedirect then .redirect
  else .prepare m.type (m.type == .oneXRtt) (m.concurrentHrpd.getD false)

/-- `ULHandoverPreparationTransfer`: the MEID is included for 1xRTT only. -/
structure UlPreparationTransfer where
  type : Cdma2000Type
  dedicatedInfo : List UInt8
  meid : Option Nat
  deriving Repr, DecidableEq

/-- Content of `ULHandoverPreparationTransfer` (clause 5.4.5.3). -/
@[req "REQ-36331-5.4.5.3-002" "REQ-36331-5.4.5.3-003"]
def ulPreparationTransfer (type : Cdma2000Type) (info : List UInt8) (meid : Nat) :
    UlPreparationTransfer :=
  { type, dedicatedInfo := info, meid := if type == .oneXRtt then some meid else none }

/-- The MEID is present exactly for 1xRTT. -/
theorem meid_iff_oneXRtt (t : Cdma2000Type) (i : List UInt8) (m : Nat) :
    (ulPreparationTransfer t i m).meid.isSome = true ↔ t = .oneXRtt := by
  cases t <;> simp [ulPreparationTransfer]

/-- Outcome of an inter-RAT cell change order to E-UTRAN. -/
inductive CellChangeOutcome where
  | succeeded
  | failed
  deriving Repr, DecidableEq

/-- The order succeeds when the RRC connection is set up, and fails when its
establishment fails (clause 5.4.6.3). -/
@[req "REQ-36331-5.4.6.3-001" "REQ-36331-5.4.6.3-003"]
def cellChangeOutcome (connectionSetUp : Bool) : CellChangeOutcome :=
  if connectionSetUp then .succeeded else .failed

end FiveGLean.TS36331
