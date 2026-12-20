/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.LTS
import FiveGLean.TS38322.Pdu

/-!
# TS 38.322: transparent mode (clauses 4.2.1.1, 5.2.1)

A TM RLC entity is either transmitting or receiving (clause 4.2.1). The transmitting entity
queues RLC SDUs and submits a TMD PDU, equal to the SDU, to the lower layer at a transmission
opportunity (clause 4.2: "RLC PDUs are submitted to lower layer only when a transmission
opportunity has been notified"). It never segments: an SDU that does not fit in the grant
stays queued. The receiving entity delivers the PDU unchanged.

Re-establishment (5.1.2) and release (5.1.3) discard everything. A released entity ignores all
inputs.
-/

namespace FiveGLean.TS38322

open FiveGLean.Core

/-- Inputs of a transmitting TM RLC entity. -/
inductive TmTxIn where
  /-- An RLC SDU from the upper layer. -/
  | sdu (data : Bytes)
  /-- A transmission opportunity: the total size of the RLC PDU that can be submitted. -/
  | txOpp (grant : Nat)
  /-- Re-establishment requested by the upper layers (clause 5.1.2). -/
  | reestablish
  /-- Release requested by the upper layers (clause 5.1.3). -/
  | release
  deriving Repr, DecidableEq

/-- State of a transmitting TM RLC entity. -/
structure TmTxState where
  queue : List Bytes := []
  released : Bool := false
  deriving Repr, DecidableEq

/-- A TMD PDU submitted to the lower layer. -/
abbrev TmTxOut := Bytes

/-- The transmitting TM RLC entity. -/
def tmTx : Machine TmTxState TmTxIn TmTxOut where
  init := {}
  step s i :=
    if s.released then (s, []) else
    match i with
    | .sdu d => ({ s with queue := s.queue ++ [d] }, [])
    | .txOpp g =>
      match s.queue with
      | d :: q => if d.length ≤ g then ({ s with queue := q }, [encodeTmd d]) else (s, [])
      | [] => (s, [])
    | .reestablish => ({}, [])
    | .release => ({ released := true }, [])

/-- Inputs of a receiving TM RLC entity. -/
inductive TmRxIn where
  | pdu (bs : Bytes)
  | reestablish
  | release
  deriving Repr, DecidableEq

/-- The receiving TM RLC entity: the state is the `released` flag. -/
def tmRx : Machine Bool TmRxIn Bytes where
  init := false
  step s i :=
    if s then (s, []) else
    match i with
    | .pdu bs => (s, [decodeTmd bs])
    | .reestablish => (false, [])
    | .release => (true, [])

/-! ## Properties -/

/-- A TM entity does not segment and does not add a header: an SDU that is submitted is the
SDU as received from the upper layer. -/
@[req "REQ-38322-4.2.1.1.2-001" "REQ-38322-4.2.1.1.2-002" "REQ-38322-4.2.1.1.2-003"]
theorem tmTx_submits_sdu_unchanged (d : Bytes) (q : List Bytes) (g : Nat) (h : d.length ≤ g) :
    tmTx.step { queue := d :: q } (.txOpp g) = ({ queue := q }, [d]) := by
  simp [tmTx, h, encodeTmd]

/-- A TM entity never segments an SDU that exceeds the transmission opportunity: it stays
queued and no TMD PDU is submitted. -/
@[req "REQ-38322-4.2.1.1.2-002"]
theorem tmTx_no_segment_if_too_large (d : Bytes) (q : List Bytes) (g : Nat) (h : g < d.length) :
    tmTx.step { queue := d :: q } (.txOpp g) = ({ queue := d :: q }, []) := by
  have hn : ¬ d.length ≤ g := by omega
  simp [tmTx, hn]

/-- When submitting a new TMD PDU to lower layer, the transmitting TM entity submits the SDU
without any modification. -/
@[req "REQ-38322-5.2.1.1.1-001" "REQ-38322-5.2.1.1.1-002"]
theorem tmTx_new_tmd_unchanged (d : Bytes) (q : List Bytes) (g : Nat) (h : d.length ≤ g) :
    (tmTx.step { queue := d :: q } (.txOpp g)).2 = [d] := by
  simp [tmTx, h, encodeTmd]

/-- The receiving TM entity delivers the TMD PDU without modification. -/
@[req "REQ-38322-4.2.1.1.3-001" "REQ-38322-4.2.1.1.3-002" "REQ-38322-5.2.1.2.1-001"
  "REQ-38322-5.2.1.2.1-002"]
theorem tmRx_delivers_pdu_unchanged (bs : Bytes) : tmRx.step false (.pdu bs) = (false, [bs]) := rfl

/-- Re-establishment discards the queued SDUs and resets the transmitting TM entity. -/
@[req "REQ-38322-5.1.2-001" "REQ-38322-5.1.2-002" "REQ-38322-5.1.2-004"]
theorem tmTx_reestablish (s : TmTxState) (h : s.released = false) :
    tmTx.step s .reestablish = ({}, []) := by
  simp [tmTx, h]

/-- Release discards the queued SDUs and marks the transmitting TM entity released. -/
@[req "REQ-38322-5.1.3-001" "REQ-38322-5.1.3-002" "REQ-38322-5.1.3-003"]
theorem tmTx_release (s : TmTxState) (h : s.released = false) :
    tmTx.step s .release = ({ released := true }, []) := by
  simp [tmTx, h]

/-- A released transmitting TM entity ignores all subsequent inputs. -/
@[req "REQ-38322-5.1.3-003"]
theorem tmTx_released_ignores (s : TmTxState) (h : s.released = true) (i : TmTxIn) :
    tmTx.step s i = (s, []) := by
  simp [tmTx, h]

/-- Re-establishment resets the receiving TM entity. -/
theorem tmRx_reestablish : tmRx.step false .reestablish = (false, []) := rfl

/-- Release marks the receiving TM entity released. -/
theorem tmRx_release : tmRx.step false .release = (true, []) := rfl

end FiveGLean.TS38322
