/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.Architecture

/-!
# TS 38.305 clauses 6.4 and 6.5: transfer of LPP, SLPP and NRPPa PDUs

The AMF carries the PDUs between the LMF and the UE or the NG-RAN node, keeping no state: the
routing identifier in the message tells it which LMF to answer.

Main properties: `uplink_returns_to_lmf` (an answer that carries the routing identifier of the
request reaches the LMF that sent it), `nrppa_reply_to_lmf` and `feedback_needs_broadcast`
(a node gives broadcast feedback only for an LMF that sent it assistance information).
-/

namespace FiveGLean.TS38305.Transport

open FiveGLean.Spec

/-- The protocol carried. -/
inductive Protocol where
  | lpp
  | slpp
  | nrppa
  deriving DecidableEq, Repr

/-- A PDU with its LCS correlation identifier and the routing identifier of the LMF. -/
structure Envelope where
  protocol : Protocol
  routingId : Nat
  correlationId : Nat
  pdu : List UInt8
  deriving DecidableEq, Repr

/-- The LMF asks the AMF to transfer a PDU, naming itself and the correlation identifier. -/
def lmfSend (p : Protocol) (lmf corr : Nat) (pdu : List UInt8) : Envelope :=
  { protocol := p, routingId := lmf, correlationId := corr, pdu := pdu }

/-- The answer of the UE or of the node: its own PDU with the routing identifier it received.
The AMF sends it to the LMF indicated by that identifier. -/
def answerWith (received : Envelope) (pdu : List UInt8) : Envelope :=
  { received with pdu := pdu }

/-- The LMF an uplink message goes to. -/
def lmfOf (m : Envelope) : Nat := m.routingId

/-- The reply to a downlink LPP or SLPP message reaches the LMF that sent it, although the AMF
kept no state: it may treat the reply as a separate transfer. -/
@[req "REQ-38305-6.4.2-004" "REQ-38305-6.4.3-004"]
theorem uplink_returns_to_lmf (p : Protocol) (lmf corr : Nat) (dl ul : List UInt8) :
    lmfOf (answerWith (lmfSend p lmf corr dl) ul) = lmf := rfl

/-- The same for NRPPa, both for a UE and for a node. -/
@[req "REQ-38305-6.5.2-002" "REQ-38305-6.5.3-004" "REQ-38305-6.5.4-002"]
theorem nrppa_reply_to_lmf (lmf corr : Nat) (dl ul : List UInt8) :
    lmfOf (answerWith (lmfSend .nrppa lmf corr dl) ul) = lmf := rfl

/-- One direction of a PDU transfer: downlink from the LMF or uplink to it. -/
inductive Leg where
  | downlink
  | uplink
  deriving DecidableEq, Repr

/-- A transfer log is any sequence of legs: the two cases of a LPP or SLPP transfer may
occur separately, in either order, together and repeatedly. -/
@[req "REQ-38305-6.4.2-001" "REQ-38305-6.4.2-002" "REQ-38305-6.4.2-003" "REQ-38305-6.4.3-001"]
def validLog (_ : List Leg) : Bool := true

/-- Steps may be repeated and interleaved: appending to a valid log keeps it valid. -/
@[req "REQ-38305-6.4.3-002" "REQ-38305-6.4.3-003" "REQ-38305-6.5.2-001" "REQ-38305-6.5.3-003"]
theorem log_closed (a b : List Leg) : validLog (a ++ b) = true := rfl

/-- What a node communicates with its TRPs or TPs to configure them. -/
@[req "REQ-38305-6.5.3-001" "REQ-38305-6.5.3-002"]
structure TrpConfiguration where
  trpId : Nat
  config : List UInt8
  deriving DecidableEq, Repr

/-- A node with its TRP configurations, several per node. -/
def configureTrps (cfgs : List TrpConfiguration) (t : Nat) : Option (List UInt8) :=
  (cfgs.find? (·.trpId == t)).map (·.config)

/-! ## Feedback on broadcast assistance data (6.5.4) -/

/-- The LMFs whose assistance information a node received. -/
structure BroadcastNode where
  received : List Nat := []
  deriving Repr

/-- The node receives assistance information from an LMF. -/
def BroadcastNode.receive (n : BroadcastNode) (lmf : Nat) : BroadcastNode :=
  { received := lmf :: n.received }

/-- The node gives feedback to an LMF only if the delivery procedure has happened. -/
@[req "REQ-38305-6.5.4-001"]
def BroadcastNode.feedback (n : BroadcastNode) (lmf : Nat) (corr : Nat) (report : List UInt8) :
    Option Envelope :=
  if lmf ∈ n.received then some (lmfSend .nrppa lmf corr report) else none

/-- No feedback without a previous delivery. -/
theorem feedback_needs_broadcast (n : BroadcastNode) (l c : Nat) (r : List UInt8) (e : Envelope)
    (h : n.feedback l c r = some e) : l ∈ n.received := by
  simp only [BroadcastNode.feedback] at h
  split at h
  · assumption
  · simp at h

/-- After a delivery, the feedback goes back to that LMF. -/
theorem feedback_after_receive (n : BroadcastNode) (l c : Nat) (r : List UInt8) :
    (n.receive l).feedback l c r = some (lmfSend .nrppa l c r) := by
  simp [BroadcastNode.receive, BroadcastNode.feedback]

end FiveGLean.TS38305.Transport
