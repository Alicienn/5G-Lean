/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Transit

/-!
# TS 23.228 clause 4.22: Explicit Congestion Notification

Which nodes act as ECN endpoints towards a multimedia telephony terminal, how they negotiate ECN
and how congestion marks turn into rate adaptation. The client procedures themselves are those
of TS 26.114.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-- The IMS nodes that can terminate ECN. -/
inductive EcnNode where
  | ue | mgcfImMgw | ibcfTrGw | imsAlgAgw | mrfcMrfp | mscServer
  deriving DecidableEq, Repr

/-- The capabilities of a node with ECN support. A UE supporting multimedia telephony and ECN
follows TS 26.114; the other nodes act as ECN endpoints towards the terminal. -/
@[req "REQ-23228-4.22.1-001" "REQ-23228-4.22.2-001" "REQ-23228-4.22.2-002"
  "REQ-23228-4.22.6-001"]
structure EcnSupport where
  node : EcnNode
  /-- Client procedures of TS 26.114. -/
  ts26114 : Bool := true
  /-- The node terminates ECN as an endpoint. -/
  endpoint : Bool := true
  /-- Whether ECN may be used does not depend on the radio access technology of the client. -/
  ratAgnostic : Bool := true
  deriving DecidableEq, Repr

/-- The CS interworking nodes are endpoints that ignore the radio access technology; an
MSC Server enhanced for ICS or SRVCC applies the same procedures. -/
@[req "REQ-23228-4.22.7-001" "REQ-23228-4.22.2-003"]
def csInterworkingSupport (node : EcnNode) : EcnSupport := { node }

theorem msc_like_mgcf :
    (csInterworkingSupport .mscServer).endpoint = (csInterworkingSupport .mgcfImMgw).endpoint :=
  rfl

/-- ECN is negotiated in SDP only when it is known that the path towards the terminal handles
marked packets correctly. -/
@[req "REQ-23228-4.22.2-004"]
def negotiateTowardsTerminal (pathHandlesEcn : Bool) : Bool := pathHandlesEcn

/-- The IBCF/TrGW interworking with a network that may not handle ECN: it knows from local
configuration whether the remote network does, learns from the offer/answer whether the remote
entity supports ECN, and then negotiates ECN itself, terminating it towards the terminal. -/
structure BorderEcn where
  remoteNetworkOk : Bool
  remoteSupportsEcn : Bool
  deriving DecidableEq, Repr

/-- How the IBCF/TrGW treats ECN: transparently end to end, or terminating it towards the local
terminal. -/
inductive EcnMode where
  | transparent | terminate
  deriving DecidableEq, Repr

@[req "REQ-23228-4.22.3-001" "REQ-23228-4.22.3-002" "REQ-23228-4.22.3-003"
  "REQ-23228-4.22.3-004"]
def borderEcnMode (b : BorderEcn) : EcnMode :=
  if b.remoteNetworkOk && b.remoteSupportsEcn then .transparent else .terminate

theorem unsure_network_terminates (s : Bool) :
    borderEcnMode { remoteNetworkOk := false, remoteSupportsEcn := s } = .terminate := rfl

/-- When the IBCF/TrGW terminates ECN it negotiates it in SDP towards the capable terminal and
follows the TS 26.114 client procedures, ignoring the radio access technology. -/
@[req "REQ-23228-4.22.3-005" "REQ-23228-4.22.3-006" "REQ-23228-4.22.3-007"]
def borderSupport : EcnSupport := { node := .ibcfTrGw }

theorem border_is_endpoint : borderSupport.endpoint = true ∧ borderSupport.ratAgnostic = true :=
  ⟨rfl, rfl⟩

/-! ## Adaptation at an ECN endpoint -/

/-- What a media gateway does between a terminal and its remote side. -/
structure Gateway where
  /-- The codec mode the gateway itself prefers towards the terminal, e.g. after congestion. -/
  preferredMode : Option Nat := none
  transcoding : Bool := false
  deriving DecidableEq, Repr

/-- Congestion marks (ECN-CE) received from the terminal trigger a rate adaptation request
towards it, transcoding or not. -/
@[req "REQ-23228-4.22.2-006" "REQ-23228-4.22.3-008" "REQ-23228-4.22.5-005"]
def onCongestionMark (g : Gateway) (marked : Bool) (currentMode : Nat) : Option Nat :=
  if marked then some (g.preferredMode.getD (currentMode - 1)) else none

theorem marks_trigger_request (g : Gateway) (m : Nat) :
    (onCongestionMark g true m).isSome = true := rfl

/-- Adaptation requests of the other side towards the terminal: a gateway that only bridges
compatible codecs forwards them, and may replace the requested mode by a lower one that it
prefers. -/
@[req "REQ-23228-4.22.2-005" "REQ-23228-4.22.3-009" "REQ-23228-4.22.5-006"]
def forwardRequest (g : Gateway) (requested : Nat) : Nat :=
  match g.preferredMode with
  | some p => Nat.min p requested
  | none => requested

theorem forwarded_never_higher (g : Gateway) (r : Nat) : forwardRequest g r ≤ r := by
  unfold forwardRequest
  split
  · exact Nat.min_le_right _ _
  · exact Nat.le_refl _

/-- When the gateway transcodes it adapts the media itself on an adaptation request of the
terminal. -/
@[req "REQ-23228-4.22.2-007" "REQ-23228-4.22.3-010" "REQ-23228-4.22.5-007"]
def adaptBitrate (g : Gateway) (current requested : Nat) : Option Nat :=
  if g.transcoding then some (Nat.min current requested) else none

theorem no_local_adaptation_without_transcoding (g : Gateway) (c r : Nat)
    (h : g.transcoding = false) : adaptBitrate g c r = none := by
  simp [adaptBitrate, h]

/-! ## IMS-ALG and IMS-AGW -/

/-- The situation of the IMS access gateway. -/
structure AccessEcn where
  agwForwardsBits : Bool
  coreAndAccessOk : Bool
  deriving DecidableEq, Repr

/-- The P-CSCF must be able to refuse ECN in offer/answer when the AGW cannot forward the ECN
bits or the networks do not handle marked packets. -/
@[req "REQ-23228-4.22.5-001" "REQ-23228-4.22.5-002"]
def pcscfAllowsEcn (a : AccessEcn) : Bool := a.agwForwardsBits && a.coreAndAccessOk

theorem ecn_refused_without_forwarding (c : Bool) :
    pcscfAllowsEcn { agwForwardsBits := false, coreAndAccessOk := c } = false := rfl

/-- The IMS-ALG/AGW may terminate ECN itself when it cannot stay transparent, for instance after
a PS to CS access transfer, and then adapts rates end to end. -/
@[req "REQ-23228-4.22.5-003" "REQ-23228-4.22.5-004"]
def agwTerminates (transparentPossible : Bool) : EcnMode :=
  if transparentPossible then .transparent else .terminate

end FiveGLean.TS23228
