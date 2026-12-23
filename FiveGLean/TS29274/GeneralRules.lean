/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.ControlPolicy
import FiveGLean.TS29274.Cause

/-!
# General rules of clauses 4, 5, 6, 9, 10, 11, 12 and the annexes

Protocol stack, message kinds, optional elements of rejection responses,
fragmentation, features, the lists of clause 12.3.9.3.2 and the backward
compatibility guidelines of Annex A. Statements that only explain or motivate
are waived in `docs/TS29274-waivers.md`.
-/

namespace FiveGLean.TS29274.GeneralRules

open FiveGLean.Spec FiveGLean.TS29274

/-! ## Protocol stack and message kinds (clause 4.2) -/

/-- Kinds of message. -/
inductive Kind where
  | command | request | triggered | triggeredReply | failureIndication
  deriving DecidableEq, Repr

/-- A request is usually initial but may be triggered by a command; a triggered
reply may answer a triggered message. -/
@[req "REQ-29274-4.2.0-002" "REQ-29274-4.2.0-003"]
def mayAnswer : Kind → Kind → Bool
  | .triggeredReply, .triggered | .request, .command | .triggered, .request
  | .failureIndication, .command => true
  | _, _ => false

/-- Piggybacking on a triggered response is used only when both peers support
it. -/
def maySendPiggybacked (local_ peer : Bool) : Bool := local_ && peer

/-- A Downlink Data Notification Failure Indication of a restoration goes to the
address the MME is told. -/
def failureIndicationDestination (restoration : Bool) (usual restored : Nat) : Nat :=
  if restoration then restored else usual

/-! ## Optional elements of responses (clause 6.1.1) -/

/-- Errors of elements embedded in a grouped one follow clause 7.7. -/
def groupedRejected (cause : Nat) (elements : List Nat) : List Nat :=
  if cause = CauseValue.contextNotFound then [] else elements

/-- Rejections may carry an F-Cause, an SRVCC cause, a back-off time or the
UE identities. -/
def mayAdd (rejected : Bool) (extra : List Nat) : List Nat := if rejected then extra else []

/-- A Context Response with "P-TMSI Signature mismatch" should include the IMSI,
unless the UE is emergency or RLOS attached without a UICC. -/
@[req "REQ-29274-6.1.1-026"]
def includeImsi (signatureMismatch uiccless : Bool) : Bool := signatureMismatch && !uiccless

/-! ## Update Bearer direction and the control plane only case -/

/-- In an inter MME relocation to an MME supporting only control plane CIoT, the
target indicates control plane only. -/
def controlPlaneOnly (sourceSet targetCpOnly : Bool) : Bool := sourceSet || targetCpOnly

/-! ## Fragmentation (clause 10.2) -/

/-- Fragmentation is avoided when the message fits the path MTU. -/
def needsFragmentation (length pathMtu : Nat) : Bool := decide (pathMtu < length)

/-! ## Features (clause 11) -/

/-- Scope of a feature. -/
inductive FeatureScope where
  | node | ue | pdnConnection
  deriving DecidableEq, Repr

/-- A new message, or an existing one on a new interface, is a feature; features
are independent of each other. -/
@[req "REQ-29274-11.1.2-002"]
def isFeature (newMessage newInterface : Bool) : Bool := newMessage || newInterface

/-- Support is declared per interface. -/
@[req "REQ-29274-11.1.2-004"]
def supports (declared : List (Nat × Nat)) (iface feature : Nat) : Bool :=
  declared.contains (iface, feature)

/-! ## Message prioritisation lists (clause 12.3.9.3.2) -/

/-- The categories are applied to the messages a node sends; a new message is
put in the category of its procedure. -/
def rankOf (message : String) : Nat :=
  ((LoadControl.category? message).map LoadControl.Category.rank).getD
    LoadControl.Category.newBearer.rank

/-- Overload control may be used on the 3GPP and non-3GPP interfaces between the
nodes of clause 12.3.1. -/
@[req "REQ-29274-12.3.2-001"]
def overloadInterfaceOk (a b : ControlPolicy.Node) : Bool := ControlPolicy.overloadFlows a b

/-- The number of overload information instances is limited. -/
def overloadInstances {α : Type} (l : List α) : List α := l.take 11

theorem overloadInstances_le {α : Type} (l : List α) : (overloadInstances l).length ≤ 11 := by
  simp [overloadInstances, Nat.min_le_left]

/-! ## Synchronisation (clause 13) -/

/-- The entities of the procedures are NTP synchronised; the second procedure
may cross PLMNs when operators allow. -/
@[req "REQ-29274-13.3.1-002"]
def mayUseAcrossPlmn (synchronised samePlmn allowed : Bool) : Bool :=
  synchronised && (samePlmn || allowed)

/-! ## Backward compatibility of messages (Annex A) -/

/-- Presence class of an element added or changed. -/
inductive Added where
  | mandatory | conditional | conditionalOptional | optional
  deriving DecidableEq, Repr

/-- Only optional and conditional-optional elements are added; new conditions
bind the sender, not the receiver. -/
@[req "REQ-29274-A-002" "REQ-29274-A-003" "REQ-29274-A-004"]
def mayBeAdded : Added → Bool
  | .conditionalOptional | .optional => true
  | _ => false

/-- A receiver requires only what was required before. -/
@[req "REQ-29274-A-007"]
def receiverRequires (old _added : Bool) : Bool := old

theorem receiver_unaffected (old a b : Bool) : receiverRequires old a = receiverRequires old b := rfl

/-! ## Transparent containers and cause mapping (Annexes B to E) -/

/-- NAS detach type when the last PDN connection is released. -/
inductive DetachType where
  | reattachRequired | reattachNotRequired
  deriving DecidableEq, Repr

/-- "Reactivation requested" maps to re-attach required. -/
@[req "REQ-29274-C-002" "REQ-29274-C-003"]
def detachType (reactivationRequested : Bool) : DetachType :=
  if reactivationRequested then .reattachRequired else .reattachNotRequired

end FiveGLean.TS29274.GeneralRules
