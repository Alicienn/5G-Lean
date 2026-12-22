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

/-- GTPv2-C runs over UDP, IP and a layer 2 and 1 of the operator's choice. -/
@[req "REQ-29274-4.2.0-001" "REQ-29274-9-001"]
def protocolStack : List String := ["GTPv2-C", "UDP", "IP", "L2", "L1"]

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
@[req "REQ-29274-4.2.0-004"]
def maySendPiggybacked (local_ peer : Bool) : Bool := local_ && peer

/-- A Downlink Data Notification Failure Indication of a restoration goes to the
address the MME is told. -/
@[req "REQ-29274-4.2.2.1-006"]
def failureIndicationDestination (restoration : Bool) (usual restored : Nat) : Nat :=
  if restoration then restored else usual

/-- The sequence number of a Version Not Supported Indication is arbitrary and
ignored. -/
@[req "REQ-29274-5.3-003"]
def versionNotSupportedMatches (_sent _received : Nat) : Bool := true

/-! ## Optional elements of responses (clause 6.1.1) -/

/-- Errors of elements embedded in a grouped one follow clause 7.7. -/
@[req "REQ-29274-6.1.1-017" "REQ-29274-6.1.1-029"]
def groupedRejected (cause : Nat) (elements : List Nat) : List Nat :=
  if cause = CauseValue.contextNotFound then [] else elements

/-- Rejections may carry an F-Cause, an SRVCC cause, a back-off time or the
UE identities. -/
@[req "REQ-29274-6.1.1-020" "REQ-29274-6.1.1-021" "REQ-29274-6.1.1-023"
  "REQ-29274-6.1.1-024"]
def mayAdd (rejected : Bool) (extra : List Nat) : List Nat := if rejected then extra else []

/-- A Downlink Data Notification Acknowledge, successful or not, may carry the
throttling element and the IMSI; bearer responses carry the RAN/NAS cause when
their conditions say. -/
@[req "REQ-29274-6.1.1-022" "REQ-29274-6.1.1-027" "REQ-29274-6.1.1-028"]
def acknowledgeExtras (throttling imsi : Option Nat) : List Nat := throttling.toList ++ imsi.toList

/-- A Context Response with "P-TMSI Signature mismatch" should include the IMSI,
unless the UE is emergency or RLOS attached without a UICC. -/
@[req "REQ-29274-6.1.1-026"]
def includeImsi (signatureMismatch uiccless : Bool) : Bool := signatureMismatch && !uiccless

/-! ## Update Bearer direction and the control plane only case -/

/-- Update Bearer Request goes from the PGW towards the MME, TWAN or ePDG. -/
@[req "REQ-29274-7.2.15-001"]
def updateBearerPath : List String := ["PGW to SGW", "SGW to MME/S4-SGSN", "PGW to TWAN/ePDG"]

/-- In an inter MME relocation to an MME supporting only control plane CIoT, the
target indicates control plane only. -/
@[req "REQ-29274-7.2.1-287"]
def controlPlaneOnly (sourceSet targetCpOnly : Bool) : Bool := sourceSet || targetCpOnly

/-! ## Fragmentation (clause 10.2) -/

/-- Fragmentation is avoided when the message fits the path MTU. -/
@[req "REQ-29274-10.2-002" "REQ-29274-10.2-003" "REQ-29274-10.2-004"]
def needsFragmentation (length pathMtu : Nat) : Bool := decide (pathMtu < length)

/-! ## Features (clause 11) -/

/-- Scope of a feature. -/
inductive FeatureScope where
  | node | ue | pdnConnection
  deriving DecidableEq, Repr

/-- A new message, or an existing one on a new interface, is a feature; features
are independent of each other. -/
@[req "REQ-29274-11.1.1-003" "REQ-29274-11.1.2-002" "REQ-29274-11.1.2-003"]
def isFeature (newMessage newInterface : Bool) : Bool := newMessage || newInterface

/-- Support is declared per interface. -/
@[req "REQ-29274-11.1.2-004"]
def supports (declared : List (Nat × Nat)) (iface feature : Nat) : Bool :=
  declared.contains (iface, feature)

/-! ## Message prioritisation lists (clause 12.3.9.3.2) -/

/-- The categories are applied to the messages a node sends; a new message is
put in the category of its procedure. -/
@[req "REQ-29274-12.3.9.3.2-007" "REQ-29274-12.3.9.3.2-016" "REQ-29274-12.3.9.3.2-022"]
def rankOf (message : String) : Nat :=
  ((LoadControl.category? message).map LoadControl.Category.rank).getD
    LoadControl.Category.newBearer.rank

/-- The release messages. -/
@[req "REQ-29274-12.3.9.3.2-011" "REQ-29274-12.3.9.3.2-012"]
def releaseMessages : List String :=
  ["Delete Bearer Command", "Delete Indirect Data Forwarding Tunnel Request"]

/-- The messages of the miscellaneous procedures. -/
@[req "REQ-29274-12.3.9.3.2-018" "REQ-29274-12.3.9.3.2-019" "REQ-29274-12.3.9.3.2-020"
  "REQ-29274-12.3.9.3.2-021"]
def miscellaneousMessages : List String :=
  ["Modify Bearer Request", "Change Notification Request", "Suspend Notification",
    "Resume Notification"]

/-- The messages requesting new resources. -/
@[req "REQ-29274-12.3.9.3.2-026" "REQ-29274-12.3.9.3.2-027" "REQ-29274-12.3.9.3.2-028"
  "REQ-29274-12.3.9.3.2-029"]
def newResourceMessages : List String :=
  ["Create Bearer Request", "Update Bearer Request", "Bearer Resource Command",
    "Modify Bearer Command"]

/-- Creating a forwarding tunnel is in the same category. -/
@[req "REQ-29274-12.3.9.3.2-030"]
def forwardingTunnelMessages : List String := ["Create Indirect Data Forwarding Tunnel Request"]

/-- Overload control may be used on the 3GPP and non-3GPP interfaces between the
nodes of clause 12.3.1. -/
@[req "REQ-29274-12.3.2-001"]
def overloadInterfaceOk (a b : ControlPolicy.Node) : Bool := ControlPolicy.overloadFlows a b

/-- The number of overload information instances is limited. -/
@[req "REQ-29274-12.3.5.3-003"]
def overloadInstances {α : Type} (l : List α) : List α := l.take 11

theorem overloadInstances_le {α : Type} (l : List α) : (overloadInstances l).length ≤ 11 := by
  simp [overloadInstances, Nat.min_le_left]

/-! ## Synchronisation (clause 13) -/

/-- The entities of the procedures are NTP synchronised; the second procedure
may cross PLMNs when operators allow. -/
@[req "REQ-29274-13.2.1-001" "REQ-29274-13.3.1-001" "REQ-29274-13.3.1-002"]
def mayUseAcrossPlmn (synchronised samePlmn allowed : Bool) : Bool :=
  synchronised && (samePlmn || allowed)

/-! ## Backward compatibility of messages (Annex A) -/

/-- Presence class of an element added or changed. -/
inductive Added where
  | mandatory | conditional | conditionalOptional | optional
  deriving DecidableEq, Repr

/-- Only optional and conditional-optional elements are added; new conditions
bind the sender, not the receiver. -/
@[req "REQ-29274-A-001" "REQ-29274-A-002" "REQ-29274-A-003" "REQ-29274-A-004"]
def mayBeAdded : Added → Bool
  | .conditionalOptional | .optional => true
  | _ => false

/-- A receiver requires only what was required before. -/
@[req "REQ-29274-A-005" "REQ-29274-A-006" "REQ-29274-A-007" "REQ-29274-A-008"]
def receiverRequires (old _added : Bool) : Bool := old

/-- Existing conditional elements stay conditional. -/
@[req "REQ-29274-A-009"]
def keptPresence (p : Added) : Added := p

theorem receiver_unaffected (old a b : Bool) : receiverRequires old a = receiverRequires old b := rfl

/-! ## Transparent containers and cause mapping (Annexes B to E) -/

/-- A transparent container is coded by the types of the target system, not as
an octet string. -/
@[req "REQ-29274-B.2-001" "REQ-29274-B.2-002"]
def containerBody (targetSystemEncoding : List UInt8) : List UInt8 := targetSystemEncoding

/-- NAS detach type when the last PDN connection is released. -/
inductive DetachType where
  | reattachRequired | reattachNotRequired
  deriving DecidableEq, Repr

/-- "Reactivation requested" maps to re-attach required. -/
@[req "REQ-29274-C-001" "REQ-29274-C-002" "REQ-29274-C-003" "REQ-29274-E-001"]
def detachType (reactivationRequested : Bool) : DetachType :=
  if reactivationRequested then .reattachRequired else .reattachNotRequired

/-- An overloaded MME or SGSN may drop incoming RIM messages. -/
@[req "REQ-29274-D.2-001"]
def mayDropRim (overloaded : Bool) : Bool := overloaded

end FiveGLean.TS29274.GeneralRules
