/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: N2 bindings, slice authentication, and N3 transfer

A small executable model for UE-specific N2 transport bindings, per-slice
authentication results, and CIoT N3 transfer eligibility. External NGAP, EAP,
AAA, NAS, and PDU-session messages are represented by state changes and events.
-/

namespace FiveGLean.TS23502

open FiveGLean.Spec

/-- UE identity used as the key in the AMF's per-UE binding table. -/
abbrev UeId := Nat

/-- Identifier of an available N2 transport network layer association. -/
abbrev TnlaId := Nat

/-- One UE's selected NGAP UE-TNLA binding. -/
abbrev Binding := UeId × TnlaId

/-- Replace the binding for a UE with the selected association. -/
@[req "REQ-23502-4.2.7.2.1-001" "REQ-23502-4.2.7.2.1-003"
  "REQ-23502-4.2.7.2.2-001" "REQ-23502-4.2.7.2.3-001"]
def bindUE (bindings : List Binding) (ue : UeId) (tnla : TnlaId) : List Binding :=
  (bindings.filter fun b => b.1 != ue) ++ [(ue, tnla)]

/-- Remove the UE-specific N2 binding while leaving other UE bindings intact. -/
@[req "REQ-23502-4.2.7.2.5-001"]
def releaseBinding (bindings : List Binding) (ue : UeId) : List Binding :=
  bindings.filter fun b => b.1 != ue

/-- A binding re-establishment request names the UE and its replacement TNLA. -/
structure RebindRequest where
  ue : UeId
  newTnla : TnlaId
  deriving DecidableEq, Repr

/-- Apply an AMF-directed rebind to one UE. -/
@[req "REQ-23502-4.2.7.2.1-002" "REQ-23502-4.2.7.2.4-001" "REQ-23502-4.2.7.2.4-002"
  "REQ-23502-4.2.7.2.4-003" "REQ-23502-4.2.7.2.4-004"]
def rebind (bindings : List Binding) (request : RebindRequest) : List Binding :=
  bindUE bindings request.ue request.newTnla

/-- Rebinding leaves exactly one entry for the selected UE. -/
theorem bindUE_unique (bs : List Binding) (u : UeId) (t : TnlaId) :
    (bindUE bs u t).filter (fun b => b.1 == u) = [(u, t)] := by
  simp [bindUE]

/-- Per-UE service state retained when an N2 association is released after an
AMF failure or planned unavailability. -/
structure UeServiceState where
  cmConnected : Bool
  n3InterfaceActive : Bool
  deriving DecidableEq, Repr

/-- AMF failure removes each affected UE's N2 binding while preserving the UE
connection-management and N3 state represented by the context. -/
def handleAmfFailure (bindings : List Binding) (ue : UeId)
    (service : UeServiceState) : List Binding × UeServiceState :=
  (releaseBinding bindings ue, service)

/-- AMF failure does not alter the represented CM or N3 state. -/
theorem handleAmfFailure_preserves_service (bindings : List Binding) (ue : UeId)
    (service : UeServiceState) :
    (handleAmfFailure bindings ue service).2 = service := by
  rfl

/-- An abstract S-NSSAI key. -/
abbrev Snssai := Nat

/-- Result of slice-specific authentication and authorization. -/
inductive AuthResult where
  | success
  | failure
  deriving DecidableEq, Repr

/-- Stored authentication outcome for one S-NSSAI. -/
abbrev SliceResult := Snssai × AuthResult

/-- Store or replace the EAP outcome for one slice. -/
@[req "REQ-23502-4.2.9.2-007"]
def storeSliceResult (results : List SliceResult) (sn : Snssai)
    (result : AuthResult) : List SliceResult :=
  (results.filter fun r => r.1 != sn) ++ [(sn, result)]

/-- A slice authentication request is permitted for an in-scope slice. -/
@[req "REQ-23502-4.2.9.1-001" "REQ-23502-4.2.9.2-001"]
def shouldAuthenticate (required : Bool) (triggered : Bool) : Bool :=
  required && triggered

/-- Whether a previously authenticated slice can be skipped on a second access. -/
@[req "REQ-23502-4.2.9.2-002" "REQ-23502-4.2.9.2-003"]
def maySkipSecondAccess (previous : AuthResult) (policyAllowsSkip : Bool) : Bool :=
  policyAllowsSkip && previous == .success

/-- AMF action after a failed slice authentication. -/
inductive AuthFailureAction where
  | retain
  | releaseSessions
  | deregister
  deriving DecidableEq, Repr

/-- Select the failure action from whether failed slices have sessions and
whether all allowed/requested slices failed without a default slice. -/
@[req "REQ-23502-4.2.9.2-008" "REQ-23502-4.2.9.2-009"
  "REQ-23502-4.2.9.4-003" "REQ-23502-4.2.9.4-004"]
def authFailureAction (hasAssociatedSessions allSlicesFailedNoDefault : Bool) :
    AuthFailureAction :=
  if allSlicesFailedNoDefault then .deregister
  else if hasAssociatedSessions then .releaseSessions
  else .retain

/-- Revoke a slice's result from the UE context. -/
@[req "REQ-23502-4.2.9.3-002" "REQ-23502-4.2.9.4-005"]
def revokeSlice (results : List SliceResult) (sn : Snssai) : List SliceResult :=
  results.filter fun r => r.1 != sn

/-- A replacement default slice may be admitted if it does not have a
previous failure on this access. -/
@[req "REQ-23502-4.2.9.4-002"]
def canUseDefaultSlice (existsDefault previousFailed : Bool) : Bool :=
  existsDefault && !previousFailed

/-- AMF allocation change can be requested during a UE configuration update. -/
@[req "REQ-23502-4.2.9.4-001"]
def configurationUpdateRequestsRegistration (needsAmfReallocation : Bool) : Bool :=
  needsAmfReallocation

/-- A PDU session identifier in the small N3 transfer model. -/
abbrev N2PduSession := Nat

/-- Access radio type for the active-user-plane cap. -/
inductive RatType where
  | other
  | nbIot
  deriving DecidableEq, Repr

/-- UE and AMF negotiated N3 together with control-plane CIoT operation. -/
structure N3Negotiation where
  n3Supported : Bool
  cpCiotSupported : Bool
  deriving DecidableEq, Repr

/-- A session's control-plane-only restriction. -/
structure SessionPolicy where
  session : N2PduSession
  controlPlaneOnly : Bool
  deriving DecidableEq, Repr

/-- Check if a session can be requested for N3 transfer. -/
@[req "REQ-23502-4.2.10.1-001" "REQ-23502-4.2.10.1-003"
  "REQ-23502-4.2.10.1-006" "REQ-23502-4.2.10.2-001"]
def sessionMayUseN3 (negotiation : N3Negotiation) (p : SessionPolicy) : Bool :=
  negotiation.n3Supported && negotiation.cpCiotSupported && !p.controlPlaneOnly

/-- UE connection management state. -/
inductive CmState where
  | idle
  | connected
  deriving DecidableEq, Repr

/-- Both UE- and SMF-triggered procedures accept either CM state. -/
@[req "REQ-23502-4.2.10.1-002" "REQ-23502-4.2.10.2-002"]
def procedureMayStart (_state : CmState) : Bool := true

/-- The UE may select a bounded list of sessions; NB-IoT permits at most two. -/
@[req "REQ-23502-4.2.10.1-004"]
def validActivationCount (rat : RatType) (activeCount : Nat) : Bool :=
  match rat with
  | .other => true
  | .nbIot => activeCount ≤ 2

/-- AMF accepts activation only when the NB-IoT active-session cap is not
already exhausted. -/
@[req "REQ-23502-4.2.10.1-007" "REQ-23502-4.2.10.2-003"]
def amfMayActivate (rat : RatType) (activeCount : Nat) : Bool :=
  validActivationCount rat activeCount

/-- Once N3 transfer is established, data uses user-plane radio bearers. -/
@[req "REQ-23502-4.2.10.2-004"]
def dataUsesUserPlaneBearers (n3Established : Bool) : Bool := n3Established

/-- UE radio capability information received earlier may be carried in the
AMF's capability-match request. -/
@[req "REQ-23502-4.2.8-002"]
def capabilityMatchIncludesPriorInfo (hasPreviouslyReceivedInfo : Bool) : Bool :=
  hasPreviouslyReceivedInfo

/-- The AMF sends a capability-match request when more radio capability
information is required. -/
@[req "REQ-23502-4.2.8-001"]
def shouldSendCapabilityMatchRequest (needsMoreInformation : Bool) : Bool :=
  needsMoreInformation

end FiveGLean.TS23502
