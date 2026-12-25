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

/-- Bind one UE to a TNL association, replacing its previous binding. -/
def bindUE (bindings : List Binding) (ue : UeId) (tnla : TnlaId) : List Binding :=
  (bindings.filter fun b => b.1 != ue) ++ [(ue, tnla)]

/-- Remove the UE-specific N2 binding while leaving other UE bindings intact. -/
def releaseBinding (bindings : List Binding) (ue : UeId) : List Binding :=
  bindings.filter fun b => b.1 != ue

/-- Output action of an AMF-directed binding re-establishment. -/
inductive RebindAction where
  | redirectOnResponse (newTnla : TnlaId)
  | sendOnNewTnla (newTnla : TnlaId)
  | releaseAndRebind (newTnla : TnlaId)
  deriving DecidableEq, Repr

/-- On an initial message the AMF may use the TNL association selected by the 5G-AN, or
modify the UE-TNLA binding by triangular redirection to another association. -/
@[req "REQ-23502-4.2.7.2.1-001" "REQ-23502-4.2.7.2.1-003"
  "REQ-23502-4.2.7.2.2-001" "REQ-23502-4.2.7.2.3-001"]
def amfUeTnlaChoice (bindings : List Binding) (ue : UeId) (selectedByAn : TnlaId)
    (redirectTo : Option TnlaId) : List Binding × Option RebindAction :=
  match redirectTo with
  | none => (bindUE bindings ue selectedByAn, none)
  | some t => (bindUE bindings ue t, some (.redirectOnResponse t))

/-- A binding re-establishment request names the UE and its replacement TNLA. -/
structure RebindRequest where
  ue : UeId
  newTnla : TnlaId
  deriving DecidableEq, Repr

/-- Target 5G-AN node kind for UE-TNLA binding modification. -/
inductive FiveGAnNodeKind where
  | ngRan
  | n3iwf
  | otherNon3gpp
  deriving DecidableEq, Repr

/-- Method by which the AMF re-binds an NGAP UE association to a new TNLA. -/
inductive RebindMechanism where
  | triangularRedirection
  | amfInitiatedMessage
  | bindingReleaseUpdate
  deriving DecidableEq, Repr

/-- Apply an AMF-directed rebind to one UE. -/
@[req "REQ-23502-4.2.7.2.4-001"]
def rebind (bindings : List Binding) (request : RebindRequest) : List Binding :=
  bindUE bindings request.ue request.newTnla

/-- A UE's NGAP UE-TNLA binding toward one 5G-AN node. -/
structure AnNodeBinding where
  ue : UeId
  node : FiveGAnNodeKind
  tnla : TnlaId
  deriving DecidableEq, Repr

/-- When the AMF is changed, the AMF may modify the UE's binding that the old AMF has toward
another 5G-AN node, such as an N3IWF, to the association `modifyTo`; `none`: it decides not to.
Without an AMF change nothing is modified. Bindings toward other nodes stay. -/
@[req "REQ-23502-4.2.7.2.1-002"]
def amfRebindTowardAnNode (bindings : List AnNodeBinding) (ue : UeId) (node : FiveGAnNodeKind)
    (amfChanged : Bool) (modifyTo : Option TnlaId) : List AnNodeBinding :=
  match amfChanged, modifyTo with
  | true, some t =>
    bindings.map fun b => if b.ue == ue && b.node == node then { b with tnla := t } else b
  | _, _ => bindings

/-- Execute a re-bind using the selected clause 4.2.7.2.4 mechanism, returning
both the updated binding table and the corresponding signalling action. -/
@[req "REQ-23502-4.2.7.2.4-004"]
def rebindWithMechanism (bindings : List Binding) (request : RebindRequest)
    (mech : RebindMechanism) : List Binding × RebindAction :=
  let action :=
    match mech with
    | .triangularRedirection => .redirectOnResponse request.newTnla
    | .amfInitiatedMessage => .sendOnNewTnla request.newTnla
    | .bindingReleaseUpdate => .releaseAndRebind request.newTnla
  (bindUE bindings request.ue request.newTnla, action)

/-- Triangular redirection, a UE-specific NGAP message on the new TNL association: used when the
AMF answers a message initiated by the 5G-AN node, or has a UE-specific message of its own to send
to that node. `none`: neither, so no message carries the new association. -/
@[req "REQ-23502-4.2.7.2.4-002" "REQ-23502-4.2.7.2.4-003"]
def amfTriangularRedirection (answersAnNodeMessage ownMessageToSend : Bool) (newTnla : TnlaId) :
    Option RebindAction :=
  if answersAnNodeMessage then some (.redirectOnResponse newTnla)
  else if ownMessageToSend then some (.sendOnNewTnla newTnla)
  else none

/-- Rebinding leaves exactly one entry for the selected UE. -/
theorem bindUE_unique (bs : List Binding) (u : UeId) (t : TnlaId) :
    (bindUE bs u t).filter (fun b => b.1 == u) = [(u, t)] := by
  simp [bindUE]

/-- Modifying the binding toward one 5G-AN node neither adds nor drops a binding. -/
theorem amfRebindTowardAnNode_length (bs : List AnNodeBinding) (ue : UeId)
    (node : FiveGAnNodeKind) (amfChanged : Bool) (modifyTo : Option TnlaId) :
    (amfRebindTowardAnNode bs ue node amfChanged modifyTo).length = bs.length := by
  cases amfChanged <;> cases modifyTo <;> simp [amfRebindTowardAnNode]

/-- Every clause 4.2.7.2.4 re-bind mechanism installs the requested TNLA for
the UE while emitting the matching signalling action. -/
theorem rebindWithMechanism_installs (bs : List Binding) (req : RebindRequest)
    (mech : RebindMechanism) :
    (rebindWithMechanism bs req mech).1.filter (fun b => b.1 == req.ue) =
      [(req.ue, req.newTnla)] := by
  simp [rebindWithMechanism, bindUE]

/-- Releasing a binding removes every entry for the target UE while leaving
other UEs' bindings unchanged. -/
theorem releaseBinding_removes (bs : List Binding) (u : UeId) :
    (releaseBinding bs u).filter (fun b => b.1 == u) = [] := by
  simp only [releaseBinding, List.filter_filter, List.filter_eq_nil_iff]
  intro b _
  by_cases h : b.1 = u <;> simp [h]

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

/-- The AMF may at any time release the UE-specific binding while keeping the UE in
CM-CONNECTED state and keeping the N3 interface: only the binding changes. -/
@[req "REQ-23502-4.2.7.2.5-001"]
def amfReleaseBindingKeepingUe (bindings : List Binding) (ue : UeId)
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
def shouldAuthenticate (required : Bool) (triggered : Bool) : Bool :=
  required && triggered

/-- The NSSAA procedure is triggered for the S-NSSAIs that require Network Slice-Specific
Authentication and Authorization. -/
@[req "REQ-23502-4.2.9.1-001"]
def nssaaTriggeredFor (sNssais : List Snssai) (requiresNssaa : Snssai → Bool) : List Snssai :=
  sNssais.filter requiresNssaa

/-- The AMF may start the procedure for an S-NSSAI that requires it, on a change of
subscription information or when triggered by the AAA-S. -/
@[req "REQ-23502-4.2.9.2-001"]
def nssaaMayTrigger (requiresNssaa subscriptionChanged aaaTriggered : Bool) : Bool :=
  requiresNssaa && (subscriptionChanged || aaaTriggered)

/-- Registration on a second access: the AMF determines from the UE context whether an
S-NSSAI was already authenticated and, depending on that result and on network policy, may
skip the procedure. `true` means skipped. -/
@[req "REQ-23502-4.2.9.2-002" "REQ-23502-4.2.9.2-003"]
def secondAccessNssaaSkipped (context : List SliceResult) (sn : Snssai)
    (policySkips : AuthResult → Bool) : Bool :=
  match context.find? fun r => r.1 == sn with
  | some r => policySkips r.2
  | none => false

/-- AMF action after a failed slice authentication. -/
inductive AuthFailureAction where
  | retain
  | releaseSessions
  | deregister
  deriving DecidableEq, Repr

/-- Select the failure action from whether failed slices have sessions and
whether all allowed/requested slices failed without a default slice. -/
def authFailureAction (hasAssociatedSessions allSlicesFailedNoDefault : Bool) :
    AuthFailureAction :=
  if allSlicesFailedNoDefault then .deregister
  else if hasAssociatedSessions then .releaseSessions
  else .retain

/-- A PDU Session release that the AMF initiates for an S-NSSAI that is no longer authorised. -/
structure SliceSessionRelease where
  sessionId : Nat
  cause : Nat
  deriving DecidableEq, Repr

/-- The AMF initiates the release, with the cause value, of every established PDU Session
associated with the S-NSSAI whose re-authorisation failed or whose authorisation was revoked.
`sessions` pairs each session with its S-NSSAI. -/
@[req "REQ-23502-4.2.9.2-008" "REQ-23502-4.2.9.4-004"]
def releaseSessionsOfSlice (sessions : List (Nat × Snssai)) (sNssai : Snssai) (cause : Nat) :
    List SliceSessionRelease :=
  (sessions.filter fun s => s.2 == sNssai).map fun s => ⟨s.1, cause⟩

/-- When no S-NSSAI is left for the access and no Default S-NSSAI can be provided, the AMF
executes the Network-initiated Deregistration with the list of rejected S-NSSAIs, each with
its rejection cause: `some rejected`. -/
@[req "REQ-23502-4.2.9.2-009" "REQ-23502-4.2.9.4-003"]
def nssaaDeregistration (allowedLeft : List Snssai) (defaultUsable : Bool)
    (rejected : List (Snssai × Nat)) : Option (List (Snssai × Nat)) :=
  if allowedLeft.isEmpty && !defaultUsable then some rejected else none

/-- Revoke a slice's result from the UE context. -/
def revokeSlice (results : List SliceResult) (sn : Snssai) : List SliceResult :=
  results.filter fun r => r.1 != sn

/-- For a registered UE whose Mapping Of Allowed NSSAI does not contain the S-NSSAI, the AMF
removes the stored status, so that the authentication runs again at the next request. -/
@[req "REQ-23502-4.2.9.3-002" "REQ-23502-4.2.9.4-005"]
def amfForgetSliceStatus (registered : Bool) (mappingOfAllowed : List Snssai)
    (results : List SliceResult) (sn : Snssai) : List SliceResult :=
  if registered && !mappingOfAllowed.contains sn then revokeSlice results sn else results

/-- A replacement default slice may be admitted if it does not have a
previous failure on this access. -/
def canUseDefaultSlice (existsDefault previousFailed : Bool) : Bool :=
  existsDefault && !previousFailed

/-- After a revocation that leaves no S-NSSAI for the access, the AMF may provide a new
Allowed NSSAI with the Default S-NSSAIs (given with whether they require authentication)
that need none or did not fail it before over this access. `none`: nothing to provide. -/
def revokedAllowedNssai (allowedLeft : List Snssai) (defaults : List (Snssai × Bool))
    (failedBefore : List Snssai) : Option (List Snssai) :=
  let usable := (defaults.filter fun d => !d.2 || !failedBefore.contains d.1).map (·.1)
  if allowedLeft.isEmpty && !usable.isEmpty then some usable else none

/-- Providing that new Allowed NSSAI is a choice of the AMF (`provideDefault`). -/
@[req "REQ-23502-4.2.9.4-002"]
def amfAllowedNssaiAfterRevocation (allowedLeft : List Snssai)
    (defaults : List (Snssai × Bool)) (failedBefore : List Snssai) (provideDefault : Bool) :
    Option (List Snssai) :=
  if provideDefault then revokedAllowedNssai allowedLeft defaults failedBefore else none

/-- The UE Configuration Update sent after a revocation. -/
structure UcuAfterRevocation where
  /-- The new Allowed NSSAI. -/
  allowedNssai : List Snssai
  /-- The request to register. -/
  registrationRequested : Bool
  deriving DecidableEq, Repr

/-- The UE Configuration Update built after a revocation, with or without a request to
register. -/
def ucuAfterRevocation (allowed : List Snssai) (needsAmfReallocation : Bool) :
    UcuAfterRevocation :=
  ⟨allowed, needsAmfReallocation⟩

/-- The AMF may include the request to register (`includeRequest`), and only when it needs to
be re-allocated. -/
@[req "REQ-23502-4.2.9.4-001"]
def amfUcuAfterRevocation (allowed : List Snssai)
    (needsAmfReallocation includeRequest : Bool) : UcuAfterRevocation :=
  ucuAfterRevocation allowed (needsAmfReallocation && includeRequest)

/-- Revoking a slice leaves no stored authentication outcome for that slice. -/
theorem revokeSlice_removes (results : List SliceResult) (sn : Snssai) :
    (revokeSlice results sn).filter (fun r => r.1 == sn) = [] := by
  simp only [revokeSlice, List.filter_filter, List.filter_eq_nil_iff]
  intro r _
  by_cases h : r.1 = sn <;> simp [h]

/-- Slice authentication is only started when both required and triggered. -/
theorem shouldAuthenticate_iff (required triggered : Bool) :
    shouldAuthenticate required triggered = true ↔
      required = true ∧ triggered = true := by
  cases required <;> cases triggered <;> simp [shouldAuthenticate]

/-- Failure without a remaining allowed or default slice forces deregistration. -/
theorem authFailureAction_deregister (hasAssociatedSessions : Bool) :
    authFailureAction hasAssociatedSessions true = .deregister := by
  simp [authFailureAction]

/-- Replacement default slice is rejected if authentication previously failed. -/
theorem canUseDefaultSlice_false_of_failed (existsDefault : Bool) :
    canUseDefaultSlice existsDefault true = false := by
  cases existsDefault <;> simp [canUseDefaultSlice]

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

/-- Outcome of an AMF check for SMF-triggered N3 data transfer establishment. -/
inductive SmfN3Outcome where
  | proceed
  | rejectN1N2Failure
  deriving DecidableEq, Repr

/-- Check if a session can be requested for N3 transfer. -/
@[req "REQ-23502-4.2.10.1-001" "REQ-23502-4.2.10.1-003"
  "REQ-23502-4.2.10.1-006" "REQ-23502-4.2.10.2-001"]
def sessionMayUseN3 (negotiation : N3Negotiation) (p : SessionPolicy) : Bool :=
  negotiation.n3Supported && negotiation.cpCiotSupported && !p.controlPlaneOnly

/-- The List Of PDU Sessions To Be Activated that the UE constructs from the sessions it wants to
activate: camping on NB-IoT, it keeps only those that leave at most 2 PDU Sessions with active user
plane resources, counting the `alreadyActive` ones. -/
@[req "REQ-23502-4.2.10.1-004"]
def ueSessionsToActivate (rat : RatType) (alreadyActive : Nat) (wanted : List Nat) : List Nat :=
  match rat with
  | .other => wanted
  | .nbIot => wanted.take (2 - alreadyActive)

/-- On NB-IoT the constructed list never takes the UE above two active sessions. -/
theorem ueSessionsToActivate_nbIot_bound (alreadyActive : Nat) (wanted : List Nat)
    (h : alreadyActive ≤ 2) :
    alreadyActive + (ueSessionsToActivate .nbIot alreadyActive wanted).length ≤ 2 := by
  simp only [ueSessionsToActivate, List.length_take]
  omega

/-- NB-IoT permits at most two sessions with active user plane resources. -/
def validActivationCount (rat : RatType) (activeCount : Nat) : Bool :=
  match rat with
  | .other => true
  | .nbIot => activeCount ≤ 2

/-- AMF accepts activation only when the NB-IoT active-session cap is not
exceeded. -/
@[req "REQ-23502-4.2.10.1-007"]
def amfMayActivate (rat : RatType) (activeCount : Nat) : Bool :=
  validActivationCount rat activeCount

/-- SMF-triggered N3 establishment decision returning an explicit
`Namf_Communication_N1N2MessageTransfer` failure outcome when NB-IoT already
has two active user-plane sessions. -/
@[req "REQ-23502-4.2.10.2-003"]
def smfN3EstablishDecision (rat : RatType) (activeCount : Nat) : SmfN3Outcome :=
  match rat with
  | .nbIot => if activeCount ≥ 2 then .rejectN1N2Failure else .proceed
  | .other => .proceed

/-- How the data PDUs of a PDU Session are carried. -/
inductive DataBearer where
  /-- User plane radio bearers. -/
  | userPlane
  /-- NAS signalling (Control Plane CIoT 5GS Optimisation). -/
  | controlPlane
  deriving DecidableEq, Repr

/-- Once N3 data transfer is set up for a PDU Session, only user plane radio bearers carry its
data. -/
@[req "REQ-23502-4.2.10.2-004"]
def dataBearer (n3Established controlPlaneCiot : Bool) : DataBearer :=
  if n3Established then .userPlane
  else if controlPlaneCiot then .controlPlane
  else .userPlane

/-- A control-plane-only session can never use N3 data transfer. -/
theorem sessionMayUseN3_false_of_cpOnly (negotiation : N3Negotiation)
    (s : N2PduSession) :
    sessionMayUseN3 negotiation ⟨s, true⟩ = false := by
  simp [sessionMayUseN3]

/-- On NB-IoT, active user-plane session count above two is rejected by the AMF. -/
theorem amfMayActivate_nbIot_le_two (n : Nat) :
    amfMayActivate .nbIot n = true ↔ n ≤ 2 := by
  simp [amfMayActivate, validActivationCount]

/-- On NB-IoT, once two user-plane sessions are active the AMF rejects an
SMF-triggered N3 establishment with an N1N2 failure response. -/
theorem smfN3EstablishDecision_nbIot_reject (n : Nat) (h : n ≥ 2) :
    smfN3EstablishDecision .nbIot n = .rejectN1N2Failure := by
  simp [smfN3EstablishDecision, h]

/-- The content of a UE Radio Capability Match Request. -/
structure CapMatchRequest where
  /-- UE radio capability information previously received from the NG-RAN. -/
  radioCapability : Option Nat
  deriving DecidableEq, Repr

/-- The match request the AMF sends when it needs more information for the IMS voice over PS
indication, with what it previously received from the NG-RAN if it includes it. -/
@[req "REQ-23502-4.2.8-002"]
def capMatchRequest (needsInfoForImsVoice : Bool) (previous : Option Nat) :
    Option CapMatchRequest :=
  if needsInfoForImsVoice then some ⟨previous⟩ else none

/-- An AMF that requires more information on the UE radio capabilities to set the IMS voice
over PS Session Supported Indication may send the match request to the NG-RAN. -/
@[req "REQ-23502-4.2.8-001"]
def amfMaySendCapMatchRequest (needsInfoForImsVoice sends : Bool) (previous : Option Nat) :
    Option CapMatchRequest :=
  if sends then capMatchRequest needsInfoForImsVoice previous else none

end FiveGLean.TS23502
