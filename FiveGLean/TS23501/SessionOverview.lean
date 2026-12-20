/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Session

/-!
# TS 23.501: session management overview

Computable data and decisions for clauses 5.6.1, 5.6.4 and 5.6.8. The model reuses
`PduType`, `AccessType` and `SscMode` from `Session.lean`.
-/

namespace FiveGLean.TS23501

open FiveGLean.Spec

/-! ## Clause 5.6.1: subscription and session overview -/

/-- Per-DNN and per-S-NSSAI session subscription information. -/
@[req "REQ-23501-5.6.1-001" "REQ-23501-5.6.1-008" "REQ-23501-5.6.1-009"
  "REQ-23501-5.6.1-010" "REQ-23501-5.6.1-011" "REQ-23501-5.6.1-012"
  "REQ-23501-5.6.1-013" "REQ-23501-5.6.1-014" "REQ-23501-5.6.1-015"
  "REQ-23501-5.6.1-016" "REQ-23501-5.6.1-017" "REQ-23501-5.6.1-018"]
structure SmSubscription where
  /-- Subscribed data network names. -/
  subscribedDnns : List String := []
  /-- Default data network name, when supplied. -/
  defaultDnn : Option String := none
  /-- Allowed PDU session types and an optional default. -/
  allowedTypes : List PduType := []
  defaultType : Option PduType := none
  /-- Allowed SSC modes and an optional default. -/
  allowedSscModes : List SscMode := []
  defaultSscMode : Option SscMode := none
  /-- Session AMBR, default 5QI, and default ARP. -/
  sessionAmbr : Option Nat := none
  default5Qi : Option Nat := none
  defaultArp : Option Nat := none
  /-- Other subscription parameters for session establishment. -/
  ipIndex : Option Nat := none
  staticIpPrefix : Option String := none
  userPlaneSecurityPolicy : Option String := none
  chargingCharacteristics : Option String := none
  /-- Whether operator policy permits this information to be sent to a V-SMF in LBO mode. -/
  lboInformationSharing : Bool := false
  deriving Repr

/-- Operator policy governing replacement of a requested DNN. -/
@[req "REQ-23501-5.6.1-002" "REQ-23501-5.6.1-003"]
structure SmDnnReplacementPolicy where
  /-- DNNs explicitly listed for replacement per S-NSSAI. -/
  listedDnns : List (Prod String String) := []
  /-- Whether unsupported requested DNNs may be replaced. -/
  replaceUnsupported : Bool := false
  /-- Replacement DNN selected by operator policy. -/
  replacementDnn : Option String := none
  deriving Repr

/-- Whether the policy applies to the requested DNN and support status. -/
def SmDnnReplacementPolicy.applies (p : SmDnnReplacementPolicy) (snssai dnn : String)
    (supported : Bool) : Bool :=
  (List.contains p.listedDnns (snssai, dnn)) || (!supported && p.replaceUnsupported)

/-- Outcome of AMF DNN handling when NRF cannot select an SMF. -/
inductive SmDnnOutcome where
  /-- Proceed using the requested name. -/
  | proceed (dnn : String)
  /-- Proceed using the operator replacement name. -/
  | replaced (dnn : String)
  /-- Reject because the DNN is unsupported and replacement does not apply. -/
  | rejectUnsupported
  deriving DecidableEq, Repr

/-- Handle an unsupported or policy-listed DNN request. -/
@[req "REQ-23501-5.6.1-004" "REQ-23501-5.6.1-005"]
def smHandleDnn (p : SmDnnReplacementPolicy) (snssai dnn : String) (supported : Bool)
    : SmDnnOutcome :=
  if p.applies snssai dnn supported then
    match p.replacementDnn with
    | some replacement => .replaced replacement
    | none => if supported then .proceed dnn else .rejectUnsupported
  else if supported then .proceed dnn else .rejectUnsupported

/-- The UE passes a received trigger to its identified application. -/
@[req "REQ-23501-5.6.1-006"]
def smPassTrigger (trigger : String) : String := trigger

/-- An application can request a session for a specific DNN. -/
@[req "REQ-23501-5.6.1-007"]
structure SmApplicationDnnRequest where
  dnn : String
  deriving DecidableEq, Repr

/-- A wildcard subscription entry permits any DNN on its S-NSSAI. -/
@[req "REQ-23501-5.6.1-029"]
def smDnnSubscribed (subscription : SmSubscription) (dnn : String) (wildcard : Bool) : Bool :=
  wildcard || List.contains subscription.subscribedDnns dnn

/-- The service type of a PDU session: one access at a time or simultaneous multi-access. -/
@[req "REQ-23501-5.6.1-019" "REQ-23501-5.6.1-020" "REQ-23501-5.6.1-021"]
inductive SmConnectivity where
  | single (access : AccessType)
  | multiAccess
  deriving DecidableEq, Repr

/-- Access guidance sent by the home network for UE access selection. -/
@[req "REQ-23501-5.6.1-022"]
structure SmAccessPolicy where
  preferredAccesses : List AccessType := []
  deriving Repr

/-- Request to move a single-access session to the other access. -/
@[req "REQ-23501-5.6.1-023"]
def smMoveRequested (connectivity : SmConnectivity) : Bool :=
  match connectivity with
  | .single _ => true
  | .multiAccess => false

/-- Decide a single-access move independently for each session identifier. -/
@[req "REQ-23501-5.6.1-024"]
def smMoveSingleAccess (sessions : List (Prod Nat SmConnectivity)) (sessionId : Nat)
    (target : AccessType) : List (Prod Nat SmConnectivity) :=
  sessions.map fun entry =>
    if entry.1 == sessionId then
      match entry.2 with
      | .single _ => (entry.1, .single target)
      | .multiAccess => entry
    else entry

/-- Reject the unsupported control-plane-only move from 3GPP to non-3GPP access. -/
@[req "REQ-23501-5.6.1-025"]
def smRejectCpOnlyMove (sourceAccess targetAccess : AccessType) (controlPlaneOnly : Bool) : Bool :=
  sourceAccess == .threeGpp && targetAccess == .nonThreeGpp && controlPlaneOnly

/-- Establishment request identity and multi-access negotiation information. -/
@[req "REQ-23501-5.6.1-026" "REQ-23501-5.6.1-028"]
structure SmEstablishmentRequest where
  /-- The required PDU session identifier. -/
  sessionId : Nat
  /-- Whether the UE asks for a multi-access PDU session. -/
  maPduRequest : Bool := false
  /-- ATSSS capabilities supplied with an MA PDU request. -/
  atsssCapabilities : List String := []
  deriving Repr

/-- The PDU session identifier stored in UDM for cross-access handover. -/
@[req "REQ-23501-5.6.1-027"]
def smUdmSessionId (request : SmEstablishmentRequest) : Nat := request.sessionId

/-- Session inventory entry tying a session to its data network, access, SMF, UPF and path. -/
@[req "REQ-23501-5.6.1-030" "REQ-23501-5.6.1-031" "REQ-23501-5.6.1-032"
  "REQ-23501-5.6.1-034"]
structure SmSessionEntry where
  sessionId : Nat
  dnn : String
  access : SmConnectivity
  smfId : Nat
  upfN6Id : Nat
  /-- User-plane path elements between access network and DN-facing UPF. -/
  path : List Nat := []
  deriving Repr

/-- A per-session SMF registration record, suitable for UDM registration and deregistration. -/
@[req "REQ-23501-5.6.1-033"]
structure SmUdmRegistration where
  sessionId : Nat
  smfId : Nat
  registered : Bool
  deriving DecidableEq, Repr

/-- Update or remove the registration for exactly one PDU session. -/
def smSetUdmRegistration (records : List SmUdmRegistration) (sessionId smfId : Nat)
    (registered : Bool) : List SmUdmRegistration :=
  let retained := records.filter (fun r => r.sessionId != sessionId)
  if registered then { sessionId := sessionId, smfId := smfId, registered := true } :: retained
  else retained

/-! ## Clause 5.6.4: multiple anchors, UL CL and branching -/

/-- User-plane anchor configuration for a session, including optional UL classifiers and
branching-point source-prefix routing. -/
@[req "REQ-23501-5.6.4.1-001" "REQ-23501-5.6.4.2-001" "REQ-23501-5.6.4.2-002"
  "REQ-23501-5.6.4.2-003" "REQ-23501-5.6.4.2-004" "REQ-23501-5.6.4.2-006"
  "REQ-23501-5.6.4.2-007" "REQ-23501-5.6.4.2-008" "REQ-23501-5.6.4.2-009"
  "REQ-23501-5.6.4.2-010" "REQ-23501-5.6.4.3-001" "REQ-23501-5.6.4.3-002"
  "REQ-23501-5.6.4.3-003" "REQ-23501-5.6.4.3-005" "REQ-23501-5.6.4.3-006"]
structure SmAnchorPath where
  pduType : PduType
  anchors : List Nat := []
  ulClassifiers : List Nat := []
  branchingPoint : Option Nat := none
  ipv6Prefixes : List String := []
  /-- Destination prefix rules and their selected anchor. -/
  destinationRoutes : List (Prod String Nat) := []
  /-- Source prefix routes programmed at a branching point. -/
  sourceRoutes : List (Prod String Nat) := []
  /-- Whether local policy releases the session if its IPv4 PSA is removed. -/
  releaseWhenIpv4PsaRemoved : Bool := false
  /-- A temporary forwarding tunnel between source and target UL CL nodes. -/
  temporaryN9Forwarding : Option (Prod Nat Nat) := none
  /-- AF influence and late notification are represented as operator-visible flags. -/
  afInfluencesForwarding : Bool := false
  notifyAfOfDnaiChange : Bool := false
  /-- Whether SMF traffic routing was selected for EAS discovery with an EASDF. -/
  easdfTrafficRouting : Bool := false
  /-- Optional traffic functions enabled at a classifier or branching point. -/
  trafficMeasurement : Bool := false
  trafficReplication : Bool := false
  bitRateEnforcement : Bool := false
  /-- Continuity and service-use cases for a multi-homed session. -/
  makeBeforeBreak : Bool := false
  localAndCentralService : Bool := false
  deriving Repr

/-- Whether a PDU type can use a UL classifier. -/
@[req "REQ-23501-5.6.4.2-001"]
def smUlClassifierTypeAllowed (t : PduType) : Bool :=
  match t with
  | .ipv4 | .ipv6 | .ipv4v6 | .ethernet => true
  | .unstructured => false

/-- Insert or remove a UL classifier from the session path. -/
@[req "REQ-23501-5.6.4.2-002" "REQ-23501-5.6.4.2-003"]
def smSetUlClassifier (path : SmAnchorPath) (classifier : Nat) (insert : Bool)
    : SmAnchorPath :=
  if insert then { path with ulClassifiers := classifier :: path.ulClassifiers }
  else { path with ulClassifiers := path.ulClassifiers.filter fun item => item != classifier }

/-- Destination filtering by an UL classifier selects the first matching configured anchor. -/
@[req "REQ-23501-5.6.4.2-005"]
def smUlRoute (path : SmAnchorPath) (destinationPrefix : String) : Option Nat :=
  (path.destinationRoutes.find? (fun route => route.1 == destinationPrefix)).map Prod.snd

/-- Releasing the session after removal of its IPv4 PSA is governed by the configured policy. -/
@[req "REQ-23501-5.6.4.2-004"]
def smReleaseAfterIpv4PsaRemoval (path : SmAnchorPath) (ipv4PsaRemoved : Bool) : Bool :=
  path.releaseWhenIpv4PsaRemoved && ipv4PsaRemoved

/-- Configure a branching point to spread uplink traffic by source prefix. -/
@[req "REQ-23501-5.6.4.3-004"]
def smBranchRoute (path : SmAnchorPath) (sourcePrefix : String) : Option Nat :=
  (path.sourceRoutes.find? (fun route => route.1 == sourcePrefix)).map Prod.snd

/-- Report whether SMF selected traffic routing as part of EASDF-based EAS discovery. -/
@[req "REQ-23501-5.6.4.1-003"]
def smEasdfTrafficRouting (path : SmAnchorPath) : Bool := path.easdfTrafficRouting

/-- UE classification of the purpose of multi-homing using the referenced TS 23.502 method. -/
@[req "REQ-23501-5.6.4.3-007"]
inductive SmMultiHomingPurpose where
  | serviceContinuity
  | localAccess
  deriving DecidableEq, Repr

/-! ## Clause 5.6.8: selective UP connection activation -/

/-- CM state of the UE for one access. -/
inductive SmCmState where
  | idle
  | connected
  deriving DecidableEq, Repr

/-- A session's eligibility for UP activation on an access, according to UE policy and NSSAI. -/
structure SmActivationEligibility where
  sessionId : Nat
  access : AccessType
  uePolicyAllows : Bool
  snssaiAllowed : Bool
  deriving Repr

/-- A session can be reactivated only when both UE policy and access NSSAI permit it. -/
def SmActivationEligibility.allowed (e : SmActivationEligibility) : Bool :=
  e.uePolicyAllows && e.snssaiAllowed

/-- Selectively list the session identifiers eligible for activation on an access. -/
@[req "REQ-23501-5.6.8-001" "REQ-23501-5.6.8-002" "REQ-23501-5.6.8-005"
  "REQ-23501-5.6.8-008"]
def smAllowedSessions (sessions : List SmActivationEligibility) (access : AccessType)
    : List Nat :=
  (sessions.filter fun s => s.access == access && s.allowed).map fun item => item.sessionId

/-- Independent activation is supported for a CM-IDLE UE on the specified access. -/
@[req "REQ-23501-5.6.8-001" "REQ-23501-5.6.8-002"]
def smIndependentActivationSupported (state : SmCmState) (access : AccessType) : Bool :=
  state == .idle && (access == .threeGpp || access == .nonThreeGpp)

/-- The network can initiate reactivation when the UE is connected on the session's access. -/
@[req "REQ-23501-5.6.8-003"]
def smNetworkReactivationSupported (state : SmCmState) : Bool := state == .connected

/-- Paging may carry the session's associated access type when the UE is idle on 3GPP. -/
@[req "REQ-23501-5.6.8-004"]
def smPagingAccess (state : SmCmState) (sessionAccess : AccessType) : Option AccessType :=
  if state == .idle then some sessionAccess else none

/-- The 5GC reactivates a paged session over 3GPP only if it was included in the UE's list
and paging was due to pending downlink data. -/
@[req "REQ-23501-5.6.8-006"]
def smReactivatePagedSession (sessionId : Nat) (allowedSessions : List Nat)
    (pendingDownlink : Bool) : Bool :=
  (List.contains allowedSessions sessionId) && pendingDownlink

/-- Access type included in a notification for a UE connected over 3GPP. -/
@[req "REQ-23501-5.6.8-007" "REQ-23501-5.6.8-009"]
def smNotificationAccess (connectedAccess notifiedAccess : AccessType) : Option AccessType :=
  if connectedAccess == .threeGpp then some notifiedAccess else none

/-- Reply over 3GPP to a notification when that access is available. -/
@[req "REQ-23501-5.6.8-010"]
def smShouldReplyToNotification (threeGppAvailable : Bool) : Bool := threeGppAvailable

/-- An existing PDU session may be designated as always-on. -/
@[req "REQ-23501-5.6.8-011"]
structure SmAlwaysOnStatus where
  alwaysOn : Bool
  deriving DecidableEq, Repr

/-- Inactivity does not deactivate the UP connection of an always-on session. -/
@[req "REQ-23501-5.6.8-012"]
def smDeactivateForInactivity (status : SmAlwaysOnStatus) : Bool := !status.alwaysOn

/-! ## Simple properties -/

/-- A session is not reactivated unless it is in the allowed list and has pending downlink data. -/
theorem sm_reactivate_requires_membership_and_data (id : Nat) (allowed : List Nat)
    (pending : Bool) (h : smReactivatePagedSession id allowed pending = true) :
    And (List.Mem id allowed) (pending = true) := by
  simp [smReactivatePagedSession] at h
  exact h

/-- Always-on sessions are never deactivated for inactivity. -/
theorem sm_always_on_not_deactivated (h : SmAlwaysOnStatus) (ha : h.alwaysOn = true) :
    smDeactivateForInactivity h = false := by
  simp [smDeactivateForInactivity, ha]


end FiveGLean.TS23501

