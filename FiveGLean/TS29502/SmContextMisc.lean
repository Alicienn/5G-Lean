/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.502 SM context miscellaneous procedures

Computable request, response, and state-transition models for inter-system
mobility, access changes, forwarding, release, and user-plane suspension.
-/

namespace FiveGLean.TS29502

/-- User-plane connection states used by miscellaneous SM context procedures. -/
inductive MiscUpState where
  | active | activating | deactivated | suspended
  deriving DecidableEq, Repr

/-- Procedure causes relevant to the clauses modelled in this packet. -/
inductive MiscCause where
  | insufficientUpResources | reactivation | duplicateSessionId
  | sliceCongestion | sliceUnavailable | handoverCancel | handoverFailure
  | noDataForwarding
  deriving DecidableEq, Repr

/-- Kind of operation requested by an AMF or I-SMF from an SMF. -/
inductive MiscOperation where
  | servingAmfUpdate | qosFlowModify | epsTo5gsHandover | forwardingSetup
  | forwardingRemove | bufferedDownlinkForward | release | suspend
  deriving DecidableEq, Repr

/-- Compact request body for the packet's Update SM Context operations. -/
structure MiscRequest where
  /-- Requested SM context operation. -/
  operation : MiscOperation
  /-- New serving AMF identity, when changing serving AMF. -/
  servingNfId : Option String := none
  /-- Whether the consumer advertises supported service features. -/
  supportsFeatures : Bool := false
  /-- Whether the request asks to release the PDU session. -/
  release : Bool := false
  /-- Procedure cause associated with release or failure handling. -/
  cause : Option MiscCause := none
  /-- Whether indirect data forwarding is being enabled or removed. -/
  dataForwarding : Option Bool := none
  /-- Downlink N9 forwarding tunnels at the target I-UPF. -/
  dlForwardingTunnels : List String := []
  /-- Uplink N9 forwarding tunnels at the target I-UPF. -/
  ulForwardingTunnels : List String := []
  /-- Tunnel endpoint for forwarding buffered downlink packets. -/
  n9ForwardingTunnel : Option String := none
  /-- Opaque N2 SM information received from or sent to the access network. -/
  n2Information : Option String := none
  /-- User location supplied with a suspension request. -/
  userLocation : Option String := none
  /-- Timestamp paired with the user location. -/
  locationTimestamp : Option String := none
  /-- Whether associated RAN resources may be skipped during release. -/
  skipRanRelease : Bool := false
  /-- Secondary RAT usage reports received during handover. -/
  secondaryRatReports : List String := []
  /-- EPS bearer contexts and their forwarding tunnel information. -/
  epsBearerContexts : List String := []
  /-- Requested user-plane connection state. -/
  upState : Option MiscUpState := none
  /-- Additional procedure-specific information when required. -/
  otherInfo : Option String := none
  deriving DecidableEq, Repr

/-- Response body and side effects returned by an SMF procedure. -/
structure MiscResponse where
  /-- HTTP status returned by the SMF. -/
  status : Nat
  /-- User-plane state included in the response. -/
  upState : Option MiscUpState := none
  /-- Failure cause included in the response. -/
  cause : Option MiscCause := none
  /-- Whether supported feature information is included. -/
  supportedFeatures : Bool := false
  /-- N2 information to return to the NF service consumer. -/
  n2Information : Option String := none
  /-- QoS flow identifiers switched successfully. -/
  successfulQfis : List Nat := []
  /-- QoS flow identifiers that failed to switch. -/
  failedQfis : List Nat := []
  /-- Tunnel details for direct or indirect forwarding. -/
  n2TunnelInformation : Option String := none
  /-- Whether the error is the missing EPS forwarding case. -/
  forbiddenNoForwarding : Bool := false
  deriving DecidableEq, Repr

/-- The small persistent SM context state shared by these procedures. -/
structure MiscSmContext where
  /-- Current user-plane connection state. -/
  upState : MiscUpState
  /-- Whether the N3 tunnel currently forwards traffic. -/
  n3TunnelActive : Bool
  /-- Stored access-network tunnel information. -/
  storedAnTunnel : Option String := none
  /-- Stored core-network tunnel information. -/
  storedCnTunnel : Option String := none
  /-- Indirect forwarding tunnels currently established. -/
  forwardingTunnels : List String := []
  /-- Whether release of the session has started. -/
  releaseStarted : Bool := false
  /-- Whether associated RAN resources are being released. -/
  ranReleaseRequested : Bool := false
  /-- Whether a handover procedure is pending. -/
  handoverPending : Bool := false
  deriving DecidableEq, Repr

/-- Whether a request carries the mandatory serving AMF identity. -/
@[req "REQ-29502-5.2.2.3.6-001" "REQ-29502-5.2.2.3.6-002" "REQ-29502-5.2.2.3.6-003" "REQ-29502-5.2.2.3.6-005"]
def miscServingAmfRequest (amf : String) (features : Bool) (other : Option String := none) : MiscRequest :=
  { operation := .servingAmfUpdate, servingNfId := some amf,
    supportsFeatures := features, otherInfo := other }

/-- Include the supported feature indicator only when sent and supported. -/
@[req "REQ-29502-5.2.2.3.6-004" "REQ-29502-5.2.2.3.6-006"]
def miscFeatureResponse (received supported : Bool) : MiscResponse :=
  { status := 200, supportedFeatures := received && supported }

/-- Return a failed activation with its cause, or a request to activate the UP. -/
@[req "REQ-29502-5.2.2.3.6-007" "REQ-29502-5.2.2.3.6-008"]
def miscActivationResponse (canActivate : Bool) : MiscResponse :=
  if canActivate then
    { status := 200, upState := some .activating, n2Information := some "assign-resources" }
  else
    { status := 200, upState := some .deactivated, cause := some .insufficientUpResources }

/-- Represent the NG-RAN request to modify this session's QoS flows. -/
@[req "REQ-29502-5.2.2.3.7-001" "REQ-29502-5.2.2.3.7-002" "REQ-29502-5.2.2.3.7-003"]
def miscQosModifyRequest (n2 : String) : MiscRequest :=
  { operation := .qosFlowModify, n2Information := some n2 }

/-- Return successful or failed QoS flow switching details. -/
@[req "REQ-29502-5.2.2.3.7-004" "REQ-29502-5.2.2.3.7-005" "REQ-29502-5.2.2.3.7-006" "REQ-29502-5.2.2.3.7-007"]
def miscQosModifyResponse (canSwitch : Bool) (ok failed : List Nat) : MiscResponse :=
  if canSwitch then
    { status := 200, n2Information := some "modify-confirm",
      successfulQfis := ok, failedQfis := failed }
  else
    { status := 500, n2Information := some "modify-unsuccessful" }

/-- Identify an EPS to 5GS handover using N26 and the base handover procedure. -/
@[req "REQ-29502-5.2.2.3.8.1-001" "REQ-29502-5.2.2.3.8.2-001"]
def miscEpsTo5gsRequest (n2 : String) : MiscRequest :=
  { operation := .epsTo5gsHandover, n2Information := some n2 }

/-- Successful response data for direct or indirect EPS-to-5GS forwarding. -/
@[req "REQ-29502-5.2.2.3.8.2-002" "REQ-29502-5.2.2.3.8.2-003" "REQ-29502-5.2.2.3.8.2-004"]
def miscEpsTo5gsResponse (indirect : Bool) (tunnel : String) : MiscResponse :=
  { status := 200, n2Information := none,
    n2TunnelInformation := if indirect then some ("CN:" ++ tunnel) else some ("E-RAB:" ++ tunnel) }

/-- Carry secondary RAT reports and the home-routed SMF switch in handover. -/
@[req "REQ-29502-5.2.2.3.8.3-001" "REQ-29502-5.2.2.3.8.3-002" "REQ-29502-5.2.2.3.8.3-003"]
def miscHandoverReports (reports : List String) : MiscRequest :=
  { operation := .epsTo5gsHandover, secondaryRatReports := reports }

/-- Timeout handling removes the local context and the remote V-SMF/I-SMF context. -/
@[req "REQ-29502-5.2.2.3.8.3-004" "REQ-29502-5.2.2.3.8.3-005"]
def miscHandoverTimeout (ctx : MiscSmContext) : MiscSmContext :=
  { ctx with handoverPending := false, releaseStarted := true }

/-- Cancel a prepared home-routed handover and release reserved resources. -/
@[req "REQ-29502-5.2.2.3.8.4-001" "REQ-29502-5.2.2.3.8.4-002"]
def miscCancelPreparedHandover (ctx : MiscSmContext) : MiscSmContext :=
  { ctx with handoverPending := false, forwardingTunnels := [] }

/-- Mark failed EPS-to-5GS handover cancellation and release reserved resources. -/
@[req "REQ-29502-5.2.2.3.8.5-001" "REQ-29502-5.2.2.3.8.5-002" "REQ-29502-5.2.2.3.8.5-003" "REQ-29502-5.2.2.3.8.5-004"]
def miscFailedHandover (ctx : MiscSmContext) : MiscSmContext :=
  { ctx with handoverPending := false, forwardingTunnels := [] }

/-- Gate setup of EPS data forwarding on forwarding enablement and received F-TEIDs. -/
@[req "REQ-29502-5.2.2.3.9.1-001" "REQ-29502-5.2.2.3.9.1-002"]
def miscShouldSetupEpsForwarding (enabled hasFteid : Bool) : Bool := enabled && hasFteid

/-- Request EPS forwarding with the MME bearer contexts and forwarding flag. -/
@[req "REQ-29502-5.2.2.3.9.2-001" "REQ-29502-5.2.2.3.9.2-002" "REQ-29502-5.2.2.3.9.2-003" "REQ-29502-5.2.2.3.9.2-004"]
def miscEpsForwardingRequest (bearers : List String) : MiscRequest :=
  { operation := .forwardingSetup, dataForwarding := some true, epsBearerContexts := bearers }

/-- Map EPS bearer identifiers to QoS flow identifiers for indirect forwarding. -/
@[req "REQ-29502-5.2.2.3.9.2-005"]
def miscMapEpsBearers (associations : List (String × Nat)) (bearers : List String) : List Nat :=
  (bearers.filterMap fun bearer => (associations.find? fun p => p.1 == bearer).map Prod.snd)

/-- Produce direct or indirect forwarding tunnel information in the success response. -/
@[req "REQ-29502-5.2.2.3.9.2-006" "REQ-29502-5.2.2.3.9.2-007" "REQ-29502-5.2.2.3.9.2-008" "REQ-29502-5.2.2.3.9.2-009"]
def miscEpsForwardingResponse (indirect : Bool) (tunnel : String) : MiscResponse :=
  { status := 200, n2Information := some "handover-command",
    n2TunnelInformation := some (if indirect then "CN-UPF:" ++ tunnel else "E-UTRAN:" ++ tunnel) }

/-- Return an error when SMF forwarding setup cannot proceed. -/
@[req "REQ-29502-5.2.2.3.9.2-010"]
def miscForwardingError : MiscResponse := { status := 500 }

/-- Missing forwarding F-TEIDs produce the specified forbidden response. -/
@[req "REQ-29502-5.2.2.3.9.2-011" "REQ-29502-5.2.2.3.9.2-012"]
def miscNoEpsForwarding (hasFteid : Bool) : MiscResponse :=
  if hasFteid then { status := 200 } else { status := 403, cause := some .noDataForwarding, forbiddenNoForwarding := true }

/-- Cancel EPS handover forwarding and resume the existing session. -/
@[req "REQ-29502-5.2.2.3.9.3-001" "REQ-29502-5.2.2.3.9.3-002"]
def miscCancelEpsForwarding (ctx : MiscSmContext) : MiscSmContext :=
  { ctx with handoverPending := false, forwardingTunnels := [] }

/-- Handle preparation failure by releasing its temporary resources. -/
@[req "REQ-29502-5.2.2.3.9.3-003" "REQ-29502-5.2.2.3.9.3-004"]
def miscEpsPreparationFailure (ctx : MiscSmContext) : MiscSmContext :=
  { ctx with handoverPending := false, forwardingTunnels := [] }

/-- Request release caused by PDU session reactivation. -/
@[req "REQ-29502-5.2.2.3.10-001" "REQ-29502-5.2.2.3.10-002" "REQ-29502-5.2.2.3.10-003" "REQ-29502-5.2.2.3.10-004"]
def miscReactivationRelease : MiscRequest :=
  { operation := .release, release := true, cause := some .reactivation }

/-- Duplicate-session handling releases the old context before resuming the initial request. -/
@[req "REQ-29502-5.2.2.3.11-001" "REQ-29502-5.2.2.3.11-002" "REQ-29502-5.2.2.3.11-003" "REQ-29502-5.2.2.3.11-004"]
def miscDuplicateSessionRelease : MiscRequest :=
  { operation := .release, release := true, cause := some .duplicateSessionId }

/-- Complete duplicate-session release and request RAN resource release when UP is active. -/
@[req "REQ-29502-5.2.2.3.11-005" "REQ-29502-5.2.2.3.11-006" "REQ-29502-5.2.2.3.11-007"]
def miscStartDuplicateRelease (ctx : MiscSmContext) : MiscSmContext :=
  { ctx with releaseStarted := true, ranReleaseRequested := ctx.upState == .active }

/-- Release a session associated with a detected unavailable slice. -/
@[req "REQ-29502-5.2.2.3.12-001" "REQ-29502-5.2.2.3.12-002" "REQ-29502-5.2.2.3.12-003" "REQ-29502-5.2.2.3.12-004"]
def miscSliceRelease (cause : MiscCause) (skipRan : Bool) : MiscRequest :=
  { operation := .release, release := true, cause := some cause, skipRanRelease := skipRan }

/-- Encode the allowed slice release cause and optional RAN release skip flag. -/
@[req "REQ-29502-5.2.2.3.12-005" "REQ-29502-5.2.2.3.12-006" "REQ-29502-5.2.2.3.12-007"]
def miscSliceReleaseValid (r : MiscRequest) : Bool :=
  r.release && (r.cause == some .sliceCongestion || r.cause == some .sliceUnavailable)

/-- Request I-SMF handover forwarding setup with target N9 tunnel lists. -/
@[req "REQ-29502-5.2.2.3.13-001" "REQ-29502-5.2.2.3.13-002" "REQ-29502-5.2.2.3.13-003" "REQ-29502-5.2.2.3.13-004"]
def miscN9ForwardingSetup (dl ul : List String) : MiscRequest :=
  { operation := .forwardingSetup, dataForwarding := some true,
    dlForwardingTunnels := dl, ulForwardingTunnels := ul }

/-- Preserve both downlink and uplink forwarding tunnel lists. -/
@[req "REQ-29502-5.2.2.3.13-005" "REQ-29502-5.2.2.3.13-006" "REQ-29502-5.2.2.3.13-007"]
def miscN9TunnelLists (r : MiscRequest) : List String × List String :=
  (r.dlForwardingTunnels, r.ulForwardingTunnels)

/-- Failed I-SMF handover forwarding setup returns an error. -/
@[req "REQ-29502-5.2.2.3.13-008"]
def miscN9SetupError : MiscResponse := { status := 500 }

/-- Request removal of the previously established indirect forwarding tunnels. -/
@[req "REQ-29502-5.2.2.3.13A-001" "REQ-29502-5.2.2.3.13A-002" "REQ-29502-5.2.2.3.13A-003" "REQ-29502-5.2.2.3.13A-004"]
def miscN9ForwardingRemove : MiscRequest :=
  { operation := .forwardingRemove, dataForwarding := some false }

/-- Successful forwarding removal returns no content; failure returns an error. -/
@[req "REQ-29502-5.2.2.3.13A-005" "REQ-29502-5.2.2.3.13A-006" "REQ-29502-5.2.2.3.13A-007"]
def miscN9RemovalResponse (success : Bool) : MiscResponse :=
  { status := if success then 204 else 500 }

/-- Request the old I-SMF to forward buffered downlink packets to allocated endpoints. -/
@[req "REQ-29502-5.2.2.3.14-001" "REQ-29502-5.2.2.3.14-002" "REQ-29502-5.2.2.3.14-003"]
def miscBufferedDlRequest (tunnel : String) : MiscRequest :=
  { operation := .bufferedDownlinkForward, n9ForwardingTunnel := some tunnel }

/-- Successful buffered forwarding triggers N4 modification and returns no content. -/
@[req "REQ-29502-5.2.2.3.14-004" "REQ-29502-5.2.2.3.14-005"]
def miscBufferedDlResponse (success : Bool) : MiscResponse :=
  { status := if success then 204 else 500 }

/-- Request suspension only when the SMF supports the feature. -/
@[req "REQ-29502-5.2.2.3.15-001" "REQ-29502-5.2.2.3.15-002" "REQ-29502-5.2.2.3.15-003" "REQ-29502-5.2.2.3.15-004"]
def miscSuspendRequest (supported : Bool) (location timestamp : String) : Option MiscRequest :=
  if supported then
    let request : MiscRequest := {
      operation := MiscOperation.suspend
      upState := some MiscUpState.suspended
      userLocation := some location
      locationTimestamp := some timestamp
    }
    some request
  else none

/-- Add the optional access-network suspend information to the request. -/
@[req "REQ-29502-5.2.2.3.15-005" "REQ-29502-5.2.2.3.15-006"]
def miscSuspendWithN2 (r : MiscRequest) (n2 : Option String) : MiscRequest :=
  { r with n2Information := n2 }

/-- Deactivate N3 and persist both tunnel endpoints while entering suspended state. -/
@[req "REQ-29502-5.2.2.3.15-007" "REQ-29502-5.2.2.3.15-008"]
def miscSuspendContext (ctx : MiscSmContext) (an cn : String) : Prod MiscSmContext MiscResponse :=
  let updated : MiscSmContext := { ctx with
    upState := MiscUpState.suspended,
    n3TunnelActive := false,
    storedAnTunnel := some an,
    storedCnTunnel := some cn }
  let response : MiscResponse := { status := 200, upState := some MiscUpState.suspended }
  (updated, response)

/-- A stored suspended context can page via AMF when a later downlink report arrives. -/
def miscPageOnDownlinkReport (ctx : MiscSmContext) : Bool :=
  ctx.upState == .suspended && ctx.storedAnTunnel.isSome && ctx.storedCnTunnel.isSome

end FiveGLean.TS29502
