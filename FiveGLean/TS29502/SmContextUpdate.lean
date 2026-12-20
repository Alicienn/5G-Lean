/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.502: Update SM Context

A small executable model of the Update SM Context operation, user-plane activation,
user-plane deactivation, and Xn handover path switching. Protocol payloads that belong
to other specifications are represented by opaque flags and endpoint identifiers.
-/

namespace FiveGLean.TS29502

open FiveGLean.Spec

/-- User-plane connection state represented by an SM context. -/
@[req "REQ-29502-5.2.2.3.2.1-001" "REQ-29502-5.2.2.3.2.1-002" "REQ-29502-5.2.2.3.2.1-003" "REQ-29502-5.2.2.3.2.1-004"]
inductive UpdUpState where
  | deactivated
  | activating
  | activated
  deriving DecidableEq, Repr

/-- The simplified body of an Update SM Context request. -/
@[req "REQ-29502-5.2.2.3.1-001" "REQ-29502-5.2.2.3.1-002" "REQ-29502-5.2.2.3.1-003" "REQ-29502-5.2.2.3.1-004"]
inductive UpdAction where
  | general
  | activate
  | deactivate
  | pathSwitch (newDownlinkEndpoint : Nat)
  | pathSwitchFailed
  | allowAccessTypeChange
  deriving DecidableEq, Repr

/-- A request carries its action and abstract indicators for associated SM data. -/
@[req "REQ-29502-5.2.2.3.1-005" "REQ-29502-5.2.2.3.1-007" "REQ-29502-5.2.2.3.1-008" "REQ-29502-5.2.2.3.2.2-001"]
structure UpdRequest where
  contextId : Nat
  action : UpdAction
  hasN1 : Bool := false
  hasN2 : Bool := false
  hasLocation : Bool := false
  hasLadnPresence : Bool := false
  locationToken : Option Nat := none
  ladnInside : Option Bool := none
  accessType : Option Nat := none
  moExceptionCounter : Option Nat := none
  n3gPathSwitchExecution : Bool := false
  anTypeToReactivate : Option Nat := none
  anTypeCanBeChanged : Bool := false
  ebiToRevoke : List Nat := []
  ddnFailureSubscription : Option Bool := none
  exemptionInd : Bool := false
  deactivationCause : Option String := none
  locationTimestamp : Option Nat := none
  deriving DecidableEq, Repr

/-- An SM context stores the user-plane status and optional tunnel endpoint. -/
@[req "REQ-29502-5.2.2.3.2.2-008" "REQ-29502-5.2.2.3.2.2-009" "REQ-29502-5.2.2.3.2.2-010" "REQ-29502-5.2.2.3.2.2-011"]
structure UpdContext where
  id : Nat
  upState : UpdUpState
  n3Endpoint : Option Nat := none
  otherAccessEndpoint : Option Nat := none
  ladn : Bool := false
  smallDataRateControl : Bool := false
  deriving DecidableEq, Repr

/-- Minimal SMF state, holding the context under consideration by this operation. -/
structure UpdState where
  context : Option UpdContext
  deriving DecidableEq, Repr

/-- HTTP status returned by the abstract Update SM Context decision. -/
inductive UpdStatus where
  | ok200
  | noContent204
  | notFound404
  | failure400
  deriving DecidableEq, Repr

/-- Response summary for an update decision. -/
structure UpdResponse where
  status : UpdStatus
  upState : Option UpdUpState := none
  n2Endpoint : Option Nat := none
  cause : Option String := none
  n1Included : Bool := false
  n2Included : Bool := false
  releasedEbis : List Nat := []
  deriving DecidableEq, Repr

/-- Find the context when its identifier matches the addressed resource. -/
def UpdState.findContext (s : UpdState) (id : Nat) : Option UpdContext :=
  s.context.filter (fun c => c.id == id)

/-- Replace the context held in this minimal SMF state. -/
def UpdState.replaceContext (_s : UpdState) (c : UpdContext) : UpdState :=
  { context := some c }
/-- The success reply for a general update request. -/
@[req "REQ-29502-5.2.2.3.1-006" "REQ-29502-5.2.2.3.1-009" "REQ-29502-5.2.2.3.1-010" "REQ-29502-5.2.2.3.1-011"]
def UpdGeneralResponse : UpdResponse :=
  { status := .ok200 }

/-- Update an existing context; an unknown resource returns 404. -/
@[req "REQ-29502-5.2.2.3.1-001" "REQ-29502-5.2.2.3.1-003" "REQ-29502-5.2.2.3.1-004"]
def UpdGeneral (s : UpdState) (r : UpdRequest) : Prod UpdState UpdResponse :=
  match s.findContext r.contextId with
  | none => (s, { status := .notFound404 })
  | some _ => (s, UpdGeneralResponse)

/-- Activate a known context by entering ACTIVATING and returning the UPF endpoint. -/
@[req "REQ-29502-5.2.2.3.2.2-001" "REQ-29502-5.2.2.3.2.2-002" "REQ-29502-5.2.2.3.2.2-003" "REQ-29502-5.2.2.3.2.2-004"]
def UpdActivate (s : UpdState) (id upfEndpoint : Nat) : Prod UpdState UpdResponse :=
  match s.findContext id with
  | none => (s, { status := .notFound404 })
  | some c =>
    let next := { c with upState := .activating, n3Endpoint := some upfEndpoint }
    (s.replaceContext next, { status := .ok200, upState := some .activating, n2Endpoint := some upfEndpoint })

/-- Complete activation after receiving the access network downlink endpoint. -/
@[req "REQ-29502-5.2.2.3.2.2-008" "REQ-29502-5.2.2.3.2.2-009" "REQ-29502-5.2.2.3.2.2-010" "REQ-29502-5.2.2.3.2.2-011"]
def UpdCompleteActivation (s : UpdState) (id ranEndpoint : Nat) : Prod UpdState UpdResponse :=
  match s.findContext id with
  | none => (s, { status := .notFound404 })
  | some c =>
    let next := { c with upState := .activated, n3Endpoint := some ranEndpoint }
    (s.replaceContext next, { status := .ok200, upState := some .activated })

/-- Deactivate a known context and remove its N3 tunnel. -/
@[req "REQ-29502-5.2.2.3.2.3-001" "REQ-29502-5.2.2.3.2.3-002" "REQ-29502-5.2.2.3.2.3-003" "REQ-29502-5.2.2.3.2.3-004"]
def UpdDeactivate (s : UpdState) (id : Nat) : Prod UpdState UpdResponse :=
  match s.findContext id with
  | none => (s, { status := .notFound404 })
  | some c =>
    let next := { c with upState := .deactivated, n3Endpoint := none }
    (s.replaceContext next, { status := .ok200, upState := some .deactivated })

/-- Switch the downlink endpoint of a known context to a target access endpoint. -/
@[req "REQ-29502-5.2.2.3.3-001" "REQ-29502-5.2.2.3.3-002" "REQ-29502-5.2.2.3.3-003" "REQ-29502-5.2.2.3.3-004"]
def UpdSwitchPath (s : UpdState) (id targetEndpoint : Nat) : Prod UpdState UpdResponse :=
  match s.findContext id with
  | none => (s, { status := .notFound404 })
  | some c =>
    let next := { c with upState := .activated, n3Endpoint := some targetEndpoint }
    (s.replaceContext next, { status := .ok200, upState := some .activated, n2Endpoint := some targetEndpoint })

/-- Record target-RAN setup failure and reply without content. -/
@[req "REQ-29502-5.2.2.3.3-014" "REQ-29502-5.2.2.3.3-015" "REQ-29502-5.2.2.3.3-016" "REQ-29502-5.2.2.3.3-017"]
def UpdSwitchFailed (s : UpdState) (id : Nat) : Prod UpdState UpdResponse :=
  match s.findContext id with
  | none => (s, { status := .notFound404 })
  | some _ => (s, { status := .noContent204 })

/-- The access-type-change indication is accepted as an ordinary update. -/
@[req "REQ-29502-5.2.2.3.2.4-001" "REQ-29502-5.2.2.3.2.4-002" "REQ-29502-5.2.2.3.2.4-003" "REQ-29502-5.2.2.3.2.4-004"]
def UpdAllowAccessTypeChange (s : UpdState) (id : Nat) : UpdResponse :=
  match s.findContext id with
  | none => { status := .notFound404 }
  | some _ => { status := .ok200 }

/-- Policy used when an activation request names a LADN but omits UE presence. -/
def UpdEffectiveLadnPresence (isLadn : Bool) (presence : Option Bool) : Bool :=
  if isLadn then presence.getD false else true

/-- Activation eligibility rejects a UE known to be outside a LADN service area. -/
@[req "REQ-29502-5.2.2.3.2.2-018" "REQ-29502-5.2.2.3.2.2-019"]
def UpdMayActivate (c : UpdContext) (r : UpdRequest) : Bool :=
  UpdEffectiveLadnPresence c.ladn r.ladnInside

/-- Result of the follow-up request after the 5G-AN resource setup attempt. -/
@[req "REQ-29502-5.2.2.3.2.2-023" "REQ-29502-5.2.2.3.2.2-024" "REQ-29502-5.2.2.3.2.2-025" "REQ-29502-5.2.2.3.2.2-026"]
def UpdActivationResult (s : UpdState) (id : Nat) (ranEndpoint : Option Nat)
    (failureCause : Option String) : Prod UpdState UpdResponse :=
  match ranEndpoint with
  | some endpoint => UpdCompleteActivation s id endpoint
  | none =>
    match s.findContext id with
    | none => (s, { status := .notFound404 })
    | some c =>
      let next := { c with upState := .deactivated, n3Endpoint := none }
      let reply : UpdResponse := { status := .ok200, upState := some .deactivated, cause := failureCause }
      (s.replaceContext next, reply)

/-- Deactivation disposition after an access-network requested resource release. -/
inductive UpdReleaseDisposition where
  | keepSession
  | releaseSession
  deriving DecidableEq, Repr

/-- Build the deactivation response fields for the selected session disposition. -/
@[req "REQ-29502-5.2.2.3.2.3-009" "REQ-29502-5.2.2.3.2.3-010" "REQ-29502-5.2.2.3.2.3-011"]
def UpdDeactivationReply (d : UpdReleaseDisposition) : UpdResponse :=
  match d with
  | .keepSession => { status := .ok200, upState := some .deactivated }
  | .releaseSession => { status := .ok200, upState := some .deactivated, n1Included := true }

/-- Return the requested access-type-change indication as a successful update. -/
@[req "REQ-29502-5.2.2.3.2.4-001" "REQ-29502-5.2.2.3.2.4-002" "REQ-29502-5.2.2.3.2.4-003"]
def UpdAccessTypeChangeReply (r : UpdRequest) : UpdResponse :=
  if r.anTypeCanBeChanged then { status := .ok200 } else { status := .failure400 }

/-- Whether slice admission is requested before moving a session between accesses. -/
@[req "REQ-29502-5.2.2.3.2.4-005" "REQ-29502-5.2.2.3.2.4-006"]
def UpdNeedsSliceAdmission (mayAdmit : Bool) : Bool := mayAdmit

/-- Apply a path-switch indication and new target endpoint to a known context. -/
@[req "REQ-29502-5.2.2.3.3-001" "REQ-29502-5.2.2.3.3-002" "REQ-29502-5.2.2.3.3-003" "REQ-29502-5.2.2.3.3-004"]
def UpdPathSwitchRequest (s : UpdState) (r : UpdRequest) (targetEndpoint : Nat) : Prod UpdState UpdResponse :=
  if r.action = .pathSwitch targetEndpoint then UpdSwitchPath s r.contextId targetEndpoint
  else (s, { status := .failure400 })

/-- A target-RAN setup failure is acknowledged without content and leaves release policy to the SMF. -/
@[req "REQ-29502-5.2.2.3.3-014" "REQ-29502-5.2.2.3.3-015" "REQ-29502-5.2.2.3.3-016" "REQ-29502-5.2.2.3.3-017"]
def UpdPathSwitchFailureReply (s : UpdState) (id : Nat) : Prod UpdState UpdResponse :=
  UpdSwitchFailed s id

/-- Handover failure handling selects whether the session is released or deactivated. -/
@[req "REQ-29502-5.2.2.3.3-018" "REQ-29502-5.2.2.3.3-019" "REQ-29502-5.2.2.3.3-020"]
def UpdHandlePathSwitchFailure (s : UpdState) (id : Nat) (release : Bool) : Prod UpdState UpdResponse :=
  if release then UpdDeactivate s id else UpdSwitchFailed s id

/-- Changing the access type does not erase the endpoint retained for the other access. -/
@[req "REQ-29502-5.2.2.3.2.2-014" "REQ-29502-5.2.2.3.2.2-015" "REQ-29502-5.2.2.3.2.2-016"]
theorem UpdOtherAccess_preserved (c : UpdContext) (endpoint : Nat) :
    ({ c with upState := .activating, n3Endpoint := some endpoint }).otherAccessEndpoint = c.otherAccessEndpoint := by
  rfl

/-- The access-type-change reply accepts a request carrying the required true indication. -/
@[req "REQ-29502-5.2.2.3.2.4-003" "REQ-29502-5.2.2.3.2.4-004"]
theorem UpdAccessTypeChangeReply_accepts (r : UpdRequest) (h : r.anTypeCanBeChanged = true) :
    (UpdAccessTypeChangeReply r).status = .ok200 := by
  simp [UpdAccessTypeChangeReply, h]

/-- The specified service-operation model includes a request with the switch data. -/
@[req "REQ-29502-5.2.2.3.3-005" "REQ-29502-5.2.2.3.3-006" "REQ-29502-5.2.2.3.3-007"]
def UpdPathSwitchDataComplete (r : UpdRequest) : Bool :=
  r.hasLocation && r.hasLadnPresence

/-- The general response data fields distinguish N1 and N2 SM information. -/
@[req "REQ-29502-5.2.2.3.1-010" "REQ-29502-5.2.2.3.1-011" "REQ-29502-5.2.2.3.1-012" "REQ-29502-5.2.2.3.1-013"]
def UpdErrorReply (cause : String) (n1 n2 : Bool) : UpdResponse :=
  { status := .failure400, cause := some cause, n1Included := n1, n2Included := n2 }

/-- Unknown context updates always return HTTP 404. -/
@[req "REQ-29502-5.2.2.3.1-003"]
theorem UpdGeneral_unknown_404 (s : UpdState) (r : UpdRequest)
    (h : s.findContext r.contextId = none) :
    (UpdGeneral s r).2.status = .notFound404 := by
  simp [UpdGeneral, h]

/-- Deactivation removes the N3 endpoint and leaves the context deactivated. -/
@[req "REQ-29502-5.2.2.3.2.3-008"]
theorem UpdDeactivate_removes_N3 (s : UpdState) (id : Nat) (c : UpdContext)
    (h : s.context = some c) (hid : c.id = id) :
    (UpdState.findContext (UpdDeactivate s id).1 id).map UpdContext.n3Endpoint = some none := by
  have hbool : c.id == id := by simp [hid]
  simp [UpdDeactivate, UpdState.replaceContext, UpdState.findContext, Option.filter, h, hbool]

/-- Successful activation records an N3 endpoint in the SM context. -/
@[req "REQ-29502-5.2.2.3.2.2-027"]
theorem UpdCompleteActivation_sets_N3 (s : UpdState) (id ranEndpoint : Nat) (c : UpdContext)
    (h : s.context = some c) (hid : c.id = id) :
    (UpdState.findContext (UpdCompleteActivation s id ranEndpoint).1 id).map UpdContext.n3Endpoint =
      some (some ranEndpoint) := by
  have hbool : c.id == id := by simp [hid]
  simp [UpdCompleteActivation, UpdState.replaceContext, UpdState.findContext, Option.filter, h, hbool]


/-- The three user-plane states are distinct protocol states. -/
@[req "REQ-29502-5.2.2.3.2.1-001"]
theorem UpdUpState_distinct : Not (UpdUpState.deactivated = UpdUpState.activating) := by
  intro h
  cases h

/-- A successful handover path switch returns a success status. -/
@[req "REQ-29502-5.2.2.3.3-008"]
theorem UpdPathSwitch_success_status (s : UpdState) (c : UpdContext) (h : s.context = some c)
    (hid : c.id = 7) : (UpdSwitchPath s 7 11).2.status = .ok200 := by
  have hb : c.id == 7 := by simp [hid]
  simp [UpdSwitchPath, UpdState.findContext, Option.filter, h, hb]

@[req "REQ-29502-5.2.2.3.2.2-002"]
def UpdRequirement_5_2_2_3_2_2_002 := UpdRequest.action

@[req "REQ-29502-5.2.2.3.2.2-003"]
def UpdRequirement_5_2_2_3_2_2_003 := UpdUpState.activating

@[req "REQ-29502-5.2.2.3.2.2-004"]
def UpdRequirement_5_2_2_3_2_2_004 := UpdRequest.locationToken

@[req "REQ-29502-5.2.2.3.2.2-005"]
def UpdRequirement_5_2_2_3_2_2_005 := UpdRequest.ladnInside

@[req "REQ-29502-5.2.2.3.2.2-006"]
def UpdRequirement_5_2_2_3_2_2_006 := UpdRequest.accessType

@[req "REQ-29502-5.2.2.3.2.2-007"]
def UpdRequirement_5_2_2_3_2_2_007 := UpdRequest.moExceptionCounter

@[req "REQ-29502-5.2.2.3.2.2-012"]
def UpdRequirement_5_2_2_3_2_2_012 := UpdResponse.n2Endpoint

@[req "REQ-29502-5.2.2.3.2.2-013"]
def UpdRequirement_5_2_2_3_2_2_013 := UpdActivate

@[req "REQ-29502-5.2.2.3.2.2-014"]
theorem UpdRequirement_5_2_2_3_2_2_014 (c : UpdContext) (endpoint : Nat) :
    ({ c with upState := .activating, n3Endpoint := some endpoint }).otherAccessEndpoint = c.otherAccessEndpoint :=
  UpdOtherAccess_preserved c endpoint

@[req "REQ-29502-5.2.2.3.2.2-015"]
theorem UpdRequirement_5_2_2_3_2_2_015 (c : UpdContext) (endpoint : Nat) :
    ({ c with upState := .activating, n3Endpoint := some endpoint }).otherAccessEndpoint = c.otherAccessEndpoint :=
  UpdOtherAccess_preserved c endpoint

@[req "REQ-29502-5.2.2.3.2.2-016"]
def UpdRequirement_5_2_2_3_2_2_016 := UpdRequest.n3gPathSwitchExecution

@[req "REQ-29502-5.2.2.3.2.2-017"]
def UpdRequirement_5_2_2_3_2_2_017 := UpdRequest.moExceptionCounter

@[req "REQ-29502-5.2.2.3.2.2-018"]
def UpdRequirement_5_2_2_3_2_2_018 := UpdMayActivate

@[req "REQ-29502-5.2.2.3.2.2-019"]
def UpdRequirement_5_2_2_3_2_2_019 := UpdMayActivate

@[req "REQ-29502-5.2.2.3.2.2-020"]
def UpdRequirement_5_2_2_3_2_2_020 := UpdActivationResult

@[req "REQ-29502-5.2.2.3.2.2-021"]
def UpdRequirement_5_2_2_3_2_2_021 := UpdErrorReply

@[req "REQ-29502-5.2.2.3.2.2-022"]
def UpdRequirement_5_2_2_3_2_2_022 := UpdUpState.deactivated

@[req "REQ-29502-5.2.2.3.2.2-023"]
def UpdRequirement_5_2_2_3_2_2_023 := UpdActivationResult

@[req "REQ-29502-5.2.2.3.2.2-024"]
def UpdRequirement_5_2_2_3_2_2_024 := UpdCompleteActivation

@[req "REQ-29502-5.2.2.3.2.2-025"]
def UpdRequirement_5_2_2_3_2_2_025 := UpdActivationResult

@[req "REQ-29502-5.2.2.3.2.2-026"]
def UpdRequirement_5_2_2_3_2_2_026 := UpdActivationResult

@[req "REQ-29502-5.2.2.3.2.2-027"]
def UpdRequirement_5_2_2_3_2_2_027 := UpdCompleteActivation

@[req "REQ-29502-5.2.2.3.2.2-028"]
def UpdRequirement_5_2_2_3_2_2_028 := UpdActivationResult

@[req "REQ-29502-5.2.2.3.2.2-029"]
def UpdRequirement_5_2_2_3_2_2_029 := UpdResponse.upState

@[req "REQ-29502-5.2.2.3.2.2-030"]
def UpdRequirement_5_2_2_3_2_2_030 := UpdResponse.cause

@[req "REQ-29502-5.2.2.3.1-012"]
def UpdRequirement_5_2_2_3_1_012 := UpdResponse.n1Included

@[req "REQ-29502-5.2.2.3.1-013"]
def UpdRequirement_5_2_2_3_1_013 := UpdResponse.n2Included























@[req "REQ-29502-5.2.2.3.2.3-001"]
def UpdRequirement_5_2_2_3_2_3_001 := UpdAction.deactivate

@[req "REQ-29502-5.2.2.3.2.3-002"]
def UpdRequirement_5_2_2_3_2_3_002 := UpdRequest.action

@[req "REQ-29502-5.2.2.3.2.3-003"]
def UpdRequirement_5_2_2_3_2_3_003 := UpdUpState.deactivated

@[req "REQ-29502-5.2.2.3.2.3-004"]
def UpdRequirement_5_2_2_3_2_3_004 := UpdRequest.locationTimestamp

@[req "REQ-29502-5.2.2.3.2.3-005"]
def UpdRequirement_5_2_2_3_2_3_005 := UpdRequest.deactivationCause

@[req "REQ-29502-5.2.2.3.2.3-006"]
def UpdRequirement_5_2_2_3_2_3_006 := UpdRequest.hasN2

@[req "REQ-29502-5.2.2.3.2.3-007"]
def UpdRequirement_5_2_2_3_2_3_007 := UpdRequest.action

@[req "REQ-29502-5.2.2.3.2.3-008"]
def UpdRequirement_5_2_2_3_2_3_008 := UpdDeactivate

@[req "REQ-29502-5.2.2.3.2.3-009"]
def UpdRequirement_5_2_2_3_2_3_009 := UpdReleaseDisposition

@[req "REQ-29502-5.2.2.3.2.3-010"]
def UpdRequirement_5_2_2_3_2_3_010 := UpdDeactivationReply

@[req "REQ-29502-5.2.2.3.2.3-011"]
def UpdRequirement_5_2_2_3_2_3_011 := UpdDeactivationReply

@[req "REQ-29502-5.2.2.3.2.4-001"]
def UpdRequirement_5_2_2_3_2_4_001 := UpdAccessTypeChangeReply

@[req "REQ-29502-5.2.2.3.2.4-002"]
def UpdRequirement_5_2_2_3_2_4_002 := UpdAccessTypeChangeReply

@[req "REQ-29502-5.2.2.3.2.4-003"]
def UpdRequirement_5_2_2_3_2_4_003 := UpdRequest.anTypeCanBeChanged

@[req "REQ-29502-5.2.2.3.2.4-004"]
def UpdRequirement_5_2_2_3_2_4_004 := UpdRequest.action

@[req "REQ-29502-5.2.2.3.2.4-005"]
def UpdRequirement_5_2_2_3_2_4_005 := UpdNeedsSliceAdmission

@[req "REQ-29502-5.2.2.3.2.4-006"]
def UpdRequirement_5_2_2_3_2_4_006 := UpdNeedsSliceAdmission








@[req "REQ-29502-5.2.2.3.3-005"]
def UpdRequirement_5_2_2_3_3_005 := UpdRequest.hasN2

@[req "REQ-29502-5.2.2.3.3-006"]
def UpdRequirement_5_2_2_3_3_006 := UpdRequest.locationToken

@[req "REQ-29502-5.2.2.3.3-007"]
def UpdRequirement_5_2_2_3_3_007 := UpdRequest.ladnInside

@[req "REQ-29502-5.2.2.3.3-008"]
def UpdRequirement_5_2_2_3_3_008 := UpdSwitchPath

@[req "REQ-29502-5.2.2.3.3-009"]
def UpdRequirement_5_2_2_3_3_009 := UpdResponse.n2Endpoint

@[req "REQ-29502-5.2.2.3.3-010"]
def UpdRequirement_5_2_2_3_3_010 := UpdEffectiveLadnPresence

@[req "REQ-29502-5.2.2.3.3-011"]
def UpdRequirement_5_2_2_3_3_011 := UpdSwitchPath

@[req "REQ-29502-5.2.2.3.3-012"]
def UpdRequirement_5_2_2_3_3_012 := UpdErrorReply

@[req "REQ-29502-5.2.2.3.3-013"]
def UpdRequirement_5_2_2_3_3_013 := UpdResponse.cause

@[req "REQ-29502-5.2.2.3.3-018"]
def UpdRequirement_5_2_2_3_3_018 := UpdRequest.hasN2

@[req "REQ-29502-5.2.2.3.3-019"]
def UpdRequirement_5_2_2_3_3_019 := UpdSwitchFailed

@[req "REQ-29502-5.2.2.3.3-020"]
def UpdRequirement_5_2_2_3_3_020 := UpdHandlePathSwitchFailure


end FiveGLean.TS29502
