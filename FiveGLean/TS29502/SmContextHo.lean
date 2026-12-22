/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29571.Subscription

/-!
# TS 29.502 handover update SM Context model

Computable state transitions for N2 and Xn handover preparation, execution, cancellation,
and inter-access handover updates. Tunnel endpoints are represented by natural-number
identifiers; opaque protocol transfer payloads are intentionally abstracted.
-/

namespace FiveGLean.TS29502

open FiveGLean.Spec

/-- Handover lifecycle values exposed by an SM context. -/
@[req "REQ-29502-5.2.2.3.4.1-001" "REQ-29502-5.2.2.3.4.1-002"
  "REQ-29502-5.2.2.3.4.1-003" "REQ-29502-5.2.2.3.4.1-004"]
inductive HoState where
  | none
  | preparing
  | prepared
  | completed
  | cancelled
  deriving DecidableEq, Repr

/-- Terminal lifecycle values also permitted by the specification. -/
@[req "REQ-29502-5.2.2.3.4.1-005" "REQ-29502-5.2.2.3.4.1-006"]
def HoState.terminal : HoState → Bool
  | .completed => true
  | .cancelled => true
  | .none => true
  | .preparing => false
  | .prepared => false

/-- Access type used by the inter-access handover case. -/
@[req "REQ-29502-5.2.2.3.5.2-003"]
abbrev HoAccess := FiveGLean.TS29571.AccessType

/-- Tunnel termination data for an N3 downlink path. -/
structure HoTunnel where
  address : Nat
  teid : Nat
  deriving DecidableEq, Repr

/-- SM context fields needed to model handover path changes. -/
structure HoContext where
  hoState : HoState := .none
  activeDownlink : HoTunnel
  previousDownlink : HoTunnel
  targetId : Option Nat := none
  uplinkFteid : Option HoTunnel := none
  targetDownlink : Option HoTunnel := none
  targetServingNfId : Option Nat := none
  servingNfId : Option Nat := none
  access : HoAccess := .access3gpp
  userPlaneActive : Bool := true
  deriving DecidableEq, Repr

/-- Information supplied for a handover preparation request. -/
@[req "REQ-29502-5.2.2.3.4.2-002" "REQ-29502-5.2.2.3.4.2-005"
  "REQ-29502-5.2.2.3.4.2-006" "REQ-29502-5.2.2.3.4.2-007"]
structure HoPrepareRequest where
  targetId : Nat
  targetServingNfId : Option Nat := none
  directPathAvailable : Bool := false
  supportedFeatures : Option Nat := none
  deriving DecidableEq, Repr

/-- Outcome of resource preparation at the SMF and target access node. -/
inductive HoPrepareResult where
  | ready (uplinkFteid : HoTunnel)
  | failed (cause : Nat)
  deriving DecidableEq, Repr

/-- Begin preparation and retain the existing serving AMF while storing the target AMF. -/
@[req "REQ-29502-5.2.2.3.4.2-001" "REQ-29502-5.2.2.3.4.2-003"
  "REQ-29502-5.2.2.3.4.2-004" "REQ-29502-5.2.2.3.4.2-013"]
def hoBeginPreparation (c : HoContext) (r : HoPrepareRequest) : HoContext :=
  { c with hoState := .preparing, targetId := some r.targetId, targetServingNfId := r.targetServingNfId, targetDownlink := none }

/-- Apply the SMF preparation result; a failure resets lifecycle state and target data. -/
@[req "REQ-29502-5.2.2.3.4.2-009" "REQ-29502-5.2.2.3.4.2-010"
  "REQ-29502-5.2.2.3.4.2-011" "REQ-29502-5.2.2.3.4.2-014"]
def hoPreparationResult (c : HoContext) (r : HoPrepareResult) : HoContext :=
  match r with
  | .ready up => { c with hoState := .preparing, uplinkFteid := some up }
  | .failed _ => { c with hoState := .none, targetId := none, uplinkFteid := none, targetDownlink := none, targetServingNfId := none }

/-- The selected uplink tunnel is assigned during preparation; it does not change DL routing. -/
def hoPrepared (c : HoContext) (target : HoTunnel) : HoContext :=
  { c with hoState := .prepared, targetDownlink := some target }

/-- Record that a target access node did not establish the requested resources. -/
@[req "REQ-29502-5.2.2.3.4.2-026"]
def hoResourceFailure (c : HoContext) (_cause : Nat) : HoContext :=
  { c with hoState := .none, targetDownlink := none, targetServingNfId := none }

/-- A consumer receiving an unsuccessful response considers preparation absent. -/
@[req "REQ-29502-5.2.2.3.4.2-018" "REQ-29502-5.2.2.3.4.2-030"]
def hoConsumerAfterError (c : HoContext) : HoContext :=
  { c with hoState := .none }

/-- Consumer request carrying the target-side downlink endpoint after successful setup. -/
@[req "REQ-29502-5.2.2.3.4.2-019" "REQ-29502-5.2.2.3.4.2-020"
  "REQ-29502-5.2.2.3.4.2-021" "REQ-29502-5.2.2.3.4.2-023"]
def hoTargetSetupRequest (c : HoContext) (target : HoTunnel) : HoContext :=
  { c with hoState := .prepared, targetDownlink := some target }

/-- Successful target resource setup leaves the context prepared for execution. -/
@[req "REQ-29502-5.2.2.3.4.2-024" "REQ-29502-5.2.2.3.4.2-025"]
def hoTargetSetupSuccess (c : HoContext) : HoContext :=
  { c with hoState := .prepared }

/-- Release reserved target resources and clear state when target setup fails. -/
@[req "REQ-29502-5.2.2.3.4.2-026"]
def hoTargetSetupFailure (c : HoContext) : HoContext :=
  { c with hoState := .none, targetDownlink := none, targetServingNfId := none }

/-- Execution request marks the handover completed and optionally changes serving AMF. -/
@[req "REQ-29502-5.2.2.3.4.3-001" "REQ-29502-5.2.2.3.4.3-002"
  "REQ-29502-5.2.2.3.4.3-003" "REQ-29502-5.2.2.3.4.3-004"]
def hoExecutionRequest (c : HoContext) (newServing : Option Nat) : HoContext :=
  { c with hoState := .completed, servingNfId := newServing.orElse (fun _ => c.servingNfId) }

/-- Complete handover: route downlink to the target, clear transient handover fields. -/
@[req "REQ-29502-5.2.2.3.4.3-008" "REQ-29502-5.2.2.3.4.3-009"
  "REQ-29502-5.2.2.3.4.3-010"]
def hoComplete (c : HoContext) : HoContext :=
  { c with hoState := .none, activeDownlink := c.targetDownlink.getD c.activeDownlink, previousDownlink := c.activeDownlink, targetDownlink := none, targetServingNfId := none }

/-- Complete the user-plane switch requested through an intermediate SMF. -/
@[req "REQ-29502-5.2.2.3.4.3-011"]
def hoCompleteViaIntermediate (c : HoContext) (target : HoTunnel) : HoContext :=
  { c with hoState := .none, activeDownlink := target, previousDownlink := c.activeDownlink, targetDownlink := none, targetServingNfId := none }

/-- Model a missing LADN presence indication as outside the service area. -/
@[req "REQ-29502-5.2.2.3.4.3-012"]
def hoLadnPresence (isLadn : Bool) (presence : Option Bool) : Bool :=
  if isLadn then presence.getD false else true

/-- Preserve the external policy decision associated with successful handover execution. -/

def hoExecutionPolicy (_c : HoContext) (policyAccepted : Bool) : Bool := policyAccepted

/-- Mark a successful session's execution as completed; failed sessions remain untouched. -/
@[req "REQ-29502-5.2.2.3.4.3-014"]
def hoCompleteSuccessfulOnly (c : HoContext) (succeeded : Bool) : HoContext :=
  if succeeded then hoComplete c else c

/-- A preparation timeout deactivates the session and terminates the attempt. -/
@[req "REQ-29502-5.2.2.3.4.3-015" "REQ-29502-5.2.2.3.4.3-016"]
def hoPreparationTimeout (c : HoContext) : HoContext :=
  { c with hoState := .none, userPlaneActive := false, targetServingNfId := none }

/-- Either release the failed session or retain it with user plane deactivated. -/
@[req "REQ-29502-5.2.2.3.4.3-017" "REQ-29502-5.2.2.3.4.3-018"]
def hoFailureDisposition (c : HoContext) (release : Bool) : Option HoContext :=
  if release then none else some { c with hoState := .none, userPlaneActive := false, targetServingNfId := none }

/-- Delegate intermediate-SMF failure handling to the supplied policy result. -/

def hoIntermediateFailure (_c : HoContext) (policyAccepted : Bool) : Bool := policyAccepted

/-- Cancellation request records the cancellation lifecycle value. -/
@[req "REQ-29502-5.2.2.3.4.3-020" "REQ-29502-5.2.2.3.4.4-001"
  "REQ-29502-5.2.2.3.4.4-002" "REQ-29502-5.2.2.3.4.4-003"]
def hoCancelRequest (c : HoContext) : HoContext := { c with hoState := .cancelled }

/-- Carry the cancellation cause as an opaque code while retaining other context data. -/
@[req "REQ-29502-5.2.2.3.4.4-004" "REQ-29502-5.2.2.3.4.4-005"
  "REQ-29502-5.2.2.3.4.4-006"]
def hoCancelWithCause (c : HoContext) (_cause : Nat) : HoContext :=
  { c with hoState := .cancelled }

/-- Cancel preparation, release target resources, and restore the old downlink path. -/
@[req "REQ-29502-5.2.2.3.4.4-007" "REQ-29502-5.2.2.3.4.4-008"]
def hoCancel (c : HoContext) : HoContext :=
  { c with hoState := .none, activeDownlink := c.previousDownlink, targetDownlink := none, targetServingNfId := none }

/-- Supported inter-access handover procedure selector. -/
@[req "REQ-29502-5.2.2.3.5.1-002"
  "REQ-29502-5.2.2.3.5.1-003" "REQ-29502-5.2.2.3.5.1-004"]
def hoInterAccessUsesUpdate (sameAmf samePlmn : Bool) : Bool := sameAmf || samePlmn

/-- A cross-PLMN target uses the separate create-context procedure. -/
@[req "REQ-29502-5.2.2.3.5.1-005" "REQ-29502-5.2.2.3.5.1-006"]
def hoInterAccessUsesCreate (samePlmn : Bool) : Bool := !samePlmn

/-- Record the permitted target-AMF location choice for a home-routed session. -/
@[req "REQ-29502-5.2.2.3.5.1-007"]
def hoHomeRoutedTargetAllowed (targetInVisitedPlmn n3iwfInHomePlmn : Bool) : Bool :=
  targetInVisitedPlmn || n3iwfInHomePlmn

/-- Inter-access handover request changes the access type in the individual context. -/
@[req "REQ-29502-5.2.2.3.5.2-001" "REQ-29502-5.2.2.3.5.2-002"
  "REQ-29502-5.2.2.3.5.2-003" "REQ-29502-5.2.2.3.5.2-004"]
def hoChangeAccess (c : HoContext) (target : HoAccess) : HoContext :=
  { c with access := target }

/-- Unavailable target access leaves the existing context unchanged and returns an error. -/
@[req "REQ-29502-5.2.2.3.5.2-005"]
def hoAccessHandoverResult (c : HoContext) (target : HoAccess) (canProceed : Bool) :
    Option HoContext :=
  if canProceed then some (hoChangeAccess c target) else none

/-- The anchor SMF admission decision is made before moving to the target access. -/

def hoSliceAdmissionBeforeMove (_c : HoContext) (admitted : Bool) : Bool := admitted

/-- Cancellation restores the previously active downlink termination point. -/
@[req "REQ-29502-5.2.2.3.4.4-007"]
theorem hoCancel_restores_previous (c : HoContext) :
    (hoCancel c).activeDownlink = c.previousDownlink := by
  rfl

/-- Completion switches the active downlink termination point to the prepared target. -/
@[req "REQ-29502-5.2.2.3.4.3-010"]
theorem hoComplete_switches_target (c : HoContext) (target : HoTunnel)
    (h : c.targetDownlink = some target) :
    (hoComplete c).activeDownlink = target := by
  simp [hoComplete, h, Option.getD]

end FiveGLean.TS29502

